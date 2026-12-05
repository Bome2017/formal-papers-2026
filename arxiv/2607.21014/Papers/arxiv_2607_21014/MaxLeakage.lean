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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2607_21014.Protocol

/-!
# Per-Server Maximal Leakage, Monotonicity, and Boundary Analysis

This module formalizes Section IV-C (`subsec:max_leakage`), the maximal leakage half of Theorem 2
(`thm:maxl_rate`, equation `eq:max_leakage_closed`), Remark 3 (`rem:max_properties`), and a
genuine-carrier star-graph counterexample (`completeBipartiteGraph (Fin 3) (Fin 1)`) for the
$U_n = K$ boundary case of `arXiv:2607.21014v1`. All results in this module rely solely on
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.maxLeakage_eq_query_response`,
  `Papers.arxiv_2607_21014.maxLeakage_eq_logb_sum_sup_query`,
  `Papers.arxiv_2607_21014.maxLeakage_eq_logb_sum_sup_queryUp`,
  `Papers.arxiv_2607_21014.maxLeakage_nonneg`: query-response equivalence, upstream reduction to
  $Q_n^{\uparrow}$, and nonnegativity.
* `Papers.arxiv_2607_21014.maxLeakage_eq_zero_of_mem_firstPart`,
  `Papers.arxiv_2607_21014.maxLeakage_half`,
  `Papers.arxiv_2607_21014.isMaxPrivate_half`: zero leakage on $\mathcal{I}_1$ and at $p = 1/2$.
* `Papers.arxiv_2607_21014.maxLeakagePolySum`,
  `Papers.arxiv_2607_21014.maxLeakagePolySum_eq_div`,
  `Papers.arxiv_2607_21014.sup'_upQueryCondProb_of_ne_zero`,
  `Papers.arxiv_2607_21014.sum_sup'_upQueryCondProb_ne_zero`,
  `Papers.arxiv_2607_21014.sup'_upQueryCondProb_zero_of_lt`,
  `Papers.arxiv_2607_21014.sup'_upQueryCondProb_zero_of_eq`: polynomial sum, per-vector
  maximizers, and binomial weight summation.
* `Papers.arxiv_2607_21014.maxLeakage_eq_exact`,
  `Papers.arxiv_2607_21014.maxLeakage_eq_closed_of_upstreamDeg_lt`,
  `Papers.arxiv_2607_21014.maxLeakage_le_closed`,
  `Papers.arxiv_2607_21014.maxLeakage_eq_logb_polySum_of_upstreamDeg_eq`,
  `Papers.arxiv_2607_21014.maxLeakage_lt_closed_of_upstreamDeg_eq`: unified formula for all $n$
  and $p \in [1/2, 1]$, closed form under $U_n < K$, boundary $U_n = K$ form, and gap.
* `Papers.arxiv_2607_21014.strictMono_maxLeakage_closed_in_deg`,
  `Papers.arxiv_2607_21014.strictMonoOn_maxLeakage_in_bias`: strict monotonicity in $U_n$
  and $p$.
* `Papers.arxiv_2607_21014.starK31Partition`,
  `Papers.arxiv_2607_21014.starK31_maxLeakage_lt_closed`: star-graph $K_{3,1}$ counterexample
  for `eq:max_leakage_closed` when $U_n = K$.

## Source correspondence

* Section II-B (`def:max_leakage`, `eq:max_leakage`), Section III-B (`thm:maxl_rate`,
  `eq:max_leakage_closed`), and Section IV-C (`subsec:max_leakage`, `eq:max_red`, `eq:ratio`,
  `eq:max_w0`, `eq:max_w1`, `eq:sum_expanded`, `eq:sum_max`, `rem:max_properties`) of
  `main.tex`.

## Formalization Notes

* Equation `eq:max_w0` (and hence `eq:max_leakage_closed` in Theorem 2 `thm:maxl_rate`) assumes a
  non-upstream edge $m \notin \mathcal{U}_n$ exists when $q^{\uparrow} = \mathbf{0}$, requiring
  $U_n < K$. When $U_n = K$ (e.g., on `completeBipartiteGraph (Fin 3) (Fin 1)` at `Sum.inr 0`
  with $p = 7 / 10$), the true maximizer for $q^{\uparrow} = \mathbf{0}$ is
  $(1 - p) p^{U_n - 1} < p^{U_n}$, giving strict inequality in `eq:max_leakage_closed`. Also the
  rational expression `(p + p ^ U * (1 - 2 * p)) / (1 - p)` has a removable singularity at
  `p = 1`, where `maxLeakagePolySum p U` evaluates continuously to `U + 1`.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators
open MeasureTheory ProbabilityTheory PaperLib

section GeneralReduction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ b : ZMod 2, f b) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Joint observation `(query P n ω, response P n ω)` has the same `maximalLeakageRV` from
`desiredEdge` as observing `query P n ω` alone. -/
theorem maximalLeakageRV_desiredEdge_query_response (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge
      (fun ω ↦ (query P n ω, response P n ω)) (protocolMeasure G p) =
      InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge (query P n)
        (protocolMeasure G p) := by
  let γ : (↥(G.neighborFinset n) → ZMod 2) → ZMod 2 → ℝ :=
    fun q a ↦ if q = 0 then (if a = 0 then 1 else 0) else 1 / 2
  refine InformationTheory.maximalLeakageRV_prod_right_eq_of_cond_factor (γ := γ)
    (fun q a ↦ by dsimp [γ]; split_ifs <;> norm_num)
    (fun q ↦ by
      rw [sum_zmod2]; dsimp [γ]; have h10 : (1 : ZMod 2) ≠ 0 := by decide
      split_ifs <;> norm_num [h10])
    (fun e q a ↦ ?_)
  have h1 : ProtocolOutcome.desiredEdge ⁻¹' {e} ∩
      (query P n ⁻¹' {q} ∩ response P n ⁻¹' {a}) =
      {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω = q ∧ response P n ω = a} := rfl
  have h2 : ProtocolOutcome.desiredEdge ⁻¹' {e} ∩ query P n ⁻¹' {q} =
      {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω = q} := rfl
  rw [h1, h2]
  exact prob_desiredEdge_query_response P hE hp n e q a

/-- Observing `(query P n ω, response P n ω)` yields the exact same per-server maximal leakage as
`maxLeakage P p n`. -/
theorem maxLeakage_eq_query_response (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    maxLeakage P p n =
      InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge
        (fun ω ↦ (query P n ω, response P n ω)) (protocolMeasure G p) / Real.log 2 := by
  rw [maxLeakage_def, maximalLeakageRV_desiredEdge_query_response P hE hp n]

/-- Explicit `logb 2` partition-sum formula for `maxLeakage P p n` (`eq:max_leakage`). -/
theorem maxLeakage_eq_logb_sum_sup_query (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    maxLeakage P p n =
      Real.logb 2
        (∑ q : ↥(G.neighborFinset n) → ZMod 2,
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
            downQueryProb P p n (queryDecompEquiv P n q).1 *
              upQueryCondProb P p n e (queryDecompEquiv P n q).2) := by
  have : Nonempty ↥G.edgeFinset := Finset.Nonempty.to_subtype hE
  have hK_ne : (G.edgeFinset.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')
  rw [maxLeakage_def, InformationTheory.maximalLeakageRV_def,
    InformationTheory.maximalLeakageRVSum_eq_sum_sup', Real.logb]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1; funext e
  have hset : ProtocolOutcome.desiredEdge ⁻¹' {e} ∩ query P n ⁻¹' {q} =
      {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ query P n ω = q} := rfl
  rw [desiredEdge_prob hE hp e, ite_eq_right_iff.mpr (fun h ↦ absurd h hK_ne), hset,
    prob_desiredEdge_query P hE hp n e q, mul_assoc, mul_div_cancel_left₀ _ hK_ne]

/-- Reduction of per-server maximal leakage from the full query `Q_n` to the upstream subvector
`Q_n^↑` (`eq:max_red`). -/
theorem maxLeakage_eq_logb_sum_sup_queryUp (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (n : V) :
    maxLeakage P p n =
      Real.logb 2
        (∑ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
            upQueryCondProb P p n e qu) := by
  have : Nonempty ↥G.edgeFinset := Finset.Nonempty.to_subtype hE
  have hK_ne : (G.edgeFinset.card : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne')
  have hcomp : (queryDecompEquiv P n) ∘ (query P n) =
      fun ω ↦ (queryDown P n ω, queryUp P n ω) := funext (queryDecompEquiv_query P n)
  have hred₁ : InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge (query P n)
      (protocolMeasure G p) =
      InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge
        (fun ω ↦ (queryDown P n ω, queryUp P n ω)) (protocolMeasure G p) := by
    rw [← hcomp, InformationTheory.maximalLeakageRV_comp_equiv_right]
  have hred₂ : InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge
      (fun ω ↦ (queryDown P n ω, queryUp P n ω)) (protocolMeasure G p) =
      InformationTheory.maximalLeakageRV ProtocolOutcome.desiredEdge (queryUp P n)
        (protocolMeasure G p) := by
    refine InformationTheory.maximalLeakageRV_prod_left_eq_of_cond_factor
      (γ := fun _ qd ↦ downQueryProb P p n qd)
      (fun _ qd ↦ downQueryProb_nonneg P hp n qd)
      (fun _ ↦ sum_downQueryProb_eq_one P p n)
      (fun e qu qd ↦ ?_)
    have h1 : ProtocolOutcome.desiredEdge ⁻¹' {e} ∩
        (queryUp P n ⁻¹' {qu} ∩ queryDown P n ⁻¹' {qd}) =
        {ω : ProtocolOutcome G |
          ω.desiredEdge = e ∧ queryDown P n ω = qd ∧ queryUp P n ω = qu} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]; tauto
    have h2 : ProtocolOutcome.desiredEdge ⁻¹' {e} ∩ queryUp P n ⁻¹' {qu} =
        {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ queryUp P n ω = qu} := rfl
    rw [h1, h2, prob_desiredEdge_queryDown_queryUp P hE hp n e qd qu,
      prob_desiredEdge_queryUp P hE hp n e qu]; ring
  rw [maxLeakage_def, hred₁, hred₂, InformationTheory.maximalLeakageRV_def,
    InformationTheory.maximalLeakageRVSum_eq_sum_sup', Real.logb]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun qu _ ↦ ?_
  congr 1; funext e
  have hset : ProtocolOutcome.desiredEdge ⁻¹' {e} ∩ queryUp P n ⁻¹' {qu} =
      {ω : ProtocolOutcome G | ω.desiredEdge = e ∧ queryUp P n ω = qu} := rfl
  rw [desiredEdge_prob hE hp e, ite_eq_right_iff.mpr (fun h ↦ absurd h hK_ne), hset,
    prob_desiredEdge_queryUp P hE hp n e qu, mul_div_cancel_left₀ _ hK_ne]

/-- The upstream maximal-leakage partition sum is at least `1`. -/
theorem one_le_sum_sup'_upQueryCondProb (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (p : ℝ) (n : V) :
    1 ≤ ∑ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
        upQueryCondProb P p n e qu := by
  have ⟨e₀, he₀⟩ := hE
  let e : ↥G.edgeFinset := ⟨e₀, he₀⟩
  calc
    (1 : ℝ) = ∑ qu : ↥(P.upstreamNeighbors n) → ZMod 2, upQueryCondProb P p n e qu :=
      (sum_upQueryCondProb_eq_one P p n e).symm
    _ ≤ ∑ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e' ↦
            upQueryCondProb P p n e' qu :=
      Finset.sum_le_sum fun qu _ ↦
        Finset.le_sup' (fun e' : ↥G.edgeFinset ↦ upQueryCondProb P p n e' qu) (Finset.mem_univ e)

/-- Per-server maximal leakage is nonnegative for every `p ∈ [0, 1]`. -/
theorem maxLeakage_nonneg (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (n : V) :
    0 ≤ maxLeakage P p n := by
  rw [maxLeakage_eq_logb_sum_sup_queryUp P hE hp n, ← Real.logb_one (b := 2)]
  exact Real.logb_le_logb_of_le (by norm_num) zero_lt_one
    (one_le_sum_sup'_upQueryCondProb P hE p n)

end GeneralReduction

section ZeroLeakageCases

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Servers in the first independent set $\mathcal{I}_1$ have zero maximal leakage for every
`p ∈ [0, 1]`. -/
theorem maxLeakage_eq_zero_of_mem_firstPart (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) {n : V}
    (hn : n ∈ P.firstPart) :
    maxLeakage P p n = 0 := by
  have hemp : P.upstreamNeighbors n = ∅ := P.upstreamNeighbors_eq_empty_of_mem_firstPart hn
  have his : IsEmpty ↥(P.upstreamNeighbors n) := by rw [hemp]; infer_instance
  have hup : ∀ (e : ↥G.edgeFinset) (qu : ↥(P.upstreamNeighbors n) → ZMod 2),
      upQueryCondProb P p n e qu = 1 := fun e qu ↦ by
    rw [upQueryCondProb_def]; exact Finset.prod_eq_one fun m _ ↦ isEmptyElim m
  have ⟨e₀, he₀⟩ := hE
  have hsup : ∀ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
        upQueryCondProb P p n e qu) = 1 := fun qu ↦
    le_antisymm (Finset.sup'_le _ _ fun e _ ↦ (hup e qu).le)
      (by
        have hle := Finset.le_sup' (fun e : ↥G.edgeFinset ↦ upQueryCondProb P p n e qu)
          (Finset.mem_univ ⟨e₀, he₀⟩)
        rwa [hup ⟨e₀, he₀⟩ qu] at hle)
  rw [maxLeakage_eq_logb_sum_sup_queryUp P hE hp n]
  simp_rw [hsup, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_nsmul,
    Real.logb_one]

/-- At `p = 1 / 2`, every server has zero maximal leakage (`ε_n^{max} = 0`). -/
theorem maxLeakage_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) (n : V) :
    maxLeakage P (1 / 2) n = 0 := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hup : ∀ (e : ↥G.edgeFinset) (qu : ↥(P.upstreamNeighbors n) → ZMod 2),
      upQueryCondProb P (1 / 2) n e qu = (1 / 2 : ℝ) ^ P.upstreamDeg n := fun e qu ↦ by
    rw [upQueryCondProb_def]
    have hconst : ∀ m : ↥(P.upstreamNeighbors n),
        (if qu m + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then (1 / 2 : ℝ)
          else 1 - 1 / 2) = 1 / 2 := fun m ↦ by split_ifs <;> norm_num
    simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_coe, P.upstreamDeg_def]
  have ⟨e₀, he₀⟩ := hE
  have hsup : ∀ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
        upQueryCondProb P (1 / 2) n e qu) = (1 / 2 : ℝ) ^ P.upstreamDeg n := fun qu ↦
    le_antisymm (Finset.sup'_le _ _ fun e _ ↦ (hup e qu).le)
      (by
        have hle := Finset.le_sup' (fun e : ↥G.edgeFinset ↦ upQueryCondProb P (1 / 2) n e qu)
          (Finset.mem_univ ⟨e₀, he₀⟩)
        rwa [hup ⟨e₀, he₀⟩ qu] at hle)
  rw [maxLeakage_eq_logb_sum_sup_queryUp P hE hp n]
  simp_rw [hsup, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, ← P.upstreamDeg_def, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), Real.logb_one]

/-- At `p = 1 / 2`, the protocol is `0`-maximally-private across all servers. -/
theorem isMaxPrivate_half (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) :
    IsMaxPrivate P (1 / 2) 0 :=
  (isMaxPrivate_iff P (1 / 2) 0).mpr fun n ↦ (maxLeakage_half P hE n).le

end ZeroLeakageCases

section PolySumAlgebra

/-- Singularity-free polynomial partition sum $p^U + \sum_{i=1}^{U} p^i$, agreeing with
$(p + p^U (1 - 2p)) / (1 - p)$ for $p \neq 1$ and evaluating to $U + 1$ at $p = 1$. -/
noncomputable def maxLeakagePolySum (p : ℝ) (U : ℕ) : ℝ :=
  p ^ U + ∑ i ∈ Finset.Icc 1 U, p ^ i

theorem maxLeakagePolySum_def (p : ℝ) (U : ℕ) :
    maxLeakagePolySum p U = p ^ U + ∑ i ∈ Finset.Icc 1 U, p ^ i := by
  rfl

@[simp]
theorem maxLeakagePolySum_zero (p : ℝ) : maxLeakagePolySum p 0 = 1 := by
  simp [maxLeakagePolySum_def]

@[simp]
theorem maxLeakagePolySum_one (U : ℕ) : maxLeakagePolySum 1 U = (U : ℝ) + 1 := by
  rw [maxLeakagePolySum_def]; simp [add_comm]

theorem maxLeakagePolySum_succ (p : ℝ) (U : ℕ) :
    maxLeakagePolySum p (U + 1) = maxLeakagePolySum p U + p ^ U * (2 * p - 1) := by
  have hinsert : Finset.Icc 1 (U + 1) = insert (U + 1) (Finset.Icc 1 U) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [maxLeakagePolySum_def, maxLeakagePolySum_def, hinsert, Finset.sum_insert (by simp),
    pow_succ]
  ring

theorem maxLeakagePolySum_eq_div {p : ℝ} (hp1 : p ≠ 1) (U : ℕ) :
    maxLeakagePolySum p U = (p + p ^ U * (1 - 2 * p)) / (1 - p) := by
  have hden : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  induction U with
  | zero => rw [maxLeakagePolySum_zero, pow_zero]; field_simp [hden]; ring
  | succ U ih => rw [maxLeakagePolySum_succ, ih, pow_succ]; field_simp [hden]; ring

@[simp]
theorem maxLeakagePolySum_two_inv (U : ℕ) : maxLeakagePolySum 2⁻¹ U = 1 := by
  rw [maxLeakagePolySum_eq_div (by norm_num)]; norm_num

theorem maxLeakagePolySum_half (U : ℕ) : maxLeakagePolySum (1 / 2) U = 1 := by
  simp

theorem maxLeakagePolySum_pos {p : ℝ} (hp : 0 < p) (U : ℕ) : 0 < maxLeakagePolySum p U := by
  rw [maxLeakagePolySum_def]
  exact add_pos_of_pos_of_nonneg (pow_pos hp U) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hp.le _)

end PolySumAlgebra

section ClosedFormAndMaximizers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma prod_ite_zero_eq_pow {α : Type*} [Fintype α] (x : α → ZMod 2) (p : ℝ) :
    (∏ m : α, if x m = 0 then p else 1 - p) =
      p ^ (Fintype.card α - hammingNorm x) * (1 - p) ^ hammingNorm x := by
  classical
  let s₀ : Finset α := Finset.univ.filter fun m ↦ x m = 0
  let s₁ : Finset α := Finset.univ.filter fun m ↦ x m ≠ 0
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset α))
    (p := fun m ↦ x m = 0) (fun m ↦ if x m = 0 then p else 1 - p)).symm
  have hp₀ : (∏ m ∈ s₀, if x m = 0 then p else 1 - p) = p ^ s₀.card := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ p) fun m hm ↦
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hm).2 h), Finset.prod_const]
  have hp₁ : (∏ m ∈ s₁, if x m = 0 then p else 1 - p) = (1 - p) ^ s₁.card := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ 1 - p) fun m hm ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hm).2), Finset.prod_const]
  have hsum : s₀.card + s₁.card = Fintype.card α := by
    simpa [s₀, s₁, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (fun m ↦ x m = 0)
  have hcard₁ : s₁.card = hammingNorm x := rfl
  have hcard₀ : s₀.card = Fintype.card α - hammingNorm x := by omega
  change (∏ m : α, if x m = 0 then p else 1 - p) = _
  rw [hsplit]
  change (∏ m ∈ s₀, if x m = 0 then p else 1 - p) *
    (∏ m ∈ s₁, if x m = 0 then p else 1 - p) = _
  rw [hp₀, hp₁, hcard₀, hcard₁]

private lemma hammingNorm_add_single_of_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ZMod 2) {m₀ : α} (hm₀ : x m₀ = 1) :
    1 ≤ hammingNorm x ∧ hammingNorm (x + (Pi.single m₀ 1 : α → ZMod 2)) = hammingNorm x - 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hmem : m₀ ∈ Finset.univ.filter fun m ↦ x m ≠ 0 := by simp [hm₀]
  have hfilt : (Finset.univ.filter fun m ↦ (x + (Pi.single m₀ 1 : α → ZMod 2)) m ≠ 0) =
      (Finset.univ.filter fun m ↦ x m ≠ 0).erase m₀ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hm : m = m₀
    · subst hm; simp [hm₀, h11]
    · simp [hm]
  refine ⟨Finset.card_pos.mpr ⟨m₀, hmem⟩, ?_⟩
  change (Finset.univ.filter fun m ↦ (x + (Pi.single m₀ 1 : α → ZMod 2)) m ≠ 0).card =
    (Finset.univ.filter fun m ↦ x m ≠ 0).card - 1
  rw [hfilt, Finset.card_erase_of_mem hmem]

private lemma hammingNorm_add_single_of_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (x : α → ZMod 2) {m₀ : α} (hm₀ : x m₀ = 0) :
    hammingNorm x < Fintype.card α ∧
      hammingNorm (x + (Pi.single m₀ 1 : α → ZMod 2)) = hammingNorm x + 1 := by
  have hnot : m₀ ∉ Finset.univ.filter fun m ↦ x m ≠ 0 := by simp [hm₀]
  have hlt : hammingNorm x < Fintype.card α := by
    change (Finset.univ.filter fun m ↦ x m ≠ 0).card < (Finset.univ : Finset α).card
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ hnot (by rw [heq]; exact Finset.mem_univ m₀)⟩)
  have hfilt : (Finset.univ.filter fun m ↦ (x + (Pi.single m₀ 1 : α → ZMod 2)) m ≠ 0) =
      insert m₀ (Finset.univ.filter fun m ↦ x m ≠ 0) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hm : m = m₀
    · subst hm; simp [hm₀]
    · simp [hm]
  refine ⟨hlt, ?_⟩
  change (Finset.univ.filter fun m ↦ (x + (Pi.single m₀ 1 : α → ZMod 2)) m ≠ 0).card =
    (Finset.univ.filter fun m ↦ x m ≠ 0).card + 1
  rw [hfilt, Finset.card_insert_of_notMem hnot]

private lemma upQueryCondProb_of_not_mem_upstreamEdges (P : SeqIndepPartition G) (p : ℝ)
    (n : V) {e : ↥G.edgeFinset} (he : (e : Sym2 V) ∉ P.upstreamEdges n)
    (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    upQueryCondProb P p n e qu =
      p ^ (P.upstreamDeg n - hammingNorm qu) * (1 - p) ^ hammingNorm qu := by
  rw [upQueryCondProb_def]
  have hne : ∀ m : ↥(P.upstreamNeighbors n), (e : Sym2 V) ≠ s(m.1, n) := fun m hm ↦
    he (P.mem_upstreamEdges_iff.mpr ⟨m.1, m.2, hm.symm⟩)
  have hprod :
      (∏ m : ↥(P.upstreamNeighbors n),
        if qu m + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p) =
      ∏ m : ↥(P.upstreamNeighbors n), if qu m = 0 then p else 1 - p :=
    Finset.prod_congr rfl fun m _ ↦ by simp [hne m]
  rw [hprod, prod_ite_zero_eq_pow, Fintype.card_coe, P.upstreamDeg_def]

private lemma upQueryCondProb_of_mem_upstreamEdges (P : SeqIndepPartition G) (p : ℝ)
    (n : V) {e : ↥G.edgeFinset} {m₀ : ↥(P.upstreamNeighbors n)}
    (he : (e : Sym2 V) = s(m₀.1, n)) (qu : ↥(P.upstreamNeighbors n) → ZMod 2) :
    upQueryCondProb P p n e qu =
      p ^ (P.upstreamDeg n - hammingNorm (qu + (Pi.single m₀ 1 : _ → ZMod 2))) *
        (1 - p) ^ hammingNorm (qu + (Pi.single m₀ 1 : _ → ZMod 2)) := by
  have hm₀_ne : m₀.1 ≠ n := (P.mem_upstreamNeighbors_iff.mp m₀.2).1.ne'
  have hinj : ∀ m : ↥(P.upstreamNeighbors n), s(m₀.1, n) = s(m.1, n) ↔ m = m₀ := fun m ↦ by
    constructor
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨hm, -⟩ | ⟨hmn, -⟩
      · exact Subtype.ext hm.symm
      · exact absurd hmn hm₀_ne
    · rintro rfl; rfl
  rw [upQueryCondProb_def]
  have hprod :
      (∏ m : ↥(P.upstreamNeighbors n),
        if qu m + (if (e : Sym2 V) = s(m.1, n) then 1 else 0) = 0 then p else 1 - p) =
      ∏ m : ↥(P.upstreamNeighbors n),
        if (qu + (Pi.single m₀ 1 : _ → ZMod 2)) m = 0 then p else 1 - p := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hm : m = m₀
    · subst hm; simp [he]
    · have hne : (e : Sym2 V) ≠ s(m.1, n) := by rw [he]; exact mt (hinj m).mp hm
      simp [hne, hm]
  rw [hprod, prod_ite_zero_eq_pow, Fintype.card_coe, P.upstreamDeg_def]

private lemma upQueryCondProb_mem_upstreamEdges_eq_one_bit (P : SeqIndepPartition G) (p : ℝ)
    (n : V) {e : ↥G.edgeFinset} {m₀ : ↥(P.upstreamNeighbors n)}
    (he : (e : Sym2 V) = s(m₀.1, n)) {qu : ↥(P.upstreamNeighbors n) → ZMod 2}
    (hm₀ : qu m₀ = 1) :
    upQueryCondProb P p n e qu =
      p ^ (P.upstreamDeg n + 1 - hammingNorm qu) * (1 - p) ^ (hammingNorm qu - 1) := by
  obtain ⟨_, hnorm⟩ := hammingNorm_add_single_of_eq_one qu hm₀
  have hle : hammingNorm qu ≤ P.upstreamDeg n := by
    rw [P.upstreamDeg_def, ← Fintype.card_coe]; exact hammingNorm_le_card_fintype
  have hexp : P.upstreamDeg n - (hammingNorm qu - 1) = P.upstreamDeg n + 1 - hammingNorm qu := by
    omega
  rw [upQueryCondProb_of_mem_upstreamEdges P p n he qu, hnorm, hexp]

private lemma upQueryCondProb_mem_upstreamEdges_eq_zero_bit (P : SeqIndepPartition G) (p : ℝ)
    (n : V) {e : ↥G.edgeFinset} {m₀ : ↥(P.upstreamNeighbors n)}
    (he : (e : Sym2 V) = s(m₀.1, n)) {qu : ↥(P.upstreamNeighbors n) → ZMod 2}
    (hm₀ : qu m₀ = 0) :
    upQueryCondProb P p n e qu =
      p ^ (P.upstreamDeg n - 1 - hammingNorm qu) * (1 - p) ^ (hammingNorm qu + 1) := by
  obtain ⟨_, hnorm⟩ := hammingNorm_add_single_of_eq_zero qu hm₀
  have hexp : P.upstreamDeg n - (hammingNorm qu + 1) = P.upstreamDeg n - 1 - hammingNorm qu := by
    omega
  rw [upQueryCondProb_of_mem_upstreamEdges P p n he qu, hnorm, hexp]

/-- Per-vector maximizer for a nonzero upstream query subvector `qu ≠ 0` (`eq:max_w1`). -/
theorem sup'_upQueryCondProb_of_ne_zero (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) {n : V}
    {qu : ↥(P.upstreamNeighbors n) → ZMod 2} (hqu : qu ≠ 0) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
        (fun e ↦ upQueryCondProb P p n e qu) =
      p ^ (P.upstreamDeg n + 1 - hammingNorm qu) * (1 - p) ^ (hammingNorm qu - 1) := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have h1p_le_p : 1 - p ≤ p := by linarith [hp.1]
  have hleU : hammingNorm qu ≤ P.upstreamDeg n := by
    rw [P.upstreamDeg_def, ← Fintype.card_coe]; exact hammingNorm_le_card_fintype
  have hpos_w : 1 ≤ hammingNorm qu := hammingNorm_pos_iff.mpr hqu
  have hex : ∃ m₀ : ↥(P.upstreamNeighbors n), qu m₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hqu (funext hall)
  obtain ⟨m₀, hm₀⟩ := hex
  have hm₀1 : qu m₀ = 1 := zmod2_eq_one_of_ne_zero hm₀
  let e₀ : ↥G.edgeFinset :=
    ⟨s(m₀.1, n), G.mem_edgeFinset.mpr (P.mem_upstreamNeighbors_iff.mp m₀.2).1.symm⟩
  refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) ?_
  · by_cases he : (e : Sym2 V) ∈ P.upstreamEdges n
    · obtain ⟨m, hm, hme⟩ := P.mem_upstreamEdges_iff.mp he
      let m' : ↥(P.upstreamNeighbors n) := ⟨m, hm⟩
      by_cases hbit : qu m' = 1
      · rw [upQueryCondProb_mem_upstreamEdges_eq_one_bit P p n hme.symm hbit]
      · have hbit0 : qu m' = 0 := by
          by_contra hnz; exact hbit (zmod2_eq_one_of_ne_zero hnz)
        obtain ⟨hlt, _⟩ := hammingNorm_add_single_of_eq_zero qu hbit0
        rw [Fintype.card_coe, ← P.upstreamDeg_def] at hlt
        rw [upQueryCondProb_mem_upstreamEdges_eq_zero_bit P p n hme.symm hbit0]
        have he1 : P.upstreamDeg n + 1 - hammingNorm qu =
            (P.upstreamDeg n - 1 - hammingNorm qu) + 2 := by omega
        have he2 : hammingNorm qu + 1 = (hammingNorm qu - 1) + 2 := by omega
        rw [he1, he2, pow_add, pow_add]
        have hsq : (1 - p) ^ 2 ≤ p ^ 2 := by nlinarith
        calc
          p ^ (P.upstreamDeg n - 1 - hammingNorm qu) *
              ((1 - p) ^ (hammingNorm qu - 1) * (1 - p) ^ 2)
              ≤ p ^ (P.upstreamDeg n - 1 - hammingNorm qu) *
                  ((1 - p) ^ (hammingNorm qu - 1) * p ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsq (pow_nonneg h1p0 _)) (pow_nonneg hp0 _)
          _ = p ^ (P.upstreamDeg n - 1 - hammingNorm qu) * p ^ 2 *
                  (1 - p) ^ (hammingNorm qu - 1) := by ring
    · rw [upQueryCondProb_of_not_mem_upstreamEdges P p n he qu]
      have he1 : P.upstreamDeg n + 1 - hammingNorm qu =
          (P.upstreamDeg n - hammingNorm qu) + 1 := by omega
      have he2 : hammingNorm qu = (hammingNorm qu - 1) + 1 := by omega
      rw [he1, pow_succ]
      conv_lhs => rhs; rw [he2, pow_succ]
      calc
        p ^ (P.upstreamDeg n - hammingNorm qu) * ((1 - p) ^ (hammingNorm qu - 1) * (1 - p))
            ≤ p ^ (P.upstreamDeg n - hammingNorm qu) * ((1 - p) ^ (hammingNorm qu - 1) * p) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1p_le_p (pow_nonneg h1p0 _)) (pow_nonneg hp0 _)
        _ = p ^ (P.upstreamDeg n - hammingNorm qu) * p * (1 - p) ^ (hammingNorm qu - 1) := by ring
  · have hle := Finset.le_sup' (fun e : ↥G.edgeFinset ↦ upQueryCondProb P p n e qu)
      (Finset.mem_univ e₀)
    rwa [upQueryCondProb_mem_upstreamEdges_eq_one_bit P p n (m₀ := m₀) rfl hm₀1] at hle

/-- Ratio form of `sup'_upQueryCondProb_of_ne_zero` for `p ∈ [1 / 2, 1)`. -/
theorem sup'_upQueryCondProb_of_ne_zero_of_lt_one (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Ico (1 / 2) 1) {n : V}
    {qu : ↥(P.upstreamNeighbors n) → ZMod 2} (hqu : qu ≠ 0) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
        (fun e ↦ upQueryCondProb P p n e qu) =
      p / (1 - p) * (p ^ (P.upstreamDeg n - hammingNorm qu) * (1 - p) ^ hammingNorm qu) := by
  have hpIcc : p ∈ Set.Icc (1 / 2) 1 := ⟨hp.1, hp.2.le⟩
  have hden : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
  have hleU : hammingNorm qu ≤ P.upstreamDeg n := by
    rw [P.upstreamDeg_def, ← Fintype.card_coe]; exact hammingNorm_le_card_fintype
  have hpos_w : 1 ≤ hammingNorm qu := hammingNorm_pos_iff.mpr hqu
  have he1 : P.upstreamDeg n + 1 - hammingNorm qu = (P.upstreamDeg n - hammingNorm qu) + 1 := by
    omega
  have he2 : hammingNorm qu = (hammingNorm qu - 1) + 1 := by omega
  rw [sup'_upQueryCondProb_of_ne_zero P hE hpIcc hqu, he1, pow_succ]
  conv_rhs => rhs; rhs; rw [he2, pow_succ]
  field_simp [hden]

private lemma card_filter_hammingNorm_eq (α : Type*) [Fintype α] [DecidableEq α] (w : ℕ) :
    (Finset.univ.filter fun q : α → ZMod 2 ↦ hammingNorm q = w).card =
      (Fintype.card α).choose w := by
  classical
  rw [← Finset.card_univ (α := α), ← Finset.card_powersetCard w (Finset.univ : Finset α)]
  refine Finset.card_bij (fun q _ ↦ Finset.univ.filter fun m ↦ q m ≠ 0)
    (fun q hq ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hq).2⟩)
    (fun q₁ _ q₂ _ h ↦ funext fun m ↦ ?_)
    (fun s hs ↦ ?_)
  · have hm : q₁ m ≠ 0 ↔ q₂ m ≠ 0 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp h m
    by_cases h₁ : q₁ m = 0
    · by_cases h₂ : q₂ m = 0
      · exact h₁.trans h₂.symm
      · exact absurd (hm.mpr h₂) (not_not.mpr h₁)
    · have h₂ : q₂ m ≠ 0 := hm.mp h₁
      rw [zmod2_eq_one_of_ne_zero h₁, zmod2_eq_one_of_ne_zero h₂]
  · rw [Finset.mem_powersetCard] at hs
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    refine ⟨fun m ↦ if m ∈ s then 1 else 0, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfilt : (Finset.univ.filter fun m ↦ (if m ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
        ext m; simp [h10]
      change (Finset.univ.filter fun m ↦ (if m ∈ s then (1 : ZMod 2) else 0) ≠ 0).card = w
      rw [hfilt, hs.2]
    · ext m; simp [h10]

private lemma sum_Icc_choose_pow_eq (p : ℝ) (U : ℕ) :
    (∑ w ∈ Finset.Icc 1 U, (U.choose w : ℝ) * (p ^ (U + 1 - w) * (1 - p) ^ (w - 1))) =
      ∑ i ∈ Finset.Icc 1 U, p ^ i := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [sub_self, one_pow, one_mul]
    by_cases hU : U = 0
    · subst hU; simp
    · have hU1 : 1 ≤ U := Nat.pos_of_ne_zero hU
      rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hU1⟩)]
      have hrest :
          (∑ w ∈ (Finset.Icc 1 U).erase 1, (U.choose w : ℝ) * (0 : ℝ) ^ (w - 1)) = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hw1 : 1 ≤ w := (Finset.mem_Icc.mp (Finset.mem_erase.mp hw).2).1
        have hne : w ≠ 1 := (Finset.mem_erase.mp hw).1
        simp [zero_pow (by omega : w - 1 ≠ 0)]
      rw [hrest, add_zero, Nat.choose_one_right, show (1 - 1 : ℕ) = 0 from rfl, pow_zero, mul_one]
      simp [Finset.sum_const, Nat.card_Icc]
  · have hden : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
    have hbinom :
        (∑ w ∈ Finset.Icc 1 U, (U.choose w : ℝ) * p ^ (U - w) * (1 - p) ^ w) = 1 - p ^ U := by
      have hadd := add_pow (1 - p) p U
      rw [sub_add_cancel, one_pow] at hadd
      have hrange : Finset.range (U + 1) = insert 0 (Finset.Icc 1 U) := by
        ext w; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)] at hadd
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        at hadd
      have hcongr :
          (∑ w ∈ Finset.Icc 1 U, (1 - p) ^ w * p ^ (U - w) * (U.choose w : ℝ)) =
            ∑ w ∈ Finset.Icc 1 U, (U.choose w : ℝ) * p ^ (U - w) * (1 - p) ^ w :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have htele : (1 - p) * ∑ i ∈ Finset.Icc 1 U, p ^ i = p * (1 - p ^ U) := by
      clear hbinom
      induction U with
      | zero => simp
      | succ U ih =>
        have hinsert : Finset.Icc 1 (U + 1) = insert (U + 1) (Finset.Icc 1 U) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hinsert, Finset.sum_insert (by simp), mul_add, ih, pow_succ]; ring
    have hlhs :
        (1 - p) *
            ∑ w ∈ Finset.Icc 1 U, (U.choose w : ℝ) * (p ^ (U + 1 - w) * (1 - p) ^ (w - 1)) =
          p * (1 - p ^ U) := by
      rw [Finset.mul_sum, ← hbinom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨hw1, hwU⟩ := Finset.mem_Icc.mp hw
      have he1 : p ^ (U + 1 - w) = p ^ (U - w) * p := by
        rw [show U + 1 - w = (U - w) + 1 by omega, pow_succ]
      have he2 : (1 - p) ^ w = (1 - p) ^ (w - 1) * (1 - p) := by
        conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ]
      rw [he1, he2]; ring
    exact mul_left_cancel₀ hden (hlhs.trans htele.symm)

/-- Binomial sum over all nonzero upstream query subvectors (`eq:sum_expanded`, valid on all of
`[1 / 2, 1]`). -/
theorem sum_sup'_upQueryCondProb_ne_zero (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) (n : V) :
    (∑ qu ∈ Finset.univ.filter (· ≠ (0 : ↥(P.upstreamNeighbors n) → ZMod 2)),
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
        upQueryCondProb P p n e qu) =
      ∑ i ∈ Finset.Icc 1 (P.upstreamDeg n), p ^ i := by
  classical
  have hcongr :
      (∑ qu ∈ Finset.univ.filter (· ≠ (0 : ↥(P.upstreamNeighbors n) → ZMod 2)),
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE)) fun e ↦
          upQueryCondProb P p n e qu) =
        ∑ qu ∈ Finset.univ.filter (· ≠ (0 : ↥(P.upstreamNeighbors n) → ZMod 2)),
          p ^ (P.upstreamDeg n + 1 - hammingNorm qu) * (1 - p) ^ (hammingNorm qu - 1) :=
    Finset.sum_congr rfl fun qu hqu ↦
      sup'_upQueryCondProb_of_ne_zero P hE hp (Finset.mem_filter.mp hqu).2
  rw [hcongr]
  have hmaps : ∀ qu ∈ Finset.univ.filter (· ≠ (0 : ↥(P.upstreamNeighbors n) → ZMod 2)),
      hammingNorm qu ∈ Finset.Icc 1 (P.upstreamDeg n) := fun qu hqu ↦ by
    rw [Finset.mem_Icc]
    refine ⟨hammingNorm_pos_iff.mpr (Finset.mem_filter.mp hqu).2, ?_⟩
    rw [P.upstreamDeg_def, ← Fintype.card_coe]; exact hammingNorm_le_card_fintype
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun qu ↦ p ^ (P.upstreamDeg n + 1 - hammingNorm qu) * (1 - p) ^ (hammingNorm qu - 1))
  rw [← hfib, ← sum_Icc_choose_pow_eq p (P.upstreamDeg n)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
  have hfilt :
      ((Finset.univ.filter (· ≠ (0 : ↥(P.upstreamNeighbors n) → ZMod 2))).filter
        fun qu ↦ hammingNorm qu = w) =
        Finset.univ.filter fun qu ↦ hammingNorm qu = w := by
    ext qu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hnorm; exact hammingNorm_pos_iff.mp (by omega)
  have hconst :
      (∑ qu ∈ (Finset.univ.filter (· ≠ (0 : ↥(P.upstreamNeighbors n) → ZMod 2))).filter
          fun qu ↦ hammingNorm qu = w,
        p ^ (P.upstreamDeg n + 1 - hammingNorm qu) * (1 - p) ^ (hammingNorm qu - 1)) =
        ∑ _ ∈ Finset.univ.filter fun qu : ↥(P.upstreamNeighbors n) → ZMod 2 ↦
            hammingNorm qu = w,
          p ^ (P.upstreamDeg n + 1 - w) * (1 - p) ^ (w - 1) := by
    rw [hfilt]; exact Finset.sum_congr rfl fun qu hqu ↦ by rw [(Finset.mem_filter.mp hqu).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_hammingNorm_eq, Fintype.card_coe,
    ← P.upstreamDeg_def]

/-- Zero-query maximizer when `U_n < K` (`eq:max_w0`). -/
theorem sup'_upQueryCondProb_zero_of_lt (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) {n : V}
    (hU : P.upstreamDeg n < G.edgeFinset.card) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
        (fun e ↦ upQueryCondProb P p n e 0) =
      p ^ P.upstreamDeg n := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have h1p_le_p : 1 - p ≤ p := by linarith [hp.1]
  have hlt_card : (P.upstreamEdges n).card < G.edgeFinset.card := by rwa [P.card_upstreamEdges]
  have hdiff : (G.edgeFinset \ P.upstreamEdges n).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (P.upstreamEdges_subset_edgeFinset n)]; omega)
  obtain ⟨e₀, he₀⟩ := hdiff
  obtain ⟨he₀_edge, he₀_not_up⟩ := Finset.mem_sdiff.mp he₀
  refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) ?_
  · by_cases he : (e : Sym2 V) ∈ P.upstreamEdges n
    · obtain ⟨m, hm, hme⟩ := P.mem_upstreamEdges_iff.mp he
      have hm_pos : 1 ≤ P.upstreamDeg n := by
        rw [P.upstreamDeg_def]; exact Finset.card_pos.mpr ⟨m, hm⟩
      have hzero : (0 : ↥(P.upstreamNeighbors n) → ZMod 2) ⟨m, hm⟩ = 0 := rfl
      rw [upQueryCondProb_mem_upstreamEdges_eq_zero_bit P p n hme.symm hzero, hammingNorm_zero,
        Nat.sub_zero, zero_add, pow_one, mul_comm]
      calc
        (1 - p) * p ^ (P.upstreamDeg n - 1) ≤ p * p ^ (P.upstreamDeg n - 1) :=
          mul_le_mul_of_nonneg_right h1p_le_p (pow_nonneg hp0 _)
        _ = p ^ P.upstreamDeg n := by
          conv_rhs => rw [show P.upstreamDeg n = (P.upstreamDeg n - 1) + 1 by omega, pow_succ']
    · rw [upQueryCondProb_of_not_mem_upstreamEdges P p n he 0, hammingNorm_zero, Nat.sub_zero,
        pow_zero, mul_one]
  · have hle := Finset.le_sup' (fun e : ↥G.edgeFinset ↦ upQueryCondProb P p n e 0)
      (Finset.mem_univ ⟨e₀, he₀_edge⟩)
    rwa [upQueryCondProb_of_not_mem_upstreamEdges P p n he₀_not_up 0, hammingNorm_zero,
      Nat.sub_zero, pow_zero, mul_one] at hle

/-- Zero-query maximizer in the boundary case `U_n = K` (`P.upstreamEdges n = G.edgeFinset`). -/
theorem sup'_upQueryCondProb_zero_of_eq (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    (p : ℝ) {n : V} (hU : P.upstreamDeg n = G.edgeFinset.card) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
        (fun e ↦ upQueryCondProb P p n e 0) =
      (1 - p) * p ^ (P.upstreamDeg n - 1) := by
  have heq_set : P.upstreamEdges n = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le (P.upstreamEdges_subset_edgeFinset n)
      (by rw [P.card_upstreamEdges, hU])
  have hconst : ∀ e : ↥G.edgeFinset,
      upQueryCondProb P p n e 0 = (1 - p) * p ^ (P.upstreamDeg n - 1) := fun e ↦ by
    have he : (e : Sym2 V) ∈ P.upstreamEdges n := by rw [heq_set]; exact e.2
    obtain ⟨m, hm, hme⟩ := P.mem_upstreamEdges_iff.mp he
    have hzero : (0 : ↥(P.upstreamNeighbors n) → ZMod 2) ⟨m, hm⟩ = 0 := rfl
    rw [upQueryCondProb_mem_upstreamEdges_eq_zero_bit P p n hme.symm hzero, hammingNorm_zero,
      Nat.sub_zero, zero_add, pow_one, mul_comm]
  have ⟨e₀, he₀⟩ := hE
  refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ (hconst e).le) ?_
  have hle := Finset.le_sup' (fun e : ↥G.edgeFinset ↦ upQueryCondProb P p n e 0)
    (Finset.mem_univ ⟨e₀, he₀⟩)
  rwa [hconst ⟨e₀, he₀⟩] at hle

/-- Exact unified per-server maximal leakage formula valid for all `n : V` and `p ∈ [1 / 2, 1]`,
handling both `U_n < K` and `U_n = K`. -/
theorem maxLeakage_eq_exact (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) (n : V) :
    maxLeakage P p n =
      if n ∈ P.firstPart then 0
      else Real.logb 2
        ((if P.upstreamDeg n < G.edgeFinset.card then p ^ P.upstreamDeg n
          else (1 - p) * p ^ (P.upstreamDeg n - 1)) +
          ∑ i ∈ Finset.Icc 1 (P.upstreamDeg n), p ^ i) := by
  have hp01 : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], hp.2⟩
  by_cases hn : n ∈ P.firstPart
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    exact maxLeakage_eq_zero_of_mem_firstPart P hE hp01 hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, maxLeakage_eq_logb_sum_sup_queryUp P hE hp01 n]
    congr 1
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (↥(P.upstreamNeighbors n) → ZMod 2))
      (fun qu ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
        fun e ↦ upQueryCondProb P p n e qu)
      (Finset.mem_univ (0 : ↥(P.upstreamNeighbors n) → ZMod 2))
    have herase :
        (Finset.univ : Finset (↥(P.upstreamNeighbors n) → ZMod 2)).erase 0 =
          Finset.univ.filter (· ≠ (0 : ↥(P.upstreamNeighbors n) → ZMod 2)) := by
      ext qu; simp [Finset.mem_erase, Finset.mem_filter]
    rw [← hsplit, herase, sum_sup'_upQueryCondProb_ne_zero P hE hp n]
    congr 1
    rcases lt_or_eq_of_le (P.upstreamDeg_le_card_edgeFinset n) with hlt | heq
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, sup'_upQueryCondProb_zero_of_lt P hE hp hlt]
    · have hnot : ¬ P.upstreamDeg n < G.edgeFinset.card := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sup'_upQueryCondProb_zero_of_eq P hE p heq]

/-- Polynomial closed-form maximal leakage formula on all of `[1 / 2, 1]` whenever `U_n < K`. -/
theorem maxLeakage_eq_logb_polySum_of_upstreamDeg_lt (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) {n : V}
    (hU : P.upstreamDeg n < G.edgeFinset.card) :
    maxLeakage P p n = Real.logb 2 (maxLeakagePolySum p (P.upstreamDeg n)) := by
  rw [maxLeakage_eq_exact P hE hp n]
  by_cases hn : n ∈ P.firstPart
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, P.upstreamDeg_eq_zero_of_mem_firstPart hn,
      maxLeakagePolySum_zero, Real.logb_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, ite_eq_left_iff.mpr fun h ↦ absurd hU h,
      maxLeakagePolySum_def]

/-- Paper closed-form equality (`eq:max_leakage_closed` in Theorem 2 `thm:maxl_rate`) for
`p ∈ [1 / 2, 1)` under the boundary condition `U_n < K`. -/
theorem maxLeakage_eq_closed_of_upstreamDeg_lt (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Ico (1 / 2) 1) {n : V}
    (hU : P.upstreamDeg n < G.edgeFinset.card) :
    maxLeakage P p n =
      if n ∈ P.firstPart then 0
      else Real.logb 2 ((p + p ^ P.upstreamDeg n * (1 - 2 * p)) / (1 - p)) := by
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_lt P hE ⟨hp.1, hp.2.le⟩ hU,
    maxLeakagePolySum_eq_div hp.2.ne]
  split_ifs with hn
  · rw [P.upstreamDeg_eq_zero_of_mem_firstPart hn, pow_zero, one_mul]
    have hden : 1 - p ≠ 0 := sub_ne_zero.mpr hp.2.ne'
    have heq : (p + (1 - 2 * p)) / (1 - p) = 1 := by field_simp [hden]; ring
    rw [heq, Real.logb_one]
  · rfl

/-- Boundary evaluation at `p = 1` for `n` with `U_n < K`. -/
theorem maxLeakage_at_one_of_upstreamDeg_lt (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {n : V} (hU : P.upstreamDeg n < G.edgeFinset.card) :
    maxLeakage P 1 n = Real.logb 2 ((P.upstreamDeg n : ℝ) + 1) := by
  have hp : (1 : ℝ) ∈ Set.Icc (1 / 2) 1 := by norm_num
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_lt P hE hp hU, maxLeakagePolySum_one]

/-- Unconditional upper bound of Theorem 2 (`eq:max_leakage_closed`) for all `n : V` and
`p ∈ [1 / 2, 1)`, including `U_n = K`. -/
theorem maxLeakage_le_closed (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ico (1 / 2) 1) (n : V) :
    maxLeakage P p n ≤
      if n ∈ P.firstPart then 0
      else Real.logb 2 ((p + p ^ P.upstreamDeg n * (1 - 2 * p)) / (1 - p)) := by
  have hpIcc : p ∈ Set.Icc (1 / 2) 1 := ⟨hp.1, hp.2.le⟩
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have h1p_le_p : 1 - p ≤ p := by linarith [hp.1]
  by_cases hn : n ∈ P.firstPart
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    exact (maxLeakage_eq_zero_of_mem_firstPart P hE ⟨by linarith [hp.1], hp.2.le⟩ hn).le
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    rcases lt_or_eq_of_le (P.upstreamDeg_le_card_edgeFinset n) with hlt | heq
    · rw [maxLeakage_eq_closed_of_upstreamDeg_lt P hE hp hlt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    · have hnot : ¬ P.upstreamDeg n < G.edgeFinset.card := by omega
      have hpos_U : 1 ≤ P.upstreamDeg n := P.one_le_upstreamDeg_of_not_mem_firstPart hn
      have hsum_pos :
          0 < (1 - p) * p ^ (P.upstreamDeg n - 1) +
            ∑ i ∈ Finset.Icc 1 (P.upstreamDeg n), p ^ i := by
        have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (P.upstreamDeg n) :=
          Finset.mem_Icc.mpr ⟨le_rfl, hpos_U⟩
        have hp_pos : 0 < p := by linarith [hp.1]
        have hpow_le : p ≤ ∑ i ∈ Finset.Icc 1 (P.upstreamDeg n), p ^ i := by
          simpa using Finset.single_le_sum (f := fun i ↦ p ^ i)
            (fun _ _ ↦ pow_nonneg hp0 _) h1_mem
        have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
        linarith [mul_nonneg h1p0 (pow_nonneg hp0 (P.upstreamDeg n - 1))]
      have hle_poly :
          (1 - p) * p ^ (P.upstreamDeg n - 1) +
              ∑ i ∈ Finset.Icc 1 (P.upstreamDeg n), p ^ i ≤
            maxLeakagePolySum p (P.upstreamDeg n) := by
        rw [maxLeakagePolySum_def]
        gcongr
        calc
          (1 - p) * p ^ (P.upstreamDeg n - 1) ≤ p * p ^ (P.upstreamDeg n - 1) :=
            mul_le_mul_of_nonneg_right h1p_le_p (pow_nonneg hp0 _)
          _ = p ^ P.upstreamDeg n := by
            conv_rhs => rw [show P.upstreamDeg n = (P.upstreamDeg n - 1) + 1 by omega, pow_succ']
      rw [maxLeakage_eq_exact P hE hpIcc n, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ← maxLeakagePolySum_eq_div hp.2.ne]
      exact Real.logb_le_logb_of_le (by norm_num) hsum_pos hle_poly

/-- Boundary closed form on `[1 / 2, 1]` when `U_n = K`:
`maxLeakage P p n = Real.logb 2 (maxLeakagePolySum p (U_n - 1))`. -/
theorem maxLeakage_eq_logb_polySum_of_upstreamDeg_eq (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) {n : V}
    (hU : P.upstreamDeg n = G.edgeFinset.card) :
    maxLeakage P p n = Real.logb 2 (maxLeakagePolySum p (P.upstreamDeg n - 1)) := by
  have hpos_K : 0 < G.edgeFinset.card := hE.card_pos
  have hU_pos : 1 ≤ P.upstreamDeg n := by omega
  have hn : n ∉ P.firstPart := by
    intro hmem
    have hz := P.upstreamDeg_eq_zero_of_mem_firstPart hmem
    omega
  have hnot_lt : ¬ P.upstreamDeg n < G.edgeFinset.card := by omega
  have hIcc : Finset.Icc 1 (P.upstreamDeg n) =
      insert (P.upstreamDeg n) (Finset.Icc 1 (P.upstreamDeg n - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_mem : P.upstreamDeg n ∉ Finset.Icc 1 (P.upstreamDeg n - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    intro _
    omega
  rw [maxLeakage_eq_exact P hE hp n, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt, hIcc, Finset.sum_insert hnot_mem,
    maxLeakagePolySum_def]
  congr 1
  have hpow : p ^ P.upstreamDeg n = p * p ^ (P.upstreamDeg n - 1) := by
    conv_lhs => rw [show P.upstreamDeg n = (P.upstreamDeg n - 1) + 1 by omega, pow_succ']
  linarith

/-- Strict boundary gap for `U_n = K` and `p ∈ (1 / 2, 1)`: actual maximal leakage is strictly
less than the paper's `eq:max_leakage_closed` formula. -/
theorem maxLeakage_lt_closed_of_upstreamDeg_eq (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1) {n : V}
    (hU : P.upstreamDeg n = G.edgeFinset.card) :
    maxLeakage P p n < Real.logb 2 ((p + p ^ P.upstreamDeg n * (1 - 2 * p)) / (1 - p)) := by
  have hpos_K : 0 < G.edgeFinset.card := hE.card_pos
  have hU_pos : 1 ≤ P.upstreamDeg n := by omega
  have hp_pos : 0 < p := by linarith [hp.1]
  have h2p : 0 < 2 * p - 1 := by linarith [hp.1]
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_eq P hE ⟨hp.1.le, hp.2.le⟩ hU,
    ← maxLeakagePolySum_eq_div hp.2.ne]
  have hsuc : maxLeakagePolySum p (P.upstreamDeg n) =
      maxLeakagePolySum p (P.upstreamDeg n - 1) + p ^ (P.upstreamDeg n - 1) * (2 * p - 1) := by
    conv_lhs => rw [show P.upstreamDeg n = (P.upstreamDeg n - 1) + 1 by omega]
    exact maxLeakagePolySum_succ p _
  rw [hsuc]
  exact Real.logb_lt_logb (by norm_num) (maxLeakagePolySum_pos hp_pos _)
    (lt_add_of_pos_right _ (mul_pos (pow_pos hp_pos _) h2p))

end ClosedFormAndMaximizers

section Monotonicity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Remark 3 (`rem:max_properties`): for fixed `p ∈ (1 / 2, 1)`, the closed-form maximal leakage
is strictly increasing in the upstream degree `U`. -/
theorem strictMono_maxLeakage_closed_in_deg {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2) 1) :
    StrictMono fun U : ℕ ↦ Real.logb 2 ((p + p ^ U * (1 - 2 * p)) / (1 - p)) := by
  have hp_pos : 0 < p := by linarith [hp.1]
  have h2p : 0 < 2 * p - 1 := by linarith [hp.1]
  refine strictMono_nat_of_lt_succ fun U ↦ ?_
  rw [← maxLeakagePolySum_eq_div hp.2.ne, ← maxLeakagePolySum_eq_div hp.2.ne,
    maxLeakagePolySum_succ]
  exact Real.logb_lt_logb (by norm_num) (maxLeakagePolySum_pos hp_pos U)
    (lt_add_of_pos_right _ (mul_pos (pow_pos hp_pos U) h2p))

/-- Remark 3 (`rem:max_properties`): for any server `n ∉ ℐ₁` with `U_n < K`, `maxLeakage P p n`
is strictly increasing in the bias `p` on `[1 / 2, 1]`. -/
theorem strictMonoOn_maxLeakage_in_bias (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {n : V} (hn : n ∉ P.firstPart) (hU : P.upstreamDeg n < G.edgeFinset.card) :
    StrictMonoOn (fun p ↦ maxLeakage P p n) (Set.Icc (1 / 2) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  dsimp only
  have hp₁_pos : 0 < p₁ := by linarith [hp₁.1]
  have hU_pos : 1 ≤ P.upstreamDeg n := P.one_le_upstreamDeg_of_not_mem_firstPart hn
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_lt P hE hp₁ hU,
    maxLeakage_eq_logb_polySum_of_upstreamDeg_lt P hE hp₂ hU]
  refine Real.logb_lt_logb (by norm_num) (maxLeakagePolySum_pos hp₁_pos _) ?_
  rw [maxLeakagePolySum_def, maxLeakagePolySum_def]
  have hpow : p₁ ^ P.upstreamDeg n < p₂ ^ P.upstreamDeg n :=
    pow_lt_pow_left₀ hlt hp₁_pos.le (by omega)
  have hsum : ∑ i ∈ Finset.Icc 1 (P.upstreamDeg n), p₁ ^ i ≤
      ∑ i ∈ Finset.Icc 1 (P.upstreamDeg n), p₂ ^ i :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hp₁_pos.le hlt.le i
  linarith

end Monotonicity

section StarK31Counterexample

private lemma starK31_adj_inl_inr (i : Fin 3) (j : Fin 1) :
    (completeBipartiteGraph (Fin 3) (Fin 1)).Adj (Sum.inl i) (Sum.inr j) := by
  simp [completeBipartiteGraph_adj]

private def starK31Parts (s : Fin 2) : Finset (Fin 3 ⊕ Fin 1) :=
  if s.val = 0 then {Sum.inl 0, Sum.inl 1, Sum.inl 2} else {Sum.inr 0}

/-- The star graph $K_{3,1}$ (`completeBipartiteGraph (Fin 3) (Fin 1)`) is connected. -/
theorem starK31_connected : (completeBipartiteGraph (Fin 3) (Fin 1)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ w : Fin 3 ⊕ Fin 1,
      (completeBipartiteGraph (Fin 3) (Fin 1)).Reachable w (Sum.inr 0) := by
    rintro (i | j)
    · exact (starK31_adj_inl_inr i 0).reachable
    · fin_cases j; rfl
  exact (hreach u).trans (hreach v).symm

/-- Every vertex of $K_{3,1}$ has strictly positive degree (no isolated vertices). -/
theorem starK31_degree_pos (v : Fin 3 ⊕ Fin 1)
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 1)).Adj] :
    0 < (completeBipartiteGraph (Fin 3) (Fin 1)).degree v := by
  rw [SimpleGraph.degree, Finset.card_pos]
  rcases v with i | j
  · exact ⟨Sum.inr 0, (SimpleGraph.mem_neighborFinset _ _ _).mpr (starK31_adj_inl_inr i 0)⟩
  · exact ⟨Sum.inl 0, (SimpleGraph.mem_neighborFinset _ _ _).mpr (starK31_adj_inl_inr 0 j).symm⟩

/-- $K_{3,1}$ has nonempty edge set. -/
theorem starK31_edgeFinset_nonempty
    (inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 1)).Adj) :
    (completeBipartiteGraph (Fin 3) (Fin 1)).edgeFinset.Nonempty := by
  let _ := inst
  exact ⟨s(Sum.inl 0, Sum.inr 0), SimpleGraph.mem_edgeFinset.mpr (starK31_adj_inl_inr 0 0)⟩

/-- $K_{3,1}$ has exactly $K = 3$ edges. -/
theorem starK31_card_edgeFinset
    (inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 1)).Adj) :
    (completeBipartiteGraph (Fin 3) (Fin 1)).edgeFinset.card = 3 := by
  let _ := inst
  have heq :
      (completeBipartiteGraph (Fin 3) (Fin 1)).edgeFinset =
        {s(Sum.inl 0, Sum.inr 0), s(Sum.inl 1, Sum.inr 0), s(Sum.inl 2, Sum.inr 0)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      rcases u with i | j <;> rcases v with k | l
      · simp
      · fin_cases i <;> fin_cases l <;> decide
      · fin_cases j; fin_cases k <;> decide
      · simp
  rw [heq]
  have h0 : s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 1)) ∉
      ({s(Sum.inl 1, Sum.inr 0), s(Sum.inl 2, Sum.inr 0)} : Finset (Sym2 (Fin 3 ⊕ Fin 1))) := by
    simp
  have h1 : s(Sum.inl (1 : Fin 3), Sum.inr (0 : Fin 1)) ∉
      ({s(Sum.inl 2, Sum.inr 0)} : Finset (Sym2 (Fin 3 ⊕ Fin 1))) := by
    simp
  rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]

/-- Canonical largest sequential independent-set partition of $K_{3,1}$ with
$\mathcal{I}_1 = \{\mathrm{inl}\ 0, \mathrm{inl}\ 1, \mathrm{inl}\ 2\}$ and
$\mathcal{I}_2 = \{\mathrm{inr}\ 0\}$. -/
noncomputable def starK31Partition :
    SeqIndepPartition (completeBipartiteGraph (Fin 3) (Fin 1)) where
  numParts := 2
  parts := starK31Parts
  parts_nonempty s := by
    fin_cases s
    · exact ⟨Sum.inl 0, by simp [starK31Parts]⟩
    · exact ⟨Sum.inr 0, by simp [starK31Parts]⟩
  pairwise_disjoint s t hst := by
    fin_cases s <;> fin_cases t
    · exact absurd rfl hst
    · simp [starK31Parts]
    · simp [starK31Parts]
    · exact absurd rfl hst
  biUnion_eq_univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases v with i | j
    · refine ⟨0, ?_⟩; fin_cases i <;> simp [starK31Parts]
    · refine ⟨1, ?_⟩; fin_cases j; simp [starK31Parts]
  isIndepSet_parts s := by
    rcases s with ⟨_ | _ | s, hs⟩
    · intro u hu v hv _
      change u ∈ ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset _) at hu
      change v ∈ ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset _) at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [completeBipartiteGraph_adj]
    · intro u hu v hv hne
      change u ∈ ({Sum.inr 0} : Finset _) at hu
      change v ∈ ({Sum.inr 0} : Finset _) at hv
      rw [Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) hne
    · omega
  exists_adj_of_lt s t hst v hv := by
    rcases s with ⟨_ | _ | s, hs⟩ <;> rcases t with ⟨_ | _ | t, ht⟩
    · exact absurd hst (lt_irrefl _)
    · change v ∈ ({Sum.inr 0} : Finset _) at hv
      rw [Finset.mem_singleton] at hv
      subst hv; exact ⟨Sum.inl 0, by simp [starK31Parts], starK31_adj_inl_inr 0 0⟩
    · omega
    · change (0 + 1 : ℕ) < 0 at hst; omega
    · exact absurd hst (lt_irrefl _)
    · omega
    · omega
    · omega
    · omega

theorem starK31Partition_numParts : starK31Partition.numParts = 2 := by
  rfl

theorem starK31Partition_firstPart :
    starK31Partition.firstPart = {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
  have hpos : 0 < starK31Partition.numParts := by rw [starK31Partition_numParts]; decide
  rw [starK31Partition.firstPart_of_pos hpos]; rfl

theorem starK31Partition_lastPart : starK31Partition.lastPart = {Sum.inr 0} := by
  have hpos : 0 < starK31Partition.numParts := by rw [starK31Partition_numParts]; decide
  rw [starK31Partition.lastPart_of_pos hpos]; rfl

theorem starK31Partition_parts_zero (h : 0 < starK31Partition.numParts) :
    starK31Partition.parts ⟨0, h⟩ = {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
  rw [← starK31Partition.firstPart_of_pos h, starK31Partition_firstPart]

theorem starK31Partition_parts_one (h : 1 < starK31Partition.numParts) :
    starK31Partition.parts ⟨1, h⟩ = {Sum.inr 0} := by
  have hpos : 0 < starK31Partition.numParts := by omega
  have h1 : (⟨1, h⟩ : Fin starK31Partition.numParts) =
      ⟨starK31Partition.numParts - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
    Fin.ext (by dsimp only; rw [starK31Partition_numParts]; rfl)
  rw [h1, ← starK31Partition.lastPart_of_pos hpos, starK31Partition_lastPart]

/-- `starK31Partition` is a largest sequential independent-set partition of $K_{3,1}$. -/
theorem starK31Partition_isLargest : starK31Partition.IsLargest := by
  rw [SeqIndepPartition.isLargest_iff]
  intro s S hS hle
  have hpos : 0 < starK31Partition.numParts := by rw [starK31Partition_numParts]; decide
  have hlt2 : s.val < 2 := starK31Partition_numParts ▸ s.isLt
  have hcases : s.val = 0 ∨ s.val = 1 := by omega
  rcases hcases with hs0 | hs1
  · have hpart0 : starK31Partition.parts s = {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
      have hs_eq : s = ⟨0, hpos⟩ := Fin.ext hs0
      rw [hs_eq, ← starK31Partition.firstPart_of_pos hpos, starK31Partition_firstPart]
    rw [hpart0]
    by_cases hr : Sum.inr (0 : Fin 1) ∈ S
    · have hsub : S ⊆ {Sum.inr 0} := fun v hv ↦ by
        rcases v with i | j
        · exact absurd (starK31_adj_inl_inr i 0) (hS hv hr (by simp))
        · fin_cases j; simp
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : S ⊆ {Sum.inl 0, Sum.inl 1, Sum.inl 2} := fun v hv ↦ by
        rcases v with i | j
        · fin_cases i <;> simp
        · fin_cases j; exact absurd hv hr
      exact (Finset.card_le_card hsub).trans (by decide)
  · have hpart1 : starK31Partition.parts s = {Sum.inr 0} := by
      have hs_eq : s = ⟨starK31Partition.numParts - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
        Fin.ext (by dsimp only; rw [hs1, starK31Partition_numParts]; rfl)
      rw [hs_eq, ← starK31Partition.lastPart_of_pos hpos, starK31Partition_lastPart]
    rw [hpart1]
    have hsub : S ⊆ {Sum.inr 0} := fun v hv ↦ by
      rcases v with i | j
      · have hv_mem : Sum.inl i ∈ starK31Partition.firstPart := by
          rw [starK31Partition_firstPart]; fin_cases i <;> simp
        have h0 : (starK31Partition.partIdx (Sum.inl i)).val = 0 :=
          (starK31Partition.mem_firstPart_iff_partIdx_val_eq_zero _).mp hv_mem
        have h1 : s.val ≤ (starK31Partition.partIdx (Sum.inl i)).val := hle (Sum.inl i) hv
        omega
      · fin_cases j; simp
    exact (Finset.card_le_card hsub).trans (by decide)

theorem starK31Partition_not_mem_firstPart :
    Sum.inr (0 : Fin 1) ∉ starK31Partition.firstPart := by
  rw [starK31Partition_firstPart]; simp

/-- At the hub vertex `Sum.inr 0` of $K_{3,1}$, the upstream degree equals $K = 3$. -/
theorem starK31Partition_upstreamDeg_inr
    (inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 1)).Adj) :
    starK31Partition.upstreamDeg (Sum.inr 0) = 3 := by
  let _ := inst
  have hr_mem : Sum.inr (0 : Fin 1) ∈ starK31Partition.lastPart := by
    rw [starK31Partition_lastPart]; simp
  have hr_idx : (starK31Partition.partIdx (Sum.inr (0 : Fin 1))).val = 1 := by
    rw [(starK31Partition.mem_lastPart_iff_partIdx_val_eq_pred _).mp hr_mem,
      starK31Partition_numParts]
  have hmem :
      ∀ i : Fin 3, Sum.inl i ∈ starK31Partition.upstreamNeighbors (Sum.inr 0) := fun i ↦ by
    rw [starK31Partition.mem_upstreamNeighbors_iff]
    have hl_mem : Sum.inl i ∈ starK31Partition.firstPart := by
      rw [starK31Partition_firstPart]; fin_cases i <;> simp
    have hl_idx : (starK31Partition.partIdx (Sum.inl i)).val = 0 :=
      (starK31Partition.mem_firstPart_iff_partIdx_val_eq_zero _).mp hl_mem
    exact ⟨(starK31_adj_inl_inr i 0).symm, Fin.lt_def.mpr (by rw [hl_idx, hr_idx]; decide)⟩
  have heq : starK31Partition.upstreamNeighbors (Sum.inr 0) =
      {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
    ext v
    rcases v with i | j
    · fin_cases i
      · simpa using hmem 0
      · simpa using hmem 1
      · simpa using hmem 2
    · simp [starK31Partition.mem_upstreamNeighbors_iff, completeBipartiteGraph_adj]
  rw [starK31Partition.upstreamDeg_def, heq]; decide

/-- True maximal leakage at the hub of $K_{3,1}$ when $p = 7 / 10$: $\log_2(42 / 25)$. -/
theorem starK31_maxLeakage_seven_tenths
    (inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 1)).Adj) :
    maxLeakage starK31Partition (7 / 10) (Sum.inr 0) = Real.logb 2 (42 / 25) := by
  let _ := inst
  have hp : (7 / 10 : ℝ) ∈ Set.Icc (1 / 2) 1 := by norm_num
  have hnot_lt : ¬ starK31Partition.upstreamDeg (Sum.inr 0) <
      (completeBipartiteGraph (Fin 3) (Fin 1)).edgeFinset.card := by
    rw [starK31Partition_upstreamDeg_inr inst, starK31_card_edgeFinset inst]
    exact lt_irrefl _
  rw [maxLeakage_eq_exact starK31Partition (starK31_edgeFinset_nonempty inst) hp (Sum.inr 0),
    ite_eq_right_iff.mpr fun h ↦ absurd h starK31Partition_not_mem_firstPart,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt, starK31Partition_upstreamDeg_inr inst]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]; norm_num

/-- Paper formula `(eq:max_leakage_closed)` evaluated at $U = 3, p = 7 / 10$:
$\log_2(469 / 250)$. -/
theorem starK31_closed_formula_seven_tenths :
    Real.logb 2 (((7 / 10 : ℝ) + (7 / 10) ^ 3 * (1 - 2 * (7 / 10))) / (1 - 7 / 10)) =
      Real.logb 2 (469 / 250) := by
  norm_num

/-- Genuine-carrier counterexample for `eq:max_leakage_closed`: on connected $K_{3,1}$ with
largest independent-set partition and $p = 7 / 10$, the hub has $U_n = K = 3$ and strictly less
maximal leakage than the paper's formula. -/
theorem starK31_maxLeakage_lt_closed
    (inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 1)).Adj) :
    maxLeakage starK31Partition (7 / 10) (Sum.inr 0) <
      Real.logb 2 (((7 / 10 : ℝ) + (7 / 10) ^ 3 * (1 - 2 * (7 / 10))) / (1 - 7 / 10)) := by
  rw [starK31_maxLeakage_seven_tenths inst, starK31_closed_formula_seven_tenths]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

theorem starK31_maxLeakage_ne_closed
    (inst : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 1)).Adj) :
    maxLeakage starK31Partition (7 / 10) (Sum.inr 0) ≠
      Real.logb 2 (((7 / 10 : ℝ) + (7 / 10) ^ 3 * (1 - 2 * (7 / 10))) / (1 - 7 / 10)) :=
  (starK31_maxLeakage_lt_closed inst).ne

end StarK31Counterexample

end Papers.arxiv_2607_21014
