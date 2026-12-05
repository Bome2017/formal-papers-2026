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

public import Papers.arxiv_2607_21014.Rate

/-!
# General-Graph Rate Lower Bound (Corollary 1) for G-WPIR

This module formalizes Corollary 1 (`cor:rate_lb`, `eq:rate_lb`) of `arXiv:2607.21014v1`, proving
the unconditional download upper bounds $\mathbb{E}[D(p)] \le N - |\mathcal{I}_1| p$ and
$\mathbb{E}[D(p)] \le N - 1$, the resulting rate lower bound
$R(p) \ge \max\{1 / (N - |\mathcal{I}_1| p), 1 / (N - 1)\}$, its specialization to largest
independent sets ($|\mathcal{I}_1| = \alpha(\mathcal{G})$) and to $p = 1/2$, and monotonicity in
$|\mathcal{I}_1|$. All results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.expectedDownload_le_card_sub_firstPart_mul`: unconditional bound
  $\mathbb{E}[D(p)] \le N - |\mathcal{I}_1| p$.
* `Papers.arxiv_2607_21014.expectedDownload_le_card_sub_one`: unconditional bound
  $\mathbb{E}[D(p)] \le N - 1$ proved along the partition-monotone vertex enumeration.
* `Papers.arxiv_2607_21014.rate_ge_max`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.IsLargest.rate_ge_max`,
  `Papers.arxiv_2607_21014.SeqIndepPartition.IsLargest.rate_half_ge`,
  `Papers.arxiv_2607_21014.rateLowerBound_le_indepNum`: Corollary 1 (`cor:rate_lb`) rate
  lower bounds and optimality of the largest-independent-set choice.

## Source correspondence

* Section IV-A (`subsec:rate_biased`, Corollary 1 `cor:rate_lb`, equation `eq:rate_lb`, and
  Footnote 1) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators
open MeasureTheory ProbabilityTheory

section RateLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Unconditional first-part download upper bound $\mathbb{E}[D] \le N - |\mathcal{I}_1|\, p$. -/
theorem expectedDownload_le_card_sub_firstPart_mul (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    expectedDownload P p ≤ (Fintype.card V : ℝ) - P.firstPart.card * p := by
  rw [expectedDownload_eq_card_sub_sum_prob_query_eq_zero P hE hp]
  have hsub : (P.firstPart.card : ℝ) * p ≤
      ∑ n : V, (protocolMeasure G p).real {ω | query P n ω = 0} := by
    calc
      (P.firstPart.card : ℝ) * p = ∑ _n ∈ P.firstPart, p := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ P.firstPart, (protocolMeasure G p).real {ω | query P n ω = 0} :=
        Finset.sum_le_sum fun n hn ↦ le_prob_query_eq_zero_of_mem_firstPart P hE hp hn
      _ ≤ ∑ n : V, (protocolMeasure G p).real {ω | query P n ω = 0} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ measureReal_nonneg
  linarith

private lemma sum_fin_one_sub_mul_pow_add_pow (p : ℝ) :
    ∀ m : ℕ, (∑ i : Fin m, (1 - p) * p ^ i.val) + p ^ m = 1
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_one_sub_mul_pow_add_pow p m
    have hring : (1 - p) * p ^ m + p ^ (m + 1) = p ^ m := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

private lemma sum_fin_bound_case1 {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    (∑ i : Fin N, if i.val = N - 1 then p ^ (N - 1) else (1 - p) * p ^ i.val) = 1 := by
  have heq : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  rw [← Equiv.sum_comp (finCongr heq)]
  simp only [finCongr_apply, Fin.val_cast]
  rw [Fin.sum_univ_castSucc]
  have hrest : (∑ i : Fin (N - 1),
      if (i.castSucc : Fin ((N - 1) + 1)).val = N - 1 then
        p ^ (N - 1)
      else (1 - p) * p ^ (i.castSucc : Fin ((N - 1) + 1)).val) =
      ∑ i : Fin (N - 1), (1 - p) * p ^ i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : i.val < N - 1 := i.isLt
    simp [Fin.val_castSucc, hlt.ne]
  have hlast : (if (Fin.last (N - 1)).val = N - 1 then
      p ^ (N - 1)
    else (1 - p) * p ^ (Fin.last (N - 1)).val) = p ^ (N - 1) := by
    simp [Fin.val_last]
  rw [hrest, hlast, sum_fin_one_sub_mul_pow_add_pow]

private lemma sum_fin_bound_case2 {N : ℕ} (hN : 2 ≤ N) (p : ℝ) :
    (∑ i : Fin N,
      if i.val = N - 1 then (1 - p) * p ^ (N - 2)
      else if i.val = N - 2 then p ^ (N - 1)
      else (1 - p) * p ^ i.val) = 1 := by
  have heq : (N - 2) + 2 = N := by omega
  rw [← Equiv.sum_comp (finCongr heq)]
  simp only [finCongr_apply, Fin.val_cast]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hrest : (∑ i : Fin (N - 2),
      if ((i.castSucc).castSucc : Fin ((N - 2) + 2)).val = N - 1 then (1 - p) * p ^ (N - 2)
      else if ((i.castSucc).castSucc : Fin ((N - 2) + 2)).val = N - 2 then p ^ (N - 1)
      else (1 - p) * p ^ ((i.castSucc).castSucc : Fin ((N - 2) + 2)).val) =
      ∑ i : Fin (N - 2), (1 - p) * p ^ i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : i.val < N - 2 := i.isLt
    have hne1 : i.val ≠ N - 1 := by omega
    have hne2 : i.val ≠ N - 2 := hlt.ne
    simp [Fin.val_castSucc, hne1, hne2]
  have hmid : (if (Fin.last (N - 2)).castSucc.val = N - 1 then (1 - p) * p ^ (N - 2)
      else if (Fin.last (N - 2)).castSucc.val = N - 2 then p ^ (N - 1)
      else (1 - p) * p ^ (Fin.last (N - 2)).castSucc.val) = p ^ (N - 1) := by
    have hne1 : N - 2 ≠ N - 1 := by omega
    simp [hne1]
  have hlast : (if (Fin.last ((N - 2) + 1)).val = N - 1 then (1 - p) * p ^ (N - 2)
      else if (Fin.last ((N - 2) + 1)).val = N - 2 then p ^ (N - 1)
      else (1 - p) * p ^ (Fin.last ((N - 2) + 1)).val) = (1 - p) * p ^ (N - 2) := by
    have hval : (Fin.last ((N - 2) + 1)).val = N - 1 := by
      rw [Fin.val_last]
      omega
    simp only [hval, ↓reduceIte]
  have hpow : p ^ (N - 1) = p * p ^ (N - 2) := by
    have hsp : N - 1 = (N - 2) + 1 := by omega
    rw [hsp, pow_succ']
  rw [hrest, hmid, hlast, hpow]
  have ih := sum_fin_one_sub_mul_pow_add_pow p (N - 2)
  linarith

private lemma one_le_sum_vertexOrderEquiv_cond_null (P : SeqIndepPartition G)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1)
    (e : ↥G.edgeFinset) :
    1 ≤ ∑ i : Fin (Fintype.card V),
      downQueryProb P p (P.vertexOrderEquiv i) 0 *
        upQueryCondProb P p (P.vertexOrderEquiv i) e 0 := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have h2N : 2 ≤ Fintype.card V := two_le_card_verts hE
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let e_ord := P.vertexOrderEquiv
  have hedge_pair : ∃ a b : Fin (Fintype.card V),
      a < b ∧ G.Adj (e_ord a) (e_ord b) ∧ (e : Sym2 V) = s(e_ord a, e_ord b) := by
    obtain ⟨e₀, he₀, hdes⟩ :
        ∃ e₀, ∃ he₀ : e₀ ∈ G.edgeFinset, e = ⟨e₀, he₀⟩ := ⟨e.1, e.2, rfl⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeFinset.mp he₀
      let ia := e_ord.symm x
      let ib := e_ord.symm y
      have hne : ia ≠ ib := fun h ↦ hadj.ne (e_ord.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨ia, ib, hlt, ?_, ?_⟩
        · simpa [ia, ib, e_ord] using hadj
        · rw [hdes]
          simp [ia, ib, e_ord]
      · refine ⟨ib, ia, hgt, ?_, ?_⟩
        · simpa [ia, ib, e_ord] using hadj.symm
        · rw [hdes]
          simp [ia, ib, e_ord, Sym2.eq_swap]
  obtain ⟨a, b, hab, hadj_ab, he_eq⟩ := hedge_pair
  have hpart_lt : P.partIdx (e_ord a) < P.partIdx (e_ord b) :=
    lt_of_le_of_ne (P.partIdx_vertexOrderEquiv_le_of_le hab.le) (P.partIdx_ne_of_adj hadj_ab)
  have hb_mem_up : (e : Sym2 V) ∈ P.upstreamEdges (e_ord b) := by
    rw [he_eq]
    exact P.mem_upstreamEdges_iff.mpr ⟨e_ord a, P.mem_upstreamNeighbors_iff.mpr
      ⟨hadj_ab.symm, hpart_lt⟩, rfl⟩
  have hnot_mem_up : ∀ i : Fin (Fintype.card V), i ≠ b →
      (e : Sym2 V) ∉ P.upstreamEdges (e_ord i) := fun i hne hi ↦
    Finset.disjoint_left.mp (P.pairwise_disjoint_upstreamEdges (e_ord.injective.ne hne))
      hi hb_mem_up
  have hdown_ge : ∀ i : Fin (Fintype.card V), p ≤ downQueryProb P p (e_ord i) 0 := by
    intro i
    rcases Nat.eq_zero_or_pos (P.downstreamDeg (e_ord i)) with hd0 | hd
    · rw [downQueryProb_zero_of_eq_zero P p hd0]
      exact hp.2
    · rw [downQueryProb_zero_of_pos P p hd]
  have hdown_last :
      downQueryProb P p (e_ord ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩) 0 = 1 := by
    apply downQueryProb_zero_of_eq_zero
    exact P.downstreamDeg_eq_zero_of_mem_lastPart P.vertexOrderEquiv_last_mem_lastPart
  have hp_sub : 1 - p ≤ p := by linarith [hp.1]
  have hp_pow_mono : ∀ {j k : ℕ}, j ≤ k → p ^ k ≤ p ^ j := fun hjk ↦
    pow_le_pow_of_le_one hp01.1 hp01.2 hjk
  have hnon_b : ∀ i : Fin (Fintype.card V), i ≠ b →
      (1 - p) * p ^ i.val ≤
        downQueryProb P p (e_ord i) 0 * upQueryCondProb P p (e_ord i) e 0 := by
    intro i hib
    rw [upQueryCondProb_zero_of_not_mem P p _ (hnot_mem_up i hib)]
    have hpow_le : p ^ i.val ≤ p ^ P.upstreamDeg (e_ord i) :=
      hp_pow_mono (P.upstreamDeg_vertexOrderEquiv_le i)
    calc
      (1 - p) * p ^ i.val ≤ p * p ^ i.val :=
        mul_le_mul_of_nonneg_right hp_sub (pow_nonneg hp01.1 _)
      _ ≤ downQueryProb P p (e_ord i) 0 * p ^ i.val :=
        mul_le_mul_of_nonneg_right (hdown_ge i) (pow_nonneg hp01.1 _)
      _ ≤ downQueryProb P p (e_ord i) 0 * p ^ P.upstreamDeg (e_ord i) :=
        mul_le_mul_of_nonneg_left hpow_le (downQueryProb_nonneg P hp01 _ _)
  by_cases hb_last : b.val = Fintype.card V - 1
  · rw [← sum_fin_bound_case2 h2N p]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui : P.upstreamDeg (e_ord i) ≤ i.val := P.upstreamDeg_vertexOrderEquiv_le i
    by_cases hi_last : i.val = Fintype.card V - 1
    · have hib : i = b := Fin.ext (hi_last.trans hb_last.symm)
      subst hib
      have hil_eq : i = ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
        Fin.ext hi_last
      simp only [hi_last, ↓reduceIte]
      rw [upQueryCondProb_zero_of_mem P p _ hb_mem_up, hil_eq, hdown_last, one_mul]
      refine mul_le_mul_of_nonneg_left (hp_pow_mono ?_) (sub_nonneg.mpr hp.2)
      have hui_b : P.upstreamDeg
          (e_ord ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩) ≤
          Fintype.card V - 1 := by
        simpa [← hil_eq, hi_last] using hui
      omega
    · have hib : i ≠ b := fun h ↦ hi_last (congrArg Fin.val h |>.trans hb_last)
      simp only [hi_last, ↓reduceIte]
      by_cases hi_prev : i.val = Fintype.card V - 2
      · simp only [hi_prev, ↓reduceIte]
        rw [upQueryCondProb_zero_of_not_mem P p _ (hnot_mem_up i hib)]
        have hpow_le : p ^ (Fintype.card V - 2) ≤ p ^ P.upstreamDeg (e_ord i) :=
          hp_pow_mono (by omega)
        have hpow_succ : p ^ (Fintype.card V - 1) = p * p ^ (Fintype.card V - 2) := by
          have hs : Fintype.card V - 1 = (Fintype.card V - 2) + 1 := by omega
          rw [hs, pow_succ']
        calc
          p ^ (Fintype.card V - 1) = p * p ^ (Fintype.card V - 2) := hpow_succ
          _ ≤ downQueryProb P p (e_ord i) 0 * p ^ (Fintype.card V - 2) :=
              mul_le_mul_of_nonneg_right (hdown_ge i) (pow_nonneg hp01.1 _)
          _ ≤ downQueryProb P p (e_ord i) 0 * p ^ P.upstreamDeg (e_ord i) :=
              mul_le_mul_of_nonneg_left hpow_le (downQueryProb_nonneg P hp01 _ _)
      · simp only [hi_prev, ↓reduceIte]
        exact hnon_b i hib
  · rw [← sum_fin_bound_case1 (by omega : 1 ≤ Fintype.card V) p]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hui : P.upstreamDeg (e_ord i) ≤ i.val := P.upstreamDeg_vertexOrderEquiv_le i
    by_cases hi_last : i.val = Fintype.card V - 1
    · have hib : i ≠ b := fun h ↦ hb_last ((congrArg Fin.val h).symm.trans hi_last)
      have hil_eq : i = ⟨Fintype.card V - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
        Fin.ext hi_last
      simp only [hi_last, ↓reduceIte]
      rw [upQueryCondProb_zero_of_not_mem P p _ (hnot_mem_up i hib), hil_eq, hdown_last, one_mul]
      exact hp_pow_mono (by simpa [← hil_eq, hi_last] using hui)
    · simp only [hi_last, ↓reduceIte]
      by_cases hib : i = b
      · subst hib
        rw [upQueryCondProb_zero_of_mem P p _ hb_mem_up]
        have hb1 : 1 ≤ i.val := by
          have : a.val < i.val := hab
          omega
        have hpow_le : p ^ (i.val - 1) ≤ p ^ (P.upstreamDeg (e_ord i) - 1) :=
          hp_pow_mono (Nat.sub_le_sub_right hui 1)
        have hpow_succ : p * p ^ (i.val - 1) = p ^ i.val := by
          have hs : i.val = (i.val - 1) + 1 := (Nat.sub_add_cancel hb1).symm
          conv_rhs => rw [hs, pow_succ']
        calc
          (1 - p) * p ^ i.val = p * ((1 - p) * p ^ (i.val - 1)) := by
              rw [← hpow_succ]
              ring
          _ ≤ downQueryProb P p (e_ord i) 0 * ((1 - p) * p ^ (i.val - 1)) :=
              mul_le_mul_of_nonneg_right (hdown_ge i)
                (mul_nonneg (sub_nonneg.mpr hp.2) (pow_nonneg hp01.1 _))
          _ ≤ downQueryProb P p (e_ord i) 0 * ((1 - p) * p ^ (P.upstreamDeg (e_ord i) - 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpow_le (sub_nonneg.mpr hp.2))
                (downQueryProb_nonneg P hp01 _ _)
      · exact hnon_b i hib

/-- Unconditional upper bound $\mathbb{E}[D(p)] \le N - 1$ for every graph with at least one edge
and every $p \in [1/2, 1]$. -/
theorem expectedDownload_le_card_sub_one (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    expectedDownload P p ≤ (Fintype.card V : ℝ) - 1 := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  rw [expectedDownload_eq_card_sub_sum_prob_query_eq_zero P hE hp01]
  have hsum : 1 ≤ ∑ n : V, (protocolMeasure G p).real {ω | query P n ω = 0} := by
    rw [← P.vertexOrderEquiv.sum_comp]
    simp_rw [prob_query_eq_zero_eq_down_mul_up P hE hp01, prob_queryUp_eq_sum_cond P hE hp01,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hK_pos : (0 : ℝ) < G.edgeFinset.card := Nat.cast_pos.mpr hE.card_pos
    have hrewrite :
        (∑ e : ↥G.edgeFinset, ∑ i : Fin (Fintype.card V),
          downQueryProb P p (P.vertexOrderEquiv i) 0 *
            ((G.edgeFinset.card : ℝ)⁻¹ * upQueryCondProb P p (P.vertexOrderEquiv i) e 0)) =
        ∑ e : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ *
          ∑ i : Fin (Fintype.card V),
            downQueryProb P p (P.vertexOrderEquiv i) 0 *
              upQueryCondProb P p (P.vertexOrderEquiv i) e 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hrewrite]
    calc
      (1 : ℝ) = ∑ _e : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          mul_inv_cancel₀ hK_pos.ne']
      _ ≤ ∑ e : ↥G.edgeFinset, (G.edgeFinset.card : ℝ)⁻¹ *
            ∑ i : Fin (Fintype.card V),
              downQueryProb P p (P.vertexOrderEquiv i) 0 *
                upQueryCondProb P p (P.vertexOrderEquiv i) e 0 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          simpa using mul_le_mul_of_nonneg_left
            (one_le_sum_vertexOrderEquiv_cond_null P hE hp e)
            (inv_nonneg.mpr hK_pos.le)
  linarith

/-- Corollary 1 (`cor:rate_lb`, `eq:rate_lb`): lower bound on the achievable PIR rate for an
arbitrary sequential independent-set partition `P` and $p \in [1/2, 1]$. -/
theorem rate_ge_max (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    max (1 / ((Fintype.card V : ℝ) - P.firstPart.card * p)) (1 / ((Fintype.card V : ℝ) - 1)) ≤
      rate P p := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hD_pos : 0 < expectedDownload P p := expectedDownload_pos P hE hp01
  have h1 : expectedDownload P p ≤ (Fintype.card V : ℝ) - P.firstPart.card * p :=
    expectedDownload_le_card_sub_firstPart_mul P hE hp01
  have h2 : expectedDownload P p ≤ (Fintype.card V : ℝ) - 1 :=
    expectedDownload_le_card_sub_one P hE hp
  rw [rate_def, max_le_iff]
  exact ⟨one_div_le_one_div_of_le hD_pos h1, one_div_le_one_div_of_le hD_pos h2⟩

/-- Corollary 1 (`cor:rate_lb`, `eq:rate_lb`) specialized to a largest sequential independent-set
partition (`P.IsLargest`), where $|\mathcal{I}_1| = \alpha(\mathcal{G})$. -/
theorem SeqIndepPartition.IsLargest.rate_ge_max {P : SeqIndepPartition G} (hP : P.IsLargest)
    (hE : G.edgeFinset.Nonempty) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    max (1 / ((Fintype.card V : ℝ) - G.indepNum * p)) (1 / ((Fintype.card V : ℝ) - 1)) ≤
      rate P p := by
  have h2N : 2 ≤ Fintype.card V := two_le_card_verts hE
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hbase := Papers.arxiv_2607_21014.rate_ge_max P hE hp
  simpa [hP.card_firstPart_eq_indepNum] using hbase

/-- At $p = 1/2$ under a largest sequential independent-set partition, Corollary 1 recovers the
strictly private bound $R(1/2) \ge 2 / (2 N - \alpha(\mathcal{G}))$ of [shanbhag2026private]. -/
theorem SeqIndepPartition.IsLargest.rate_half_ge {P : SeqIndepPartition G} (hP : P.IsLargest)
    (hE : G.edgeFinset.Nonempty) :
    2 / (2 * (Fintype.card V : ℝ) - G.indepNum) ≤ rate P (1 / 2) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hmax := hP.rate_ge_max hE hp
  have hle : 1 / ((Fintype.card V : ℝ) - G.indepNum * (1 / 2)) ≤ rate P (1 / 2) :=
    le_trans (le_max_left _ _) hmax
  have heq : 2 / (2 * (Fintype.card V : ℝ) - G.indepNum) =
      1 / ((Fintype.card V : ℝ) - G.indepNum * (1 / 2)) := by
    field_simp
  rw [heq]
  exact hle

/-- Monotonicity of the Corollary 1 rate lower bound in $|\mathcal{I}_1|$: any sequential
independent-set partition `P` yields at most the guarantee obtained when $|\mathcal{I}_1| =
\alpha(\mathcal{G})$. -/
theorem rateLowerBound_le_indepNum (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    max (1 / ((Fintype.card V : ℝ) - P.firstPart.card * p)) (1 / ((Fintype.card V : ℝ) - 1)) ≤
      max (1 / ((Fintype.card V : ℝ) - G.indepNum * p)) (1 / ((Fintype.card V : ℝ) - 1)) := by
  have h2N : 2 ≤ Fintype.card V := two_le_card_verts hE
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have h_ind_le : G.indepNum ≤ Fintype.card V := hS.card_eq ▸ S.card_le_univ
  rcases eq_or_lt_of_le h_ind_le with h_eq | h_lt
  · have hS_univ : S = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hS.card_eq, h_eq]; simp)
    have h_ind := hS.isIndepSet
    rw [hS_univ, Finset.coe_univ] at h_ind
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v => exact absurd (G.mem_edgeFinset.mp he) (h_ind (Set.mem_univ u) (Set.mem_univ v)
        (G.ne_of_adj (G.mem_edgeFinset.mp he)))
  · have hpos : 0 < (Fintype.card V : ℝ) - G.indepNum * p := by
      have h_le : G.indepNum ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt h_lt
      have h_le' : (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        have := (Nat.cast_le (α := ℝ)).mpr h_le
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      nlinarith [hp.1, hp.2]
    have hle : (Fintype.card V : ℝ) - G.indepNum * p ≤
        (Fintype.card V : ℝ) - P.firstPart.card * p := by
      have hcard : (P.firstPart.card : ℝ) ≤ G.indepNum := by
        exact_mod_cast P.card_firstPart_le_indepNum
      nlinarith [hp.1]
    exact max_le_max (one_div_le_one_div_of_le hpos hle) le_rfl

end RateLowerBound

end Papers.arxiv_2607_21014
