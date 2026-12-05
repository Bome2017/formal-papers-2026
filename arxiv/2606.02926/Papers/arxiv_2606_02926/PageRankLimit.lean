module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg,
   Shawn Bowers, Bertram Ludäscher, "Diamonds Are Forever: Stabilization Semantics for
   Unrestricted Aggregation and Recursion in Logica", arXiv:2606.02926,
   https://arxiv.org/abs/2606.02926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2606_02926.Interpretations

import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# PageRank and Leibniz π Convergence in DO Semantics

This module formalizes Theorem `thm:pagerank` and the Leibniz `π`-approximation remark of
Section 4.3 (`main.tex:241-251, 681-691`) of Skvortsov et al., *Diamonds Are Forever:
Stabilization Semantics for Unrestricted Aggregation and Recursion in Logica*
(`arXiv:2606.02926`), under standard Lean axioms, reusing `Mathlib.LinearAlgebra.Matrix.Stochastic`
and `Mathlib.Analysis.Real.Pi.Leibniz`.

## Main definitions

- `PageRankAtom`, `PageRankPred`, `pageRankEmbedding`, `googleMatrix`, `IsPageRankEigen`,
  `pageRankStep`, `pageRankState`, `pageRankRewrite`, `pageRankNMFS`:
  the Logica PageRank program over a finite nonempty page set with column-stochastic link matrix
  and damping factor `d ∈ [0, 1)`.
- `PiAtom`, `leibnizApprox`, `piRewriteL`, `piRewritePi`, `piNMFS`, `piOutput`:
  the Logica Leibniz `π`-approximation program.

## Main results

- `thm_pagerank`: the PageRank program has a unique `ω`-limit interpretation in the Hausdorff
  topology (`def:hausdorff`), assigning to each page its unique PageRank eigenvector
  (Theorem `thm:pagerank`).
- `pi_program_omegaLimit`: on the `Pi`-predicate output projection, the Leibniz program stabilizes
  inside every `ε`-neighborhood of `π` (`main.tex:691`).
-/

public section

namespace Papers.arxiv_2606_02926

open scoped Matrix

/-! ### 1. Theorem `thm:pagerank` (`main.tex:241-244`, `681-689`) -/

section PageRank

/-- Ground atoms for the PageRank Logica program over page type `V`:
extensional predicates `Page(v)` and `Link(u, v)`, and intensional predicate `PageRank(v) = r`. -/
inductive PageRankAtom (V : Type*) where
  /-- Extensional atom `Page(v)`. -/
  | page (v : V)
  /-- Extensional atom `Link(u, v)`. -/
  | link (u v : V)
  /-- Intensional functional atom `PageRank(v) = val`. -/
  | pageRank (v : V) (val : ℝ)

/-- Predicate symbols of the PageRank program. -/
inductive PageRankPred where
  /-- `Page` predicate (code `0`). -/
  | page
  /-- `Link` predicate (code `1`). -/
  | link
  /-- `PageRank` predicate (code `2`). -/
  | pageRank
  deriving DecidableEq, Repr

/-- Natural-number code for PageRank predicate symbols. -/
def pageRankPredCode : PageRankPred ↪ ℕ where
  toFun
    | .page => 0
    | .link => 1
    | .pageRank => 2
  inj' a b h := by cases a <;> cases b <;> simp at h <;> rfl

/-- Raw Euclidean coordinate embedding of `PageRankAtom V` into `ℝ³`. -/
noncomputable def pageRankRawEmbed {V : Type*} (pageCode : V ↪ ℕ) :
    PageRankAtom V → EuclideanSpace ℝ (Fin 3)
  | .page v => WithLp.toLp 2 ![0, (pageCode v : ℝ), 0]
  | .link u v => WithLp.toLp 2 ![1, (pageCode u : ℝ), (pageCode v : ℝ)]
  | .pageRank v val => WithLp.toLp 2 ![2, (pageCode v : ℝ), val]

/-- Euclidean Herbrand embedding `ρ : PageRankAtom V → ℝ³` (Definition `def:hausdorff`). -/
noncomputable def pageRankEmbedding {V : Type*} (pageCode : V ↪ ℕ) :
    HerbrandEmbedding PageRankPred (PageRankAtom V) 3 where
  predOf
    | .page _ => .page
    | .link _ _ => .link
    | .pageRank _ _ => .pageRank
  predCode := pageRankPredCode
  embed := pageRankRawEmbed pageCode
  dim_pos := by decide
  embed_zero a := by
    cases a
    · simp [pageRankRawEmbed, pageRankPredCode]
    · simp only [pageRankRawEmbed, WithLp.ofLp_toLp]
      change (1 : ℝ) = ((1 : ℕ) : ℝ)
      simp
    · simp only [pageRankRawEmbed, WithLp.ofLp_toLp]
      change (2 : ℝ) = ((2 : ℕ) : ℝ)
      simp
  embed_injective := by
    intro a₁ a₂ h
    have h0 : (pageRankRawEmbed pageCode a₁).ofLp 0 = (pageRankRawEmbed pageCode a₂).ofLp 0 :=
      congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (pageRankRawEmbed pageCode a₁).ofLp 1 = (pageRankRawEmbed pageCode a₂).ofLp 1 :=
      congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (pageRankRawEmbed pageCode a₁).ofLp 2 = (pageRankRawEmbed pageCode a₂).ofLp 2 :=
      congrFun (congrArg WithLp.ofLp h) 2
    cases a₁ <;> cases a₂ <;> simp only [pageRankRawEmbed, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    all_goals try norm_num at h0
    · exact congrArg PageRankAtom.page (pageCode.injective (Nat.cast_inj.mp h1))
    · exact congrArg₂ PageRankAtom.link (pageCode.injective (Nat.cast_inj.mp h1))
        (pageCode.injective (Nat.cast_inj.mp h2))
    · exact congrArg₂ PageRankAtom.pageRank (pageCode.injective (Nat.cast_inj.mp h1)) h2

/-- State combining an extensional database `edb` with the PageRank assignment `p : V → ℝ`. -/
def pageRankState {V : Type*} (edb : Set (PageRankAtom V)) (p : V → ℝ) : Set (PageRankAtom V) :=
  edb ∪ Set.range fun v ↦ PageRankAtom.pageRank v (p v)

/-- Read the current PageRank vector from a derivation state (defaulting to `0` when absent). -/
noncomputable def readPageRank {V : Type*} (T : Set (PageRankAtom V)) (v : V) : ℝ :=
  @dite _ (∃ r : ℝ, PageRankAtom.pageRank v r ∈ T) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

private lemma readPageRank_pageRankState {V : Type*} {edb : Set (PageRankAtom V)}
    (hedb : ∀ a ∈ edb, ∀ v r, a ≠ .pageRank v r) (p : V → ℝ) :
    readPageRank (pageRankState edb p) = p := by
  ext v
  unfold readPageRank
  have hex : ∃ r : ℝ, PageRankAtom.pageRank v r ∈ pageRankState edb p :=
    ⟨p v, Or.inr ⟨v, rfl⟩⟩
  split_ifs
  rcases hex.choose_spec with hE | ⟨w, hw⟩
  · exact absurd rfl (hedb _ hE v _)
  · rcases PageRankAtom.pageRank.inj hw with ⟨rfl, hr⟩
    exact hr.symm

private lemma readPageRank_edb {V : Type*} {edb : Set (PageRankAtom V)}
    (hedb : ∀ a ∈ edb, ∀ v r, a ≠ .pageRank v r) :
    readPageRank edb = 0 := by
  ext v
  unfold readPageRank
  simp only [Pi.zero_apply]
  split_ifs with h
  · rcases h with ⟨r, hr⟩
    exact absurd rfl (hedb _ hr v r)
  · rfl

private lemma dist_pageRankAtom_le_abs {V : Type*} (pageCode : V ↪ ℕ) (v : V) (r₁ r₂ : ℝ) :
    dist ((pageRankEmbedding pageCode).embed (.pageRank v r₁))
      ((pageRankEmbedding pageCode).embed (.pageRank v r₂)) ≤ |r₁ - r₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [pageRankEmbedding, pageRankRawEmbed, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dist_self, zero_pow two_ne_zero,
    zero_add, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs, le_rfl]

variable {V : Type*} [Fintype V]

/-- Google transition matrix `M = (1 - d) * (1 / |V|) * J + d * L` (`main.tex:686`). -/
noncomputable def googleMatrix (d : ℝ) (L : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (1 - d) / (Fintype.card V : ℝ) + d * L i j

/-- A probability vector `x : V → ℝ` is a PageRank eigenvector for `(d, L)` if `0 ≤ x`,
`∑ i, x i = 1`, and `googleMatrix d L *ᵥ x = x` (`main.tex:682, 686`). -/
def IsPageRankEigen (d : ℝ) (L : Matrix V V ℝ) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ googleMatrix d L *ᵥ x = x

/-- Affine PageRank update operator corresponding to the two rules of Section 2
(`main.tex:242-243`):
`PageRank(y) = (1 - d) / |V| + d * ∑ x, L y x * p x`, where `d = 1 - ResetProb` is the damping
factor and `L` is the column-stochastic link matrix. -/
noncomputable def pageRankStep (d : ℝ) (L : Matrix V V ℝ) (p : V → ℝ) (y : V) : ℝ :=
  (1 - d) / (Fintype.card V : ℝ) + d * (L *ᵥ p) y

/-- Per-predicate rewrite rule `w_PageRank` (`def:logica-system`, `main.tex:242-243, 686`). -/
noncomputable def pageRankRewrite (d : ℝ) (L : Matrix V V ℝ)
    (T : Set (PageRankAtom V)) : Set (PageRankAtom V) :=
  {a ∈ T | ∀ v r, a ≠ .pageRank v r} ∪
    Set.range fun y ↦ PageRankAtom.pageRank y (pageRankStep d L (readPageRank T) y)

/-- The nonmonotonic formal system `(H, edb, {w_PageRank})` of the PageRank program. -/
noncomputable def pageRankNMFS (edb : Set (PageRankAtom V)) (d : ℝ) (L : Matrix V V ℝ) :
    NMFS (PageRankAtom V) where
  axioms := edb
  rules := {pageRankRewrite d L}

private lemma pageRankRewrite_pageRankState {edb : Set (PageRankAtom V)}
    (hedb : ∀ a ∈ edb, ∀ v r, a ≠ .pageRank v r) (d : ℝ) (L : Matrix V V ℝ) (p : V → ℝ) :
    pageRankRewrite d L (pageRankState edb p) = pageRankState edb (pageRankStep d L p) := by
  rw [pageRankRewrite, readPageRank_pageRankState hedb p, pageRankState]
  congr 1
  ext a
  constructor
  · rintro ⟨haE | ⟨v, rfl⟩, hne⟩
    · exact haE
    · exact absurd rfl (hne v (p v))
  · intro haE
    exact ⟨Or.inl haE, hedb a haE⟩

private lemma pageRankRewrite_edb {edb : Set (PageRankAtom V)}
    (hedb : ∀ a ∈ edb, ∀ v r, a ≠ .pageRank v r) (d : ℝ) (L : Matrix V V ℝ) :
    pageRankRewrite d L edb = pageRankState edb (pageRankStep d L 0) := by
  rw [pageRankRewrite, readPageRank_edb hedb, pageRankState]
  congr 1
  ext a
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hedb a h⟩⟩

private lemma pageRankStep_l1_contraction [DecidableEq V] {d : ℝ} (hd0 : 0 ≤ d)
    {L : Matrix V V ℝ} (hL : L ∈ Matrix.colStochastic ℝ V) (p q : V → ℝ) :
    ∑ y : V, |pageRankStep d L p y - pageRankStep d L q y| ≤ d * ∑ x : V, |p x - q x| := by
  have hdiff : ∀ y, pageRankStep d L p y - pageRankStep d L q y =
      d * ∑ x : V, L y x * (p x - q x) := by
    intro y
    simp only [pageRankStep, Matrix.mulVec, dotProduct]
    have hsub : (∑ x : V, L y x * p x) - (∑ x : V, L y x * q x) =
        ∑ x : V, L y x * (p x - q x) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [← hsub]
    ring
  calc
    ∑ y : V, |pageRankStep d L p y - pageRankStep d L q y|
        = ∑ y : V, d * |∑ x : V, L y x * (p x - q x)| := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hdiff y, abs_mul, abs_of_nonneg hd0]
    _ = d * ∑ y : V, |∑ x : V, L y x * (p x - q x)| := (Finset.mul_sum _ _ _).symm
    _ ≤ d * ∑ y : V, ∑ x : V, L y x * |p x - q x| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) hd0
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_colStochastic hL)]
    _ = d * ∑ x : V, (∑ y : V, L y x) * |p x - q x| := by
          rw [Finset.sum_comm]
          exact congrArg (d * ·) (Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm)
    _ = d * ∑ x : V, |p x - q x| := by
          refine congrArg (d * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
          rw [Matrix.sum_col_of_mem_colStochastic hL x, one_mul]

private lemma pageRankStep_l1_iterate [DecidableEq V] {d : ℝ} (hd0 : 0 ≤ d)
    {L : Matrix V V ℝ} (hL : L ∈ Matrix.colStochastic ℝ V)
    {vstar : V → ℝ} (hfix : pageRankStep d L vstar = vstar)
    (p : V → ℝ) (m : ℕ) :
    ∑ y : V, |((pageRankStep d L)^[m] p) y - vstar y| ≤ d ^ m * ∑ x : V, |p x - vstar x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc
      ∑ y : V, |pageRankStep d L ((pageRankStep d L)^[m] p) y - vstar y|
          = ∑ y : V, |pageRankStep d L ((pageRankStep d L)^[m] p) y -
              pageRankStep d L vstar y| := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [congrFun hfix y]
      _ ≤ d * ∑ x : V, |((pageRankStep d L)^[m] p) x - vstar x| :=
            pageRankStep_l1_contraction hd0 hL _ _
      _ ≤ d * (d ^ m * ∑ x : V, |p x - vstar x|) := mul_le_mul_of_nonneg_left ih hd0
      _ = d ^ (m + 1) * ∑ x : V, |p x - vstar x| := by rw [pow_succ', mul_assoc]

private lemma googleMatrix_mulVec_of_sum_one (d : ℝ) (L : Matrix V V ℝ)
    {x : V → ℝ} (hx : ∑ i, x i = 1) :
    googleMatrix d L *ᵥ x = pageRankStep d L x := by
  ext y
  simp only [googleMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, pageRankStep]
  calc
    ∑ j : V, ((1 - d) / (Fintype.card V : ℝ) + d * L y j) * x j
        = (∑ j : V, ((1 - d) / (Fintype.card V : ℝ)) * x j) +
            ∑ j : V, d * (L y j * x j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((1 - d) / (Fintype.card V : ℝ)) * (∑ j : V, x j) +
          d * ∑ j : V, L y j * x j := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (1 - d) / (Fintype.card V : ℝ) + d * ∑ j : V, L y j * x j := by rw [hx, mul_one]

private lemma existsUnique_isPageRankEigen [Nonempty V] [DecidableEq V]
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {L : Matrix V V ℝ} (hL : L ∈ Matrix.colStochastic ℝ V) :
    ∃! vstar : V → ℝ, IsPageRankEigen d L vstar ∧ pageRankStep d L vstar = vstar := by
  let f : PiLp 1 (fun _ : V ↦ ℝ) → PiLp 1 (fun _ : V ↦ ℝ) :=
    fun p ↦ WithLp.toLp 1 (pageRankStep d L p.ofLp)
  let dnn : NNReal := ⟨d, hd0⟩
  have hf_contr : ContractingWith dnn f := by
    refine ⟨hd1, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    have hdist_eq : ∀ a b : PiLp 1 (fun _ : V ↦ ℝ),
        dist a b = ∑ y : V, |a.ofLp y - b.ofLp y| := fun a b ↦ by
      rw [dist_eq_norm, PiLp.norm_eq_of_L1]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [Real.norm_eq_abs]
    rw [hdist_eq (f p) (f q), hdist_eq p q]
    change ∑ y : V, |pageRankStep d L p.ofLp y - pageRankStep d L q.ofLp y| ≤
      d * ∑ y : V, |p.ofLp y - q.ofLp y|
    exact pageRankStep_l1_contraction hd0 hL p.ofLp q.ofLp
  let vstarLp : PiLp 1 (fun _ : V ↦ ℝ) := hf_contr.fixedPoint f
  let vstar : V → ℝ := vstarLp.ofLp
  have hvstar_fix : pageRankStep d L vstar = vstar := by
    have hfp : f vstarLp = vstarLp := hf_contr.fixedPoint_isFixedPt
    simpa [f, vstar, WithLp.ofLp_toLp] using congrArg WithLp.ofLp hfp
  have hvstar_sum : ∑ y : V, vstar y = 1 := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ y : V, vstar y = (1 - d) + d * ∑ y : V, vstar y := by
      calc
        ∑ y : V, vstar y
            = ∑ y : V, pageRankStep d L vstar y :=
              Finset.sum_congr rfl fun y _ ↦ (congrFun hvstar_fix y).symm
        _ = (∑ _y : V, (1 - d) / (Fintype.card V : ℝ)) + d * ∑ y : V, (L *ᵥ vstar) y := by
              simp only [pageRankStep, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 - d) + d * ∑ y : V, vstar y := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard,
                Matrix.sum_mulVec_of_mem_colStochastic hL]
    have hmul : (1 - d) * ∑ y : V, vstar y = (1 - d) * 1 := by linarith
    exact mul_left_cancel₀ (sub_ne_zero.mpr hd1.ne') hmul
  have hvstar_nn : ∀ y : V, 0 ≤ vstar y := by
    have hiter_nn : ∀ (m : ℕ) (y : V), 0 ≤ ((pageRankStep d L)^[m] 0) y := by
      intro m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih =>
        intro y
        rw [Function.iterate_succ_apply', pageRankStep]
        have h1 : 0 ≤ (1 - d) / (Fintype.card V : ℝ) :=
          div_nonneg (by linarith) (Nat.cast_nonneg _)
        have h2 : 0 ≤ d * (L *ᵥ ((pageRankStep d L)^[m] 0)) y :=
          mul_nonneg hd0 (Matrix.nonneg_mulVec_of_mem_colStochastic hL ih y)
        linarith
    intro y
    by_contra hlt
    push Not at hlt
    have hε : 0 < -vstar y := by linarith
    let D₀ : ℝ := ∑ x : V, |(0 : V → ℝ) x - vstar x|
    have hD₀_nn : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have htend : Filter.Tendsto (fun m : ℕ ↦ d ^ m * D₀) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const D₀
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend) (-vstar y) hε
    have hm' := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hd0 m) hD₀_nn)] at hm'
    have hle1 : |((pageRankStep d L)^[m] 0) y - vstar y| ≤
        ∑ z : V, |((pageRankStep d L)^[m] 0) z - vstar z| :=
      Finset.single_le_sum (f := fun z : V ↦ |((pageRankStep d L)^[m] 0) z - vstar z|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
    have hle2 := pageRankStep_l1_iterate hd0 hL hvstar_fix 0 m
    have hpos : -vstar y ≤ ((pageRankStep d L)^[m] 0) y - vstar y := by linarith [hiter_nn m y]
    have habs : ((pageRankStep d L)^[m] 0) y - vstar y ≤
        |((pageRankStep d L)^[m] 0) y - vstar y| := le_abs_self _
    linarith
  refine ⟨vstar, ⟨⟨hvstar_nn, hvstar_sum,
    (googleMatrix_mulVec_of_sum_one d L hvstar_sum).trans hvstar_fix⟩, hvstar_fix⟩, ?_⟩
  rintro x ⟨_, hxfix⟩
  have hle := pageRankStep_l1_iterate hd0 hL hvstar_fix x 1
  simp only [Function.iterate_one, hxfix, pow_one] at hle
  have hsum_nn : 0 ≤ ∑ y : V, |x y - vstar y| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_zero : ∑ y : V, |x y - vstar y| = 0 := by nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ abs_nonneg (x y - vstar y)).mp hsum_zero
  ext y
  exact sub_eq_zero.mp (abs_eq_zero.mp (hall y (Finset.mem_univ y)))

private lemma hausdorffEDist_pageRankState_le (pageCode : V ↪ ℕ)
    (edb : Set (PageRankAtom V)) (p q : V → ℝ) :
    Metric.hausdorffEDist
      ((pageRankEmbedding pageCode).embed '' pageRankState edb p)
      ((pageRankEmbedding pageCode).embed '' pageRankState edb q) ≤
        ENNReal.ofReal (∑ y : V, |p y - q y|) := by
  have hsum_ge : ∀ v : V, |p v - q v| ≤ ∑ y : V, |p y - q y| := fun v ↦
    Finset.single_le_sum (f := fun y : V ↦ |p y - q y|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨a, haE | ⟨v, rfl⟩, rfl⟩
    · refine ⟨(pageRankEmbedding pageCode).embed a, ⟨a, Or.inl haE, rfl⟩, ?_⟩
      simp
    · refine ⟨(pageRankEmbedding pageCode).embed (.pageRank v (q v)),
        ⟨.pageRank v (q v), Or.inr ⟨v, rfl⟩, rfl⟩, ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        ((dist_pageRankAtom_le_abs pageCode v (p v) (q v)).trans (hsum_ge v))
  · rintro _ ⟨a, haE | ⟨v, rfl⟩, rfl⟩
    · refine ⟨(pageRankEmbedding pageCode).embed a, ⟨a, Or.inl haE, rfl⟩, ?_⟩
      simp
    · refine ⟨(pageRankEmbedding pageCode).embed (.pageRank v (p v)),
        ⟨.pageRank v (p v), Or.inr ⟨v, rfl⟩, rfl⟩, ?_⟩
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal
        ((dist_pageRankAtom_le_abs pageCode v (p v) (q v)).trans (hsum_ge v))

/-- **Theorem `thm:pagerank`** (`main.tex:681-689`): for any finite nonempty page set `V`,
finite extensional database `edb` containing no `PageRank` atoms, damping factor `d ∈ [0, 1)`,
and column-stochastic link matrix `L`, there exists a unique PageRank eigenvector `v* : V → ℝ`
(`IsPageRankEigen d L v*`), and the state `edb ∪ {PageRank(v, v* v)}` is the unique `ω`-limit
interpretation of `pageRankNMFS edb d L` in the Hausdorff topology (`def:hausdorff`). -/
theorem thm_pagerank [Nonempty V] [DecidableEq V] (pageCode : V ↪ ℕ)
    {edb : Set (PageRankAtom V)} (hedb_fin : edb.Finite)
    (hedb : ∀ a ∈ edb, ∀ v r, a ≠ .pageRank v r)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {L : Matrix V V ℝ} (hL : L ∈ Matrix.colStochastic ℝ V) :
    let ρ := (pageRankEmbedding pageCode).embed
    let _ : EMetricSpace (CompactStates ρ) :=
      hausdorffEMetricSpace (pageRankEmbedding pageCode).embed_injective
    ∃! vstar : V → ℝ,
      IsPageRankEigen d L vstar ∧
      ∃ hcomp : pageRankState edb vstar ∈ CompactStates ρ,
        (pageRankNMFS edb d L).IsOmegaLimit (CompactStates ρ) ⟨pageRankState edb vstar, hcomp⟩ ∧
        ∀ T : CompactStates ρ,
          (pageRankNMFS edb d L).IsOmegaLimit (CompactStates ρ) T →
            T = ⟨pageRankState edb vstar, hcomp⟩ := by
  let ρ := (pageRankEmbedding pageCode).embed
  let _ : EMetricSpace (CompactStates ρ) :=
    hausdorffEMetricSpace (pageRankEmbedding pageCode).embed_injective
  obtain ⟨vstar, ⟨hvstar, hvstar_fix⟩, hvstar_uniq⟩ := existsUnique_isPageRankEigen hd0 hd1 hL
  have hcomp_state : ∀ p : V → ℝ, pageRankState edb p ∈ CompactStates ρ := fun p ↦
    finite_mem_compactStates (hedb_fin.union (Set.finite_range _))
  have hcomp_star : pageRankState edb vstar ∈ CompactStates ρ := hcomp_state vstar
  have hreach_iter : ∀ (p : V → ℝ) (m : ℕ),
      (pageRankNMFS edb d L).Reachable (pageRankState edb p)
        (pageRankState edb ((pageRankStep d L)^[m] p)) := by
    intro p m
    induction m with
    | zero => exact (pageRankNMFS edb d L).reachable_refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hstep : (pageRankNMFS edb d L).Reachable
          (pageRankState edb ((pageRankStep d L)^[m] p))
          (pageRankState edb (pageRankStep d L ((pageRankStep d L)^[m] p))) := by
        rw [← pageRankRewrite_pageRankState hedb d L]
        exact (pageRankNMFS edb d L).reachable_rule rfl
      exact (pageRankNMFS edb d L).reachable_trans ih hstep
  have hreach_from_state : ∀ (p : V → ℝ) (U : Set (PageRankAtom V)),
      (pageRankNMFS edb d L).Reachable (pageRankState edb p) U →
        ∃ m : ℕ, U = pageRankState edb ((pageRankStep d L)^[m] p) := by
    intro p U hU
    refine (pageRankNMFS edb d L).reachable_induction
      (motive := fun W _ ↦ ∃ m : ℕ, W = pageRankState edb ((pageRankStep d L)^[m] p))
      ⟨0, rfl⟩ ?_ hU
    intro b c _ hstep ih
    rcases ih with ⟨m, rfl⟩
    rcases (pageRankNMFS edb d L).step_iff.mp hstep with ⟨w, hw, rfl⟩
    have hweq : w = pageRankRewrite d L := hw
    subst hweq
    refine ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply', pageRankRewrite_pageRankState hedb d L]
  have hstate_shape : ∀ T, (pageRankNMFS edb d L).IsState T →
      T = edb ∨ ∃ p : V → ℝ, T = pageRankState edb p := by
    intro T hT
    have hreach := (pageRankNMFS edb d L).isState_iff_reachable.mp hT
    refine (pageRankNMFS edb d L).reachable_induction
      (motive := fun U _ ↦ U = edb ∨ ∃ p : V → ℝ, U = pageRankState edb p)
      (Or.inl rfl) ?_ hreach
    intro b c _ hstep ih
    rcases (pageRankNMFS edb d L).step_iff.mp hstep with ⟨w, hw, rfl⟩
    have hweq : w = pageRankRewrite d L := hw
    subst hweq
    rcases ih with rfl | ⟨p, rfl⟩
    · exact Or.inr ⟨pageRankStep d L 0, pageRankRewrite_edb hedb d L⟩
    · exact Or.inr ⟨pageRankStep d L p, pageRankRewrite_pageRankState hedb d L p⟩
  have hlim : (pageRankNMFS edb d L).IsOmegaLimit (CompactStates ρ)
      ⟨pageRankState edb vstar, hcomp_star⟩ := by
    rw [isOmegaLimit_hausdorff_iff (pageRankNMFS edb d L)
      (pageRankEmbedding pageCode).embed_injective ⟨pageRankState edb vstar, hcomp_star⟩]
    intro ε hε
    rw [(pageRankNMFS edb d L).holds_iff]
    intro Tᵢ hTᵢ
    have hstep_to_vec : ∃ p₀ : V → ℝ,
        (pageRankNMFS edb d L).Reachable Tᵢ (pageRankState edb p₀) := by
      rcases hstate_shape Tᵢ hTᵢ with hTi | ⟨p₀, rfl⟩
      · refine ⟨pageRankStep d L 0, ?_⟩
        rw [hTi, ← pageRankRewrite_edb hedb d L]
        exact (pageRankNMFS edb d L).reachable_rule rfl
      · exact ⟨p₀, (pageRankNMFS edb d L).reachable_refl _⟩
    obtain ⟨p₀, hTᵢp₀⟩ := hstep_to_vec
    let D₀ : ℝ := ∑ x : V, |p₀ x - vstar x|
    have hD₀_nn : 0 ≤ D₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have htend : Filter.Tendsto (fun m : ℕ ↦ d ^ m * D₀) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const D₀
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    have hND : d ^ N * D₀ < ε := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hd0 N) hD₀_nn)] at hdist
      exact hdist
    let pN : V → ℝ := (pageRankStep d L)^[N] p₀
    have hpN_l1 : ∑ y : V, |pN y - vstar y| < ε :=
      (pageRankStep_l1_iterate hd0 hL hvstar_fix p₀ N).trans_lt hND
    refine ⟨pageRankState edb pN,
      (pageRankNMFS edb d L).reachable_trans hTᵢp₀ (hreach_iter p₀ N), ?_⟩
    intro Tₖ hjk
    obtain ⟨m, rfl⟩ := hreach_from_state pN Tₖ hjk
    refine ⟨hcomp_state _, ?_⟩
    have hm_l1 : ∑ y : V, |((pageRankStep d L)^[m] pN) y - vstar y| < ε := by
      have h1 := pageRankStep_l1_iterate hd0 hL hvstar_fix pN m
      have hdm : d ^ m ≤ 1 := pow_le_one₀ hd0 hd1.le
      have h2 : d ^ m * ∑ y : V, |pN y - vstar y| ≤ 1 * ∑ y : V, |pN y - vstar y| :=
        mul_le_mul_of_nonneg_right hdm (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      linarith
    exact (hausdorffEDist_pageRankState_le pageCode edb _ vstar).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hm_l1)
  refine ⟨vstar, ⟨hvstar, hcomp_star, hlim, fun T hT ↦
    (pageRankNMFS edb d L).obs_omega_limit_unique hT hlim⟩, ?_⟩
  rintro v' ⟨hv', _⟩
  exact hvstar_uniq v' ⟨hv', (googleMatrix_mulVec_of_sum_one d L hv'.2.1).symm.trans hv'.2.2⟩

/-- Non-degenerate 2-page witness for `thm_pagerank`: a symmetric 2-node link cycle `0 ↔ 1` with
damping factor `d = 17/20`, verifying all hypotheses of `thm_pagerank` and confirming that the
unique PageRank eigenvector is `(1/2, 1/2)`. -/
theorem thm_pagerank_twoPage_witness :
    let pageCode : Fin 2 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    let edb : Set (PageRankAtom (Fin 2)) :=
      {.page 0, .page 1, .link 0 1, .link 1 0}
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let ρ := (pageRankEmbedding pageCode).embed
    let _ : EMetricSpace (CompactStates ρ) :=
      hausdorffEMetricSpace (pageRankEmbedding pageCode).embed_injective
    let vstar : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
    IsPageRankEigen ((17 : ℝ) / 20) L vstar ∧
    ∃ hcomp : pageRankState edb vstar ∈ CompactStates ρ,
      (pageRankNMFS edb ((17 : ℝ) / 20) L).IsOmegaLimit (CompactStates ρ)
        ⟨pageRankState edb vstar, hcomp⟩ := by
  let pageCode : Fin 2 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let edb : Set (PageRankAtom (Fin 2)) := {.page 0, .page 1, .link 0 1, .link 1 0}
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let vstar : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hedb_fin : edb.Finite := by simp [edb]
  have hedb : ∀ a ∈ edb, ∀ v r, a ≠ .pageRank v r := by
    rintro a (rfl | rfl | rfl | rfl) v r h <;> cases h
  have hL : L ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [L]
    · ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, L, Fin.sum_univ_two]
  have hvstar : IsPageRankEigen ((17 : ℝ) / 20) L vstar := by
    refine ⟨fun _ ↦ by norm_num [vstar], ?_, ?_⟩
    · simp [vstar]
    · ext i
      fin_cases i <;>
        simp [googleMatrix, Matrix.mulVec, dotProduct, L, vstar, Fin.sum_univ_two] <;>
        norm_num
  obtain ⟨v', hv', _⟩ :=
    thm_pagerank pageCode hedb_fin hedb (by norm_num : (0 : ℝ) ≤ 17 / 20)
      (by norm_num : (17 : ℝ) / 20 < 1) hL
  have hv'_eq : v' = vstar := by
    have hstep : pageRankStep ((17 : ℝ) / 20) L vstar = vstar :=
      (googleMatrix_mulVec_of_sum_one _ L hvstar.2.1).symm.trans hvstar.2.2
    obtain ⟨u, _, hu_uniq⟩ :=
      existsUnique_isPageRankEigen (V := Fin 2) (by norm_num : (0 : ℝ) ≤ 17 / 20)
        (by norm_num : (17 : ℝ) / 20 < 1) hL
    have h1 := hu_uniq vstar ⟨hvstar, hstep⟩
    have h2 := hu_uniq v' ⟨hv'.1,
      (googleMatrix_mulVec_of_sum_one _ L hv'.1.2.1).symm.trans hv'.1.2.2⟩
    exact h2.trans h1.symm
  rcases hv'.2 with ⟨hcomp, hlim, _⟩
  subst hv'_eq
  exact ⟨hvstar, hcomp, hlim⟩

end PageRank

/-! ### 2. Leibniz `π`-Approximation Program (`main.tex:249-251`, `691`) -/

section LeibnizPi

/-- Ground atoms for the Leibniz `π`-approximation program: `L(n)` and `Pi(x)`. -/
inductive PiAtom where
  /-- Counter atom `L() = n`. -/
  | counter (n : ℕ)
  /-- Approximation atom `Pi() = x`. -/
  | piVal (x : ℝ)

/-- Leibniz partial sum `4 * ∑_{k < n} (-1)^k / (2k + 1)` (`main.tex:251`). -/
noncomputable def leibnizApprox (n : ℕ) : ℝ :=
  4 * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)

/-- Counter rewrite rule `w_L` of the Leibniz `π` program (`main.tex:249-250`). -/
noncomputable def piRewriteL (T : Set PiAtom) : Set PiAtom := by
  classical
  exact {a ∈ T | ∀ n, a ≠ .counter n} ∪
    if ∃ n, PiAtom.counter n ∈ T then {a | ∃ n, PiAtom.counter n ∈ T ∧ a = .counter (n + 1)}
    else {.counter 1}

/-- Approximation rewrite rule `w_Pi` of the Leibniz `π` program (`main.tex:251`). -/
noncomputable def piRewritePi (T : Set PiAtom) : Set PiAtom :=
  {a ∈ T | ∀ x, a ≠ .piVal x} ∪
    {a | ∃ n, PiAtom.counter n ∈ T ∧ a = .piVal (leibnizApprox n)}

/-- The Logica Leibniz `π`-approximation nonmonotonic formal system (`main.tex:249-251`). -/
noncomputable def piNMFS : NMFS PiAtom where
  axioms := ∅
  rules := {piRewriteL, piRewritePi}

/-- Projection of a `PiAtom` state onto the `Pi` output predicate (`main.tex:675`). -/
def piOutput (T : Set PiAtom) : Set ℝ :=
  {x | PiAtom.piVal x ∈ T}

/-- **Leibniz `π` Remark (`main.tex:691`)**: on the `Pi`-predicate output projection
(`main.tex:675`), the Leibniz program stabilizes inside every `ε`-neighborhood of `{π}`:
for every `ε > 0`, `{T | (piOutput T).Nonempty ∧ ∀ x ∈ piOutput T, |x - π| < ε}` holds. -/
theorem pi_program_omegaLimit :
    ∀ ε : ℝ, 0 < ε →
      piNMFS.Holds {T | (piOutput T).Nonempty ∧ ∀ x ∈ piOutput T, |x - Real.pi| < ε} := by
  classical
  have hwL : piRewriteL ∈ piNMFS.rules := Or.inl rfl
  have hwPi : piRewritePi ∈ piNMFS.rules := Or.inr rfl
  have hcounter_inv : ∀ T, piNMFS.IsState T →
      (∀ n, PiAtom.counter n ∉ T) ∨
        ∃ n ≥ 1, ∀ m, PiAtom.counter m ∈ T ↔ m = n := by
    intro T hT
    have hreach := piNMFS.isState_iff_reachable.mp hT
    refine piNMFS.reachable_induction
      (motive := fun U _ ↦ (∀ n, PiAtom.counter n ∉ U) ∨
        ∃ n ≥ 1, ∀ m, PiAtom.counter m ∈ U ↔ m = n)
      (Or.inl fun _ h ↦ h) ?_ hreach
    intro b c _ hstep ih
    rcases piNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl
    · rcases ih with hnone | ⟨n, hn, huniq⟩
      · refine Or.inr ⟨1, le_rfl, fun m ↦ ?_⟩
        have hnot : ¬ ∃ k, PiAtom.counter k ∈ b := fun ⟨k, hk⟩ ↦ hnone k hk
        simp [piRewriteL, hnot]
      · refine Or.inr ⟨n + 1, by omega, fun m ↦ ?_⟩
        have hex : ∃ k, PiAtom.counter k ∈ b := ⟨n, (huniq n).mpr rfl⟩
        simp only [piRewriteL, Set.mem_union, Set.mem_ofPred_eq, PiAtom.counter.injEq, ite_true,
          hex]
        constructor
        · rintro (⟨_, hne⟩ | ⟨k, hk, hmk⟩)
          · exact absurd rfl (hne m)
          · rw [(huniq k).mp hk] at hmk
            exact hmk
        · intro hm
          subst hm
          exact Or.inr ⟨n, (huniq n).mpr rfl, rfl⟩
    · rcases ih with hnone | ⟨n, hn, huniq⟩
      · left
        intro m hm
        rcases hm with ⟨hbm, _⟩ | ⟨k, _, hEq⟩
        · exact hnone m hbm
        · cases hEq
      · right
        refine ⟨n, hn, fun m ↦ ?_⟩
        constructor
        · rintro (⟨hbm, _⟩ | ⟨k, _, hEq⟩)
          · exact (huniq m).mp hbm
          · cases hEq
        · intro hm
          exact Or.inl ⟨(huniq m).mpr hm, fun x h ↦ by cases h⟩
  intro ε hε
  have htend : Filter.Tendsto leibnizApprox Filter.atTop (nhds Real.pi) := by
    have h4 : Filter.Tendsto (fun n ↦ 4 * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 * k + 1))
        Filter.atTop (nhds (4 * (Real.pi / 4))) :=
      Real.tendsto_sum_pi_div_four.const_mul 4
    have heq : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
    rwa [heq] at h4
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  let N := max N₀ 1
  have hN_approx : ∀ n ≥ N, |leibnizApprox n - Real.pi| < ε := fun n hn ↦ by
    have hdist := hN₀ n (le_trans (le_max_left N₀ 1) hn)
    rwa [Real.dist_eq] at hdist
  have hincr : ∀ (k : ℕ) (T : Set PiAtom) (n : ℕ),
      (∀ m, PiAtom.counter m ∈ T ↔ m = n) →
      ∃ T', piNMFS.Reachable T T' ∧ ∀ m, PiAtom.counter m ∈ T' ↔ m = n + k := by
    intro k
    induction k with
    | zero =>
      intro T n huniq
      exact ⟨T, piNMFS.reachable_refl T, by simpa using huniq⟩
    | succ k ih =>
      intro T n huniq
      obtain ⟨T₁, hreach, huniq₁⟩ := ih T n huniq
      refine ⟨piRewriteL T₁, piNMFS.reachable_tail hreach
        (piNMFS.step_iff.mpr ⟨piRewriteL, hwL, rfl⟩), fun m ↦ ?_⟩
      have hex : ∃ j, PiAtom.counter j ∈ T₁ := ⟨n + k, (huniq₁ (n + k)).mpr rfl⟩
      simp only [piRewriteL, Set.mem_union, Set.mem_ofPred_eq, PiAtom.counter.injEq, hex, ite_true]
      constructor
      · rintro (⟨_, hne⟩ | ⟨j, hj, hmj⟩)
        · exact absurd rfl (hne m)
        · rw [(huniq₁ j).mp hj] at hmj
          omega
      · intro hm
        exact Or.inr ⟨n + k, (huniq₁ (n + k)).mpr rfl, by omega⟩
  rw [piNMFS.holds_iff]
  intro Tᵢ hTᵢ
  have hreach_ge : ∃ T₁, piNMFS.Reachable Tᵢ T₁ ∧
      ∃ n ≥ N, ∀ m, PiAtom.counter m ∈ T₁ ↔ m = n := by
    rcases hcounter_inv Tᵢ hTᵢ with hnone | ⟨n, _, huniq⟩
    · have h1 : piNMFS.Reachable Tᵢ (piRewriteL Tᵢ) := piNMFS.reachable_rule hwL
      have huniq1 : ∀ m, PiAtom.counter m ∈ piRewriteL Tᵢ ↔ m = 1 := fun m ↦ by
        have hnot : ¬ ∃ k, PiAtom.counter k ∈ Tᵢ := fun ⟨k, hk⟩ ↦ hnone k hk
        simp [piRewriteL, hnot]
      obtain ⟨T₁, h1T₁, huniq₁⟩ := hincr N (piRewriteL Tᵢ) 1 huniq1
      exact ⟨T₁, piNMFS.reachable_trans h1 h1T₁, 1 + N, by omega, huniq₁⟩
    · obtain ⟨T₁, hreach, huniq₁⟩ := hincr N Tᵢ n huniq
      exact ⟨T₁, hreach, n + N, by omega, huniq₁⟩
  obtain ⟨T₁, hTᵢT₁, n, hnN, huniq₁⟩ := hreach_ge
  let Tⱼ := piRewritePi T₁
  have hT₁Tⱼ : piNMFS.Reachable T₁ Tⱼ := piNMFS.reachable_rule hwPi
  have hinv_Tⱼ : (∃ m ≥ N, ∀ k, PiAtom.counter k ∈ Tⱼ ↔ k = m) ∧
      (piOutput Tⱼ).Nonempty ∧ ∀ x ∈ piOutput Tⱼ, |x - Real.pi| < ε := by
    refine ⟨⟨n, hnN, fun k ↦ ?_⟩, ⟨leibnizApprox n, Or.inr ⟨n, (huniq₁ n).mpr rfl, rfl⟩⟩, ?_⟩
    · constructor
      · rintro (⟨hk, _⟩ | ⟨_, _, hEq⟩)
        · exact (huniq₁ k).mp hk
        · cases hEq
      · intro hk
        exact Or.inl ⟨(huniq₁ k).mpr hk, fun _ h ↦ by cases h⟩
    · rintro x (⟨_, hne⟩ | ⟨k, hk, hEq⟩)
      · exact absurd rfl (hne x)
      · cases hEq
        have hkn : k = n := (huniq₁ k).mp hk
        exact hN_approx k (hkn ▸ hnN)
  refine ⟨Tⱼ, piNMFS.reachable_trans hTᵢT₁ hT₁Tⱼ, fun Tₖ hjk ↦ ?_⟩
  have hstay : (∃ m ≥ N, ∀ k, PiAtom.counter k ∈ Tₖ ↔ k = m) ∧
      (piOutput Tₖ).Nonempty ∧ ∀ x ∈ piOutput Tₖ, |x - Real.pi| < ε := by
    refine piNMFS.reachable_induction
      (motive := fun U _ ↦ (∃ m ≥ N, ∀ k, PiAtom.counter k ∈ U ↔ k = m) ∧
        (piOutput U).Nonempty ∧ ∀ x ∈ piOutput U, |x - Real.pi| < ε)
      hinv_Tⱼ ?_ hjk
    intro b c _ hstep ih
    rcases ih with ⟨⟨m, hmN, huniq⟩, hne, hclose⟩
    rcases piNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl
    · refine ⟨⟨m + 1, by omega, fun k ↦ ?_⟩, ?_, ?_⟩
      · have hex : ∃ j, PiAtom.counter j ∈ b := ⟨m, (huniq m).mpr rfl⟩
        simp only [piRewriteL, Set.mem_union, Set.mem_ofPred_eq, PiAtom.counter.injEq,
          hex, ite_true]
        constructor
        · rintro (⟨_, hne'⟩ | ⟨j, hj, hkj⟩)
          · exact absurd rfl (hne' k)
          · rw [(huniq j).mp hj] at hkj; exact hkj
        · intro hk; subst hk; exact Or.inr ⟨m, (huniq m).mpr rfl, rfl⟩
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, Or.inl ⟨hx, fun _ h ↦ by cases h⟩⟩
      · rintro x (⟨hx, _⟩ | hbad)
        · exact hclose x hx
        · have hex : ∃ j, PiAtom.counter j ∈ b := ⟨m, (huniq m).mpr rfl⟩
          simp only [hex, ite_true, Set.mem_ofPred_eq] at hbad
          rcases hbad with ⟨_, _, hEq⟩
          cases hEq
    · refine ⟨⟨m, hmN, fun k ↦ ?_⟩,
        ⟨leibnizApprox m, Or.inr ⟨m, (huniq m).mpr rfl, rfl⟩⟩, ?_⟩
      · constructor
        · rintro (⟨hk, _⟩ | ⟨_, _, hEq⟩)
          · exact (huniq k).mp hk
          · cases hEq
        · intro hk
          exact Or.inl ⟨(huniq k).mpr hk, fun _ h ↦ by cases h⟩
      · rintro x (⟨_, hne'⟩ | ⟨k, hk, hEq⟩)
        · exact absurd rfl (hne' x)
        · cases hEq
          have hkm : k = m := (huniq k).mp hk
          exact hN_approx k (hkm ▸ hmN)
  exact hstay.2

end LeibnizPi

end Papers.arxiv_2606_02926
