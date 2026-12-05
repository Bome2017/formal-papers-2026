module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2608_18067.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Hyperbolic Edge Gadget, Motzkin–Straus Collapse, and Normalization

Formalizes the analytical core of Section 5 (`sec:hardness`) of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- The rank-one hyperbolic edge gadget construction (`eq:parameters`, `eq:gadget`, `eq:Aconstruct`,
  `main.tex:354-397`).
- **Lemma `lem:hyperbolic`** (`main.tex:406-437`): exact `sinh`/`cosh` ratio representation of
  `g(z) = vᵀ softmax_1(Bᵀ z)`.
- **Lemma `lem:approx`** (`main.tex:439-490`): uniform multiplicative and additive `3 K ρ²`
  approximation of `K q_G(z)` on `𝒟_1`.
- **Lemma `lem:endpoint`** (`main.tex:494-519`): endpoint log-partition bound
  `-2 ρ² ≤ Φ_1(0) - Φ_1(Bᵀ z) ≤ 0`.
- **Lemma `lem:dynamic-q`** (`main.tex:528-556`): collapse of the dynamic quadratic integral
  `sup_{x : [0,1] → Δ_n} ∫_0^1 q_G(z_x(t)) dt = q_G^* / 3 = (1 - 1 / ω(G)) / 3`, reusing
  `SimpleGraph.isGreatest_quadraticForm_adjMatrix` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus`.
- **Proposition `prop:value-approx`** (`main.tex:560-585`): quantitative value sandwich
  `|R*_cont(0, 1, A, B) - (K / 3)(1 - 1 / ω(G))| ≤ (3 K + 2) ρ²` for both general and
  constant-strategy optima.
- Quantitative threshold separation for `CLIQUE` (`main.tex:587-612`) and normalization to
  bounded payoffs `Ā, B̄ ∈ [0, 1]^{n × m}` with horizon `C = 2 Λ + 2` (`subsec:normalization`,
  `main.tex:613-658`).
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory

namespace Papers.arxiv_2608_18067

section GadgetConstruction

/-- Gadget parameter `ρ = 1 / (100 n)` (`eq:parameters`, `main.tex:360`). -/
noncomputable def gadgetRho (n : ℕ) : ℝ := 1 / (100 * (n : ℝ))

/-- Gadget parameter `K = n²` (`eq:parameters`, `main.tex:362`). -/
noncomputable def gadgetK (n : ℕ) : ℝ := (n : ℝ) ^ 2

/-- Gadget parameter `Λ = 2 M K / ρ² = 20000 M n⁴` (`eq:parameters`, `main.tex:364`). -/
noncomputable def gadgetLambda (n M : ℕ) : ℝ :=
  2 * (M : ℝ) * gadgetK n / (gadgetRho n) ^ 2

/-- Equation lemma for `gadgetRho`. -/
theorem gadgetRho_eq (n : ℕ) : gadgetRho n = 1 / (100 * (n : ℝ)) := by
  rw [gadgetRho]

/-- Equation lemma for `gadgetK`. -/
theorem gadgetK_eq (n : ℕ) : gadgetK n = (n : ℝ) ^ 2 := by
  rw [gadgetK]

/-- Equation lemma for `gadgetLambda`. -/
theorem gadgetLambda_eq (n M : ℕ) :
    gadgetLambda n M = 2 * (M : ℝ) * gadgetK n / (gadgetRho n) ^ 2 := by
  rw [gadgetLambda]

/-- Closed polynomial formula `Λ = 20000 M n⁴` (`eq:parameters`, `main.tex:364`). -/
theorem gadgetLambda_eq_poly {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    gadgetLambda n M = 20000 * (M : ℝ) * (n : ℝ) ^ 4 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [gadgetLambda_eq, gadgetK_eq, gadgetRho_eq]
  field_simp [hnR]
  ring

/-- `0 < gadgetRho n` and `gadgetRho n ≤ 1 / 100` for `n ≥ 1`. -/
theorem gadgetRho_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < gadgetRho n ∧ gadgetRho n ≤ 1 / 100 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  rw [gadgetRho_eq]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Canonical set of ordered edges `(p, q)` with `p < q` and `G.Adj p q`. -/
def orderedEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e ↦ e.1 < e.2 ∧ G.Adj e.1 e.2

/-- Membership characterization for `orderedEdgeFinset`. -/
theorem mem_orderedEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {e : Fin n × Fin n} :
    e ∈ orderedEdgeFinset G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  simp [orderedEdgeFinset]

/-- The cardinality of `orderedEdgeFinset G` equals `G.edgeFinset.card`. -/
theorem card_orderedEdgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (orderedEdgeFinset G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_
  · intro e he
    rw [mem_orderedEdgeFinset] at he
    exact SimpleGraph.mem_edgeFinset.2 he.2
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_orderedEdgeFinset] at he₁ he₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (he₁.1.trans (h2 ▸ h1 ▸ he₂.1)) (lt_irrefl _)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := G.ne_of_adj he
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact ⟨(p, q), (mem_orderedEdgeFinset G).2 ⟨hlt, he⟩, rfl⟩
      · exact ⟨(q, p), (mem_orderedEdgeFinset G).2 ⟨hgt, he.symm⟩, Sym2.eq_swap⟩

/-- Index type of the `4 M` learner actions in the hyperbolic edge gadget: each ordered edge
carries `4` columns (`eq:gadget`, `main.tex:367-379`). -/
abbrev GadgetAction {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Type :=
  { e : Fin n × Fin n // e ∈ orderedEdgeFinset G } × Fin 4

/-- Cardinality of `GadgetAction G` is `4 * M`. -/
theorem card_gadgetAction {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fintype.card (GadgetAction G) = 4 * (orderedEdgeFinset G).card := by
  simp [GadgetAction, Fintype.card_prod, Fintype.card_coe, mul_comm]

/-- Single-column entry of `B` for edge `(p, q)` and column index `c : Fin 4` (`eq:gadget`):
- `c = 0`: `ρ (e_p + e_q)`
- `c = 1`: `-ρ (e_p + e_q)`
- `c = 2`: `ρ (e_p - e_q)`
- `c = 3`: `-ρ (e_p - e_q)`. -/
noncomputable def gadgetColEntry {n : ℕ} (ρ : ℝ) (p q i : Fin n) (c : Fin 4) : ℝ :=
  let ep : ℝ := if i = p then 1 else 0
  let eq : ℝ := if i = q then 1 else 0
  match c.1 with
  | 0 => ρ * (ep + eq)
  | 1 => -(ρ * (ep + eq))
  | 2 => ρ * (ep - eq)
  | _ => -(ρ * (ep - eq))

/-- Column `0` entry of the hyperbolic edge gadget: `ρ (e_p + e_q)`. -/
theorem gadgetColEntry_zero {n : ℕ} (ρ : ℝ) (p q i : Fin n) :
    gadgetColEntry ρ p q i 0 = ρ * ((if i = p then (1 : ℝ) else 0) + if i = q then 1 else 0) := by
  rw [gadgetColEntry]; rfl

/-- Column `1` entry of the hyperbolic edge gadget: `-ρ (e_p + e_q)`. -/
theorem gadgetColEntry_one {n : ℕ} (ρ : ℝ) (p q i : Fin n) :
    gadgetColEntry ρ p q i 1 =
      -(ρ * ((if i = p then (1 : ℝ) else 0) + if i = q then 1 else 0)) := by
  rw [gadgetColEntry]; rfl

/-- Column `2` entry of the hyperbolic edge gadget: `ρ (e_p - e_q)`. -/
theorem gadgetColEntry_two {n : ℕ} (ρ : ℝ) (p q i : Fin n) :
    gadgetColEntry ρ p q i 2 = ρ * ((if i = p then (1 : ℝ) else 0) - if i = q then 1 else 0) := by
  rw [gadgetColEntry]; rfl

/-- Column `3` entry of the hyperbolic edge gadget: `-ρ (e_p - e_q)`. -/
theorem gadgetColEntry_three {n : ℕ} (ρ : ℝ) (p q i : Fin n) :
    gadgetColEntry ρ p q i 3 =
      -(ρ * ((if i = p then (1 : ℝ) else 0) - if i = q then 1 else 0)) := by
  rw [gadgetColEntry]; rfl

/-- Learner payoff matrix `B` of the hyperbolic edge gadget (`eq:gadget`, `main.tex:367-378`). -/
noncomputable def gadgetB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (GadgetAction G) ℝ :=
  Matrix.of fun i j ↦ gadgetColEntry (gadgetRho n) j.1.1.1 j.1.1.2 i j.2

/-- Rank-one factor `v` of the hyperbolic edge gadget (`+Λ, +Λ, -Λ, -Λ` per edge, `eq:gadget`). -/
noncomputable def gadgetV {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    GadgetAction G → ℝ :=
  fun j ↦
    let Λ := gadgetLambda n (orderedEdgeFinset G).card
    if j.2.1 < 2 then Λ else -Λ

/-- Optimizer payoff matrix `A = 1 vᵀ - B` of the hyperbolic edge gadget (`eq:Aconstruct`,
`main.tex:381`). -/
noncomputable def gadgetA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (GadgetAction G) ℝ :=
  Matrix.vecMulVec (fun _ ↦ 1) (gadgetV G) - gadgetB G

/-- Graph quadratic form `q_G(z) = zᵀ W_G z` (`eq:qG`, `main.tex:402`). -/
def graphQuadForm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : Fin n → ℝ) : ℝ :=
  z ⬝ᵥ G.adjMatrix ℝ *ᵥ z

/-- Evaluation of `gadgetB`. -/
theorem gadgetB_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    gadgetB G i j = gadgetColEntry (gadgetRho n) j.1.1.1 j.1.1.2 i j.2 := by
  rw [gadgetB, Matrix.of_apply]

/-- Evaluation of `gadgetV`. -/
theorem gadgetV_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (j : GadgetAction G) :
    gadgetV G j = if j.2.1 < 2 then gadgetLambda n (orderedEdgeFinset G).card
      else -gadgetLambda n (orderedEdgeFinset G).card := by
  rw [gadgetV]

/-- Evaluation of `gadgetA`. -/
theorem gadgetA_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    gadgetA G i j = gadgetV G j - gadgetB G i j := by
  rw [gadgetA, Matrix.sub_apply, Matrix.vecMulVec_apply, one_mul]

/-- The gadget satisfies `A + B = 1 vᵀ` (`main.tex:384`). -/
theorem gadget_factorization {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsRankOneFactorization (gadgetA G) (gadgetB G) (fun _ ↦ 1) (gadgetV G) := by
  rw [isRankOneFactorization_iff, gadgetA, sub_add_cancel]

/-- The constructed gadget game has rank exactly `1` whenever `n ≥ 1` and `M ≥ 1`
(`main.tex:384`). -/
theorem gadget_rank_eq_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : 1 ≤ (orderedEdgeFinset G).card) :
    gameRank (gadgetA G) (gadgetB G) = 1 := by
  refine gameRank_eq_one_of_factorization (gadget_factorization G) ?_ ?_
  · intro h
    have := congrFun h ⟨0, by omega⟩
    norm_num at this
  · intro h
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (orderedEdgeFinset G).card)
    have hj := congrFun h (⟨e, he⟩, (0 : Fin 4))
    rw [gadgetV_apply, gadgetLambda_eq_poly hn] at hj
    simp only [Fin.val_zero, Nat.zero_lt_two, ↓reduceIte, Pi.zero_apply] at hj
    have hpos : (0 : ℝ) < 20000 * ((orderedEdgeFinset G).card : ℝ) * (n : ℝ) ^ 4 := by
      have hMR : (0 : ℝ) < (orderedEdgeFinset G).card := Nat.cast_pos.2 (by omega)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      positivity
    linarith

/-- Exact edge-sum formula `q_G(z) = 2 ∑_{p < q, p ~ q} z_p z_q` (`eq:qG`, `main.tex:402`). -/
theorem graphQuadForm_eq_two_mul_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → ℝ) :
    graphQuadForm G z = 2 * ∑ e ∈ orderedEdgeFinset G, z e.1 * z e.2 := by
  rw [graphQuadForm]
  have h1 : z ⬝ᵥ G.adjMatrix ℝ *ᵥ z =
      ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q then z p * z q else 0 := by
    simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  rw [h1]
  have hsplit : (∑ p : Fin n, ∑ q : Fin n, if G.Adj p q then z p * z q else 0) =
      (∑ p : Fin n, ∑ q : Fin n, if p < q ∧ G.Adj p q then z p * z q else 0) +
      (∑ p : Fin n, ∑ q : Fin n, if q < p ∧ G.Adj p q then z p * z q else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hadj : G.Adj p q
    · have hne : p ≠ q := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hadj, hlt, not_lt.2 hlt.le]
      · simp [hadj, hgt, not_lt.2 hgt.le]
    · simp [hadj]
  have hsymm : (∑ p : Fin n, ∑ q : Fin n, if q < p ∧ G.Adj p q then z p * z q else 0) =
      ∑ p : Fin n, ∑ q : Fin n, if p < q ∧ G.Adj p q then z p * z q else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [G.adj_comm, mul_comm (z q) (z p)]
  rw [hsplit, hsymm, ← two_mul, ← Finset.sum_product']
  congr 1
  rw [orderedEdgeFinset, Finset.sum_filter]
  rfl

/-- `q_G(z) = zᵀ W_G z` is homogeneous of degree `2`. -/
theorem graphQuadForm_smul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℝ) (z : Fin n → ℝ) :
    graphQuadForm G (t • z) = t ^ 2 * graphQuadForm G z := by
  simp only [graphQuadForm_eq_two_mul_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Nonnegativity and upper bound `0 ≤ q_G(z) ≤ (∑ z_i)² ≤ 1` on `domD 1` (`main.tex:485`). -/
theorem graphQuadForm_bounds_domD {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {z : Fin n → ℝ} (hz : z ∈ domD 1) :
    0 ≤ graphQuadForm G z ∧ graphQuadForm G z ≤ 1 := by
  rw [mem_domD_iff] at hz
  refine ⟨?_, ?_⟩
  · rw [graphQuadForm_eq_two_mul_sum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hz.1 e.1) (hz.1 e.2))
  · have hle : graphQuadForm G z ≤ (∑ p : Fin n, z p) ^ 2 := by
      rw [graphQuadForm]
      have h1 : z ⬝ᵥ G.adjMatrix ℝ *ᵥ z =
          ∑ p : Fin n, ∑ q : Fin n, if G.Adj p q then z p * z q else 0 := by
        simp only [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> ring
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      split_ifs
      · exact le_refl _
      · exact mul_nonneg (hz.1 p) (hz.1 q)
    have hsum_nn : 0 ≤ ∑ p : Fin n, z p := Finset.sum_nonneg fun p _ ↦ hz.1 p
    calc graphQuadForm G z ≤ (∑ p : Fin n, z p) ^ 2 := hle
      _ ≤ 1 ^ 2 := by nlinarith [hz.2]
      _ = 1 := one_pow 2

/-- Every entry of `gadgetB G` lies in `[-ρ, ρ]`. -/
theorem gadgetB_abs_le {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    |gadgetB G i j| ≤ gadgetRho n := by
  have hρ : 0 < gadgetRho n := (gadgetRho_bounds hn).1
  have hne : j.1.1.1 ≠ j.1.1.2 := ne_of_lt ((mem_orderedEdgeFinset G).1 j.1.2).1
  rw [gadgetB_apply, gadgetColEntry]
  have hcases : ∀ c : Fin 4,
      |(match c.1 with
        | 0 => gadgetRho n * ((if i = j.1.1.1 then 1 else 0) + if i = j.1.1.2 then 1 else 0)
        | 1 => -(gadgetRho n * ((if i = j.1.1.1 then 1 else 0) + if i = j.1.1.2 then 1 else 0))
        | 2 => gadgetRho n * ((if i = j.1.1.1 then 1 else 0) - if i = j.1.1.2 then 1 else 0)
        | _ => -(gadgetRho n * ((if i = j.1.1.1 then 1 else 0) - if i = j.1.1.2 then 1 else 0)))|
      ≤ gadgetRho n := by
    intro c
    fin_cases c <;> by_cases h1 : i = j.1.1.1 <;> by_cases h2 : i = j.1.1.2
    all_goals
      first
      | exact absurd (h1.symm.trans h2) hne
      | simp [h1, h2, hne, hne.symm, abs_of_pos hρ, hρ.le]
  exact hcases j.2

end GadgetConstruction

section HyperbolicLemmas

/-- Exact logit computation `((gadgetB G)ᵀ *ᵥ z) (e, c)` (`main.tex:421-424`). -/
private theorem gadgetB_transpose_mulVec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → ℝ) (e : { e : Fin n × Fin n // e ∈ orderedEdgeFinset G }) (c : Fin 4) :
    ((gadgetB G)ᵀ *ᵥ z) (e, c) =
      match c.1 with
      | 0 => gadgetRho n * (z e.1.1 + z e.1.2)
      | 1 => -(gadgetRho n * (z e.1.1 + z e.1.2))
      | 2 => gadgetRho n * (z e.1.1 - z e.1.2)
      | _ => -(gadgetRho n * (z e.1.1 - z e.1.2)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, gadgetB_apply, gadgetColEntry]
  fin_cases c
  · simp [mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite]
  · simp [mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, Finset.sum_neg_distrib]
  · simp [mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite]
  · simp [mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite]

/-- Per-edge numerator identity:
`∑ c : Fin 4, v(e,c) * exp(logit(e,c)) = 4 Λ sinh(ρ z_p) sinh(ρ z_q)` (`main.tex:426-430`). -/
private theorem edge_gadget_num_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → ℝ) (e : { e : Fin n × Fin n // e ∈ orderedEdgeFinset G }) :
    ∑ c : Fin 4, gadgetV G (e, c) * Real.exp (((gadgetB G)ᵀ *ᵥ z) (e, c)) =
      4 * gadgetLambda n (orderedEdgeFinset G).card *
        (Real.sinh (gadgetRho n * z e.1.1) * Real.sinh (gadgetRho n * z e.1.2)) := by
  rw [Fin.sum_univ_four]
  simp only [gadgetV_apply, gadgetB_transpose_mulVec, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, Nat.zero_lt_two, Nat.one_lt_two, lt_irrefl,
    show ¬ (3 : ℕ) < 2 by decide, ↓reduceIte]
  set a : ℝ := gadgetRho n * z e.1.1
  set b : ℝ := gadgetRho n * z e.1.2
  have hab1 : gadgetRho n * (z e.1.1 + z e.1.2) = a + b := by ring
  have hab2 : gadgetRho n * (z e.1.1 - z e.1.2) = a - b := by ring
  rw [hab1, hab2, Real.sinh_eq, Real.sinh_eq, Real.exp_add, Real.exp_sub,
    show -(a + b) = -a + -b by ring, show -(a - b) = -a + b by ring,
    Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  have ha : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have hb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
  field_simp [ha, hb]
  ring

/-- Per-edge denominator identity:
`∑ c : Fin 4, exp(logit(e,c)) = 4 cosh(ρ z_p) cosh(ρ z_q)` (`main.tex:432-435`). -/
private theorem edge_gadget_den_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → ℝ) (e : { e : Fin n × Fin n // e ∈ orderedEdgeFinset G }) :
    ∑ c : Fin 4, Real.exp (((gadgetB G)ᵀ *ᵥ z) (e, c)) =
      4 * (Real.cosh (gadgetRho n * z e.1.1) * Real.cosh (gadgetRho n * z e.1.2)) := by
  rw [Fin.sum_univ_four]
  simp only [gadgetB_transpose_mulVec, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl]
  set a : ℝ := gadgetRho n * z e.1.1
  set b : ℝ := gadgetRho n * z e.1.2
  have hab1 : gadgetRho n * (z e.1.1 + z e.1.2) = a + b := by ring
  have hab2 : gadgetRho n * (z e.1.1 - z e.1.2) = a - b := by ring
  rw [hab1, hab2, Real.cosh_eq, Real.cosh_eq, Real.exp_add, Real.exp_sub,
    show -(a + b) = -a + -b by ring, show -(a - b) = -a + b by ring,
    Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  have ha : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
  have hb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
  field_simp [ha, hb]
  ring

/-- Total partition sum over all `4 M` columns (`main.tex:506-514`). -/
theorem gadget_partition_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → ℝ) :
    ∑ j : GadgetAction G, Real.exp (1 * ((0 : GadgetAction G → ℝ) + (gadgetB G)ᵀ *ᵥ z) j) =
      4 * ∑ e ∈ orderedEdgeFinset G,
        Real.cosh (gadgetRho n * z e.1) * Real.cosh (gadgetRho n * z e.2) := by
  simp only [one_mul, zero_add]
  rw [Fintype.sum_prod_type]
  simp_rw [edge_gadget_den_sum, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (orderedEdgeFinset G)
    (fun e ↦ Real.cosh (gadgetRho n * z e.1) * Real.cosh (gadgetRho n * z e.2))

/-- **Lemma `lem:hyperbolic` (Hyperbolic edge gadget: exact representation)** (`main.tex:406-437`):
for every `z : Fin n → ℝ` (in particular every `z ∈ domD 1`),
`g(z) = Λ * (∑_{e ∈ E} sinh(ρ z_p) sinh(ρ z_q)) / (∑_{e ∈ E} cosh(ρ z_p) cosh(ρ z_q))`. -/
theorem hyperbolic_gadget_representation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (z : Fin n → ℝ) :
    rankOneField 1 (gadgetB G) 0 (gadgetV G) z =
      gadgetLambda n (orderedEdgeFinset G).card *
        (∑ e ∈ orderedEdgeFinset G,
          Real.sinh (gadgetRho n * z e.1) * Real.sinh (gadgetRho n * z e.2)) /
        (∑ e ∈ orderedEdgeFinset G,
          Real.cosh (gadgetRho n * z e.1) * Real.cosh (gadgetRho n * z e.2)) := by
  rw [rankOneField_eq, stateStrategy_eq, dotProduct]
  simp_rw [softmax_eq, ← mul_div_assoc, ← Finset.sum_div]
  have hnum : (∑ j : GadgetAction G,
      gadgetV G j * Real.exp (1 * ((0 : GadgetAction G → ℝ) + (gadgetB G)ᵀ *ᵥ z) j)) =
      4 * gadgetLambda n (orderedEdgeFinset G).card *
        ∑ e ∈ orderedEdgeFinset G,
          Real.sinh (gadgetRho n * z e.1) * Real.sinh (gadgetRho n * z e.2) := by
    simp only [one_mul, zero_add]
    rw [Fintype.sum_prod_type]
    simp_rw [edge_gadget_num_sum, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_coe_sort (orderedEdgeFinset G)
      (fun e ↦ Real.sinh (gadgetRho n * z e.1) * Real.sinh (gadgetRho n * z e.2))
  rw [hnum, gadget_partition_sum]
  set N := ∑ e ∈ orderedEdgeFinset G,
    Real.sinh (gadgetRho n * z e.1) * Real.sinh (gadgetRho n * z e.2)
  set D := ∑ e ∈ orderedEdgeFinset G,
    Real.cosh (gadgetRho n * z e.1) * Real.cosh (gadgetRho n * z e.2)
  set Λ := gadgetLambda n (orderedEdgeFinset G).card
  calc (4 * Λ * N) / (4 * D)
      = (4 * (Λ * N)) / (4 * D) := by ring
    _ = (Λ * N) / D := mul_div_mul_left _ _ (by norm_num)

/-- Elementary hyperbolic bounds for `0 ≤ r ≤ 1` (`eq:elementary-hyperbolic`,
`main.tex:457-477`): `r ≤ sinh r ≤ r (1 + r²)` and `1 ≤ cosh r ≤ 1 + r²`. -/
theorem elementary_hyperbolic_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r ≤ Real.sinh r ∧ Real.sinh r ≤ r * (1 + r ^ 2)) ∧
      (1 ≤ Real.cosh r ∧ Real.cosh r ≤ 1 + r ^ 2) := by
  -- Helper: for `0 ≤ u ≤ 1`, `exp (u / 2) ≤ 1 + u`.
  have hexp_half : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp (u / 2) ≤ 1 + u := by
    intro u hu0 hu1
    have hconv : Real.exp ((1 - u) * 0 + u * (1 / 2)) ≤
        (1 - u) * Real.exp 0 + u * Real.exp (1 / 2) :=
      convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (1 / 2)) (by linarith) hu0 (by ring)
    have h12 : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    have heq : (1 - u) * 0 + u * (1 / 2) = u / 2 := by ring
    rw [heq, Real.exp_zero] at hconv
    nlinarith
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 ≤ 1 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨Real.one_le_cosh r, ?_⟩⟩
  · -- `r ≤ sinh r`
    by_contra hlt
    push Not at hlt
    have := (Real.sinh_le_self_iff (x := r)).1 hlt.le
    have hr0' : r = 0 := le_antisymm this hr0
    subst hr0'
    simp at hlt
  · -- `sinh r ≤ r * (1 + r ^ 2)` via `TauCeti`'s `Real.sinh_le_mul_exp_sq_div_six`
    have h1 := Real.sinh_le_mul_exp_sq_div_six hr0
    have h2 : Real.exp (r ^ 2 / 6) ≤ Real.exp (r ^ 2 / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (r ^ 2 / 2) ≤ 1 + r ^ 2 := hexp_half (r ^ 2) hr2_0 hr2_1
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hr0)
  · -- `cosh r ≤ 1 + r ^ 2` via `Real.cosh_le_exp_half_sq`
    exact (Real.cosh_le_exp_half_sq r).trans (hexp_half (r ^ 2) hr2_0 hr2_1)

/-- **Lemma `lem:approx` (Uniform quadratic approximation)** (`main.tex:439-490`):
for every `z ∈ domD 1` with `n ≥ 1` and `M ≥ 1`:
1. `K q_G(z) / (1 + ρ²)² ≤ g(z) ≤ K q_G(z) (1 + ρ²)²`, and
2. `|g(z) - K q_G(z)| ≤ 3 K ρ²`. -/
theorem uniform_quadratic_approx {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : 1 ≤ (orderedEdgeFinset G).card) {z : Fin n → ℝ} (hz : z ∈ domD 1) :
    let ρ := gadgetRho n
    let K := gadgetK n
    (K * graphQuadForm G z / (1 + ρ ^ 2) ^ 2 ≤ rankOneField 1 (gadgetB G) 0 (gadgetV G) z ∧
      rankOneField 1 (gadgetB G) 0 (gadgetV G) z ≤ K * graphQuadForm G z * (1 + ρ ^ 2) ^ 2) ∧
      |rankOneField 1 (gadgetB G) 0 (gadgetV G) z - K * graphQuadForm G z| ≤ 3 * K * ρ ^ 2 := by
  intro ρ K
  have hqb := graphQuadForm_bounds_domD G hz
  rw [mem_domD_iff] at hz
  have hρ_pos : 0 < ρ := (gadgetRho_bounds hn).1
  have hρ_le1 : ρ ≤ 1 := (gadgetRho_bounds hn).2.trans (by norm_num)
  have hKpos : 0 < K := by
    simp only [K, gadgetK_eq]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    positivity
  have hMpos : (0 : ℝ) < (orderedEdgeFinset G).card := Nat.cast_pos.2 (by omega)
  have h1ρ : 0 < 1 + ρ ^ 2 := by positivity
  have h1ρ_ge1 : 1 ≤ 1 + ρ ^ 2 := by nlinarith
  have hz_le1 : ∀ i : Fin n, z i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)).trans hz.2
  -- Per-vertex hyperbolic bounds for `r = ρ * z_i ∈ [0, ρ] ⊆ [0, 1]`.
  have hvert : ∀ i : Fin n,
      (ρ * z i ≤ Real.sinh (ρ * z i) ∧ Real.sinh (ρ * z i) ≤ ρ * z i * (1 + ρ ^ 2)) ∧
      (1 ≤ Real.cosh (ρ * z i) ∧ Real.cosh (ρ * z i) ≤ 1 + ρ ^ 2) := by
    intro i
    have hr0 : 0 ≤ ρ * z i := mul_nonneg hρ_pos.le (hz.1 i)
    have hr_le : ρ * z i ≤ ρ := mul_le_of_le_one_right hρ_pos.le (hz_le1 i)
    have hb := elementary_hyperbolic_bounds hr0 (hr_le.trans hρ_le1)
    have hsq : (ρ * z i) ^ 2 ≤ ρ ^ 2 := by nlinarith
    exact ⟨⟨hb.1.1, hb.1.2.trans (mul_le_mul_of_nonneg_left (by linarith) hr0)⟩,
      ⟨hb.2.1, hb.2.2.trans (by linarith)⟩⟩
  set S_edge : ℝ := ∑ e ∈ orderedEdgeFinset G, z e.1 * z e.2
  set Num : ℝ := ∑ e ∈ orderedEdgeFinset G, Real.sinh (ρ * z e.1) * Real.sinh (ρ * z e.2)
  set Den : ℝ := ∑ e ∈ orderedEdgeFinset G, Real.cosh (ρ * z e.1) * Real.cosh (ρ * z e.2)
  have hS_nn : 0 ≤ S_edge :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (hz.1 e.1) (hz.1 e.2)
  have hNum_lo : ρ ^ 2 * S_edge ≤ Num := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h1 := (hvert e.1).1.1
    have h2 := (hvert e.2).1.1
    have hp := mul_le_mul h1 h2 (mul_nonneg hρ_pos.le (hz.1 e.2))
      ((mul_nonneg hρ_pos.le (hz.1 e.1)).trans h1)
    linarith [show ρ ^ 2 * (z e.1 * z e.2) = (ρ * z e.1) * (ρ * z e.2) by ring]
  have hNum_hi : Num ≤ ρ ^ 2 * (1 + ρ ^ 2) ^ 2 * S_edge := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h1 := (hvert e.1).1.2
    have h2 := (hvert e.2).1.2
    have hnn1 : 0 ≤ Real.sinh (ρ * z e.1) := (mul_nonneg hρ_pos.le (hz.1 e.1)).trans (hvert e.1).1.1
    have hnn2 : 0 ≤ Real.sinh (ρ * z e.2) := (mul_nonneg hρ_pos.le (hz.1 e.2)).trans (hvert e.2).1.1
    have hp := mul_le_mul h1 h2 hnn2 (mul_nonneg (mul_nonneg hρ_pos.le (hz.1 e.1)) h1ρ.le)
    linarith [show ρ ^ 2 * (1 + ρ ^ 2) ^ 2 * (z e.1 * z e.2) =
      (ρ * z e.1 * (1 + ρ ^ 2)) * (ρ * z e.2 * (1 + ρ ^ 2)) by ring]
  have hDen_lo : ((orderedEdgeFinset G).card : ℝ) ≤ Den := by
    calc ((orderedEdgeFinset G).card : ℝ)
        = ∑ _e ∈ orderedEdgeFinset G, (1 : ℝ) := by simp
      _ ≤ Den := Finset.sum_le_sum fun e _ ↦ by
          nlinarith [(hvert e.1).2.1, (hvert e.2).2.1]
  have hDen_hi : Den ≤ ((orderedEdgeFinset G).card : ℝ) * (1 + ρ ^ 2) ^ 2 := by
    calc Den ≤ ∑ _e ∈ orderedEdgeFinset G, (1 + ρ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun e _ ↦ by
            have h1 := (hvert e.1).2.2
            have h2 := (hvert e.2).2.2
            have hp := mul_le_mul h1 h2 (by linarith [(hvert e.2).2.1]) h1ρ.le
            linarith [show (1 + ρ ^ 2) ^ 2 = (1 + ρ ^ 2) * (1 + ρ ^ 2) by ring]
      _ = ((orderedEdgeFinset G).card : ℝ) * (1 + ρ ^ 2) ^ 2 := by simp
  have hDen_pos : 0 < Den := hMpos.trans_le hDen_lo
  have hΛ : gadgetLambda n (orderedEdgeFinset G).card =
      2 * ((orderedEdgeFinset G).card : ℝ) * K / ρ ^ 2 := gadgetLambda_eq n _
  have hΛ_pos : 0 < gadgetLambda n (orderedEdgeFinset G).card := by
    rw [hΛ]
    positivity
  have hrep : rankOneField 1 (gadgetB G) 0 (gadgetV G) z =
      gadgetLambda n (orderedEdgeFinset G).card * Num / Den :=
    hyperbolic_gadget_representation G z
  have hq : graphQuadForm G z = 2 * S_edge := graphQuadForm_eq_two_mul_sum G z
  have hmul_lo : K * graphQuadForm G z / (1 + ρ ^ 2) ^ 2 ≤
      rankOneField 1 (gadgetB G) 0 (gadgetV G) z := by
    rw [hrep, hq, hΛ]
    rw [div_le_div_iff₀ (by positivity) hDen_pos]
    have h1 : 2 * ((orderedEdgeFinset G).card : ℝ) * K / ρ ^ 2 * (ρ ^ 2 * S_edge) *
        (1 + ρ ^ 2) ^ 2 =
        K * (2 * S_edge) * (((orderedEdgeFinset G).card : ℝ) * (1 + ρ ^ 2) ^ 2) := by
      field_simp [hρ_pos.ne']
    have h2 : K * (2 * S_edge) * Den ≤
        K * (2 * S_edge) * (((orderedEdgeFinset G).card : ℝ) * (1 + ρ ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hDen_hi (by positivity)
    have h3 : 2 * ((orderedEdgeFinset G).card : ℝ) * K / ρ ^ 2 * (ρ ^ 2 * S_edge) *
        (1 + ρ ^ 2) ^ 2 ≤
        2 * ((orderedEdgeFinset G).card : ℝ) * K / ρ ^ 2 * Num * (1 + ρ ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNum_lo (by rw [← hΛ]; exact hΛ_pos.le))
        (by positivity)
    linarith
  have hmul_hi : rankOneField 1 (gadgetB G) 0 (gadgetV G) z ≤
      K * graphQuadForm G z * (1 + ρ ^ 2) ^ 2 := by
    rw [hrep, hq, hΛ, div_le_iff₀ hDen_pos]
    have h1 : 2 * ((orderedEdgeFinset G).card : ℝ) * K / ρ ^ 2 *
        (ρ ^ 2 * (1 + ρ ^ 2) ^ 2 * S_edge) =
        K * (2 * S_edge) * (1 + ρ ^ 2) ^ 2 * ((orderedEdgeFinset G).card : ℝ) := by
      field_simp [hρ_pos.ne']
    have h2 : 2 * ((orderedEdgeFinset G).card : ℝ) * K / ρ ^ 2 * Num ≤
        2 * ((orderedEdgeFinset G).card : ℝ) * K / ρ ^ 2 *
          (ρ ^ 2 * (1 + ρ ^ 2) ^ 2 * S_edge) :=
      mul_le_mul_of_nonneg_left hNum_hi (by rw [← hΛ]; exact hΛ_pos.le)
    have h3 : K * (2 * S_edge) * (1 + ρ ^ 2) ^ 2 * ((orderedEdgeFinset G).card : ℝ) ≤
        K * (2 * S_edge) * (1 + ρ ^ 2) ^ 2 * Den :=
      mul_le_mul_of_nonneg_left hDen_lo (by positivity)
    linarith
  refine ⟨⟨hmul_lo, hmul_hi⟩, ?_⟩
  -- Additive bound `|g(z) - K q_G(z)| ≤ 3 K ρ²`.
  have hKnn : 0 ≤ K := hKpos.le
  have hρ4 : ρ ^ 4 ≤ ρ ^ 2 := by
    have hρ2_le1 : ρ ^ 2 ≤ 1 := by nlinarith
    calc ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
      _ ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right hρ2_le1 (sq_nonneg ρ)
      _ = ρ ^ 2 := one_mul _
  have h3ρ : (1 + ρ ^ 2) ^ 2 - 1 ≤ 3 * ρ ^ 2 := by
    have hexp : (1 + ρ ^ 2) ^ 2 - 1 = 2 * ρ ^ 2 + ρ ^ 4 := by ring
    linarith
  have hinv_gap : 1 - 1 / (1 + ρ ^ 2) ^ 2 ≤ 3 * ρ ^ 2 := by
    have h1 : 1 - 1 / (1 + ρ ^ 2) ^ 2 = ((1 + ρ ^ 2) ^ 2 - 1) / (1 + ρ ^ 2) ^ 2 := by
      field_simp [h1ρ.ne']
    rw [h1]
    have hsq_ge1 : (1 : ℝ) ≤ (1 + ρ ^ 2) ^ 2 := by nlinarith
    exact (div_le_self (by nlinarith) hsq_ge1).trans h3ρ
  rw [abs_le]
  constructor
  · have hstep : K * graphQuadForm G z - K * graphQuadForm G z / (1 + ρ ^ 2) ^ 2 =
        K * graphQuadForm G z * (1 - 1 / (1 + ρ ^ 2) ^ 2) := by ring
    have hbd : K * graphQuadForm G z * (1 - 1 / (1 + ρ ^ 2) ^ 2) ≤ 3 * K * ρ ^ 2 := by
      calc K * graphQuadForm G z * (1 - 1 / (1 + ρ ^ 2) ^ 2)
          ≤ K * 1 * (3 * ρ ^ 2) := mul_le_mul
            (mul_le_mul_of_nonneg_left hqb.2 hKnn) hinv_gap (by
              have : 1 / (1 + ρ ^ 2) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
              linarith)
            (mul_nonneg hKnn zero_le_one)
        _ = 3 * K * ρ ^ 2 := by ring
    linarith
  · have hstep : K * graphQuadForm G z * (1 + ρ ^ 2) ^ 2 - K * graphQuadForm G z =
        K * graphQuadForm G z * ((1 + ρ ^ 2) ^ 2 - 1) := by ring
    have hbd : K * graphQuadForm G z * ((1 + ρ ^ 2) ^ 2 - 1) ≤ 3 * K * ρ ^ 2 := by
      calc K * graphQuadForm G z * ((1 + ρ ^ 2) ^ 2 - 1)
          ≤ K * 1 * (3 * ρ ^ 2) := mul_le_mul
            (mul_le_mul_of_nonneg_left hqb.2 hKnn) h3ρ (by nlinarith) (mul_nonneg hKnn zero_le_one)
        _ = 3 * K * ρ ^ 2 := by ring
    linarith

/-- **Lemma `lem:endpoint` (Endpoint bound)** (`main.tex:494-519`):
for every `z ∈ domD 1` with `n ≥ 1` and `M ≥ 1`,
`-2 ρ² ≤ Φ_1(0) - Φ_1(Bᵀ z) ≤ 0`. -/
theorem endpoint_bound {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : 1 ≤ (orderedEdgeFinset G).card) {z : Fin n → ℝ} (hz : z ∈ domD 1) :
    -2 * (gadgetRho n) ^ 2 ≤
        logPartition 1 (0 : GadgetAction G → ℝ) - logPartition 1 ((gadgetB G)ᵀ *ᵥ z) ∧
      logPartition 1 (0 : GadgetAction G → ℝ) - logPartition 1 ((gadgetB G)ᵀ *ᵥ z) ≤ 0 := by
  set ρ := gadgetRho n
  rw [mem_domD_iff] at hz
  have hρ_pos : 0 < ρ := (gadgetRho_bounds hn).1
  have hρ_le1 : ρ ≤ 1 := (gadgetRho_bounds hn).2.trans (by norm_num)
  have hMpos : (0 : ℝ) < (orderedEdgeFinset G).card := Nat.cast_pos.2 (by omega)
  have hz_le1 : ∀ i : Fin n, z i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)).trans hz.2
  set Den : ℝ := ∑ e ∈ orderedEdgeFinset G, Real.cosh (ρ * z e.1) * Real.cosh (ρ * z e.2)
  have hDen_lo : ((orderedEdgeFinset G).card : ℝ) ≤ Den := by
    calc ((orderedEdgeFinset G).card : ℝ)
        = ∑ _e ∈ orderedEdgeFinset G, (1 : ℝ) := by simp
      _ ≤ Den := Finset.sum_le_sum fun e _ ↦ by
          nlinarith [Real.one_le_cosh (ρ * z e.1), Real.one_le_cosh (ρ * z e.2)]
  have hDen_hi : Den ≤ ((orderedEdgeFinset G).card : ℝ) * (1 + ρ ^ 2) ^ 2 := by
    calc Den ≤ ∑ _e ∈ orderedEdgeFinset G, (1 + ρ ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have h1 := (elementary_hyperbolic_bounds (mul_nonneg hρ_pos.le (hz.1 e.1))
            ((mul_le_of_le_one_right hρ_pos.le (hz_le1 e.1)).trans hρ_le1)).2.2
          have h2 := (elementary_hyperbolic_bounds (mul_nonneg hρ_pos.le (hz.1 e.2))
            ((mul_le_of_le_one_right hρ_pos.le (hz_le1 e.2)).trans hρ_le1)).2.2
          have hsq1 : (ρ * z e.1) ^ 2 ≤ ρ ^ 2 := by
            have hzsq : z e.1 ^ 2 ≤ 1 := by nlinarith [hz.1 e.1, hz_le1 e.1]
            calc (ρ * z e.1) ^ 2 = ρ ^ 2 * z e.1 ^ 2 := by ring
              _ ≤ ρ ^ 2 * 1 := mul_le_mul_of_nonneg_left hzsq (sq_nonneg ρ)
              _ = ρ ^ 2 := mul_one _
          have hsq2 : (ρ * z e.2) ^ 2 ≤ ρ ^ 2 := by
            have hzsq : z e.2 ^ 2 ≤ 1 := by nlinarith [hz.1 e.2, hz_le1 e.2]
            calc (ρ * z e.2) ^ 2 = ρ ^ 2 * z e.2 ^ 2 := by ring
              _ ≤ ρ ^ 2 * 1 := mul_le_mul_of_nonneg_left hzsq (sq_nonneg ρ)
              _ = ρ ^ 2 := mul_one _
          have hc1 : Real.cosh (ρ * z e.1) ≤ 1 + ρ ^ 2 := h1.trans (by linarith)
          have hc2 : Real.cosh (ρ * z e.2) ≤ 1 + ρ ^ 2 := h2.trans (by linarith)
          have hprod := mul_le_mul hc1 hc2 (Real.cosh_pos _).le (by positivity)
          linarith [show (1 + ρ ^ 2) ^ 2 = (1 + ρ ^ 2) * (1 + ρ ^ 2) by ring]
      _ = ((orderedEdgeFinset G).card : ℝ) * (1 + ρ ^ 2) ^ 2 := by simp
  have hDen_pos : 0 < Den := hMpos.trans_le hDen_lo
  have hphi0 : logPartition 1 (0 : GadgetAction G → ℝ) =
      Real.log (4 * ((orderedEdgeFinset G).card : ℝ)) := by
    rw [logPartition_zero, card_gadgetAction]
    simp [Nat.cast_mul]
  have hphiz : logPartition 1 ((gadgetB G)ᵀ *ᵥ z) = Real.log (4 * Den) := by
    rw [logPartition_eq, inv_one, one_mul]
    have hsum := gadget_partition_sum G z
    simp only [zero_add] at hsum
    rw [hsum]
  rw [hphi0, hphiz]
  have hdiff : Real.log (4 * ((orderedEdgeFinset G).card : ℝ)) - Real.log (4 * Den) =
      Real.log (((orderedEdgeFinset G).card : ℝ) / Den) := by
    rw [← Real.log_div (by positivity) (by positivity), mul_div_mul_left _ _ (by norm_num)]
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · have hlog1 : Real.log (1 + ρ ^ 2) ≤ ρ ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ρ ^ 2 by positivity)
      linarith
    have hdiv_ge : ((1 + ρ ^ 2) ^ 2)⁻¹ ≤ ((orderedEdgeFinset G).card : ℝ) / Den := by
      rw [le_div_iff₀ hDen_pos, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hlog_ge : Real.log (((1 + ρ ^ 2) ^ 2)⁻¹) ≤
        Real.log (((orderedEdgeFinset G).card : ℝ) / Den) :=
      Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_inv, Real.log_pow] at hlog_ge
    push_cast at hlog_ge
    linarith
  · exact Real.log_nonpos (by positivity) ((div_le_one hDen_pos).2 hDen_lo)

end HyperbolicLemmas

section DynamicMotzkinStraus

/-- Motzkin–Straus upper bound and attainment in `IsMixedStrategy` form (`eq:motzkin-straus`,
`main.tex:550-556`), directly reusing `SimpleGraph.isGreatest_quadraticForm_adjMatrix`. -/
theorem motzkin_straus_isMixedStrategy {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ w : Fin n → ℝ, IsMixedStrategy w →
        graphQuadForm G w ≤ 1 - 1 / (G.cliqueNum : ℝ)) ∧
      ∃ w : Fin n → ℝ, IsMixedStrategy w ∧
        graphQuadForm G w = 1 - 1 / (G.cliqueNum : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hMS := SimpleGraph.isGreatest_quadraticForm_adjMatrix (K := ℝ) G
  refine ⟨fun w hw ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (isMixedStrategy_iff_mem_range_weights (x := w)).1 hw
    rw [← hp, graphQuadForm]
    exact hMS.2 ⟨p, rfl⟩
  · obtain ⟨p, hp⟩ := hMS.1
    exact ⟨(p.weights : Fin n → ℝ), isMixedStrategy_weights p, hp⟩

/-- **Lemma `lem:dynamic-q` (Dynamic homogeneous quadratic)** (`main.tex:528-548`):
`sup_{x : [0,1] → Δ_n} ∫_0^1 q_G(z_x(t)) dt = (1 - 1 / ω(G)) / 3`,
and the supremum is attained by a constant strategy. -/
theorem dynamic_homogeneous_quadratic {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ x : ℝ → Fin n → ℝ, IsAdmissibleStrategy 1 x →
        (∫ t in (0 : ℝ)..1, graphQuadForm G (cumPlay x t)) ≤
          (1 - 1 / (G.cliqueNum : ℝ)) / 3) ∧
      (∃ w : Fin n → ℝ, IsMixedStrategy w ∧
        (∫ t in (0 : ℝ)..1, graphQuadForm G (cumPlay (constStrategy w) t)) =
          (1 - 1 / (G.cliqueNum : ℝ)) / 3) ∧
      sSup {r : ℝ | ∃ x : ℝ → Fin n → ℝ, IsAdmissibleStrategy 1 x ∧
        r = ∫ t in (0 : ℝ)..1, graphQuadForm G (cumPlay x t)} =
          (1 - 1 / (G.cliqueNum : ℝ)) / 3 := by
  obtain ⟨hMS_le, wStar, hwStar, hMS_eq⟩ := motzkin_straus_isMixedStrategy hn G
  set qStar : ℝ := 1 - 1 / (G.cliqueNum : ℝ)
  have hcont_q : Continuous (graphQuadForm G) := by
    have hfun : graphQuadForm G = fun z ↦ 2 * ∑ e ∈ orderedEdgeFinset G, z e.1 * z e.2 :=
      funext (graphQuadForm_eq_two_mul_sum G)
    rw [hfun]
    refine continuous_const.mul ?_
    induction (orderedEdgeFinset G) using Finset.induction with
    | empty => simpa using continuous_const
    | insert e s hes ih =>
      have h1 : Continuous (fun z : Fin n → ℝ ↦ z e.1 * z e.2) :=
        (continuous_apply e.1).mul (continuous_apply e.2)
      have h12 : Continuous (fun z : Fin n → ℝ ↦
          z e.1 * z e.2 + ∑ e' ∈ s, z e'.1 * z e'.2) := h1.add ih
      simpa [Finset.sum_insert hes] using h12
  have hupper : ∀ x : ℝ → Fin n → ℝ, IsAdmissibleStrategy 1 x →
      (∫ t in (0 : ℝ)..1, graphQuadForm G (cumPlay x t)) ≤ qStar / 3 := by
    intro x hx
    have hint1 : IntervalIntegrable (fun t ↦ graphQuadForm G (cumPlay x t)) volume 0 1 :=
      (hcont_q.comp_continuousOn (continuousOn_cumPlay hx)).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * qStar) volume 0 1 :=
      ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 1
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, graphQuadForm G (cumPlay x t) ≤ t ^ 2 * qStar := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · simp [cumPlay_zero, graphQuadForm]
      · have hw_t : IsMixedStrategy (t⁻¹ • cumPlay x t) :=
          inv_smul_isMixedStrategy htpos
            (mem_scaledSimplex_iff.2 ⟨cumPlay_nonneg hx ht.1 ht.2, cumPlay_sum hx ht.1 ht.2⟩)
        have hhom :
            graphQuadForm G (cumPlay x t) = t ^ 2 * graphQuadForm G (t⁻¹ • cumPlay x t) := by
          have heq : cumPlay x t = t • (t⁻¹ • cumPlay x t) := by
            rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
          conv_lhs => rw [heq]
          exact graphQuadForm_smul G t (t⁻¹ • cumPlay x t)
        rw [hhom]
        exact mul_le_mul_of_nonneg_left (hMS_le _ hw_t) (sq_nonneg t)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
    have hsq : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        refine (h1.div_const 3).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_pow 2).intervalIntegrable 0 1)]
      norm_num
    have hpow : (∫ t in (0 : ℝ)..1, t ^ 2 * qStar) = qStar / 3 := by
      rw [intervalIntegral.integral_mul_const, hsq]
      ring
    linarith
  have hattain : (∫ t in (0 : ℝ)..1, graphQuadForm G (cumPlay (constStrategy wStar) t)) =
      qStar / 3 := by
    have hfn : (fun t : ℝ ↦ graphQuadForm G (cumPlay (constStrategy wStar) t)) =
        (fun t : ℝ ↦ t ^ 2 * qStar) := by
      funext t
      rw [cumPlay_constStrategy, graphQuadForm_smul, hMS_eq]
    have hsq : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        refine (h1.div_const 3).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_pow 2).intervalIntegrable 0 1)]
      norm_num
    rw [hfn, intervalIntegral.integral_mul_const, hsq]
    ring
  refine ⟨hupper, ⟨wStar, hwStar, hattain⟩, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨qStar / 3, constStrategy wStar,
      isAdmissibleStrategy_constStrategy hwStar, hattain.symm⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact hupper x hx
  · refine le_csSup ⟨qStar / 3, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hupper x hx⟩ ?_
    exact ⟨constStrategy wStar, isAdmissibleStrategy_constStrategy hwStar, hattain.symm⟩

/-- **Proposition `prop:value-approx` (Value approximation)** (`main.tex:560-585`):
for the constructed rank-one gadget game on `G` with `n ≥ 1` vertices and `M ≥ 1` edges,
`|R*_cont(0, 1, A, B) - (K / 3)(1 - 1 / ω(G))| ≤ (3 K + 2) ρ²`,
and the exact same bound holds for the constant-strategy optimum `optConstValue`. -/
theorem value_approx {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : 1 ≤ (orderedEdgeFinset G).card) :
    let K := gadgetK n
    let ρ := gadgetRho n
    let ideal := (K / 3) * (1 - 1 / (G.cliqueNum : ℝ))
    |optContValue 1 0 1 (gadgetA G) (gadgetB G) - ideal| ≤ (3 * K + 2) * ρ ^ 2 ∧
      |optConstValue 1 0 1 (gadgetA G) (gadgetB G) - ideal| ≤ (3 * K + 2) * ρ ^ 2 := by
  intro K ρ ideal
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (GadgetAction G) := by
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (orderedEdgeFinset G).card)
    exact ⟨(⟨e, he⟩, 0)⟩
  obtain ⟨hdyn_le, ⟨wStar, hwStar, hdyn_eq⟩, _⟩ := dynamic_homogeneous_quadratic hn G
  -- Helper: rank-one decomposition for `gadgetA, gadgetB` simplifies `uᵀ x(t) = 1`.
  have hdecomp : ∀ x : ℝ → Fin n → ℝ, IsAdmissibleStrategy 1 x →
      contReward 1 0 1 (gadgetA G) (gadgetB G) x =
        (logPartition 1 (0 : GadgetAction G → ℝ) - logPartition 1 ((gadgetB G)ᵀ *ᵥ cumPlay x 1)) +
          ∫ t in (0 : ℝ)..1, rankOneField 1 (gadgetB G) 0 (gadgetV G) (cumPlay x t) := by
    intro x hx
    have h := rankOne_decomposition_field zero_lt_one zero_le_one (gadget_factorization G) 0 hx
    rw [h]
    simp only [zero_add]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hsum : (fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ x t = 1 := by
      simpa [dotProduct] using (hx.isMixedStrategy ht).sum_eq_one
    rw [hsum, one_mul]
  -- Continuity of `q_G` for integrability.
  have hcont_q : Continuous (graphQuadForm G) := by
    have hfun : graphQuadForm G = fun z ↦ 2 * ∑ e ∈ orderedEdgeFinset G, z e.1 * z e.2 :=
      funext (graphQuadForm_eq_two_mul_sum G)
    rw [hfun]
    refine continuous_const.mul ?_
    induction (orderedEdgeFinset G) using Finset.induction with
    | empty => simpa using continuous_const
    | insert e s hes ih =>
      have h1 : Continuous (fun z : Fin n → ℝ ↦ z e.1 * z e.2) :=
        (continuous_apply e.1).mul (continuous_apply e.2)
      have h12 : Continuous (fun z : Fin n → ℝ ↦
          z e.1 * z e.2 + ∑ e' ∈ s, z e'.1 * z e'.2) := h1.add ih
      simpa [Finset.sum_insert hes] using h12
  -- Upper bound for EVERY admissible strategy: `contReward x ≤ ideal + 3 K ρ²`.
  have hupper_all : optContValue 1 0 1 (gadgetA G) (gadgetB G) ≤ ideal + 3 * K * ρ ^ 2 := by
    refine optContValue_le _ _ _ _ _ fun x hx ↦ ?_
    rw [hdecomp x hx]
    have hend := (endpoint_bound hn G hM (cumPlay_mem_domD hx zero_le_one (le_refl 1))).2
    have hint_g : IntervalIntegrable
        (fun t ↦ rankOneField 1 (gadgetB G) 0 (gadgetV G) (cumPlay x t)) volume 0 1 :=
      ((continuous_rankOneField 1 (gadgetB G) 0 (gadgetV G)).comp_continuousOn
        (continuousOn_cumPlay hx)).intervalIntegrable_of_Icc zero_le_one
    have hint_q : IntervalIntegrable
        (fun t ↦ K * graphQuadForm G (cumPlay x t) + 3 * K * ρ ^ 2) volume 0 1 :=
      ((continuous_const.mul hcont_q).comp_continuousOn
        (continuousOn_cumPlay hx)).intervalIntegrable_of_Icc zero_le_one |>.add
          intervalIntegrable_const
    have hint_le : (∫ t in (0 : ℝ)..1, rankOneField 1 (gadgetB G) 0 (gadgetV G) (cumPlay x t)) ≤
        ∫ t in (0 : ℝ)..1, (K * graphQuadForm G (cumPlay x t) + 3 * K * ρ ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_g hint_q fun t ht ↦ ?_
      have happrox := (uniform_quadratic_approx hn G hM (cumPlay_mem_domD hx ht.1 ht.2)).2
      linarith [(abs_le.1 happrox).2]
    have hint_q0 : IntervalIntegrable (fun t ↦ graphQuadForm G (cumPlay x t)) volume 0 1 :=
      (hcont_q.comp_continuousOn (continuousOn_cumPlay hx)).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_add (hint_q0.const_mul K) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hint_le
    simp only [sub_zero, one_smul] at hint_le
    have hKnn : 0 ≤ K := by simp only [K, gadgetK_eq]; positivity
    have hdyn := mul_le_mul_of_nonneg_left (hdyn_le x hx) hKnn
    have hideal_eq : K * ((1 - 1 / (G.cliqueNum : ℝ)) / 3) = ideal := by
      simp only [ideal]; ring
    linarith
  -- Lower bound for `wStar`: `ideal - (3 K + 2) ρ² ≤ contReward (constStrategy wStar)`.
  have hlower_const : ideal - (3 * K + 2) * ρ ^ 2 ≤
      optConstValue 1 0 1 (gadgetA G) (gadgetB G) := by
    have hx := isAdmissibleStrategy_constStrategy (T := (1 : ℝ)) hwStar
    have hle_opt := constReward_le_optConstValue zero_le_one 1 0 (gadgetA G) (gadgetB G) hwStar
    rw [hdecomp _ hx] at hle_opt
    have hend := (endpoint_bound hn G hM (cumPlay_mem_domD hx zero_le_one (le_refl 1))).1
    have hint_g : IntervalIntegrable
        (fun t ↦ rankOneField 1 (gadgetB G) 0 (gadgetV G)
          (cumPlay (constStrategy wStar) t)) volume 0 1 :=
      ((continuous_rankOneField 1 (gadgetB G) 0 (gadgetV G)).comp_continuousOn
        (continuousOn_cumPlay hx)).intervalIntegrable_of_Icc zero_le_one
    have hint_q0 : IntervalIntegrable
        (fun t ↦ graphQuadForm G (cumPlay (constStrategy wStar) t)) volume 0 1 :=
      (hcont_q.comp_continuousOn (continuousOn_cumPlay hx)).intervalIntegrable_of_Icc zero_le_one
    have hint_lo : (∫ t in (0 : ℝ)..1,
        (K * graphQuadForm G (cumPlay (constStrategy wStar) t) - 3 * K * ρ ^ 2)) ≤
        ∫ t in (0 : ℝ)..1,
          rankOneField 1 (gadgetB G) 0 (gadgetV G) (cumPlay (constStrategy wStar) t) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hint_q0.const_mul K).sub intervalIntegrable_const) hint_g fun t ht ↦ ?_
      have happrox := (uniform_quadratic_approx hn G hM (cumPlay_mem_domD hx ht.1 ht.2)).2
      linarith [(abs_le.1 happrox).1]
    rw [intervalIntegral.integral_sub (hint_q0.const_mul K) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hdyn_eq] at hint_lo
    simp only [sub_zero, one_smul] at hint_lo
    have hideal_eq : K * ((1 - 1 / (G.cliqueNum : ℝ)) / 3) = ideal := by
      simp only [ideal]; ring
    linarith
  have hconst_le := optConstValue_le_optContValue zero_le_one 1 0 (gadgetA G) (gadgetB G)
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- **Section 5.6 quantitative threshold separation** (`eq:error-small`, `eq:clique-gap`,
`main.tex:587-612`): for `3 ≤ k ≤ n` and `M ≥ 1`, letting
`thresh = (n² / 3) * (1 - (1 / k + 1 / (k - 1)) / 2)`,
the optimal value (both general and constant) lies strictly above `thresh + 1 / 10` when
`ω(G) ≥ k` and strictly below `thresh - 1 / 10` when `ω(G) ≤ k - 1`. -/
theorem clique_threshold_separation {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : 1 ≤ (orderedEdgeFinset G).card) :
    let thresh : ℝ := ((n : ℝ) ^ 2 / 3) * (1 - (1 / (k : ℝ) + 1 / ((k - 1 : ℕ) : ℝ)) / 2)
    (3 * gadgetK n + 2) * (gadgetRho n) ^ 2 < 1 / 2000 ∧
      (k ≤ G.cliqueNum →
        thresh + 1 / 10 < optContValue 1 0 1 (gadgetA G) (gadgetB G) ∧
          thresh + 1 / 10 < optConstValue 1 0 1 (gadgetA G) (gadgetB G)) ∧
      (G.cliqueNum ≤ k - 1 →
        optContValue 1 0 1 (gadgetA G) (gadgetB G) < thresh - 1 / 10 ∧
          optConstValue 1 0 1 (gadgetA G) (gadgetB G) < thresh - 1 / 10) := by
  intro thresh
  have hn3 : 3 ≤ n := hk3.trans hkn
  have hn1 : 1 ≤ n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have herr : (3 * gadgetK n + 2) * (gadgetRho n) ^ 2 < 1 / 2000 := by
    rw [gadgetK_eq, gadgetRho_eq]
    have hpos : (0 : ℝ) < (100 * (n : ℝ)) ^ 2 := by positivity
    rw [div_pow, one_pow, mul_div_assoc', mul_one, div_lt_div_iff₀ hpos (by norm_num)]
    nlinarith
  have hgap : (1 : ℝ) / 3 ≤
      ((n : ℝ) ^ 2 / 3) * (1 - 1 / (k : ℝ)) - ((n : ℝ) ^ 2 / 3) * (1 - 1 / ((k - 1 : ℕ) : ℝ)) := by
    rw [hk1R]
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hdiff : ((n : ℝ) ^ 2 / 3) * (1 - 1 / (k : ℝ)) -
        ((n : ℝ) ^ 2 / 3) * (1 - 1 / ((k : ℝ) - 1)) =
        (n : ℝ) ^ 2 / (3 * (k : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    rw [hdiff, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  obtain ⟨hv_gen, hv_const⟩ := value_approx hn1 G hM
  have hI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : (0 : ℝ) < G.cliqueNum :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)
  refine ⟨herr, fun hge ↦ ?_, fun hle ↦ ?_⟩
  · have hω_ge : (k : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hge
    have hinv : 1 / (G.cliqueNum : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le (by linarith) hω_ge
    have hideal_ge : ((n : ℝ) ^ 2 / 3) * (1 - 1 / (k : ℝ)) ≤
        (gadgetK n / 3) * (1 - 1 / (G.cliqueNum : ℝ)) := by
      rw [gadgetK_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hmid : ((n : ℝ) ^ 2 / 3) * (1 - 1 / (k : ℝ)) - thresh =
        (((n : ℝ) ^ 2 / 3) * (1 - 1 / (k : ℝ)) -
          ((n : ℝ) ^ 2 / 3) * (1 - 1 / ((k - 1 : ℕ) : ℝ))) / 2 := by
      simp only [thresh]; ring
    constructor <;> linarith [(abs_le.1 hv_gen).1, (abs_le.1 hv_const).1]
  · have hω_le : (G.cliqueNum : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have hinv : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 / (G.cliqueNum : ℝ) :=
      one_div_le_one_div_of_le hω_pos hω_le
    have hideal_le : (gadgetK n / 3) * (1 - 1 / (G.cliqueNum : ℝ)) ≤
        ((n : ℝ) ^ 2 / 3) * (1 - 1 / ((k - 1 : ℕ) : ℝ)) := by
      rw [gadgetK_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hmid : thresh - ((n : ℝ) ^ 2 / 3) * (1 - 1 / ((k - 1 : ℕ) : ℝ)) =
        (((n : ℝ) ^ 2 / 3) * (1 - 1 / (k : ℝ)) -
          ((n : ℝ) ^ 2 / 3) * (1 - 1 / ((k - 1 : ℕ) : ℝ))) / 2 := by
      simp only [thresh]; ring
    constructor <;> linarith [(abs_le.1 hv_gen).2, (abs_le.1 hv_const).2]

end DynamicMotzkinStraus

section Normalization

/-- Shifted learner matrix `B⁺ = B + ρ J` (`eq:positive-shift`, `main.tex:620`). -/
noncomputable def gadgetBPlus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (GadgetAction G) ℝ :=
  gadgetB G + Matrix.of fun _ _ ↦ gadgetRho n

/-- Shifted rank-one factor `v⁺ = v + (Λ + 2 ρ) 1` (`eq:positive-shift`, `main.tex:622`). -/
noncomputable def gadgetVPlus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    GadgetAction G → ℝ :=
  fun j ↦ gadgetV G j + (gadgetLambda n (orderedEdgeFinset G).card + 2 * gadgetRho n)

/-- Shifted optimizer matrix `A⁺ = 1 (v⁺)ᵀ - B⁺` (`eq:positive-shift`, `main.tex:624`). -/
noncomputable def gadgetAPlus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (GadgetAction G) ℝ :=
  Matrix.vecMulVec (fun _ ↦ 1) (gadgetVPlus G) - gadgetBPlus G

/-- Normalization scale factor `C = 2 Λ + 2` (`eq:time-scale`, `main.tex:641`). -/
noncomputable def gadgetScaleC (n M : ℕ) : ℝ := 2 * gadgetLambda n M + 2

/-- Normalized optimizer matrix `Ā = C⁻¹ • A⁺` (`eq:time-scale`, `main.tex:643`). -/
noncomputable def gadgetABar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (GadgetAction G) ℝ :=
  (gadgetScaleC n (orderedEdgeFinset G).card)⁻¹ • gadgetAPlus G

/-- Normalized learner matrix `B̄ = C⁻¹ • B⁺` (`eq:time-scale`, `main.tex:645`). -/
noncomputable def gadgetBBar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (GadgetAction G) ℝ :=
  (gadgetScaleC n (orderedEdgeFinset G).card)⁻¹ • gadgetBPlus G

/-- Entry formula for `gadgetBPlus`. -/
theorem gadgetBPlus_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    gadgetBPlus G i j = gadgetB G i j + gadgetRho n := by
  rw [gadgetBPlus, Matrix.add_apply, Matrix.of_apply]

/-- Entry formula for `gadgetVPlus`. -/
theorem gadgetVPlus_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (j : GadgetAction G) :
    gadgetVPlus G j =
      gadgetV G j + (gadgetLambda n (orderedEdgeFinset G).card + 2 * gadgetRho n) := by
  rw [gadgetVPlus]

/-- Entry formula for `gadgetAPlus`. -/
theorem gadgetAPlus_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    gadgetAPlus G i j = gadgetVPlus G j - gadgetBPlus G i j := by
  rw [gadgetAPlus, Matrix.sub_apply, Matrix.vecMulVec_apply, one_mul]

/-- Entry formula for `gadgetABar`. -/
theorem gadgetABar_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    gadgetABar G i j = (gadgetScaleC n (orderedEdgeFinset G).card)⁻¹ * gadgetAPlus G i j := by
  rw [gadgetABar, Matrix.smul_apply, smul_eq_mul]

/-- Entry formula for `gadgetBBar`. -/
theorem gadgetBBar_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    gadgetBBar G i j = (gadgetScaleC n (orderedEdgeFinset G).card)⁻¹ * gadgetBPlus G i j := by
  rw [gadgetBBar, Matrix.smul_apply, smul_eq_mul]

/-- Shift identity `A⁺ = A + (Λ + ρ) J` (`main.tex:635`). -/
theorem gadgetAPlus_eq_shift {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    gadgetAPlus G =
      gadgetA G + Matrix.of fun _ _ ↦ gadgetLambda n (orderedEdgeFinset G).card + gadgetRho n := by
  ext i j
  simp only [gadgetAPlus, gadgetBPlus, gadgetVPlus, gadgetA_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.of_apply, one_mul]
  ring

/-- `gadgetScaleC n M = 40000 M n⁴ + 2` for `n ≥ 1`. -/
theorem gadgetScaleC_eq_poly {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    gadgetScaleC n M = 40000 * (M : ℝ) * (n : ℝ) ^ 4 + 2 := by
  rw [gadgetScaleC, gadgetLambda_eq_poly hn]
  ring

/-- `0 < gadgetScaleC n M` for `n ≥ 1`. -/
theorem gadgetScaleC_pos {n : ℕ} (hn : 1 ≤ n) (M : ℕ) : 0 < gadgetScaleC n M := by
  rw [gadgetScaleC_eq_poly hn]
  positivity

/-- The normalized matrices have entries in `[0, 1]` (`main.tex:631, 650`). -/
theorem gadgetBar_entries_unit {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) (j : GadgetAction G) :
    (0 ≤ gadgetABar G i j ∧ gadgetABar G i j ≤ 1) ∧
      (0 ≤ gadgetBBar G i j ∧ gadgetBBar G i j ≤ 1) := by
  set M := (orderedEdgeFinset G).card
  set ρ := gadgetRho n
  set Λ := gadgetLambda n M
  set C := gadgetScaleC n M
  have hρ_b := gadgetRho_bounds hn
  have hΛ_nn : 0 ≤ Λ := by simp only [Λ, gadgetLambda_eq_poly hn]; positivity
  have hC_pos : 0 < C := gadgetScaleC_pos hn M
  have hB_abs := gadgetB_abs_le hn G i j
  have hB_lo : -ρ ≤ gadgetB G i j := (abs_le.1 hB_abs).1
  have hB_hi : gadgetB G i j ≤ ρ := (abs_le.1 hB_abs).2
  have hBp_lo : 0 ≤ gadgetBPlus G i j := by
    simp only [gadgetBPlus, Matrix.add_apply, Matrix.of_apply]; linarith
  have hBp_hi : gadgetBPlus G i j ≤ 2 * ρ := by
    simp only [gadgetBPlus, Matrix.add_apply, Matrix.of_apply]; linarith
  have hAp_bounds : 0 ≤ gadgetAPlus G i j ∧ gadgetAPlus G i j ≤ 2 * Λ + 2 * ρ := by
    simp only [gadgetAPlus, gadgetVPlus, Matrix.sub_apply, Matrix.vecMulVec_apply, one_mul,
      gadgetV_apply]
    split_ifs <;> constructor <;> linarith
  have h2ρ_le2 : 2 * ρ ≤ 2 := by linarith [hρ_b.2]
  have hC_eq : C = 2 * Λ + 2 := rfl
  simp only [gadgetABar, gadgetBBar, Matrix.smul_apply, smul_eq_mul]
  refine ⟨⟨mul_nonneg (inv_nonneg.2 hC_pos.le) hAp_bounds.1, ?_⟩,
    ⟨mul_nonneg (inv_nonneg.2 hC_pos.le) hBp_lo, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hC_pos, mul_one]; linarith [hAp_bounds.2]
  · rw [inv_mul_le_iff₀ hC_pos, mul_one]; linarith

/-- The normalized gadget game has rank `1` (`main.tex:650`). -/
theorem gadgetBar_rank_eq_one {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : 1 ≤ (orderedEdgeFinset G).card) :
    gameRank (gadgetABar G) (gadgetBBar G) = 1 := by
  set C := gadgetScaleC n (orderedEdgeFinset G).card
  have hC_pos : 0 < C := gadgetScaleC_pos hn _
  have hfac : IsRankOneFactorization (gadgetABar G) (gadgetBBar G)
      (fun _ ↦ 1) (C⁻¹ • gadgetVPlus G) := by
    rw [isRankOneFactorization_iff]
    ext i j
    simp only [gadgetABar, gadgetBBar, gadgetAPlus, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  refine gameRank_eq_one_of_factorization hfac ?_ ?_
  · intro h; have := congrFun h ⟨0, by omega⟩; norm_num at this
  · intro h
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (orderedEdgeFinset G).card)
    have hj := congrFun h (⟨e, he⟩, (0 : Fin 4))
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, gadgetVPlus, gadgetV_apply,
      Fin.val_zero, Nat.zero_lt_two, ↓reduceIte] at hj
    have hΛ_pos : 0 < gadgetLambda n (orderedEdgeFinset G).card := by
      rw [gadgetLambda_eq_poly hn]
      have hMR : (0 : ℝ) < (orderedEdgeFinset G).card := Nat.cast_pos.2 (by omega)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      positivity
    have hρ_pos : 0 < gadgetRho n := (gadgetRho_bounds hn).1
    have hpos : 0 < C⁻¹ * (gadgetLambda n (orderedEdgeFinset G).card +
        (gadgetLambda n (orderedEdgeFinset G).card + 2 * gadgetRho n)) := by positivity
    linarith

/-- **Section 5.7 value-shift identity (`eq:scaling-value`, `main.tex:651-656`)**:
`R*_cont(0, C, Ā, B̄) = R*_cont(0, 1, A, B) + Λ + ρ`, and likewise for `optConstValue`. -/
theorem gadgetBar_value_eq {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : 1 ≤ (orderedEdgeFinset G).card) :
    let C := gadgetScaleC n (orderedEdgeFinset G).card
    let shift := gadgetLambda n (orderedEdgeFinset G).card + gadgetRho n
    optContValue 1 0 C (gadgetABar G) (gadgetBBar G) =
        optContValue 1 0 1 (gadgetA G) (gadgetB G) + shift ∧
      optConstValue 1 0 C (gadgetABar G) (gadgetBBar G) =
        optConstValue 1 0 1 (gadgetA G) (gadgetB G) + shift := by
  intro C shift
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (GadgetAction G) := by
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (orderedEdgeFinset G).card)
    exact ⟨(⟨e, he⟩, 0)⟩
  have hC_pos : 0 < C := gadgetScaleC_pos hn _
  constructor
  · have hscale := optContValue_timeScale (T := (1 : ℝ)) hC_pos 1 0 (gadgetAPlus G) (gadgetBPlus G)
    rw [mul_one] at hscale
    rw [gadgetABar, gadgetBBar, hscale, gadgetAPlus_eq_shift, gadgetBPlus,
      optContValue_add_const zero_le_one 1 shift (gadgetRho n) 0 (gadgetA G) (gadgetB G), mul_one]
  · have hscale := optConstValue_timeScale (T := (1 : ℝ)) hC_pos 1 0 (gadgetAPlus G) (gadgetBPlus G)
    rw [mul_one] at hscale
    rw [gadgetABar, gadgetBBar, hscale, gadgetAPlus_eq_shift, gadgetBPlus,
      optConstValue_add_const zero_le_one 1 shift (gadgetRho n) 0 (gadgetA G) (gadgetB G), mul_one]

end Normalization

end Papers.arxiv_2608_18067
