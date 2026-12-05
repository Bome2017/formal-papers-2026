module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Data.Sym.Card
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Loopy Inhomogeneous Random Graphs and Greedy Renormalisation

This module formalizes the loopy inhomogeneous random graph ensemble, exponential intensity
parameterization, greedy aggregation transformation, and iterated renormalisation laws of
`arXiv:2607.12459v1` (`RIHRG-final-14072026.tex`, Sections 1.2–1.3 and 2.1).

Graphs with at most single edges and single self-loops on a finite vertex set `V` are represented
canonically as Boolean indicator maps `Sym2 V → Bool`, where off-diagonal pairs (`¬ e.IsDiag`)
encode edges between distinct vertices and diagonal pairs (`e.IsDiag`) encode self-loops.
The random graph ensemble with independent Bernoulli connection probabilities
`p : Sym2 V → unitInterval` is `Measure.pi` of
`ProbabilityTheory.bernoulliMeasure true false (p e)`.

## Main declarations

* `Papers.arxiv_2607_12459.nonDiagPairs`, `Papers.arxiv_2607_12459.diagPairs`: unordered
  distinct vertex pairs and diagonal self-loop pairs in `Sym2 V`.
* `Papers.arxiv_2607_12459.loopyGraphMeasure`,
  `Papers.arxiv_2607_12459.homogeneousGraphMeasure`: inhomogeneous random loopy-graph measure and
  homogeneous Erdős–Rényi specialization.
* `Papers.arxiv_2607_12459.expConnProb`, `Papers.arxiv_2607_12459.pairIntensity`,
  `Papers.arxiv_2607_12459.connProbOfIntensity`: exponential intensity parameterization
  `f^{≠}(x, y) = 1 - exp (-g^{≠}(x, y))` and
  `f^{=}(x) = 1 - exp (-(g^{≠}(x, x) + g^{=}(x)) / 2)`.
* `Papers.arxiv_2607_12459.greedyRenorm`, `Papers.arxiv_2607_12459.aggConnProb`,
  `Papers.arxiv_2607_12459.blockAgg`, `Papers.arxiv_2607_12459.greedyRenormIter`: greedy
  vertex-block aggregation and its `ℓ`-fold iteration on `Fin (m ^ L)`.
* `Papers.arxiv_2607_12459.renormEdgeIntensity`, `Papers.arxiv_2607_12459.renormLoopIntensity`,
  `Papers.arxiv_2607_12459.map_greedyRenorm_loopyGraphMeasure`,
  `Papers.arxiv_2607_12459.map_greedyRenormIter_loopyGraphMeasure`: aggregated intensities and
  exact pushforward laws under greedy renormalisation.

## Source correspondence

* `RIHRG-final-14072026.tex` Section 1.2 (`ss.model`), Section 1.3 (`ss.map`), and Section 2.1
  (`ss.iter`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_12459

/-! ### Unordered distinct pairs and diagonal self-loops -/

section Pairs

/-- Finset of off-diagonal unordered vertex pairs (`i ≠ j`) in `Sym2 V`. -/
def nonDiagPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (¬ ·.IsDiag)

/-- Definitional unfolding of `nonDiagPairs`. -/
lemma nonDiagPairs_def (V : Type*) [Fintype V] [DecidableEq V] :
    nonDiagPairs V = Finset.univ.filter (¬ ·.IsDiag) := (rfl)

/-- Membership in `nonDiagPairs V` characterizes non-diagonal pairs. -/
@[simp, grind =]
lemma mem_nonDiagPairs_iff {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ nonDiagPairs V ↔ ¬ e.IsDiag := by
  simp [nonDiagPairs_def]

/-- Cardinality of `nonDiagPairs V` is `C(|V|, 2)`. -/
@[simp]
lemma card_nonDiagPairs (V : Type*) [Fintype V] [DecidableEq V] :
    (nonDiagPairs V).card = (Fintype.card V).choose 2 := by
  rw [nonDiagPairs_def, ← Fintype.card_subtype, Sym2.card_subtype_not_diag]

/-- Finset of diagonal self-loop pairs `s(v, v)` in `Sym2 V`. -/
def diagPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (·.IsDiag)

/-- Definitional unfolding of `diagPairs`. -/
lemma diagPairs_def (V : Type*) [Fintype V] [DecidableEq V] :
    diagPairs V = Finset.univ.filter (·.IsDiag) := (rfl)

/-- Membership in `diagPairs V` characterizes diagonal self-loops. -/
@[simp, grind =]
lemma mem_diagPairs_iff {V : Type*} [Fintype V] [DecidableEq V] {e : Sym2 V} :
    e ∈ diagPairs V ↔ e.IsDiag := by
  simp [diagPairs_def]

/-- Cardinality of `diagPairs V` equals `Fintype.card V`. -/
@[simp]
lemma card_diagPairs (V : Type*) [Fintype V] [DecidableEq V] :
    (diagPairs V).card = Fintype.card V := by
  rw [diagPairs_def]
  refine (Finset.card_bij (fun v _ ↦ s(v, v))
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.diag_isDiag v⟩)
    (fun u _ v _ h ↦ Sym2.diag_injective h) (fun e he ↦ ?_)).symm
  have hd : e.IsDiag := (Finset.mem_filter.mp he).2
  exact ⟨e.diagElem hd, Finset.mem_univ _, Sym2.diag_diagElem hd⟩

end Pairs

/-! ### Loopy inhomogeneous random graphs and connection intensities -/

section LoopyGraph

/-- The canonical inhomogeneous random graph probability measure on loopy graphs `Sym2 V → Bool`
over a finite vertex type `V`, with independent Bernoulli edge and self-loop probabilities
`p : Sym2 V → unitInterval`. -/
def loopyGraphMeasure (V : Type*) [Fintype V] (p : Sym2 V → unitInterval) :
    Measure (Sym2 V → Bool) :=
  Measure.pi fun e ↦ bernoulliMeasure true false (p e)

/-- Definitional unfolding of `loopyGraphMeasure`. -/
lemma loopyGraphMeasure_def (V : Type*) [Fintype V] (p : Sym2 V → unitInterval) :
    loopyGraphMeasure V p = Measure.pi fun e ↦ bernoulliMeasure true false (p e) := (rfl)

/-- `loopyGraphMeasure V p` is a probability measure. -/
instance instIsProbabilityMeasureLoopyGraphMeasure (V : Type*) [Fintype V]
    (p : Sym2 V → unitInterval) : IsProbabilityMeasure (loopyGraphMeasure V p) := by
  rw [loopyGraphMeasure_def]; infer_instance

/-- Homogeneous Erdős–Rényi loopy-graph measure on `V` with edge probability `pNeq` on distinct
pairs and self-loop probability `pEq` on diagonal pairs. -/
def homogeneousGraphMeasure (V : Type*) [Fintype V] (pNeq pEq : unitInterval) :
    Measure (Sym2 V → Bool) :=
  loopyGraphMeasure V fun e ↦ @ite _ e.IsDiag (Classical.propDecidable _) pEq pNeq

/-- `homogeneousGraphMeasure V pNeq pEq` is a probability measure. -/
instance instIsProbabilityMeasureHomogeneousGraphMeasure (V : Type*) [Fintype V]
    (pNeq pEq : unitInterval) : IsProbabilityMeasure (homogeneousGraphMeasure V pNeq pEq) := by
  unfold homogeneousGraphMeasure; infer_instance

/-- Definitional unfolding of `homogeneousGraphMeasure`. -/
lemma homogeneousGraphMeasure_def (V : Type*) [Fintype V] [DecidableEq V]
    (pNeq pEq : unitInterval) :
    homogeneousGraphMeasure V pNeq pEq =
      loopyGraphMeasure V fun e ↦ if e.IsDiag then pEq else pNeq := by
  unfold homogeneousGraphMeasure
  congr 1; funext e
  by_cases h : e.IsDiag
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private lemma bernoulliMeasure_singleton_eq_ofReal (p : unitInterval) (b : Bool) :
    bernoulliMeasure true false p {b} = ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)) := by
  cases b
  · have h := bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) p
      (measurableSet_singleton false) (by simp) rfl
    rw [h, ← ENNReal.ofReal_coe_nnreal]
    simp [unitInterval.coe_symm_eq]
  · have h := bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) p
      (measurableSet_singleton true) rfl (by simp)
    rw [h, ← ENNReal.ofReal_coe_nnreal]
    simp

/-- Singleton probability mass of a loopy graph configuration `G : Sym2 V → Bool` under
`loopyGraphMeasure V p`. -/
theorem loopyGraphMeasure_singleton (V : Type*) [Fintype V] (p : Sym2 V → unitInterval)
    (G : Sym2 V → Bool) :
    loopyGraphMeasure V p {G} =
      ∏ e : Sym2 V, ENNReal.ofReal (if G e then (p e : ℝ) else 1 - (p e : ℝ)) := by
  rw [loopyGraphMeasure_def, show ({G} : Set (Sym2 V → Bool)) = Set.univ.pi (fun e ↦ {G e}) by
    ext H; simp [funext_iff], Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ bernoulliMeasure_singleton_eq_ofReal (p e) (G e)

/-- Connection probability `1 - exp (-r)` in `unitInterval` for a nonnegative intensity `r`. -/
def expConnProb (r : ℝ) : unitInterval :=
  ⟨1 - Real.exp (-max r 0),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right r 0))),
    sub_le_self _ (Real.exp_pos _).le⟩

/-- Definitional unfolding of `expConnProb`. -/
lemma expConnProb_def (r : ℝ) : expConnProb r =
    ⟨1 - Real.exp (-max r 0),
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right r 0))),
      sub_le_self _ (Real.exp_pos _).le⟩ := (rfl)

/-- When `0 ≤ r`, `expConnProb r` evaluates to `1 - Real.exp (-r)`. -/
@[simp, grind =]
lemma coe_expConnProb_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (expConnProb r : ℝ) = 1 - Real.exp (-r) := by
  simp [expConnProb_def, max_eq_left hr]

/-- When `0 ≤ r`, `1 - (expConnProb r : ℝ) = Real.exp (-r)`. -/
lemma one_sub_coe_expConnProb_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    1 - (expConnProb r : ℝ) = Real.exp (-r) := by
  rw [coe_expConnProb_of_nonneg hr]; ring

/-- For every `r : ℝ`, `expConnProb r` is strictly less than `1`. -/
lemma coe_expConnProb_lt_one (r : ℝ) : (expConnProb r : ℝ) < 1 := by
  rw [expConnProb_def]
  exact sub_lt_self 1 (Real.exp_pos _)

/-- For `0 < r`, `expConnProb r` lies strictly in `(0, 1)`. -/
lemma coe_expConnProb_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < (expConnProb r : ℝ) := by
  rw [coe_expConnProb_of_nonneg hr.le, sub_pos, Real.exp_lt_one_iff]
  linarith

/-- For `0 < r`, `expConnProb r` lies strictly in `Ioo 0 1`. -/
lemma coe_expConnProb_mem_Ioo_of_pos {r : ℝ} (hr : 0 < r) :
    (expConnProb r : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨coe_expConnProb_pos_of_pos hr, coe_expConnProb_lt_one r⟩

/-- Symmetric pair intensity `g^{≠}(x_u, x_v)` for `u ≠ v` and `(g^{≠}(x_u, x_u) + g^{=}(x_u)) / 2`
on self-loops `s(u, u)`. -/
def pairIntensity {V : Type*} (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (gEq : ℝ → ℝ) (x : V → ℝ) (e : Sym2 V) : ℝ :=
  let _ := Classical.decEq V
  Sym2.lift ⟨fun u v ↦ if u = v then (gNeq (x u) (x u) + gEq (x u)) / 2 else gNeq (x u) (x v),
    fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := fun h ↦ huv h.symm
        simp [huv, hvu, hsym (x u) (x v)]⟩ e

/-- Evaluation of `pairIntensity` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
lemma pairIntensity_mk {V : Type*} [DecidableEq V] (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ) (x : V → ℝ) (u v : V) :
    pairIntensity gNeq hsym gEq x s(u, v) =
      if u = v then (gNeq (x u) (x u) + gEq (x u)) / 2 else gNeq (x u) (x v) := by
  unfold pairIntensity
  dsimp only
  simp only [Sym2.lift_mk]
  by_cases huv : u = v <;> simp [huv]

/-- Off-diagonal evaluation of `pairIntensity` when `u ≠ v`. -/
lemma pairIntensity_mk_of_ne {V : Type*} (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ) (x : V → ℝ) {u v : V} (huv : u ≠ v) :
    pairIntensity gNeq hsym gEq x s(u, v) = gNeq (x u) (x v) := by
  classical
  simp [pairIntensity_mk, huv]

/-- Diagonal self-loop evaluation of `pairIntensity` at vertex `u`. -/
lemma pairIntensity_diag {V : Type*} (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ) (x : V → ℝ) (u : V) :
    pairIntensity gNeq hsym gEq x s(u, u) = (gNeq (x u) (x u) + gEq (x u)) / 2 := by
  classical
  simp [pairIntensity_mk]

/-- Nonnegativity of `pairIntensity` when `gNeq` and `gEq` are nonnegative on `[0, ∞)`. -/
lemma pairIntensity_nonneg {V : Type*} (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (gEq : ℝ → ℝ) (hgNeq : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ gNeq a b)
    (hgEq : ∀ a, 0 ≤ a → 0 ≤ gEq a) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (e : Sym2 V) :
    0 ≤ pairIntensity gNeq hsym gEq x e := by
  classical
  induction e using Sym2.ind with | _ u v =>
  rw [pairIntensity_mk]
  split_ifs
  · exact div_nonneg (add_nonneg (hgNeq _ _ (hx u) (hx u)) (hgEq _ (hx u))) zero_le_two
  · exact hgNeq _ _ (hx u) (hx v)

/-- Connection probabilities generated by intensity functions `(gNeq, gEq)` on vertex weights `x`:
`f^{≠}(x_u, x_v) = 1 - exp (-g^{≠}(x_u, x_v))` for `u ≠ v` and
`f^{=}(x_u) = 1 - exp (-(g^{≠}(x_u, x_u) + g^{=}(x_u)) / 2)` for self-loops. -/
def connProbOfIntensity {V : Type*} (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (gEq : ℝ → ℝ) (x : V → ℝ) (e : Sym2 V) : unitInterval :=
  expConnProb (pairIntensity gNeq hsym gEq x e)

/-- Definitional unfolding of `connProbOfIntensity`. -/
lemma connProbOfIntensity_def {V : Type*} (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (gEq : ℝ → ℝ) (x : V → ℝ) (e : Sym2 V) :
    connProbOfIntensity gNeq hsym gEq x e = expConnProb (pairIntensity gNeq hsym gEq x e) := (rfl)

end LoopyGraph

/-! ### Greedy renormalisation transformation and iteration formulas -/

section GreedyRenormalisation

/-- Greedy coarse-graining map sending a loopy graph `G : Sym2 V → Bool` along a vertex aggregation
map `π : V → W`: a pair `e' : Sym2 W` is connected iff some microscopic pair `e` with
`Sym2.map π e = e'` is connected in `G`. -/
def greedyRenorm {V W : Type*} [Fintype V] (π : V → W) (G : Sym2 V → Bool) : Sym2 W → Bool :=
  let _ := Classical.decEq W
  fun e' ↦ decide (∃ e : Sym2 V, Sym2.map π e = e' ∧ G e = true)

/-- Definitional unfolding of `greedyRenorm`. -/
lemma greedyRenorm_def {V W : Type*} [Fintype V] [DecidableEq W] (π : V → W)
    (G : Sym2 V → Bool) (e' : Sym2 W) :
    greedyRenorm π G e' = decide (∃ e : Sym2 V, Sym2.map π e = e' ∧ G e = true) := by
  unfold greedyRenorm
  simp only [decide_eq_decide]

/-- Characterization of edges and self-loops in `greedyRenorm π G`. -/
@[simp, grind =]
lemma greedyRenorm_apply_eq_true {V W : Type*} [Fintype V] (π : V → W)
    (G : Sym2 V → Bool) (e' : Sym2 W) :
    greedyRenorm π G e' = true ↔ ∃ e : Sym2 V, Sym2.map π e = e' ∧ G e = true := by
  classical
  rw [greedyRenorm_def, decide_eq_true_eq]

/-- Endpoint characterization of `greedyRenorm`: `s(I, J)` is present iff there exist `i, j`
mapping to `I` and `J` (in order) whose microscopic pair `s(i, j)` is present in `G`. -/
lemma greedyRenorm_mk_eq_true {V W : Type*} [Fintype V] (π : V → W)
    (G : Sym2 V → Bool) (I J : W) :
    greedyRenorm π G s(I, J) = true ↔
      ∃ i j : V, π i = I ∧ π j = J ∧ G s(i, j) = true := by
  rw [greedyRenorm_apply_eq_true]
  constructor
  · rintro ⟨e, he, hGe⟩
    induction e using Sym2.ind with | _ i j =>
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨i, j, hi, hj, hGe⟩
    · exact ⟨j, i, hj, hi, by simpa [Sym2.eq_swap] using hGe⟩
  · rintro ⟨i, j, rfl, rfl, hG⟩
    exact ⟨s(i, j), rfl, hG⟩

/-- Functoriality of greedy aggregation under composition of vertex partitions. -/
lemma greedyRenorm_comp {U V W : Type*} [Fintype U] [Fintype V] (π₂ : V → W) (π₁ : U → V)
    (G : Sym2 U → Bool) :
    greedyRenorm π₂ (greedyRenorm π₁ G) = greedyRenorm (π₂ ∘ π₁) G := by
  ext e'
  apply Bool.eq_iff_iff.mpr
  simp only [greedyRenorm_apply_eq_true]
  constructor
  · rintro ⟨e₂, rfl, e₁, rfl, hG⟩
    exact ⟨e₁, (Sym2.map_map e₁).symm, hG⟩
  · rintro ⟨e₁, rfl, hG⟩
    exact ⟨Sym2.map π₁ e₁, Sym2.map_map e₁, e₁, rfl, hG⟩

/-- Pushforward connection probability induced on `e' : Sym2 W` by greedy aggregation of
independent connection probabilities `p : Sym2 V → unitInterval`:
`q(e') = 1 - ∏_{e : map π e = e'} (1 - p(e))`. -/
def aggConnProb {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (p : Sym2 V → unitInterval) (e' : Sym2 W) : unitInterval :=
  ⟨1 - ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), (1 - (p e : ℝ)),
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (p e).2.2)
      (fun e _ ↦ sub_le_self _ (p e).2.1)),
    sub_le_self _ (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (p e).2.2)⟩

/-- Definitional unfolding of `aggConnProb`. -/
lemma aggConnProb_def {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (p : Sym2 V → unitInterval) (e' : Sym2 W) :
    aggConnProb π p e' =
      ⟨1 - ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), (1 - (p e : ℝ)),
        sub_nonneg.mpr (Finset.prod_le_one₀ (fun e _ ↦ sub_nonneg.mpr (p e).2.2)
          (fun e _ ↦ sub_le_self _ (p e).2.1)),
        sub_le_self _ (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (p e).2.2)⟩ := (rfl)

/-- Definitional formula for `1 - (aggConnProb π p e' : ℝ)`. -/
@[simp, grind =]
lemma one_sub_aggConnProb {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (p : Sym2 V → unitInterval) (e' : Sym2 W) :
    1 - (aggConnProb π p e' : ℝ) =
      ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), (1 - (p e : ℝ)) := by
  rw [aggConnProb_def]
  dsimp only
  ring

private lemma pi_bernoulli_fib_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (π : V → W) (p : Sym2 V → unitInterval) (H : Sym2 W → Bool) :
    (Measure.pi fun e : Sym2 V ↦ bernoulliMeasure true false (p e))
        ((greedyRenorm π) ⁻¹' {H}) =
      ∏ e' : Sym2 W, bernoulliMeasure true false (aggConnProb π p e') {H e'} := by
  classical
  let e_fib : Sym2 V ≃ Σ e' : Sym2 W, {e : Sym2 V // Sym2.map π e = e'} :=
    ⟨fun e ↦ ⟨Sym2.map π e, ⟨e, rfl⟩⟩, fun s ↦ s.2.1, fun _ ↦ rfl,
      fun ⟨e', ⟨e, he⟩⟩ ↦ by subst he; rfl⟩
  let Φ : (Sym2 V → Bool) ≃ᵐ (∀ e' : Sym2 W, {e : Sym2 V // Sym2.map π e = e'} → Bool) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Σ e' : Sym2 W, {e : Sym2 V // Sym2.map π e = e'} ↦
      Bool) e_fib).trans (MeasurableEquiv.piCurry fun _ _ ↦ Bool)
  have hΦ_mp : MeasurePreserving Φ
      (Measure.pi fun e : Sym2 V ↦ bernoulliMeasure true false (p e))
      (Measure.pi fun e' : Sym2 W ↦
        Measure.pi fun e : {e : Sym2 V // Sym2.map π e = e'} ↦
          bernoulliMeasure true false (p e.1)) := by
    have h1 := measurePreserving_piCongrLeft
      (fun s : Σ e' : Sym2 W, {e : Sym2 V // Sym2.map π e = e'} ↦
        bernoulliMeasure true false (p s.2.1)) e_fib
    have h2 := TauCeti.measurePreserving_piCurry
      (fun (e' : Sym2 W) (e : {e : Sym2 V // Sym2.map π e = e'}) ↦
        bernoulliMeasure true false (p e.1))
    exact h2.comp h1
  let S (e' : Sym2 W) : Set ({e : Sym2 V // Sym2.map π e = e'} → Bool) :=
    {y | decide (∃ e, y e = true) = H e'}
  have hpre : (greedyRenorm π) ⁻¹' {H} = Φ ⁻¹' (Set.univ.pi S) := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies,
      S, Set.mem_ofPred_eq, funext_iff]
    refine forall_congr' fun e' ↦ ?_
    have hΦ_apply (e : Sym2 V) (he : Sym2.map π e = e') : Φ G e' ⟨e, he⟩ = G e := by
      have hfib : (⟨e', ⟨e, he⟩⟩ : Σ e' : Sym2 W, {e : Sym2 V // Sym2.map π e = e'}) =
          e_fib e := by
        subst he; rfl
      simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCurry, Sigma.curry]
      rw [hfib, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    have hex : (∃ e : Sym2 V, Sym2.map π e = e' ∧ G e = true) ↔
        ∃ e : {e : Sym2 V // Sym2.map π e = e'}, Φ G e' e = true := by
      constructor
      · rintro ⟨e, he, hG⟩
        exact ⟨⟨e, he⟩, by rw [hΦ_apply e he, hG]⟩
      · rintro ⟨⟨e, he⟩, hG⟩
        exact ⟨e, he, by rw [← hΦ_apply e he]; exact hG⟩
    have hdec : greedyRenorm π G e' =
        decide (∃ e : {e : Sym2 V // Sym2.map π e = e'}, Φ G e' e = true) := by
      rw [greedyRenorm_def]
      exact decide_eq_decide.mpr hex
    rw [hdec]
  rw [hpre, hΦ_mp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ (Set.toFinite _).measurableSet).nullMeasurableSet,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun e' _ ↦ ?_
  let μ_e' : Measure ({e : Sym2 V // Sym2.map π e = e'} → Bool) :=
    Measure.pi fun e ↦ bernoulliMeasure true false (p e.1)
  have hall_false : μ_e' {y | ∀ e, y e = false} =
      ENNReal.ofReal (1 - (aggConnProb π p e' : ℝ)) := by
    have hset : ({y : {e : Sym2 V // Sym2.map π e = e'} → Bool | ∀ e, y e = false}) =
        Set.univ.pi (fun _ ↦ {false}) := by
      ext y; simp
    rw [show μ_e' = Measure.pi fun e ↦ bernoulliMeasure true false (p e.1) from rfl, hset,
      Measure.pi_pi, one_sub_aggConnProb]
    have hprod : (∏ e : {e : Sym2 V // Sym2.map π e = e'},
          bernoulliMeasure true false (p e.1) {false}) =
        ∏ e : {e : Sym2 V // Sym2.map π e = e'}, ENNReal.ofReal (1 - (p e.1 : ℝ)) :=
      Finset.prod_congr rfl fun e _ ↦ by
        simpa using bernoulliMeasure_singleton_eq_ofReal (p e.1) false
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ sub_nonneg.mpr (p e.1).2.2)]
    congr 1
    refine Finset.prod_bij (fun e _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [bernoulliMeasure_singleton_eq_ofReal]
  cases hb : H e'
  · have hS : S e' = {y | ∀ e, y e = false} := by
      ext y; simp [S, hb, decide_eq_false_iff_not]
    rw [hS, hall_false]
    simp
  · have hS : S e' = ({y | ∀ e, y e = false})ᶜ := by
      ext y; simp [S, hb]
    have hprob : μ_e' (S e') = 1 - μ_e' {y | ∀ e, y e = false} := by
      rw [hS, measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ]
    rw [hprob, hall_false]
    simp only [↓reduceIte]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr (aggConnProb π p e').2.2),
      sub_sub_cancel]

/-- **Exact pushforward law under greedy aggregation**: pushing forward `loopyGraphMeasure V p`
along `greedyRenorm π` produces `loopyGraphMeasure W (aggConnProb π p)`. -/
theorem map_greedyRenorm_loopyGraphMeasure {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (π : V → W) (p : Sym2 V → unitInterval) :
    (loopyGraphMeasure V p).map (greedyRenorm π) =
      loopyGraphMeasure W (aggConnProb π p) := by
  have hm : Measurable (greedyRenorm π) := measurable_of_finite _
  refine Measure.ext_of_singleton fun H ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton H), loopyGraphMeasure_def,
    pi_bernoulli_fib_eq π p H, loopyGraphMeasure_def,
    show ({H} : Set (Sym2 W → Bool)) = Set.univ.pi (fun e' ↦ {H e'}) by
      ext G; simp [funext_iff],
    Measure.pi_pi]

/-- When connection probabilities come from nonnegative intensities `r : Sym2 V → ℝ`, greedy
aggregation preserves the exponential disconnection form `1 - exp (-∑_{e ∈ fiber} r e)`. -/
theorem aggConnProb_expConnProb {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) {r : Sym2 V → ℝ} (hr : ∀ e, 0 ≤ r e) (e' : Sym2 W) :
    aggConnProb π (fun e ↦ expConnProb (r e)) e' =
      expConnProb (∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), r e) := by
  apply Subtype.ext
  have hsum_nn : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), r e :=
    Finset.sum_nonneg fun e _ ↦ hr e
  rw [coe_expConnProb_of_nonneg hsum_nn]
  have hsub : 1 - (aggConnProb π (fun e ↦ expConnProb (r e)) e' : ℝ) =
      Real.exp (-∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), r e) := by
    rw [one_sub_aggConnProb]
    calc ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'),
          (1 - (expConnProb (r e) : ℝ))
        = ∏ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'),
            Real.exp (-r e) :=
          Finset.prod_congr rfl fun e _ ↦ by
            rw [coe_expConnProb_of_nonneg (hr e), sub_sub_cancel]
      _ = Real.exp (∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), -r e) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = e'), r e) := by
          rw [Finset.sum_neg_distrib]
  linarith

/-- Aggregated edge intensity between two blocks `I, J` under a vertex partition `π : V → W`:
`∑_{i ∈ π⁻¹(I), j ∈ π⁻¹(J)} g^{≠}(x_i, x_j)`. -/
def renormEdgeIntensity {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (x : V → ℝ) (I J : W) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun v ↦ π v = I),
    ∑ j ∈ Finset.univ.filter (fun v ↦ π v = J), gNeq (x i) (x j)

/-- Definitional unfolding of `renormEdgeIntensity`. -/
lemma renormEdgeIntensity_def {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (x : V → ℝ) (I J : W) :
    renormEdgeIntensity π gNeq x I J =
      ∑ i ∈ Finset.univ.filter (fun v ↦ π v = I),
        ∑ j ∈ Finset.univ.filter (fun v ↦ π v = J), gNeq (x i) (x j) := (rfl)

/-- Nonnegativity of `renormEdgeIntensity` when `gNeq` and `x` are nonnegative. -/
lemma renormEdgeIntensity_nonneg {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) {gNeq : ℝ → ℝ → ℝ} (hgNeq : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ gNeq a b)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (I J : W) :
    0 ≤ renormEdgeIntensity π gNeq x I J := by
  rw [renormEdgeIntensity_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hgNeq _ _ (hx i) (hx j)

/-- Aggregated self-loop intensity of a block `I` under a vertex partition `π : V → W`:
`∑_{i ∈ π⁻¹(I)} g^{=}(x_i)`. -/
def renormLoopIntensity {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gEq : ℝ → ℝ) (x : V → ℝ) (I : W) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun v ↦ π v = I), gEq (x i)

/-- Definitional unfolding of `renormLoopIntensity`. -/
lemma renormLoopIntensity_def {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gEq : ℝ → ℝ) (x : V → ℝ) (I : W) :
    renormLoopIntensity π gEq x I =
      ∑ i ∈ Finset.univ.filter (fun v ↦ π v = I), gEq (x i) := (rfl)

/-- Nonnegativity of `renormLoopIntensity` when `gEq` and `x` are nonnegative. -/
lemma renormLoopIntensity_nonneg {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) {gEq : ℝ → ℝ} (hgEq : ∀ a, 0 ≤ a → 0 ≤ gEq a)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (I : W) :
    0 ≤ renormLoopIntensity π gEq x I := by
  rw [renormLoopIntensity_def]
  exact Finset.sum_nonneg fun i _ ↦ hgEq _ (hx i)

private lemma sum_fiber_pairIntensity_ne {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ)
    (x : V → ℝ) {I J : W} (hIJ : I ≠ J) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = s(I, J)),
        pairIntensity gNeq hsym gEq x e =
      renormEdgeIntensity π gNeq x I J := by
  classical
  rw [renormEdgeIntensity_def, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij.1, hij.2]⟩
  · intro p₁ h₁ p₂ h₂ hEq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩
    · exact Prod.ext hp₁ hp₂
    · exact False.elim (hIJ (h₁.1.symm.trans (hp₁ ▸ h₂.2)))
  · intro e he
    induction e using Sym2.ind with | _ i j =>
    have hm := (Finset.mem_filter.mp he).2
    rw [Sym2.map_mk, Sym2.eq_iff] at hm
    rcases hm with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩
    · exact ⟨(j, i), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, Sym2.eq_swap⟩
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hne : i ≠ j := fun heq ↦ hIJ (hij.1.symm.trans (heq ▸ hij.2))
    exact (pairIntensity_mk_of_ne gNeq hsym gEq x hne).symm

private lemma sum_fiber_pairIntensity_diag {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ)
    (x : V → ℝ) (I : W) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = s(I, I)),
        pairIntensity gNeq hsym gEq x e =
      (renormEdgeIntensity π gNeq x I I + renormLoopIntensity π gEq x I) / 2 := by
  classical
  let A := Finset.univ.filter (fun v : V ↦ π v = I)
  let F := Finset.univ.filter (fun e : Sym2 V ↦ Sym2.map π e = s(I, I))
  have hF_eq : ∀ e : Sym2 V, e ∈ F ↔ ∀ v ∈ e, v ∈ A := fun e ↦ by
    induction e using Sym2.ind with | _ i j =>
    simp [F, A]
  have htwo : 2 * ∑ e ∈ F, pairIntensity gNeq hsym gEq x e =
      ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then gNeq (x p.1) (x p.1) + gEq (x p.1)
        else gNeq (x p.1) (x p.2)) := by
    let φ : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
    rw [← Finset.sum_fiberwise_of_maps_to (s := A ×ˢ A) (t := F) (g := φ)
      (fun p hp ↦ (hF_eq s(p.1, p.2)).mpr (fun v hv ↦ by
        simp only [Finset.mem_product] at hp
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact hp.1; exact hp.2]))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ i j =>
    have hmem := (hF_eq s(i, j)).mp he
    have hiA : i ∈ A := hmem i (Sym2.mem_mk_left i j)
    have hjA : j ∈ A := hmem j (Sym2.mem_mk_right i j)
    by_cases hij : i = j
    · subst hij
      have hfib : (A ×ˢ A).filter (fun p ↦ φ p = s(i, i)) = {(i, i)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, φ, Sym2.eq_iff,
          Prod.ext_iff]
        constructor
        · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨⟨hiA, hiA⟩, Or.inl ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.sum_singleton, pairIntensity_diag]
      simp only [↓reduceIte]
      ring
    · have hji : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
      have hfib : (A ×ˢ A).filter (fun p ↦ φ p = s(i, j)) = {(i, j), (j, i)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, φ, Sym2.eq_iff, Prod.ext_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hiA, hjA⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hjA, hiA⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfib, Finset.sum_pair hji, pairIntensity_mk_of_ne gNeq hsym gEq x hij]
      have hji' : j ≠ i := fun h ↦ hij h.symm
      simp only [hij, ↓reduceIte, hji', hsym (x j) (x i)]
      ring
  have hrhs : (∑ p ∈ A ×ˢ A, if p.1 = p.2 then gNeq (x p.1) (x p.1) + gEq (x p.1)
        else gNeq (x p.1) (x p.2)) =
      renormEdgeIntensity π gNeq x I I + renormLoopIntensity π gEq x I := by
    have hsplit : (fun p : V × V ↦ if p.1 = p.2 then gNeq (x p.1) (x p.1) + gEq (x p.1)
          else gNeq (x p.1) (x p.2)) =
        fun p : V × V ↦ gNeq (x p.1) (x p.2) + if p.1 = p.2 then gEq (x p.1) else 0 := by
      ext p; split_ifs with h
      · rw [h]
      · ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_product, ← renormEdgeIntensity_def]
    congr 1
    rw [renormLoopIntensity_def, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_ite_eq, ite_eq_left hi]
  linarith

/-- Level-`ℓ` block aggregation map sending `i : Fin (m ^ L)` to its block index
`i.val / m ^ ℓ : Fin (m ^ (L - ℓ))`. -/
def blockAgg (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (i : Fin (m ^ L)) :
    Fin (m ^ (L - ℓ)) :=
  ⟨i.val / m ^ ℓ, by
    have hm_pos : 0 < m := by omega
    have hdiv : (m ^ ℓ) * (m ^ (L - ℓ)) = m ^ L := by
      rw [← pow_add, Nat.add_sub_of_le hℓ]
    rw [Nat.div_lt_iff_lt_mul (pow_pos hm_pos ℓ)]
    rw [mul_comm, hdiv]
    exact i.isLt⟩

/-- Evaluation of `blockAgg` on `.val`. -/
@[simp, grind =]
lemma val_blockAgg (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (i : Fin (m ^ L)) :
    (blockAgg m L ℓ hℓ hm i).val = i.val / m ^ ℓ := (rfl)

/-- Composition of one-step `blockAgg` agrees with `blockAgg` at `ℓ + 1`. -/
lemma blockAgg_succ_eq_comp (m L ℓ : ℕ) (hℓ1 : ℓ + 1 ≤ L) (hm : 2 ≤ m) :
    blockAgg m L (ℓ + 1) hℓ1 hm =
      (blockAgg m (L - ℓ) 1 (Nat.le_sub_of_add_le' hℓ1) hm) ∘
        blockAgg m L ℓ (Nat.le_of_succ_le hℓ1) hm := by
  ext i
  simp [Nat.div_div_eq_div_mul, pow_succ]

/-- Iterated greedy renormalisation `G^{(ℓ)}` at scale `ℓ ≤ L` on `N = m ^ L` vertices. -/
def greedyRenormIter (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (G : Sym2 (Fin (m ^ L)) → Bool) : Sym2 (Fin (m ^ (L - ℓ))) → Bool :=
  greedyRenorm (blockAgg m L ℓ hℓ hm) G

/-- Definitional unfolding of `greedyRenormIter`. -/
lemma greedyRenormIter_def (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (G : Sym2 (Fin (m ^ L)) → Bool) :
    greedyRenormIter m L ℓ hℓ hm G = greedyRenorm (blockAgg m L ℓ hℓ hm) G := (rfl)

/-- One-step iteration identity `G^{(ℓ + 1)} = G^{(ℓ), (1)}` (Section 2.1). -/
lemma greedyRenormIter_succ (m L ℓ : ℕ) (hℓ1 : ℓ + 1 ≤ L) (hm : 2 ≤ m)
    (G : Sym2 (Fin (m ^ L)) → Bool) :
    greedyRenormIter m L (ℓ + 1) hℓ1 hm G =
      greedyRenorm (blockAgg m (L - ℓ) 1 (Nat.le_sub_of_add_le' hℓ1) hm)
        (greedyRenormIter m L ℓ (Nat.le_of_succ_le hℓ1) hm G) := by
  rw [greedyRenormIter_def, greedyRenormIter_def, greedyRenorm_comp,
    ← blockAgg_succ_eq_comp m L ℓ hℓ1 hm]

/-- Cardinality of every level-`ℓ` block `(Finset.univ.filter (fun v ↦ blockAgg m L ℓ ... v = I))`
equals `m ^ ℓ`. -/
lemma card_blockAgg_fiber (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (I : Fin (m ^ (L - ℓ))) :
    (Finset.univ.filter (fun v : Fin (m ^ L) ↦ blockAgg m L ℓ hℓ hm v = I)).card = m ^ ℓ := by
  have hm_pos : 0 < m ^ ℓ := pow_pos (by omega) ℓ
  have hpow : m ^ ℓ * m ^ (L - ℓ) = m ^ L := by rw [← pow_add, Nat.add_sub_of_le hℓ]
  have hlt : ∀ k : Fin (m ^ ℓ), I.val * m ^ ℓ + k.val < m ^ L := fun k ↦ calc
    I.val * m ^ ℓ + k.val < I.val * m ^ ℓ + m ^ ℓ := Nat.add_lt_add_left k.isLt _
    _ = (I.val + 1) * m ^ ℓ := by ring
    _ ≤ m ^ (L - ℓ) * m ^ ℓ := Nat.mul_le_mul_right _ I.isLt
    _ = m ^ L := by rw [mul_comm, hpow]
  refine (Finset.card_bij (fun k _ ↦ (⟨I.val * m ^ ℓ + k.val, hlt k⟩ : Fin (m ^ L)))
    ?_ ?_ ?_).symm.trans (Finset.card_fin (m ^ ℓ))
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, val_blockAgg]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt k.isLt, zero_add]
  · intro k₁ _ k₂ _ h
    have hv := congrArg Fin.val h
    dsimp only at hv
    exact Fin.ext (Nat.add_left_cancel hv)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, val_blockAgg] at hv
    refine ⟨⟨v.val % m ^ ℓ, Nat.mod_lt _ hm_pos⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    rw [← hv, mul_comm, Nat.div_add_mod]

/-- Aggregated pair connection probabilities after pushing forward `connProbOfIntensity` along
any vertex partition `π : V → W`. -/
def renormConnProb {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ)
    (x : V → ℝ) (e' : Sym2 W) : unitInterval :=
  Sym2.lift ⟨fun I J ↦
    if I = J then
      expConnProb ((renormEdgeIntensity π gNeq x I I + renormLoopIntensity π gEq x I) / 2)
    else expConnProb (renormEdgeIntensity π gNeq x I J),
    fun I J ↦ by
      by_cases hIJ : I = J
      · subst hIJ; simp
      · have hJI : J ≠ I := fun h ↦ hIJ h.symm
        simp only [hIJ, ↓reduceIte, hJI, renormEdgeIntensity_def]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          hsym (x i) (x j)⟩ e'

/-- Off-diagonal evaluation of `renormConnProb`. -/
lemma renormConnProb_mk_of_ne {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ)
    (x : V → ℝ) {I J : W} (hIJ : I ≠ J) :
    renormConnProb π gNeq hsym gEq x s(I, J) =
      expConnProb (renormEdgeIntensity π gNeq x I J) := by
  simp [renormConnProb, hIJ]

/-- Diagonal self-loop evaluation of `renormConnProb`. -/
@[simp]
lemma renormConnProb_diag {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ)
    (x : V → ℝ) (I : W) :
    renormConnProb π gNeq hsym gEq x s(I, I) =
      expConnProb ((renormEdgeIntensity π gNeq x I I + renormLoopIntensity π gEq x I) / 2) := by
  simp [renormConnProb]

/-- **General renormalisation law**: pushing forward `loopyGraphMeasure V` with connection
functions `(gNeq, gEq)` along `greedyRenorm π` yields `loopyGraphMeasure W (renormConnProb ...)`.
-/
theorem map_greedyRenorm_connProbOfIntensity {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (π : V → W) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ)
    (hgNeq : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ gNeq a b) (hgEq : ∀ a, 0 ≤ a → 0 ≤ gEq a)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (loopyGraphMeasure V (connProbOfIntensity gNeq hsym gEq x)).map (greedyRenorm π) =
      loopyGraphMeasure W (renormConnProb π gNeq hsym gEq x) := by
  rw [map_greedyRenorm_loopyGraphMeasure]
  congr 1
  funext e'
  rw [show connProbOfIntensity gNeq hsym gEq x =
    fun e ↦ expConnProb (pairIntensity gNeq hsym gEq x e) from rfl]
  rw [aggConnProb_expConnProb _ (pairIntensity_nonneg gNeq hsym gEq hgNeq hgEq hx)]
  induction e' using Sym2.ind with | _ I J =>
  by_cases hIJ : I = J
  · subst hIJ
    rw [renormConnProb_diag]
    exact congrArg expConnProb (sum_fiber_pairIntensity_diag _ gNeq hsym gEq x I)
  · rw [renormConnProb_mk_of_ne _ _ _ _ _ hIJ]
    exact congrArg expConnProb (sum_fiber_pairIntensity_ne _ gNeq hsym gEq x hIJ)

/-- **Iterated renormalisation law**: pushing forward `loopyGraphMeasure (Fin (m ^ L))` with
connection functions `(gNeq, gEq)` along `greedyRenormIter m L ℓ` gives `loopyGraphMeasure` on
`Fin (m ^ (L - ℓ))` with aggregated intensities `renormEdgeIntensity` and `renormLoopIntensity`. -/
theorem map_greedyRenormIter_loopyGraphMeasure (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ)
    (hgNeq : ∀ a b, 0 ≤ a → 0 ≤ b → 0 ≤ gNeq a b) (hgEq : ∀ a, 0 ≤ a → 0 ≤ gEq a)
    {x : Fin (m ^ L) → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (loopyGraphMeasure (Fin (m ^ L)) (connProbOfIntensity gNeq hsym gEq x)).map
        (greedyRenormIter m L ℓ hℓ hm) =
      loopyGraphMeasure (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm) gNeq hsym gEq x) :=
  map_greedyRenorm_connProbOfIntensity (blockAgg m L ℓ hℓ hm) gNeq hsym gEq hgNeq hgEq hx

end GreedyRenormalisation

end Papers.arxiv_2607_12459
