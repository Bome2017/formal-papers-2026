module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.GraphMinor.TreeAttachment
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_40077.Bellman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Rooted Plane-Oriented Growing Trees, Matchings, and Randomized Policies

Formalizes the rooted plane-oriented convention of Gałązka and Wdowicka
(`arXiv:2609.40077v1`): `PlaneTreeHistory`, `SimpleGraph.IsTree` trees `planeTreeGraph`, weights
`planeWeight`, `PlaneGrowthLaw`/`PMF` laws, `finTvDist`, `SimpleGraph.Subgraph.IsMatching` online
matchings, and `PlaneRandOnlinePolicy` with `planeOptOn`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Rooted plane-oriented tree histories, projections, and equivalences -/

/-- Observed history of a rooted plane-oriented tree at vertex count `t` (starting at `t = 1`). -/
@[expose] def PlaneTreeHistory : ℕ → Type
  | 0 | 1 => PUnit.{1}
  | s + 2 => PlaneTreeHistory (s + 1) × Fin (s + 1)
instance instDecidableEqPlaneTreeHistory : ∀ t, DecidableEq (PlaneTreeHistory t)
  | 0 | 1 => inferInstanceAs (DecidableEq PUnit.{1})
  | s + 2 => have := instDecidableEqPlaneTreeHistory (s + 1)
    inferInstanceAs (DecidableEq (PlaneTreeHistory (s + 1) × Fin (s + 1)))
instance instFintypePlaneTreeHistory : ∀ t, Fintype (PlaneTreeHistory t)
  | 0 | 1 => inferInstanceAs (Fintype PUnit.{1})
  | s + 2 => have := instFintypePlaneTreeHistory (s + 1)
    inferInstanceAs (Fintype (PlaneTreeHistory (s + 1) × Fin (s + 1)))
/-- Canonical default history in `PlaneTreeHistory t`, attaching every arrival to `0`. -/
def defaultPlaneTreeHistory : ∀ t, PlaneTreeHistory t
  | 0 | 1 => PUnit.unit
  | s + 2 => (defaultPlaneTreeHistory (s + 1), ⟨0, Nat.succ_pos _⟩)
instance instInhabitedPlaneTreeHistory (t : ℕ) : Inhabited (PlaneTreeHistory t) :=
  ⟨defaultPlaneTreeHistory t⟩
/-- Initial single-root plane tree history at time `1`. -/
@[expose] def initPlaneHistory : PlaneTreeHistory 1 := PUnit.unit
instance instUniquePlaneTreeHistoryOne : Unique (PlaneTreeHistory 1) :=
  ⟨⟨initPlaneHistory⟩, fun x ↦ by cases x; rfl⟩
theorem planeTreeHistory_one_eq_initPlaneHistory (h : PlaneTreeHistory 1) :
    h = initPlaneHistory := Subsingleton.elim h initPlaneHistory
/-- Extend a plane tree history at time `t` by attaching vertex `t` to parent `p : Fin t`. -/
@[expose] def extendPlaneHistory : ∀ {t : ℕ}, PlaneTreeHistory t → Fin t → PlaneTreeHistory (t + 1)
  | 0, _, p => p.elim0
  | 1, h, p | _ + 2, h, p => (h, p)
/-- Prefix history at time `t` obtained by dropping the arrival at step `t → t + 1`. -/
@[expose] def planePrevHistory : ∀ {t : ℕ}, PlaneTreeHistory (t + 1) → PlaneTreeHistory t
  | 0, _ => PUnit.unit
  | 1, h | _ + 2, h => h.1
/-- Parent chosen at step `t → t + 1` for `1 ≤ t`. -/
@[expose] def planeLastParent : ∀ {t : ℕ}, 1 ≤ t → PlaneTreeHistory (t + 1) → Fin t
  | 0, ht, _ => (Nat.not_succ_le_zero 0 ht).elim
  | 1, _, h | _ + 2, _, h => h.2
@[simp] theorem planePrevHistory_extendPlaneHistory {t : ℕ} (h : PlaneTreeHistory t)
    (p : Fin t) : planePrevHistory (extendPlaneHistory h p) = h := by
  cases t with | zero => exact p.elim0 | succ s => cases s <;> rfl
@[simp] theorem planeLastParent_extendPlaneHistory {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) (p : Fin t) : planeLastParent ht (extendPlaneHistory h p) = p := by
  cases t with | zero => exact (Nat.not_succ_le_zero 0 ht).elim | succ s => cases s <;> rfl
@[simp] theorem extendPlaneHistory_planePrevHistory_planeLastParent {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory (t + 1)) :
    extendPlaneHistory (planePrevHistory h) (planeLastParent ht h) = h := by
  cases t with | zero => exact (Nat.not_succ_le_zero 0 ht).elim | succ s => cases s <;> rfl
/-- Step equivalence `PlaneTreeHistory (t + 1) ≃ PlaneTreeHistory t × Fin t` for `1 ≤ t`. -/
def planeTreeHistorySuccEquiv {t : ℕ} (ht : 1 ≤ t) :
    PlaneTreeHistory (t + 1) ≃ PlaneTreeHistory t × Fin t where
  toFun h := (planePrevHistory h, planeLastParent ht h)
  invFun hp := extendPlaneHistory hp.1 hp.2
  left_inv h := extendPlaneHistory_planePrevHistory_planeLastParent ht h
  right_inv hp := by ext <;> simp
theorem planeTreeHistorySuccEquiv_apply {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory (t + 1)) :
    planeTreeHistorySuccEquiv ht h = (planePrevHistory h, planeLastParent ht h) := by rfl
@[simp] theorem planeTreeHistorySuccEquiv_extendPlaneHistory {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) (p : Fin t) :
    planeTreeHistorySuccEquiv ht (extendPlaneHistory h p) = (h, p) := by
  simp [planeTreeHistorySuccEquiv_apply]
@[simp] theorem planeTreeHistorySuccEquiv_symm_apply {t : ℕ} (ht : 1 ≤ t)
    (hp : PlaneTreeHistory t × Fin t) :
    (planeTreeHistorySuccEquiv ht).symm hp = extendPlaneHistory hp.1 hp.2 := by rfl
/-- Recursion principle on `PlaneTreeHistory t` for `1 ≤ t`. -/
def planeTreeHistoryRec {motive : ∀ {t : ℕ}, PlaneTreeHistory t → Sort*}
    (base : motive initPlaneHistory) (step : ∀ {t : ℕ} (_ : 1 ≤ t) (h : PlaneTreeHistory t)
      (p : Fin t), motive h → motive (extendPlaneHistory h p)) :
    ∀ {t : ℕ} (_ : 1 ≤ t) (h : PlaneTreeHistory t), motive h
  | 0, ht, _ => (Nat.not_succ_le_zero 0 ht).elim
  | 1, _, h => Subsingleton.elim initPlaneHistory h ▸ base
  | _ + 2, _, h => (extendPlaneHistory_planePrevHistory_planeLastParent (by omega) h) ▸
      step (by omega) (planePrevHistory h) (planeLastParent (by omega) h)
        (planeTreeHistoryRec base step (by omega) (planePrevHistory h))

/-! ### 2. Underlying tree simple graph, child counts, degrees, and plane weights -/

/-- The underlying labelled simple graph on `Fin t` generated by a plane tree history `h`. -/
@[expose] def planeTreeGraph : ∀ {t : ℕ}, PlaneTreeHistory t → SimpleGraph (Fin t)
  | 0, _ | 1, _ => ⊥
  | _ + 2, (h, p) => extendTreeGraph (planeTreeGraph h) p
instance instDecidableRelPlaneTreeGraphAdj : ∀ {t : ℕ} (h : PlaneTreeHistory t),
    DecidableRel (planeTreeGraph h).Adj
  | 0, _ | 1, _ => fun _ _ ↦ inferInstanceAs (Decidable False)
  | _ + 2, (h, p) => have := instDecidableRelPlaneTreeGraphAdj h
    instDecidableRelExtendTreeGraphAdj (planeTreeGraph h) p
@[simp] theorem planeTreeGraph_one (h : PlaneTreeHistory 1) : planeTreeGraph h = ⊥ := rfl
theorem planeTreeGraph_initPlaneHistory : planeTreeGraph initPlaneHistory = ⊥ := rfl
@[simp] theorem planeTreeGraph_extendPlaneHistory {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t)
    (p : Fin t) :
    planeTreeGraph (extendPlaneHistory h p) = extendTreeGraph (planeTreeGraph h) p := by
  cases t with | zero => exact (Nat.not_succ_le_zero 0 ht).elim | succ s => cases s <;> rfl
/-- Every `h : PlaneTreeHistory t` (`1 ≤ t`) induces a `SimpleGraph.IsTree` on `Fin t`. -/
theorem isTree_planeTreeGraph {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t) :
    (planeTreeGraph h).IsTree :=
  planeTreeHistoryRec (motive := fun {_} hs ↦ (planeTreeGraph hs).IsTree)
    (planeTreeGraph_initPlaneHistory ▸ SimpleGraph.IsTree.of_subsingleton)
    (fun hs h' p ih ↦ (planeTreeGraph_extendPlaneHistory hs h' p).symm ▸
      isTree_extendTreeGraph ih p) ht h
/-- Number of children `d_t^+(v)` of vertex `v : Fin t` in a rooted plane tree history `h`. -/
def childCount : ∀ {t : ℕ}, PlaneTreeHistory t → Fin t → ℕ
  | 0, _, v => v.elim0
  | 1, _, _ => 0
  | _ + 2, (h, p), v => Fin.lastCases 0 (fun u ↦ childCount h u + if u = p then 1 else 0) v
@[simp] theorem childCount_one (h : PlaneTreeHistory 1) (v : Fin 1) : childCount h v = 0 := by rfl
theorem childCount_initPlaneHistory (v : Fin 1) : childCount initPlaneHistory v = 0 :=
  childCount_one initPlaneHistory v
@[simp] theorem childCount_extendPlaneHistory_last {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t)
    (p : Fin t) : childCount (extendPlaneHistory h p) (Fin.last t) = 0 := by
  cases t with
  | zero => omega
  | succ s => cases s <;> exact @Fin.lastCases_last _ (fun _ ↦ ℕ) 0 _
@[simp] theorem childCount_extendPlaneHistory_castSucc {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) (p u : Fin t) :
    childCount (extendPlaneHistory h p) u.castSucc = childCount h u + if u = p then 1 else 0 := by
  cases t with
  | zero => omega
  | succ s => cases s <;> exact @Fin.lastCases_castSucc _ (fun _ ↦ ℕ) 0 _ u
private lemma degree_extendTreeGraph_last {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (p : Fin m) : (extendTreeGraph G p).degree (Fin.last m) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (extendTreeGraph G p).neighborFinset
      (Fin.last m) = {p.castSucc} from by
    ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact Fin.lastCases (by simp [(Fin.castSucc_lt_last p).ne.symm])
      (fun _ ↦ by simp [Fin.castSucc_inj]) v, Finset.card_singleton]
private lemma degree_extendTreeGraph_castSucc {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (p u : Fin m) :
    (extendTreeGraph G p).degree u.castSucc = G.degree u + if u = p then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hnot : Fin.last m ∉ (G.neighborFinset u).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun x _ ↦ (Fin.castSucc_lt_last x).ne
  rw [show (extendTreeGraph G p).neighborFinset u.castSucc = if u = p then
      insert (Fin.last m) ((G.neighborFinset u).map Fin.castSuccEmb)
    else (G.neighborFinset u).map Fin.castSuccEmb from by
    ext v; rw [SimpleGraph.mem_neighborFinset]
    induction v using Fin.lastCases <;> by_cases hup : u = p <;> simp [hup, hnot]]
  split_ifs <;> simp [Finset.card_insert_of_notMem, hnot]
private lemma planeDegree_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) (v : V) :
    G₁.degree v = G₂.degree v := by subst hG; convert rfl
/-- Simple-graph degree of `v` in `planeTreeGraph h`: `childCount h v + if v = 0 then 0 else 1`. -/
theorem planeTreeGraph_degree_eq {t : ℕ} [NeZero t] (h : PlaneTreeHistory t) (v : Fin t) :
    (planeTreeGraph h).degree v = childCount h v + if v = 0 then 0 else 1 := by
  have hdeg := planeTreeHistoryRec (motive := fun {m} hm ↦ ∀ x : Fin m,
      (planeTreeGraph hm).degree x = childCount hm x + if (x : ℕ) = 0 then 0 else 1)
    (fun x ↦ by rw [planeDegree_eq_of_eq planeTreeGraph_initPlaneHistory x,
      childCount_initPlaneHistory]; obtain rfl : x = 0 := Fin.eq_zero x; decide)
    (fun {m} hm h' p ih x ↦ by
      rw [planeDegree_eq_of_eq (planeTreeGraph_extendPlaneHistory hm h' p) x]
      refine Fin.lastCases (by rw [degree_extendTreeGraph_last,
        childCount_extendPlaneHistory_last hm]; simp [show m ≠ 0 by omega])
        (fun u ↦ by rw [degree_extendTreeGraph_castSucc, childCount_extendPlaneHistory_castSucc hm,
          ih u, Fin.val_castSucc]; omega) x) (Nat.pos_of_neZero t) h v
  rw [hdeg]; simp only [Fin.ext_iff, Fin.val_zero]
/-- Plane-oriented attachment weight `w_t(v) = 1 + d_t^+(v)` of vertex `v : Fin t`. -/
def planeWeight {t : ℕ} (h : PlaneTreeHistory t) (v : Fin t) : ℕ := 1 + childCount h v
theorem planeWeight_eq_one_add_childCount {t : ℕ} (h : PlaneTreeHistory t) (v : Fin t) :
    planeWeight h v = 1 + childCount h v := by rfl
@[simp] theorem planeWeight_one (h : PlaneTreeHistory 1) (v : Fin 1) : planeWeight h v = 1 := by
  rw [planeWeight_eq_one_add_childCount, childCount_one]
theorem planeWeight_initPlaneHistory (v : Fin 1) : planeWeight initPlaneHistory v = 1 :=
  planeWeight_one initPlaneHistory v
@[simp] theorem planeWeight_extendPlaneHistory_last {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t)
    (p : Fin t) : planeWeight (extendPlaneHistory h p) (Fin.last t) = 1 := by
  rw [planeWeight_eq_one_add_childCount, childCount_extendPlaneHistory_last ht]
@[simp] theorem planeWeight_extendPlaneHistory_castSucc {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) (p u : Fin t) :
    planeWeight (extendPlaneHistory h p) u.castSucc = planeWeight h u + if u = p then 1 else 0 := by
  simp only [planeWeight_eq_one_add_childCount, childCount_extendPlaneHistory_castSucc ht]; omega
theorem planeWeight_pos {t : ℕ} (_ht : 1 ≤ t) (h : PlaneTreeHistory t) (v : Fin t) :
    1 ≤ planeWeight h v := by rw [planeWeight_eq_one_add_childCount]; omega
theorem planeWeight_le {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t) (v : Fin t) :
    planeWeight h v ≤ t :=
  planeTreeHistoryRec (motive := fun {s} hs ↦ ∀ w : Fin s, planeWeight hs w ≤ s)
    (fun _ ↦ by simp) (fun {s} hs _ p ih w ↦ Fin.lastCases (by simp [hs]) (fun u ↦ by
      have := ih u; simp only [planeWeight_extendPlaneHistory_castSucc hs]; split_ifs <;> omega) w)
    ht h v
/-- The sum of plane attachment weights `∑_v w_t(v)` at time `t ≥ 1` equals `2 * t - 1`. -/
theorem sum_planeWeight {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t) :
    ∑ v : Fin t, planeWeight h v = 2 * t - 1 := by
  refine planeTreeHistoryRec (motive := fun {s} hs ↦ ∑ w : Fin s, planeWeight hs w = 2 * s - 1)
    (by simp) (fun {s} hs _ _ ih ↦ ?_) ht h
  rw [Fin.sum_univ_castSucc, planeWeight_extendPlaneHistory_last hs]
  simp [planeWeight_extendPlaneHistory_castSucc hs, Finset.sum_add_distrib, ih]; omega

/-! ### 3. Plane growth laws, `IsProbDist`/`PMF` bridges, and cumulative TV error -/

/-- Exogenous growth law on rooted plane-oriented tree histories (`t ≥ 1`). -/
structure PlaneGrowthLaw where
  /-- Conditional probability that vertex `t + 1` attaches to parent `v : Fin t` given `h`. -/
  parentProb : ∀ (t : ℕ), PlaneTreeHistory t → Fin t → ℝ
  /-- Conditional parent probabilities are nonnegative for `1 ≤ t`. -/
  parentProb_nonneg : ∀ {t : ℕ}, 1 ≤ t → ∀ (h : PlaneTreeHistory t) (v : Fin t),
    0 ≤ parentProb t h v
  /-- Conditional parent probabilities sum to `1` for `1 ≤ t`. -/
  sum_parentProb : ∀ {t : ℕ}, 1 ≤ t → ∀ (h : PlaneTreeHistory t),
    ∑ v : Fin t, parentProb t h v = 1
namespace PlaneGrowthLaw
theorem parentProb_le_one (P : PlaneGrowthLaw) {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t)
    (v : Fin t) : P.parentProb t h v ≤ 1 := by
  rw [← P.sum_parentProb ht h]
  exact Finset.single_le_sum (fun u _ ↦ P.parentProb_nonneg ht h u) (Finset.mem_univ v)
theorem isProbDist_parentProb (P : PlaneGrowthLaw) {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t) :
    ProbabilityTheory.IsProbDist (P.parentProb t h) :=
  ⟨P.parentProb_nonneg ht h, P.sum_parentProb ht h⟩
/-- Canonical `PMF (Fin t)` induced by `P.parentProb t h`. -/
noncomputable def parentPMF (P : PlaneGrowthLaw) {t : ℕ} (ht : 1 ≤ t) (h : PlaneTreeHistory t) :
    PMF (Fin t) := (P.isProbDist_parentProb ht h).toPMF
@[simp] theorem toProbDist_parentPMF (P : PlaneGrowthLaw) {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) : (P.parentPMF ht h).toProbDist = P.parentProb t h :=
  (P.isProbDist_parentProb ht h).toProbDist_toPMF
/-- Induced path probability of observing `h : PlaneTreeHistory t` under `P : PlaneGrowthLaw`. -/
def histProb (P : PlaneGrowthLaw) : ∀ {t : ℕ}, PlaneTreeHistory t → ℝ
  | 0, _ | 1, _ => 1
  | s + 2, (h, p) => P.histProb h * P.parentProb (s + 1) h p
@[simp] theorem histProb_one (P : PlaneGrowthLaw) (h : PlaneTreeHistory 1) :
    P.histProb h = 1 := by rfl
theorem histProb_init (P : PlaneGrowthLaw) : P.histProb initPlaneHistory = 1 :=
  P.histProb_one initPlaneHistory
@[simp] theorem histProb_extendPlaneHistory {t : ℕ} (ht : 1 ≤ t) (P : PlaneGrowthLaw)
    (h : PlaneTreeHistory t) (p : Fin t) :
    P.histProb (extendPlaneHistory h p) = P.histProb h * P.parentProb t h p := by
  cases t with | zero => omega | succ s => cases s <;> rfl
theorem histProb_nonneg : ∀ {t : ℕ} (P : PlaneGrowthLaw) (h : PlaneTreeHistory t), 0 ≤ P.histProb h
  | 0, _, _ | 1, _, _ => zero_le_one
  | _ + 2, P, (h, p) => mul_nonneg (histProb_nonneg P h) (P.parentProb_nonneg (by omega) h p)
end PlaneGrowthLaw
@[simp] theorem sum_planeHistProb {t : ℕ} (P : PlaneGrowthLaw) :
    ∑ h : PlaneTreeHistory t, P.histProb h = 1 := match t with
  | 0 | 1 => by change ∑ _ : PUnit.{1}, (1 : ℝ) = 1; simp
  | s + 2 => by
    rw [Fintype.sum_equiv (planeTreeHistorySuccEquiv (by omega : 1 ≤ s + 1)) _
      (fun hp ↦ P.histProb (extendPlaneHistory hp.1 hp.2))
      (fun h ↦ by simp [planeTreeHistorySuccEquiv_apply])]
    simp [PlaneGrowthLaw.histProb_extendPlaneHistory (by omega : 1 ≤ s + 1),
      Fintype.sum_prod_type, ← Finset.mul_sum, P.sum_parentProb (by omega : 1 ≤ s + 1),
      sum_planeHistProb (t := s + 1) P]
namespace PlaneGrowthLaw
theorem isProbDist_histProb (P : PlaneGrowthLaw) (t : ℕ) :
    ProbabilityTheory.IsProbDist (P.histProb (t := t)) :=
  ⟨fun h ↦ P.histProb_nonneg h, sum_planeHistProb P⟩
/-- Canonical `PMF (PlaneTreeHistory t)` induced by `P : PlaneGrowthLaw`. -/
noncomputable def histPMF (P : PlaneGrowthLaw) (t : ℕ) : PMF (PlaneTreeHistory t) :=
  (P.isProbDist_histProb t).toPMF
@[simp] theorem toProbDist_histPMF (P : PlaneGrowthLaw) (t : ℕ) :
    (P.histPMF t).toProbDist = P.histProb := (P.isProbDist_histProb t).toProbDist_toPMF
/-- Finite-horizon expectation under `P : PlaneGrowthLaw`. -/
noncomputable def expect (P : PlaneGrowthLaw) {t : ℕ} (f : PlaneTreeHistory t → ℝ) : ℝ :=
  ∑ h : PlaneTreeHistory t, P.histProb h * f h
theorem expect_def (P : PlaneGrowthLaw) {t : ℕ} (f : PlaneTreeHistory t → ℝ) :
    P.expect f = ∑ h : PlaneTreeHistory t, P.histProb h * f h := by rfl
@[simp] theorem expect_const (P : PlaneGrowthLaw) {t : ℕ} (c : ℝ) :
    P.expect (fun _ : PlaneTreeHistory t ↦ c) = c := by simp [expect_def, ← Finset.sum_mul]
theorem expect_zero (P : PlaneGrowthLaw) {t : ℕ} :
    P.expect (fun _ : PlaneTreeHistory t ↦ (0 : ℝ)) = 0 := P.expect_const 0
@[simp] theorem expect_one (P : PlaneGrowthLaw) (f : PlaneTreeHistory 1 → ℝ) :
    P.expect f = f initPlaneHistory := by
  simp [expect_def, planeTreeHistory_one_eq_initPlaneHistory]
theorem expect_add (P : PlaneGrowthLaw) {t : ℕ} (f g : PlaneTreeHistory t → ℝ) :
    P.expect (fun h ↦ f h + g h) = P.expect f + P.expect g := by
  simp only [expect_def, mul_add, Finset.sum_add_distrib]
theorem expect_nonneg (P : PlaneGrowthLaw) {t : ℕ} {f : PlaneTreeHistory t → ℝ}
    (hf : ∀ h, 0 ≤ f h) : 0 ≤ P.expect f :=
  Finset.sum_nonneg fun h _ ↦ mul_nonneg (P.histProb_nonneg h) (hf h)
theorem expect_succ {t : ℕ} (ht : 1 ≤ t) (P : PlaneGrowthLaw) (f : PlaneTreeHistory (t + 1) → ℝ) :
    P.expect f = P.expect (fun h : PlaneTreeHistory t ↦
      ∑ p : Fin t, P.parentProb t h p * f (extendPlaneHistory h p)) := by
  rw [expect_def, expect_def, Fintype.sum_equiv (planeTreeHistorySuccEquiv ht) _
      (fun hp ↦ P.histProb (extendPlaneHistory hp.1 hp.2) * f (extendPlaneHistory hp.1 hp.2))
      (fun h ↦ by simp [planeTreeHistorySuccEquiv_apply])]
  simp only [histProb_extendPlaneHistory ht, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ by rw [Finset.mul_sum]; simp_rw [mul_assoc]
end PlaneGrowthLaw
/-- Bridge relating `finTvDist` of conditional plane parent laws to `MeasureTheory.tvDist`. -/
theorem finTvDist_planeParentPMF_eq_half_tvDist (P Q : PlaneGrowthLaw) {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) [MeasurableSpace (Fin t)] [MeasurableSingletonClass (Fin t)] :
    ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h) = (1 / 2 : ℝ) *
      MeasureTheory.tvDist (P.parentPMF ht h).toMeasure (Q.parentPMF ht h).toMeasure := by
  rw [← P.toProbDist_parentPMF ht h, ← Q.toProbDist_parentPMF ht h]
  exact ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist (P.parentPMF ht h) (Q.parentPMF ht h)
/-- Cumulative expected conditional total-variation error across steps `1 ≤ t < n`. -/
noncomputable def planeCumTVError (n : ℕ) (P Q : PlaneGrowthLaw) : ℝ :=
  ∑ t ∈ Finset.Ico 1 n, P.expect (fun h : PlaneTreeHistory t ↦
    ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h))
theorem planeCumTVError_def (n : ℕ) (P Q : PlaneGrowthLaw) : planeCumTVError n P Q =
    ∑ t ∈ Finset.Ico 1 n, P.expect (fun h : PlaneTreeHistory t ↦
      ProbabilityTheory.finTvDist (P.parentProb t h) (Q.parentProb t h)) := by rfl
theorem planeCumTVError_nonneg (n : ℕ) (P Q : PlaneGrowthLaw) : 0 ≤ planeCumTVError n P Q :=
  Finset.sum_nonneg fun _ _ ↦ P.expect_nonneg fun _ ↦ ProbabilityTheory.finTvDist_nonneg _ _
@[simp] theorem planeCumTVError_self (n : ℕ) (P : PlaneGrowthLaw) : planeCumTVError n P P = 0 := by
  simp [planeCumTVError_def]

/-! ### 4. Deterministic plane online policies, execution traces, and matching subgraphs -/

/-- A deterministic nonanticipating online matching policy on rooted plane-oriented trees. -/
structure PlaneDetOnlinePolicy where
  /-- Whether to accept a feasible arrival attached to parent `v : Fin t` at state `(h, U)`. -/
  acceptDec : ∀ (t : ℕ), PlaneTreeHistory t → Finset (Fin t) → Fin t → Bool
/-- Decision trace along a plane tree history `h : PlaneTreeHistory t`. -/
abbrev PlaneDecTrace := DecTrace
/-- Execute `π : PlaneDetOnlinePolicy` sequentially along `h : PlaneTreeHistory t`. -/
def planeRunTrace (π : PlaneDetOnlinePolicy) : ∀ {t : ℕ}, PlaneTreeHistory t → PlaneDecTrace t
  | 0, _ => ⟨∅, 0⟩
  | 1, _ => ⟨Finset.univ, 0⟩
  | s + 2, (h, p) => let tr := planeRunTrace π h
    if p ∈ tr.unmatched ∧ π.acceptDec (s + 1) h tr.unmatched p = true then
      ⟨acceptUnmatched tr.unmatched p, tr.card + 1⟩
    else ⟨rejectUnmatched tr.unmatched, tr.card⟩
/-- Unmatched vertices remaining at time `t` after running `π` on `h`. -/
def planeUnmatchedVerts (π : PlaneDetOnlinePolicy) {t : ℕ} (h : PlaneTreeHistory t) :
    Finset (Fin t) := (planeRunTrace π h).unmatched
/-- Number of edges matched by `π` along `h`. -/
def planeMatchCard (π : PlaneDetOnlinePolicy) {t : ℕ} (h : PlaneTreeHistory t) : ℕ :=
  (planeRunTrace π h).card
@[simp] theorem planeRunTrace_zero (π : PlaneDetOnlinePolicy) (h : PlaneTreeHistory 0) :
    planeRunTrace π h = ⟨∅, 0⟩ := by rfl
@[simp] theorem planeRunTrace_one (π : PlaneDetOnlinePolicy) (h : PlaneTreeHistory 1) :
    planeRunTrace π h = ⟨Finset.univ, 0⟩ := by rfl
theorem planeRunTrace_init (π : PlaneDetOnlinePolicy) :
    planeRunTrace π initPlaneHistory = ⟨Finset.univ, 0⟩ := planeRunTrace_one π _
@[simp] theorem planeRunTrace_extendPlaneHistory (π : PlaneDetOnlinePolicy) {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) (p : Fin t) :
    planeRunTrace π (extendPlaneHistory h p) = if p ∈ (planeRunTrace π h).unmatched ∧
        π.acceptDec t h (planeRunTrace π h).unmatched p = true then
      ⟨acceptUnmatched (planeRunTrace π h).unmatched p, (planeRunTrace π h).card + 1⟩
    else ⟨rejectUnmatched (planeRunTrace π h).unmatched, (planeRunTrace π h).card⟩ := by
  cases t with | zero => omega | succ s => cases s <;> rfl
@[simp] theorem planeUnmatchedVerts_zero (π : PlaneDetOnlinePolicy) (h : PlaneTreeHistory 0) :
    planeUnmatchedVerts π h = ∅ := by unfold planeUnmatchedVerts; rw [planeRunTrace_zero]
@[simp] theorem planeUnmatchedVerts_one (π : PlaneDetOnlinePolicy) (h : PlaneTreeHistory 1) :
    planeUnmatchedVerts π h = Finset.univ := by unfold planeUnmatchedVerts; rw [planeRunTrace_one]
theorem planeUnmatchedVerts_init (π : PlaneDetOnlinePolicy) :
    planeUnmatchedVerts π initPlaneHistory = Finset.univ := planeUnmatchedVerts_one π _
@[simp] theorem planeUnmatchedVerts_extendPlaneHistory (π : PlaneDetOnlinePolicy) {t : ℕ}
    (ht : 1 ≤ t) (h : PlaneTreeHistory t) (p : Fin t) :
    planeUnmatchedVerts π (extendPlaneHistory h p) =
      if p ∈ planeUnmatchedVerts π h ∧ π.acceptDec t h (planeUnmatchedVerts π h) p = true then
        acceptUnmatched (planeUnmatchedVerts π h) p
      else rejectUnmatched (planeUnmatchedVerts π h) := by
  unfold planeUnmatchedVerts; rw [planeRunTrace_extendPlaneHistory π ht h p]; split_ifs <;> rfl
@[simp] theorem planeMatchCard_zero (π : PlaneDetOnlinePolicy) (h : PlaneTreeHistory 0) :
    planeMatchCard π h = 0 := by unfold planeMatchCard; rw [planeRunTrace_zero]
@[simp] theorem planeMatchCard_one (π : PlaneDetOnlinePolicy) (h : PlaneTreeHistory 1) :
    planeMatchCard π h = 0 := by unfold planeMatchCard; rw [planeRunTrace_one]
theorem planeMatchCard_init (π : PlaneDetOnlinePolicy) :
    planeMatchCard π initPlaneHistory = 0 := planeMatchCard_one π _
@[simp] theorem planeMatchCard_extendPlaneHistory (π : PlaneDetOnlinePolicy) {t : ℕ}
    (ht : 1 ≤ t) (h : PlaneTreeHistory t) (p : Fin t) :
    planeMatchCard π (extendPlaneHistory h p) = planeMatchCard π h +
      (if p ∈ planeUnmatchedVerts π h ∧ π.acceptDec t h (planeUnmatchedVerts π h) p = true
        then 1 else 0) := by
  unfold planeMatchCard planeUnmatchedVerts
  rw [planeRunTrace_extendPlaneHistory π ht h p]; split_ifs <;> rfl
private def planeCastSuccHom {m : ℕ} (G : SimpleGraph (Fin m)) (p : Fin m) :
    G →g extendTreeGraph G p :=
  ⟨Fin.castSucc, fun hadj ↦ (extendTreeGraph_adj_castSucc_castSucc G p _ _).mpr hadj⟩
private lemma planeExtendStep_adj {s : ℕ} (h : PlaneTreeHistory (s + 1)) (p : Fin (s + 1)) :
    (extendTreeGraph (planeTreeGraph h) p).Adj (Fin.last (s + 1)) p.castSucc :=
  (extendTreeGraph_adj_last_castSucc (planeTreeGraph h) p p).mpr rfl
/-- Matching subgraph on `planeTreeGraph h` constructed online by executing `π` along `h`. -/
def planeMatchingSubgraph (π : PlaneDetOnlinePolicy) :
    ∀ {t : ℕ} (h : PlaneTreeHistory t), (planeTreeGraph h).Subgraph
  | 0, _ | 1, _ => ⊥
  | s + 2, (h, p) => let Gstep := extendTreeGraph (planeTreeGraph h) p
    let M' : Gstep.Subgraph := (planeMatchingSubgraph π h).map (planeCastSuccHom _ p)
    if p ∈ (planeRunTrace π h).unmatched ∧
        π.acceptDec (s + 1) h (planeRunTrace π h).unmatched p = true then
      M' ⊔ Gstep.subgraphOfAdj (planeExtendStep_adj h p) else M'
private lemma planeMatchingSubgraph_invariant (π : PlaneDetOnlinePolicy) :
    ∀ {t : ℕ} (_ : 1 ≤ t) (h : PlaneTreeHistory t), (planeMatchingSubgraph π h).IsMatching ∧
      (∀ u : Fin t, u ∈ (planeRunTrace π h).unmatched ↔ u ∉ (planeMatchingSubgraph π h).verts) ∧
      ((planeMatchingSubgraph π h).edgeSet.ncard = (planeRunTrace π h).card)
  | 0, ht, _ => (Nat.not_succ_le_zero 0 ht).elim
  | 1, _, h => by
    simp only [planeMatchingSubgraph, planeRunTrace, SimpleGraph.Subgraph.edgeSet_bot,
      Set.ncard_empty, SimpleGraph.Subgraph.verts_bot, Set.mem_empty_iff_false, not_false_eq_true,
      Finset.mem_univ, forall_const]
    exact ⟨fun _ hv ↦ (Set.notMem_empty _ (SimpleGraph.Subgraph.verts_bot ▸ hv)).elim,
      trivial, trivial⟩
  | s + 2, _, (h, p) => by
    obtain ⟨hM, hverts, hcard⟩ := planeMatchingSubgraph_invariant π (by omega : 1 ≤ s + 1) h
    let hp : PlaneTreeHistory (s + 2) := (h, p)
    let Gstep := extendTreeGraph (planeTreeGraph h) p
    let M' : Gstep.Subgraph := (planeMatchingSubgraph π h).map (planeCastSuccHom _ p)
    let Enew := Gstep.subgraphOfAdj (planeExtendStep_adj h p)
    have hinj : Function.Injective (planeCastSuccHom (planeTreeGraph h) p) :=
      Fin.castSucc_injective _
    have hM' : M'.IsMatching := hM.map _ hinj
    have hM'_verts (u : Fin (s + 2)) : u ∈ M'.verts ↔
        ∃ u' : Fin (s + 1), u'.castSucc = u ∧ u' ∈ (planeMatchingSubgraph π h).verts := by
      rw [SimpleGraph.Subgraph.map_verts]; exact exists_congr fun _ ↦ by tauto
    have hM'_card : M'.edgeSet.ncard = (planeRunTrace π h).card := by
      rw [← hcard]; dsimp [M']; rw [SimpleGraph.Subgraph.edgeSet_map]
      exact Set.ncard_image_of_injective _ (Sym2.map.injective hinj)
    have hlast : Fin.last (s + 1) ∉ M'.verts := fun hm ↦
      let ⟨u', hu', _⟩ := (hM'_verts _).mp hm; (Fin.castSucc_lt_last u').ne hu'
    let cond : Prop := p ∈ (planeRunTrace π h).unmatched ∧
      π.acceptDec (s + 1) h (planeRunTrace π h).unmatched p = true
    have hsub : planeMatchingSubgraph π hp = if cond then M' ⊔ Enew else M' := rfl
    have htr : planeRunTrace π hp = if cond then
        ⟨acceptUnmatched (planeRunTrace π h).unmatched p, (planeRunTrace π h).card + 1⟩
      else ⟨rejectUnmatched (planeRunTrace π h).unmatched, (planeRunTrace π h).card⟩ := rfl
    change (planeMatchingSubgraph π hp).IsMatching ∧ (∀ u : Fin (s + 2),
      u ∈ (planeRunTrace π hp).unmatched ↔ u ∉ (planeMatchingSubgraph π hp).verts) ∧
      ((planeMatchingSubgraph π hp).edgeSet.ncard = (planeRunTrace π hp).card)
    rw [hsub, htr]; by_cases hacc : cond
    · simp only [hacc, ↓reduceIte]
      have hp_not : p.castSucc ∉ M'.verts := fun hm ↦ let ⟨u', hu', hm'⟩ := (hM'_verts _).mp hm
        ((hverts p).mp hacc.1) (Fin.castSucc_injective _ hu' ▸ hm')
      have hEnew : Enew.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj _
      have hcard' : (M' ⊔ Enew).edgeSet.ncard = (planeRunTrace π h).card + 1 := by
        rw [SimpleGraph.Subgraph.edgeSet_sup]; simp only [Enew, SimpleGraph.edgeSet_subgraphOfAdj]
        rw [Set.union_singleton, Set.ncard_insert_of_notMem (fun hm ↦ hlast (M'.edge_vert hm))
          (Set.toFinite _), hM'_card]
      refine ⟨hM'.sup hEnew (by
        rw [hM'.support_eq_verts, hEnew.support_eq_verts, Set.disjoint_iff]
        rintro x ⟨hx1, rfl | rfl⟩ <;> [exact hlast hx1; exact hp_not hx1]), fun u ↦ ?_, hcard'⟩
      rw [SimpleGraph.Subgraph.verts_sup, acceptUnmatched_def, Finset.mem_map]
      simp only [Enew, SimpleGraph.subgraphOfAdj_verts, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      refine Fin.lastCases (by simp [(Fin.castSucc_lt_last _).ne]) (fun u' ↦ ?_) u
      simp only [Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, Finset.mem_erase,
        ne_eq, hverts u']; rw [hM'_verts u'.castSucc]
      simp only [Fin.castSucc_inj, exists_eq_left, (Fin.castSucc_lt_last u').ne]; tauto
    · simp only [hacc, ↓reduceIte]; refine ⟨hM', fun u ↦ ?_, hM'_card⟩
      rw [rejectUnmatched_def, Finset.mem_insert, Finset.mem_map]
      refine Fin.lastCases (by simp [hlast]) (fun u' ↦ ?_) u
      simp only [Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, hverts u']
      rw [hM'_verts u'.castSucc]; simp only [Fin.castSucc_inj, exists_eq_left]
      exact ⟨fun h ↦ Or.resolve_left h (Fin.castSucc_lt_last u').ne, Or.inr⟩
/-- Every online execution of `π` on `h` (`1 ≤ t`) produces a `SimpleGraph.Subgraph.IsMatching`. -/
theorem planeMatchingSubgraph_isMatching (π : PlaneDetOnlinePolicy) {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) : (planeMatchingSubgraph π h).IsMatching :=
  (planeMatchingSubgraph_invariant π ht h).1
/-- `planeUnmatchedVerts π h` is the complement of `(planeMatchingSubgraph π h).verts`. -/
theorem mem_planeUnmatchedVerts_iff_notMem_verts (π : PlaneDetOnlinePolicy) {t : ℕ}
    (ht : 1 ≤ t) (h : PlaneTreeHistory t) (u : Fin t) :
    u ∈ planeUnmatchedVerts π h ↔ u ∉ (planeMatchingSubgraph π h).verts :=
  (planeMatchingSubgraph_invariant π ht h).2.1 u
/-- The cardinality of `(planeMatchingSubgraph π h).edgeSet` equals `planeMatchCard π h`. -/
theorem ncard_edgeSet_planeMatchingSubgraph (π : PlaneDetOnlinePolicy) {t : ℕ} (ht : 1 ≤ t)
    (h : PlaneTreeHistory t) :
    (planeMatchingSubgraph π h).edgeSet.ncard = planeMatchCard π h :=
  (planeMatchingSubgraph_invariant π ht h).2.2
/-- The cardinality of `(planeMatchingSubgraph π h).spanningCoe.edgeFinset` equals
`planeMatchCard π h`. -/
theorem card_edgeFinset_spanningCoe_planeMatchingSubgraph (π : PlaneDetOnlinePolicy) {t : ℕ}
    (ht : 1 ≤ t) (h : PlaneTreeHistory t)
    [Fintype ↑(planeMatchingSubgraph π h).spanningCoe.edgeSet] :
    (planeMatchingSubgraph π h).spanningCoe.edgeFinset.card = planeMatchCard π h := by
  unfold planeMatchCard
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
    SimpleGraph.Subgraph.edgeSet_spanningCoe]
  exact (planeMatchingSubgraph_invariant π ht h).2.2

/-! ### 5. Behavioral policies, oracle optimality, and randomized policies `planeOptOn` -/

/-- A nonanticipating behavioral online matching policy in the rooted plane-oriented convention. -/
structure PlaneOnlinePolicy where
  /-- Conditional probability of accepting a feasible arrival at `(h, U)` attached to `v`. -/
  acceptProb : ∀ (t : ℕ), PlaneTreeHistory t → Finset (Fin t) → Fin t → ℝ
  /-- Conditional acceptance probabilities are nonnegative. -/
  acceptProb_nonneg : ∀ t h U v, 0 ≤ acceptProb t h U v
  /-- Conditional acceptance probabilities are at most `1`. -/
  acceptProb_le_one : ∀ t h U v, acceptProb t h U v ≤ 1
/-- Convert a deterministic plane online policy into a `{0, 1}`-valued `PlaneOnlinePolicy`. -/
def PlaneDetOnlinePolicy.toPlaneOnlinePolicy (π : PlaneDetOnlinePolicy) : PlaneOnlinePolicy where
  acceptProb t h U v := if π.acceptDec t h U v then 1 else 0
  acceptProb_nonneg _ _ _ _ := by split_ifs <;> norm_num
  acceptProb_le_one _ _ _ _ := by split_ifs <;> norm_num
@[simp] theorem PlaneDetOnlinePolicy.toPlaneOnlinePolicy_acceptProb (π : PlaneDetOnlinePolicy)
    (t : ℕ) (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) :
    π.toPlaneOnlinePolicy.acceptProb t h U v = if π.acceptDec t h U v then 1 else 0 := by rfl
/-- Expected additional matched edges obtained by `π : PlaneOnlinePolicy` from `(h, U)` at `t`. -/
noncomputable def planePolicyContValue (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy) (n : ℕ) :
    ∀ (t : ℕ), PlaneTreeHistory t → Finset (Fin t) → ℝ
  | t, h, U => if t < n then ∑ v : Fin t, P.parentProb t h v * (if v ∈ U then
      π.acceptProb t h U v * (1 + planePolicyContValue P π n (t + 1)
          (extendPlaneHistory h v) (acceptUnmatched U v)) + (1 - π.acceptProb t h U v) *
        planePolicyContValue P π n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)
    else planePolicyContValue P π n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) else 0
termination_by t => n - t
@[simp] theorem planePolicyContValue_of_le (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy) {n t : ℕ}
    (hnt : n ≤ t) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planePolicyContValue P π n t h U = 0 := by
  rw [planePolicyContValue, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hnt hlt).elim]
theorem planePolicyContValue_self (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy) (n : ℕ)
    (h : PlaneTreeHistory n) (U : Finset (Fin n)) : planePolicyContValue P π n n h U = 0 :=
  planePolicyContValue_of_le P π le_rfl h U
theorem planePolicyContValue_of_lt (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy) {n t : ℕ}
    (htn : t < n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planePolicyContValue P π n t h U = ∑ v : Fin t, P.parentProb t h v * (if v ∈ U then
        π.acceptProb t h U v * (1 + planePolicyContValue P π n (t + 1)
            (extendPlaneHistory h v) (acceptUnmatched U v)) + (1 - π.acceptProb t h U v) *
          planePolicyContValue P π n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)
      else planePolicyContValue P π n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) := by
  conv_lhs => rw [planePolicyContValue]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot htn).elim
theorem planePolicyContValue_nonneg (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy) (n : ℕ)
    {t : ℕ} (ht1 : 1 ≤ t) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    0 ≤ planePolicyContValue P π n t h U := by
  by_cases htn : t < n
  · rw [planePolicyContValue_of_lt P π htn]
    refine Finset.sum_nonneg fun v _ ↦ mul_nonneg (P.parentProb_nonneg ht1 h v) ?_
    have ha := planePolicyContValue_nonneg P π n (by omega) (extendPlaneHistory h v)
    have := π.acceptProb_nonneg t h U v; have := π.acceptProb_le_one t h U v
    split_ifs <;> nlinarith [ha (acceptUnmatched U v), ha (rejectUnmatched U)]
  · simp [le_of_not_gt htn]
termination_by n - t
/-- Expected total matching size of `π : PlaneOnlinePolicy` at horizon `n` from time `1`. -/
noncomputable def planeExpectedMatchingCard (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy)
    (n : ℕ) : ℝ := planePolicyContValue P π n 1 initPlaneHistory Finset.univ
theorem planeExpectedMatchingCard_def (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy) (n : ℕ) :
    planeExpectedMatchingCard P π n =
      planePolicyContValue P π n 1 initPlaneHistory Finset.univ := by rfl
private lemma expect_planeMatchCard_add_planePolicyContValue (P : PlaneGrowthLaw)
    (π : PlaneDetOnlinePolicy) (n : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    P.expect (fun h : PlaneTreeHistory t ↦ (planeMatchCard π h : ℝ) +
      planePolicyContValue P π.toPlaneOnlinePolicy n t h (planeUnmatchedVerts π h)) =
    P.expect (fun h : PlaneTreeHistory n ↦ (planeMatchCard π h : ℝ)) := by
  rcases eq_or_lt_of_le htn with rfl | hlt
  · simp
  · rw [← expect_planeMatchCard_add_planePolicyContValue P π n (by omega) hlt,
      PlaneGrowthLaw.expect_succ ht1]
    refine congrArg P.expect (funext fun h ↦ ?_); symm
    have hsum : ∑ p : Fin t, P.parentProb t h p * (planeMatchCard π h : ℝ) =
        (planeMatchCard π h : ℝ) := by rw [← Finset.sum_mul, P.sum_parentProb ht1 h, one_mul]
    rw [planePolicyContValue_of_lt P π.toPlaneOnlinePolicy hlt, ← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [planeMatchCard_extendPlaneHistory π ht1 h p,
      planeUnmatchedVerts_extendPlaneHistory π ht1 h p]
    by_cases hpU : p ∈ planeUnmatchedVerts π h <;>
      [by_cases hdec : π.acceptDec t h (planeUnmatchedVerts π h) p = true <;>
        simp [hpU, hdec] <;> ring; (simp [hpU]; ring)]
termination_by n - t
/-- Exact bridge between forward path-expectation of `planeMatchCard` and backward DP value. -/
theorem expect_planeMatchCard_eq_planeExpectedMatchingCard (P : PlaneGrowthLaw)
    (π : PlaneDetOnlinePolicy) (n : ℕ) :
    P.expect (fun h : PlaneTreeHistory n ↦ (planeMatchCard π h : ℝ)) =
      planeExpectedMatchingCard P π.toPlaneOnlinePolicy n := by
  by_cases hn : 1 ≤ n
  · have h1 := expect_planeMatchCard_add_planePolicyContValue P π n le_rfl hn
    rw [PlaneGrowthLaw.expect_one] at h1
    rw [← h1, planeExpectedMatchingCard_def, planeMatchCard_init, planeUnmatchedVerts_init]; simp
  · obtain rfl : n = 0 := by omega
    simp [planeExpectedMatchingCard_def]
/-- True-model optimal expected continuation value from `(h, U)` at time `t` through `n`. -/
noncomputable def planeOptContValue (P : PlaneGrowthLaw) (n : ℕ) :
    ∀ (t : ℕ), PlaneTreeHistory t → Finset (Fin t) → ℝ
  | t, h, U => if t < n then ∑ v : Fin t, P.parentProb t h v * (if v ∈ U then
      max (1 + planeOptContValue P n (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
        (planeOptContValue P n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
    else planeOptContValue P n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) else 0
termination_by t => n - t
@[simp] theorem planeOptContValue_of_le (P : PlaneGrowthLaw) {n t : ℕ} (hnt : n ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) : planeOptContValue P n t h U = 0 := by
  rw [planeOptContValue, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hnt hlt).elim]
theorem planeOptContValue_self (P : PlaneGrowthLaw) (n : ℕ) (h : PlaneTreeHistory n)
    (U : Finset (Fin n)) : planeOptContValue P n n h U = 0 :=
  planeOptContValue_of_le P le_rfl h U
theorem planeOptContValue_of_lt (P : PlaneGrowthLaw) {n t : ℕ} (htn : t < n)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planeOptContValue P n t h U = ∑ v : Fin t, P.parentProb t h v * (if v ∈ U then
      max (1 + planeOptContValue P n (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
        (planeOptContValue P n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
    else planeOptContValue P n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U)) := by
  conv_lhs => rw [planeOptContValue]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot htn).elim
private lemma plane_convex_le_max {a x y X Y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx : x ≤ X) (hy : y ≤ Y) : a * x + (1 - a) * y ≤ max X Y := by
  have := le_trans hx (le_max_left X Y); have := le_trans hy (le_max_right X Y); nlinarith
private lemma plane_ite_convex_eq_max (X Y : ℝ) :
    (if Y ≤ X then (1 : ℝ) else 0) * X + (1 - if Y ≤ X then (1 : ℝ) else 0) * Y = max X Y := by
  by_cases h : Y ≤ X <;> simp [h, le_of_not_ge]
/-- Every behavioral plane online policy has continuation value at most `planeOptContValue`. -/
theorem planePolicyContValue_le_planeOptContValue (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy)
    (n : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planePolicyContValue P π n t h U ≤ planeOptContValue P n t h U := by
  by_cases htn : t < n
  · rw [planePolicyContValue_of_lt P π htn, planeOptContValue_of_lt P htn]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (P.parentProb_nonneg ht1 h v)
    have ih := planePolicyContValue_le_planeOptContValue P π n (by omega) (extendPlaneHistory h v)
    split_ifs
    · exact plane_convex_le_max (π.acceptProb_nonneg t h U v) (π.acceptProb_le_one t h U v)
        (by linarith [ih (acceptUnmatched U v)]) (ih (rejectUnmatched U))
    · exact ih (rejectUnmatched U)
  · simp [le_of_not_gt htn]
termination_by n - t
theorem planeExpectedMatchingCard_le_planeOptContValue (P : PlaneGrowthLaw)
    (π : PlaneOnlinePolicy) (n : ℕ) :
    planeExpectedMatchingCard P π n ≤ planeOptContValue P n 1 initPlaneHistory Finset.univ :=
  planePolicyContValue_le_planeOptContValue P π n le_rfl initPlaneHistory Finset.univ
theorem planeOptContValue_le_sub (P : PlaneGrowthLaw) (n : ℕ) {t : ℕ} (ht1 : 1 ≤ t)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planeOptContValue P n t h U ≤ ((n - t : ℕ) : ℝ) := by
  by_cases htn : t < n
  · rw [planeOptContValue_of_lt P htn]
    refine (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_
      (P.parentProb_nonneg ht1 h v)).trans_eq
      (by rw [← Finset.sum_mul, P.sum_parentProb ht1, one_mul])
    have ih := planeOptContValue_le_sub P n (by omega) (extendPlaneHistory h v)
    have hsub : (1 : ℝ) + ((n - (t + 1) : ℕ) : ℝ) = ((n - t : ℕ) : ℝ) := by
      rw [show n - t = (n - (t + 1)) + 1 by omega]; push_cast; ring
    split_ifs
    · exact max_le (by linarith [ih (acceptUnmatched U v)]) (by linarith [ih (rejectUnmatched U)])
    · linarith [ih (rejectUnmatched U)]
  · simp [le_of_not_gt htn]
termination_by n - t
/-- Canonical deterministic online oracle policy for a known plane growth law `P` and `n`. -/
noncomputable def planeOraclePolicy (P : PlaneGrowthLaw) (n : ℕ) : PlaneOnlinePolicy where
  acceptProb t h U v := if planeOptContValue P n (t + 1) (extendPlaneHistory h v)
      (rejectUnmatched U) ≤ 1 + planeOptContValue P n (t + 1) (extendPlaneHistory h v)
      (acceptUnmatched U v) then 1 else 0
  acceptProb_nonneg _ _ _ _ := by split_ifs <;> norm_num
  acceptProb_le_one _ _ _ _ := by split_ifs <;> norm_num
/-- The canonical plane oracle policy achieves `planeOptContValue P n t h U` at every state. -/
@[simp] theorem planePolicyContValue_planeOraclePolicy (P : PlaneGrowthLaw) (n t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    planePolicyContValue P (planeOraclePolicy P n) n t h U = planeOptContValue P n t h U := by
  by_cases htn : t < n
  · rw [planePolicyContValue_of_lt P (planeOraclePolicy P n) htn, planeOptContValue_of_lt P htn]
    refine Finset.sum_congr rfl fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_
    have ih := planePolicyContValue_planeOraclePolicy P n (t + 1) (extendPlaneHistory h v)
    split_ifs
    · rw [show (planeOraclePolicy P n).acceptProb t h U v = _ from rfl,
        ih (acceptUnmatched U v), ih (rejectUnmatched U)]
      exact plane_ite_convex_eq_max _ _
    · exact ih (rejectUnmatched U)
  · simp [le_of_not_gt htn]
termination_by n - t
/-- The canonical plane oracle policy achieves `planeOptContValue P n 1 initPlaneHistory univ`. -/
@[simp] theorem planeExpectedMatchingCard_planeOraclePolicy (P : PlaneGrowthLaw) (n : ℕ) :
    planeExpectedMatchingCard P (planeOraclePolicy P n) n =
      planeOptContValue P n 1 initPlaneHistory Finset.univ :=
  planePolicyContValue_planeOraclePolicy P n 1 initPlaneHistory Finset.univ
/-- Randomized nonanticipating online matching policy in the rooted plane-oriented convention. -/
structure PlaneRandOnlinePolicy (Ω : Type*) [MeasurableSpace Ω] where
  /-- Measurable step decision for parent `v : Fin t` at state `(h, U)`. -/
  acceptDec : ∀ (t : ℕ), PlaneTreeHistory t → Finset (Fin t) → Fin t → Ω → Bool
  /-- Measurability of `acceptDec t h U v`. -/
  measurable_acceptDec : ∀ t h U v, Measurable (acceptDec t h U v)
/-- Evaluate a randomized plane online policy at `ω : Ω` as a deterministic policy. -/
def PlaneRandOnlinePolicy.atOutcome {Ω : Type*} [MeasurableSpace Ω]
    (π : PlaneRandOnlinePolicy Ω) (ω : Ω) : PlaneDetOnlinePolicy where
  acceptDec t h U v := π.acceptDec t h U v ω
@[simp] theorem PlaneRandOnlinePolicy.atOutcome_acceptDec {Ω : Type*} [MeasurableSpace Ω]
    (π : PlaneRandOnlinePolicy Ω) (ω : Ω) (t : ℕ) (h : PlaneTreeHistory t)
    (U : Finset (Fin t)) (v : Fin t) :
    (π.atOutcome ω).acceptDec t h U v = π.acceptDec t h U v ω := by rfl
theorem measurableSet_planeUnmatchedVerts_eq {Ω : Type*} [MeasurableSpace Ω]
    (π : PlaneRandOnlinePolicy Ω) : ∀ {t : ℕ} (h : PlaneTreeHistory t) (U : Finset (Fin t)),
      MeasurableSet {ω : Ω | planeUnmatchedVerts (π.atOutcome ω) h = U}
  | 0, _, _ => by simp only [planeUnmatchedVerts_zero]; exact MeasurableSet.const _
  | 1, _, _ => by simp only [planeUnmatchedVerts_one]; exact MeasurableSet.const _
  | s + 2, (h, p), U' => by
    let hp : PlaneTreeHistory (s + 2) := (h, p)
    have hstep : extendPlaneHistory h p = hp := by cases s <;> rfl
    change MeasurableSet {ω : Ω | planeUnmatchedVerts (π.atOutcome ω) hp = U'}
    let S (U : Finset (Fin (s + 1))) : Set Ω := if p ∈ U then π.acceptDec (s + 1) h U p ⁻¹'
        {b | (if b = true then acceptUnmatched U p else rejectUnmatched U) = U'}
      else if rejectUnmatched U = U' then Set.univ else ∅
    have hS (U) : MeasurableSet (S U) := by
      by_cases hpU : p ∈ U <;> simp only [S, hpU, ↓reduceIte]
      exacts [π.measurable_acceptDec _ h U p MeasurableSet.of_discrete, by split_ifs <;> simp]
    have hmem (U) (ω) : ω ∈ S U ↔ (if p ∈ U ∧ π.acceptDec (s + 1) h U p ω = true then
        acceptUnmatched U p else rejectUnmatched U) = U' := by
      by_cases hpU : p ∈ U <;> simp [S, hpU]
    rw [show {ω : Ω | planeUnmatchedVerts (π.atOutcome ω) hp = U'} =
        ⋃ U : Finset (Fin (s + 1)), {ω | planeUnmatchedVerts (π.atOutcome ω) h = U} ∩ S U from by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [← hstep, planeUnmatchedVerts_extendPlaneHistory _ (by omega : 1 ≤ s + 1) h p,
        PlaneRandOnlinePolicy.atOutcome_acceptDec]
      exact ⟨fun hu' ↦ ⟨_, rfl, (hmem _ _).mpr hu'⟩, fun ⟨_, rfl, hr⟩ ↦ (hmem _ _).mp hr⟩]
    exact MeasurableSet.iUnion fun U ↦ (measurableSet_planeUnmatchedVerts_eq π h U).inter (hS U)
theorem measurable_planeMatchCard_atOutcome {Ω : Type*} [MeasurableSpace Ω]
    (π : PlaneRandOnlinePolicy Ω) : ∀ {t : ℕ} (h : PlaneTreeHistory t),
      Measurable (fun ω : Ω ↦ (planeMatchCard (π.atOutcome ω) h : ℝ))
  | 0, _ | 1, _ => by simp [measurable_const]
  | s + 2, (h, p) => by
    let hp : PlaneTreeHistory (s + 2) := (h, p)
    have hstep_eq : extendPlaneHistory h p = hp := by cases s <;> rfl
    change Measurable (fun ω : Ω ↦ (planeMatchCard (π.atOutcome ω) hp : ℝ))
    let g (ω : Ω) : ℝ := ∑ U : Finset (Fin (s + 1)), if planeUnmatchedVerts (π.atOutcome ω) h = U
      then if p ∈ U ∧ π.acceptDec (s + 1) h U p ω = true then (1 : ℝ) else 0 else 0
    have hmg : Measurable g := Finset.measurable_sum Finset.univ fun U _ ↦
      Measurable.ite (measurableSet_planeUnmatchedVerts_eq π h U) (by
        by_cases hpU : p ∈ U <;> simp only [hpU, true_and, false_and, ↓reduceIte]
        · exact Measurable.ite (π.measurable_acceptDec _ h U p (MeasurableSet.singleton true))
            measurable_const measurable_const
        · exact measurable_const) measurable_const
    rw [show (fun ω : Ω ↦ (planeMatchCard (π.atOutcome ω) hp : ℝ)) =
        fun ω ↦ (planeMatchCard (π.atOutcome ω) h : ℝ) + g ω from funext fun ω ↦ by
      have hst := planeMatchCard_extendPlaneHistory (π.atOutcome ω) (by omega : 1 ≤ s + 1) h p
      rw [hstep_eq] at hst; rw [hst, Nat.cast_add]; congr 1; dsimp [g]
      rw [Finset.sum_eq_single (planeUnmatchedVerts (π.atOutcome ω) h)]
      · simp only [↓reduceIte, PlaneRandOnlinePolicy.atOutcome_acceptDec]; split_ifs <;> simp
      · exact fun U _ hne ↦ by simp [hne.symm]
      · exact fun h0 ↦ by simp at h0]
    exact (measurable_planeMatchCard_atOutcome π h).add hmg
section
open MeasureTheory
/-- Bochner expected matching cardinality of a randomized nonanticipating plane policy `π`. -/
noncomputable def planeRandExpectedMatchingCard {Ω : Type*} [MeasurableSpace Ω]
    (P : PlaneGrowthLaw) (μ : Measure Ω) (π : PlaneRandOnlinePolicy Ω) (n : ℕ) : ℝ :=
  ∫ ω : Ω, (∑ h : PlaneTreeHistory n, P.histProb h * (planeMatchCard (π.atOutcome ω) h : ℝ)) ∂μ
theorem planeRandExpectedMatchingCard_def {Ω : Type*} [MeasurableSpace Ω]
    (P : PlaneGrowthLaw) (μ : Measure Ω) (π : PlaneRandOnlinePolicy Ω) (n : ℕ) :
    planeRandExpectedMatchingCard P μ π n = ∫ ω : Ω, (∑ h : PlaneTreeHistory n,
      P.histProb h * (planeMatchCard (π.atOutcome ω) h : ℝ)) ∂μ := by rfl
theorem planeRandExpectedMatchingCard_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : PlaneGrowthLaw) (μ : Measure Ω) (π : PlaneRandOnlinePolicy Ω) (n : ℕ) :
    planeRandExpectedMatchingCard P μ π n =
      ∫ ω : Ω, planeExpectedMatchingCard P (π.atOutcome ω).toPlaneOnlinePolicy n ∂μ := by
  rw [planeRandExpectedMatchingCard_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simpa [PlaneGrowthLaw.expect_def] using
      expect_planeMatchCard_eq_planeExpectedMatchingCard P (π.atOutcome ω) n)
/-- Every randomized plane policy has expected matching size at most `planeOptContValue`. -/
theorem planeRandExpectedMatchingCard_le_planeOptContValue {Ω : Type*} [MeasurableSpace Ω]
    (P : PlaneGrowthLaw) (μ : Measure Ω) [IsProbabilityMeasure μ] (π : PlaneRandOnlinePolicy Ω)
    (n : ℕ) : planeRandExpectedMatchingCard P μ π n ≤
      planeOptContValue P n 1 initPlaneHistory Finset.univ := by
  let f (ω : Ω) := ∑ h : PlaneTreeHistory n, P.histProb h * (planeMatchCard (π.atOutcome ω) h : ℝ)
  have hf_le (ω) : f ω ≤ planeOptContValue P n 1 initPlaneHistory Finset.univ := by
    simpa [PlaneGrowthLaw.expect_def] using (expect_planeMatchCard_eq_planeExpectedMatchingCard P
      (π.atOutcome ω) n).trans_le (planeExpectedMatchingCard_le_planeOptContValue P _ n)
  have hf_int : Integrable f μ := Integrable.of_bound (Finset.measurable_sum Finset.univ fun h _ ↦
      measurable_const.mul (measurable_planeMatchCard_atOutcome π h)).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun h _ ↦
        mul_nonneg (P.histProb_nonneg h) (Nat.cast_nonneg _))]; exact hf_le ω)
  rw [planeRandExpectedMatchingCard_def]
  exact (integral_mono hf_int (integrable_const _) hf_le).trans_eq (by simp)
/-- Canonical uniform `[0, 1]` product coin-flip measure on `Fin n → unitInterval`. -/
noncomputable def planeCoinMeasure (n : ℕ) : Measure (Fin n → unitInterval) :=
  Measure.pi (fun _ : Fin n ↦ (volume : Measure unitInterval))
theorem planeCoinMeasure_def (n : ℕ) : planeCoinMeasure n =
    Measure.pi (fun _ : Fin n ↦ (volume : Measure unitInterval)) := by rfl
instance instIsProbabilityMeasurePlaneCoinMeasure (n : ℕ) :
    IsProbabilityMeasure (planeCoinMeasure n) := by rw [planeCoinMeasure_def]; infer_instance
/-- Realize any behavioral `π : PlaneOnlinePolicy` using `Fin n → unitInterval` coin flips. -/
noncomputable def PlaneOnlinePolicy.toPlaneRandPolicy (π : PlaneOnlinePolicy) (n : ℕ) :
    PlaneRandOnlinePolicy (Fin n → unitInterval) where
  acceptDec t h U v ω :=
    if ht : t < n then decide ((ω ⟨t, ht⟩ : ℝ) ≤ π.acceptProb t h U v) else false
  measurable_acceptDec t h U v := by
    by_cases ht : t < n <;> simp only [ht, ↓reduceDIte]
    · have hm : MeasurableSet {ω : Fin n → unitInterval |
          (ω ⟨t, ht⟩ : ℝ) ≤ π.acceptProb t h U v} :=
        measurableSet_le (continuous_subtype_val.measurable.comp
          (measurable_pi_apply (⟨t, ht⟩ : Fin n))) measurable_const
      exact measurable_to_countable' fun b ↦ by cases b <;>
        simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
          decide_eq_true_eq] <;> [exact hm.compl; exact hm]
    · exact measurable_const
@[simp] theorem PlaneOnlinePolicy.toPlaneRandPolicy_acceptDec (π : PlaneOnlinePolicy) (n t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) (v : Fin t) (ω : Fin n → unitInterval) :
    (π.toPlaneRandPolicy n).acceptDec t h U v ω =
      if ht : t < n then decide ((ω ⟨t, ht⟩ : ℝ) ≤ π.acceptProb t h U v) else false := by rfl
private noncomputable def coinStepVal (π : PlaneOnlinePolicy) (P : PlaneGrowthLaw) (n t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) (ω : Fin n → unitInterval) : ℝ :=
  planePolicyContValue P ((π.toPlaneRandPolicy n).atOutcome ω).toPlaneOnlinePolicy n t h U
private lemma coinStepVal_lt (π : PlaneOnlinePolicy) (P : PlaneGrowthLaw) {n t : ℕ}
    (htn : t < n) (h : PlaneTreeHistory t) (U : Finset (Fin t)) (ω : Fin n → unitInterval) :
    coinStepVal π P n t h U ω = ∑ v : Fin t, P.parentProb t h v * (if v ∈ U then
      if (ω ⟨t, htn⟩ : ℝ) ≤ π.acceptProb t h U v then
        1 + coinStepVal π P n (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v) ω
      else coinStepVal π P n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U) ω
    else coinStepVal π P n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U) ω) := by
  unfold coinStepVal; rw [planePolicyContValue_of_lt P _ htn]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_
  by_cases hv : v ∈ U <;> simp [hv, htn]; split_ifs <;> ring
private lemma unitInterval_ite_mix (b : Prop) [Decidable b] (c p x y : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ u : unitInterval, c * (if b then (if (u : ℝ) ≤ p then 1 + x else y) else y) ∂volume =
      c * (if b then p * (1 + x) + (1 - p) * y else y)) ∧ Integrable (fun u : unitInterval ↦
        c * (if b then (if (u : ℝ) ≤ p then 1 + x else y) else y)) volume := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte]; let s : Set unitInterval := Set.Iic ⟨p, hp0, hp1⟩
    have hs (u : unitInterval) : u ∈ s ↔ (u : ℝ) ≤ p := Iff.rfl
    have hfn : (fun u : unitInterval ↦ if (u : ℝ) ≤ p then 1 + x else y) =
        s.piecewise (fun _ ↦ 1 + x) (fun _ ↦ y) := by
      ext u; by_cases hu : (u : ℝ) ≤ p <;> simp [Set.piecewise, hs, hu]
    have h1 : (volume : Measure unitInterval).real s = p := by
      rw [measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal hp0]
    refine ⟨?_, (hfn ▸ Integrable.piecewise (MeasurableSet.nullMeasurableSet measurableSet_Iic)
      integrableOn_const integrableOn_const).const_mul c⟩
    rw [integral_const_mul, hfn, integral_piecewise measurableSet_Iic integrableOn_const
      integrableOn_const, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, h1,
      measureReal_compl measurableSet_Iic, measureReal_def, measure_univ, ENNReal.toReal_one, h1]
  · simp only [hb, ↓reduceIte]; exact ⟨by simp, integrable_const _⟩
private lemma coinStepVal_meas_congr (π : PlaneOnlinePolicy) (P : PlaneGrowthLaw) (n t : ℕ)
    (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    Measurable (coinStepVal π P n t h U) ∧ ∀ {ω₁ ω₂ : Fin n → unitInterval},
      (∀ i : Fin n, t ≤ (i : ℕ) → ω₁ i = ω₂ i) →
      coinStepVal π P n t h U ω₁ = coinStepVal π P n t h U ω₂ := by
  by_cases htn : t < n
  · have ih (v : Fin t) (U') := coinStepVal_meas_congr π P n (t + 1) (extendPlaneHistory h v) U'
    refine ⟨?_, fun hagree ↦ ?_⟩
    · rw [show coinStepVal π P n t h U = _ from funext (coinStepVal_lt π P htn h U)]
      refine Finset.measurable_sum Finset.univ fun v _ ↦ measurable_const.mul ?_
      by_cases hv : v ∈ U <;> simp only [hv, ↓reduceIte]
      · exact Measurable.ite (measurableSet_le (continuous_subtype_val.measurable.comp
          (measurable_pi_apply _)) measurable_const)
          (measurable_const.add (ih v (acceptUnmatched U v)).1) (ih v (rejectUnmatched U)).1
      · exact (ih v (rejectUnmatched U)).1
    · rw [coinStepVal_lt π P htn, coinStepVal_lt π P htn]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg (P.parentProb t h v * ·) ?_
      have hr := (ih v (rejectUnmatched U)).2 fun i hi ↦ hagree i (by omega)
      by_cases hv : v ∈ U <;> simp [hv, hr, hagree ⟨t, htn⟩ le_rfl,
        (ih v (acceptUnmatched U v)).2 fun i hi ↦ hagree i (by omega)]
  · have h0 : ∀ ω, coinStepVal π P n t h U ω = 0 := fun _ ↦
      by unfold coinStepVal; exact planePolicyContValue_of_le P _ (le_of_not_gt htn) _ _
    exact ⟨by rw [funext h0]; exact measurable_const, fun _ ↦ by simp [h0]⟩
termination_by n - t
private lemma integrable_coinStepVal (π : PlaneOnlinePolicy) (P : PlaneGrowthLaw) (n : ℕ)
    {t : ℕ} (ht1 : 1 ≤ t) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    Integrable (coinStepVal π P n t h U) (planeCoinMeasure n) := by
  refine Integrable.of_bound (coinStepVal_meas_congr π P n t h U).1.aestronglyMeasurable
    ((n - t : ℕ) : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [show ‖coinStepVal π P n t h U ω‖ = coinStepVal π P n t h U ω from
    Real.norm_of_nonneg (planePolicyContValue_nonneg P _ n ht1 h U)]
  exact (planePolicyContValue_le_planeOptContValue P _ n ht1 h U).trans
    (planeOptContValue_le_sub P n ht1 h U)
private lemma coin_ite_mix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (b : Prop) [Decidable b] (c a x y : ℝ) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hx : ∫ ω, f ω ∂μ = x) (hy : ∫ ω, g ω ∂μ = y) :
    (∫ ω, c * (if b then a * (1 + f ω) + (1 - a) * g ω else g ω) ∂μ =
      c * (if b then a * (1 + x) + (1 - a) * y else y)) ∧
    Integrable (fun ω ↦ c * (if b then a * (1 + f ω) + (1 - a) * g ω else g ω)) μ := by
  by_cases hb : b
  · simp only [hb, ↓reduceIte]
    have hf1 : Integrable (fun ω ↦ 1 + f ω) μ := (integrable_const (1 : ℝ)).add hf
    refine ⟨?_, ((hf1.const_mul a).add (hg.const_mul (1 - a))).const_mul c⟩
    rw [integral_const_mul, integral_add (hf1.const_mul a) (hg.const_mul (1 - a)),
      integral_const_mul, integral_const_mul, integral_add (integrable_const _) hf, hx, hy]; simp
  · simp only [hb, ↓reduceIte, integral_const_mul, hy]; exact ⟨trivial, hg.const_mul c⟩
private lemma integral_coinStepVal (π : PlaneOnlinePolicy) (P : PlaneGrowthLaw) (n : ℕ)
    {t : ℕ} (ht1 : 1 ≤ t) (h : PlaneTreeHistory t) (U : Finset (Fin t)) :
    ∫ ω : Fin n → unitInterval, coinStepVal π P n t h U ω ∂planeCoinMeasure n =
      planePolicyContValue P π n t h U := by
  by_cases htn : t < n
  · let i₀ : Fin n := ⟨t, htn⟩
    let step (v : Fin t) := coinStepVal π P n (t + 1) (extendPlaneHistory h v)
    rw [planeCoinMeasure_def, ← TauCeti.integral_integral_update_pi
      (fun _ : Fin n ↦ (volume : Measure unitInterval)) i₀
      (by simpa only [planeCoinMeasure_def] using integrable_coinStepVal π P n ht1 h U)]
    have hinner (ω) : (∫ y : unitInterval, coinStepVal π P n t h U (Function.update ω i₀ y)
        ∂volume) = ∑ v : Fin t, P.parentProb t h v * (if v ∈ U then
          π.acceptProb t h U v * (1 + step v (acceptUnmatched U v) ω) +
          (1 - π.acceptProb t h U v) * step v (rejectUnmatched U) ω
        else step v (rejectUnmatched U) ω) := by
      have hupd (v : Fin t) (U') (y) : coinStepVal π P n (t + 1) (extendPlaneHistory h v) U'
          (Function.update ω i₀ y) = step v U' ω :=
        (coinStepVal_meas_congr π P n (t + 1) _ _).2 fun j hj ↦
          Function.update_of_ne (Fin.ne_of_gt (show i₀ < j from hj)) y ω
      have hm (v : Fin t) := unitInterval_ite_mix (v ∈ U) (P.parentProb t h v)
        (π.acceptProb t h U v) (step v (acceptUnmatched U v) ω) (step v (rejectUnmatched U) ω)
        (π.acceptProb_nonneg t h U v) (π.acceptProb_le_one t h U v)
      rw [show (fun y : unitInterval ↦ coinStepVal π P n t h U (Function.update ω i₀ y)) =
          fun y : unitInterval ↦ ∑ v : Fin t, P.parentProb t h v * (if v ∈ U then
            if (y : ℝ) ≤ π.acceptProb t h U v then 1 + step v (acceptUnmatched U v) ω
            else step v (rejectUnmatched U) ω else step v (rejectUnmatched U) ω)
          from funext fun y ↦ by
            rw [coinStepVal_lt π P htn]
            exact Finset.sum_congr rfl fun v _ ↦ congrArg (P.parentProb t h v * ·)
              (by by_cases hv : v ∈ U <;> simp [hv, i₀, hupd])]
      rw [integral_finsetSum Finset.univ fun v _ ↦ (hm v).2]
      exact Finset.sum_congr rfl fun v _ ↦ (hm v).1
    have hmix (v : Fin t) := coin_ite_mix (v ∈ U) (P.parentProb t h v) (π.acceptProb t h U v)
      (planePolicyContValue P π n (t + 1) (extendPlaneHistory h v) (acceptUnmatched U v))
      (planePolicyContValue P π n (t + 1) (extendPlaneHistory h v) (rejectUnmatched U))
      (integrable_coinStepVal π P n (by omega) _ _) (integrable_coinStepVal π P n (by omega) _ _)
      (integral_coinStepVal π P n (by omega) _ _) (integral_coinStepVal π P n (by omega) _ _)
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner), ← planeCoinMeasure_def,
      integral_finsetSum Finset.univ (fun v _ ↦ (hmix v).2), planePolicyContValue_of_lt P π htn]
    exact Finset.sum_congr rfl fun v _ ↦ (hmix v).1
  · rw [show coinStepVal π P n t h U = fun _ ↦ 0 from funext fun _ ↦ by
        unfold coinStepVal; exact planePolicyContValue_of_le P _ (le_of_not_gt htn) _ _,
      integral_zero, planePolicyContValue_of_le P π (le_of_not_gt htn)]
termination_by n - t
/-- Any behavioral `π : PlaneOnlinePolicy` is realized by `π.toPlaneRandPolicy n`. -/
theorem planeRandExpectedMatchingCard_toPlaneRandPolicy (P : PlaneGrowthLaw)
    (π : PlaneOnlinePolicy) (n : ℕ) :
    planeRandExpectedMatchingCard P (planeCoinMeasure n) (π.toPlaneRandPolicy n) n =
      planeExpectedMatchingCard P π n := by
  rw [planeRandExpectedMatchingCard_eq_integral, planeExpectedMatchingCard_def]
  exact integral_coinStepVal π P n le_rfl initPlaneHistory Finset.univ
/-- Online oracle benchmark `\mathrm{OPT}(P)` in the rooted plane-oriented convention. -/
noncomputable def planeOptOn (P : PlaneGrowthLaw) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (π : PlaneRandOnlinePolicy Ω),
    r = planeRandExpectedMatchingCard P μ π n}
theorem planeOptOn_def (P : PlaneGrowthLaw) (n : ℕ) : planeOptOn P n = sSup {r : ℝ |
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (π : PlaneRandOnlinePolicy Ω), r = planeRandExpectedMatchingCard P μ π n} := by rfl
/-- The randomized oracle supremum `planeOptOn P n` equals `planeOptContValue P n 1 ...`. -/
@[simp] theorem planeOptOn_eq_planeOptContValue (P : PlaneGrowthLaw) (n : ℕ) :
    planeOptOn P n = planeOptContValue P n 1 initPlaneHistory Finset.univ := by
  rw [planeOptOn_def]; refine IsGreatest.csSup_eq ⟨⟨Fin n → unitInterval, inferInstance,
    planeCoinMeasure n, inferInstance, (planeOraclePolicy P n).toPlaneRandPolicy n,
    by rw [planeRandExpectedMatchingCard_toPlaneRandPolicy,
      planeExpectedMatchingCard_planeOraclePolicy]⟩,
    fun _ ⟨_, _, _, _, _, h⟩ ↦ h ▸ planeRandExpectedMatchingCard_le_planeOptContValue _ _ _ n⟩
theorem planeExpectedMatchingCard_le_planeOptOn (P : PlaneGrowthLaw) (π : PlaneOnlinePolicy)
    (n : ℕ) : planeExpectedMatchingCard P π n ≤ planeOptOn P n :=
  (planeExpectedMatchingCard_le_planeOptContValue P π n).trans_eq
    (planeOptOn_eq_planeOptContValue P n).symm
theorem planeRandExpectedMatchingCard_le_planeOptOn {Ω : Type*} [MeasurableSpace Ω]
    (P : PlaneGrowthLaw) (μ : Measure Ω) [IsProbabilityMeasure μ] (π : PlaneRandOnlinePolicy Ω)
    (n : ℕ) : planeRandExpectedMatchingCard P μ π n ≤ planeOptOn P n :=
  (planeRandExpectedMatchingCard_le_planeOptContValue P μ π n).trans_eq
    (planeOptOn_eq_planeOptContValue P n).symm
end
end Papers.arxiv_2609_40077
end
