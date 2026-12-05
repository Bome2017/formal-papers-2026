module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski, Guy
   Even, Agnieszka Tatarczuk, "Online Bisection with Ring Demands", arXiv:2602.10337,
   https://arxiv.org/abs/2602.10337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10337.CycleBisection
public import Papers.arxiv_2602_10337.Rebalancing
public import Papers.arxiv_2602_10337.OfflineRatio
public import Papers.arxiv_2602_10337.HstMts
public import CslibFrontier.DataStructure.Online.Behavioral

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Online Algorithm in $\mathcal{A}^k_\alpha$ and Main Corollary

Formalization of Section 4 (`sec:online`, Theorem `thm:online`, `main.tex:264-268, 918-932`) and
Corollary `col:main` (`main.tex:270-289`) of *Online Bisection with Ring Demands*
(`arXiv:2602.10337`), together with concrete non-degenerate joint-hypothesis non-vacuity witnesses.

The restricted state space $\mathcal{S}(n, k, \alpha)$ of $\alpha$-balanced colorings with at most
$2k$ cut-edges is equipped with the recoloring metric `recolorCost`, bounded in cardinality by
$2 \le |\mathcal{S}| \le n^{5k}$, and solved online by a genuine
`Cslib.DataStructure.Online.BehavioralStrategy` instantiated from our unconditional
FRT + unfair-star HST-MTS algorithm (`HstMts.lean`).

## Main definitions

* `Papers.arxiv_2602_10337.RestrictedState`: $\alpha$-balanced colorings with at most $2k$
  cut-edges, endowed with `MetricSpace`, `Fintype`, and `DecidableEq` instances.
* `Papers.arxiv_2602_10337.OnlineBisectionMem`: controller memory for the behavioral online
  bisection strategy.
* `Papers.arxiv_2602_10337.onlineBisectionStrategy`: genuine
  `Cslib.DataStructure.Online.BehavioralStrategy` in class $\mathcal{A}^k_\alpha$.

## Main results

* `Papers.arxiv_2602_10337.two_le_card_restrictedState`,
  `Papers.arxiv_2602_10337.card_restrictedState_le`: $2 \le |\mathcal{S}| \le n^{5k}$.
* `Papers.arxiv_2602_10337.thm_online`: Theorem `thm:online`, constructing an online randomized
  strategy $\mathrm{OB} \in \mathcal{A}^k_\alpha$ that is $O(k^2 \log^2 n)$-competitive against
  every offline schedule $\mathrm{OFF} \in \mathcal{A}^k_\alpha$.
* `Papers.arxiv_2602_10337.col_main`: Corollary `col:main`, constructing a
  $(3/2 + \varepsilon)$-augmented $O(\varepsilon^{-3} \log^2 n)$-competitive behavioral randomized
  online strategy against every $1$-balanced offline schedule $\mathrm{OPT}$.
-/

open scoped BigOperators ENNReal
open Cslib.DataStructure.Online

public section

namespace Papers.arxiv_2602_10337

/-- Restricted state space $\mathcal{S}(n, k, \alpha)$ of $\alpha$-balanced $2$-colorings of the
$n$-cycle with at most `2 * k` cut-edges. -/
@[ext]
structure RestrictedState (n k : ℕ) [NeZero n] (α : ℝ) where
  /-- Underlying `2`-coloring of the cycle. -/
  val : Coloring n
  /-- Membership in the restricted class `InRestrictedSpace k α`. -/
  prop : InRestrictedSpace k α val

section RestrictedMetricSpace

variable {n k : ℕ} [NeZero n] {α : ℝ}

instance : DecidableEq (RestrictedState n k α) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.val = s₂.val)
    ⟨RestrictedState.ext, congrArg RestrictedState.val⟩

noncomputable instance : Fintype (RestrictedState n k α) :=
  Fintype.ofInjective RestrictedState.val (fun _ _ h ↦ RestrictedState.ext h)

instance : MetricSpace (RestrictedState n k α) where
  dist s₁ s₂ := (recolorCost s₁.val s₂.val : ℝ)
  dist_self s := by simp [recolorCost_self]
  dist_comm s₁ s₂ := by simp [recolorCost_comm]
  dist_triangle s₁ s₂ s₃ := by
    exact_mod_cast recolorCost_triangle s₁.val s₂.val s₃.val
  eq_of_dist_eq_zero {s₁ s₂} h := by
    have hnat : recolorCost s₁.val s₂.val = 0 := by exact_mod_cast h
    exact RestrictedState.ext ((recolorCost_eq_zero_iff s₁.val s₂.val).mp hnat)

theorem restrictedState_dist_eq (s₁ s₂ : RestrictedState n k α) :
    dist s₁ s₂ = (recolorCost s₁.val s₂.val : ℝ) := by rfl

/-- The half-cycle coloring assigning `true` to `{0, ..., n/2 - 1}` is `1`-balanced for even `n`. -/
theorem half_coloring_isBalanced_one (hn : Even n) :
    IsBalanced 1 (fun v : ZMod n ↦ decide (v.val < n / 2)) := by
  rw [isBalanced_one_iff hn]
  have hcard : redCount (fun v : ZMod n ↦ decide (v.val < n / 2)) = n / 2 := by
    rw [redCount_eq_card]
    have hbij :
        (Finset.univ.filter (fun v : ZMod n ↦ decide (v.val < n / 2) = true)).card =
        (Finset.range (n / 2)).card := by
      refine Finset.card_bij (fun v _ ↦ v.val) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hv
        exact Finset.mem_range.mpr hv
      · intro u _ v _ huv
        exact ZMod.val_injective n huv
      · intro m hm
        have hm_lt : m < n / 2 := Finset.mem_range.mp hm
        have hm_n : m < n := by omega
        refine ⟨(m : ZMod n), ?_, ZMod.val_natCast_of_lt hm_n⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          ZMod.val_natCast_of_lt hm_n]
        exact hm_lt
    rw [hbij, Finset.card_range]
  have hsum := redCount_add_blueCount (fun v : ZMod n ↦ decide (v.val < n / 2))
  rw [hcard] at hsum ⊢
  rcases hn with ⟨m, rfl⟩
  omega

/-- For even `n ≥ 2`, `k ≥ 1`, and `α ≥ 1 + 1 / k`, the restricted state space
$\mathcal{S}(n, k, \alpha)$ contains at least two distinct states (a rebalanced coloring and its
complement). -/
theorem two_le_card_restrictedState (hn : Even n) (hk : 1 ≤ k) (hα : 1 + 1 / (k : ℝ) ≤ α) :
    2 ≤ Fintype.card (RestrictedState n k α) := by
  let c₀ : Coloring n := fun v ↦ decide (v.val < n / 2)
  have hc₀ : IsBalanced 1 c₀ := half_coloring_isBalanced_one hn
  obtain ⟨_, _, hcard_reb, hbal_reb⟩ := rebalanceColoring_spec hn hk hc₀
  let c := rebalanceColoring k c₀
  have hc_in : InRestrictedSpace k α c :=
    (inRestrictedSpace_iff k α c).mpr
      ⟨isBalanced_mono hα hbal_reb, hcard_reb.trans_le (min_le_left _ _)⟩
  have hflip_in : InRestrictedSpace k α (flipColoring c) :=
    (inRestrictedSpace_iff k α (flipColoring c)).mpr
      ⟨(isBalanced_flipColoring_iff α c).mpr ((inRestrictedSpace_iff k α c).mp hc_in).1,
        by rw [cutEdges_flipColoring]; exact ((inRestrictedSpace_iff k α c).mp hc_in).2⟩
  let s₁ : RestrictedState n k α := ⟨c, hc_in⟩
  let s₂ : RestrictedState n k α := ⟨flipColoring c, hflip_in⟩
  have hne : s₁ ≠ s₂ := by
    intro h
    have h0 : c 0 = flipColoring c 0 := congrFun (congrArg RestrictedState.val h) 0
    rw [flipColoring_apply] at h0
    cases hval : c 0 <;> simp [hval] at h0
  have hsub : ({s₁, s₂} : Finset (RestrictedState n k α)).card ≤
      Fintype.card (RestrictedState n k α) := Finset.card_le_univ _
  rw [Finset.card_pair hne] at hsub
  exact hsub

/-- Cardinality upper bound $|\mathcal{S}(n, k, \alpha)| \le n^{5k}$ for `n ≥ 2` and `k ≥ 1`,
proved by injecting each coloring into its base color `c 0` and its sorted list of at most `2 * k`
cut-edges. -/
theorem card_restrictedState_le (hn2 : 2 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (RestrictedState n k α) ≤ n ^ (5 * k) := by
  let enc : RestrictedState n k α → Bool × (Fin (2 * k) → Option (ZMod n)) :=
    fun s ↦ (s.val 0, fun i ↦ (sortedCutEdges (cutEdges s.val))[i.val]?)
  have henc : Function.Injective enc := by
    intro s₁ s₂ h
    have h0 : s₁.val 0 = s₂.val 0 := congrArg Prod.fst h
    have hget : ∀ i : Fin (2 * k),
        (sortedCutEdges (cutEdges s₁.val))[i.val]? =
        (sortedCutEdges (cutEdges s₂.val))[i.val]? := fun i ↦ congrFun (congrArg Prod.snd h) i
    have hlen₁ : (sortedCutEdges (cutEdges s₁.val)).length ≤ 2 * k := by
      rw [length_sortedCutEdges]; exact ((inRestrictedSpace_iff k α s₁.val).mp s₁.prop).2
    have hlen₂ : (sortedCutEdges (cutEdges s₂.val)).length ≤ 2 * k := by
      rw [length_sortedCutEdges]; exact ((inRestrictedSpace_iff k α s₂.val).mp s₂.prop).2
    have hlist : sortedCutEdges (cutEdges s₁.val) = sortedCutEdges (cutEdges s₂.val) := by
      refine List.ext_getElem? fun j ↦ ?_
      by_cases hj : j < 2 * k
      · exact hget ⟨j, hj⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hcut : cutEdges s₁.val = cutEdges s₂.val := by
      ext e
      rw [← mem_sortedCutEdges_iff, ← mem_sortedCutEdges_iff, hlist]
    apply RestrictedState.ext
    rw [eq_coloringOfCutSet s₁.val, eq_coloringOfCutSet s₂.val, hcut, h0]
  have hcard_le : Fintype.card (RestrictedState n k α) ≤
      Fintype.card (Bool × (Fin (2 * k) → Option (ZMod n))) :=
    Fintype.card_le_of_injective enc henc
  have htarget : Fintype.card (Bool × (Fin (2 * k) → Option (ZMod n))) = 2 * (n + 1) ^ (2 * k) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_option,
      ZMod.card, Fintype.card_fin]
  have h2_le : 2 ≤ n ^ k := by
    calc 2 ≤ n := hn2
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  have hnp1_le : n + 1 ≤ n ^ 2 := by
    have : n + 1 ≤ 2 * n := by omega
    have : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
    have : n ^ 2 = n * n := sq n
    omega
  have hpow : 2 * (n + 1) ^ (2 * k) ≤ n ^ (5 * k) := by
    calc 2 * (n + 1) ^ (2 * k)
        ≤ n ^ k * (n ^ 2) ^ (2 * k) :=
          Nat.mul_le_mul h2_le (Nat.pow_le_pow_left hnp1_le (2 * k))
      _ = n ^ k * n ^ (4 * k) := by rw [← pow_mul]; ring_nf
      _ = n ^ (5 * k) := by rw [← pow_add]; congr 1; omega
  exact hcard_le.trans (htarget ▸ hpow)

theorem one_add_log_card_restrictedState_le (hn : Even n) (hn2 : 2 ≤ n) (hk : 1 ≤ k)
    (hα : 1 + 1 / (k : ℝ) ≤ α) :
    1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ) ≤
      15 * (k : ℝ) * Real.log (n : ℝ) := by
  have h2 := two_le_card_restrictedState (n := n) (k := k) (α := α) hn hk hα
  have hub := card_restrictedState_le (n := n) (k := k) (α := α) hn2 hk
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (Fintype.card (RestrictedState n k α) : ℝ) := by
    have h2r : (2 : ℝ) ≤ (Fintype.card (RestrictedState n k α) : ℝ) := by exact_mod_cast h2
    linarith [Real.log_le_log (by norm_num) h2r, Real.log_two_gt_d9]
  have hlog_ub : Real.log (Fintype.card (RestrictedState n k α) : ℝ) ≤
      5 * (k : ℝ) * Real.log (n : ℝ) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (RestrictedState n k α) : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card (RestrictedState n k α))
    have hub_r : (Fintype.card (RestrictedState n k α) : ℝ) ≤ ((n : ℝ) ^ (5 * k)) := by
      exact_mod_cast hub
    calc Real.log (Fintype.card (RestrictedState n k α) : ℝ)
        ≤ Real.log ((n : ℝ) ^ (5 * k)) := Real.log_le_log hcard_pos hub_r
      _ = ((5 * k : ℕ) : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) (5 * k)
      _ = 5 * (k : ℝ) * Real.log (n : ℝ) := by push_cast; ring
  linarith

end RestrictedMetricSpace

/-! ### Behavioral Randomized Online Strategy in $\mathcal{A}^k_\alpha$ -/

/-- Internal controller memory for the behavioral randomized online bisection algorithm in
$\mathcal{A}^k_\alpha$. Starts in `.start c₀` (projecting to `c₀`), then on the first request
samples an $8$-HST `T ~ frtPMF` and transitions to `.running T st x` for all subsequent steps. -/
inductive OnlineBisectionMem (n k : ℕ) [NeZero n] (α : ℝ) : Type
  | start (c₀ : Coloring n) : OnlineBisectionMem n k α
  | running (T : HST (RestrictedState n k α)) (st : HSTState T)
      (x : RestrictedState n k α) : OnlineBisectionMem n k α

section OnlineStrategy

variable {n : ℕ} [NeZero n]

/-- Per-request hit-cost vector on `RestrictedState n k α` induced by a ring request `r`. -/
def bisectionCostVec {k : ℕ} {α : ℝ} (r : ZMod n) : RestrictedState n k α → ℝ :=
  fun s ↦ (hitCost s.val r : ℝ)

theorem bisectionCostVec_nonneg {k : ℕ} {α : ℝ} (r : ZMod n) (s : RestrictedState n k α) :
    0 ≤ bisectionCostVec r s := Nat.cast_nonneg _

/-- Behavioral randomized online strategy in class $\mathcal{A}^k_\alpha$ obtained by running the
FRT + unfair-star HST-MTS algorithm (`HstMts.lean`) on the restricted state space
`RestrictedState n k α`. -/
noncomputable abbrev onlineBisectionStrategy (hn : Even n) {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 1 + 1 / (k : ℝ) ≤ α) :
    BehavioralStrategy (onlineBisectionProblem n α) :=
  let _ : DecidablePred (IsBalanced (n := n) 1) := Classical.decPred _
  let _ : DecidablePred (HST.IsWellFormed (S := RestrictedState n k α)) := Classical.decPred _
  let hcard : 2 ≤ Fintype.card (RestrictedState n k α) :=
    two_le_card_restrictedState (n := n) (k := k) (α := α) hn hk hα
  let sDefault : RestrictedState n k α :=
    ⟨rebalanceColoring k (fun v ↦ decide (v.val < n / 2)), by
      obtain ⟨_, _, hcard_reb, hbal_reb⟩ :=
        rebalanceColoring_spec hn hk (half_coloring_isBalanced_one hn)
      exact (inRestrictedSpace_iff k α _).mpr
        ⟨isBalanced_mono hα hbal_reb, hcard_reb.trans_le (min_le_left _ _)⟩⟩
  let initStateOf : Coloring n → RestrictedState n k α := fun c₀ ↦
    if hc₀ : IsBalanced 1 c₀ then
      ⟨rebalanceColoring k c₀, by
        obtain ⟨_, _, hcard_reb, hbal_reb⟩ := rebalanceColoring_spec hn hk hc₀
        exact (inRestrictedSpace_iff k α _).mpr
          ⟨isBalanced_mono hα hbal_reb, hcard_reb.trans_le (min_le_left _ _)⟩⟩
    else sDefault
  { Mem := OnlineBisectionMem n k α
    ValidMem := fun m ↦ match m with
      | .start c₀ => IsBalanced 1 c₀
      | .running T st x => T.IsWellFormed ∧ st.Valid ∧ x ∈ T.leaves
    project := fun m ↦ match m with
      | .start c₀ => c₀
      | .running _ _ x => x.val
    init := fun c₀ ↦ .start c₀
    step := fun m r ↦ match m with
      | .start c₀ =>
        let x₀ := initStateOf c₀
        (frtPMF hcard).bind fun T ↦
          if hwf : T.IsWellFormed then
            let st₀ := initHSTState T x₀
            let hv₀ := initHSTState_valid hwf x₀
            let st₁ := (hstStep hwf st₀ hv₀ (bisectionCostVec r)).1
            let hv₁ := hstStep_valid hwf st₀ hv₀ (bisectionCostVec r)
            (hstCoupling st₀ st₁ hv₀ hv₁ x₀).map fun y ↦ .running T st₁ y
          else PMF.pure (.start c₀)
      | .running T st x =>
        let _ : Decidable (T.IsWellFormed ∧ st.Valid) := Classical.propDecidable _
        if h : T.IsWellFormed ∧ st.Valid then
          let st' := (hstStep h.1 st h.2 (bisectionCostVec r)).1
          let hv' := hstStep_valid h.1 st h.2 (bisectionCostVec r)
          (hstCoupling st st' h.2 hv' x).map fun y ↦ .running T st' y
        else PMF.pure (.running T st x)
    valid_init := fun hs₀ ↦ ⟨hs₀, rfl⟩
    valid_step := by
      intro m r hm m' hm'
      cases m with
      | start c₀ =>
        simp only [PMF.mem_support_bind_iff] at hm'
        rcases hm' with ⟨T, hT, hm'⟩
        have hwf : T.IsWellFormed := (frtPMF_valid hcard hT).1
        simp only [hwf, ↓reduceDIte, PMF.mem_support_map_iff] at hm'
        rcases hm' with ⟨y, hy, rfl⟩
        have hy_leaf : y ∈ T.leaves :=
          hstCoupling_support_subset_leaves _ _ _ _ _ y hy
        exact ⟨⟨hwf, hstStep_valid hwf _ _ _, hy_leaf⟩,
          ((inRestrictedSpace_iff k α y.val).mp y.prop).1⟩
      | running T st x =>
        have h : T.IsWellFormed ∧ st.Valid := ⟨hm.1, hm.2.1⟩
        simp only [h.1, h.2, and_self, ↓reduceDIte, PMF.mem_support_map_iff] at hm'
        rcases hm' with ⟨y, hy, rfl⟩
        have hy_leaf : y ∈ T.leaves :=
          hstCoupling_support_subset_leaves _ _ _ _ _ y hy
        exact ⟨⟨h.1, hstStep_valid h.1 st h.2 _, hy_leaf⟩,
          ((inRestrictedSpace_iff k α y.val).mp y.prop).1⟩ }

/-- Every supported output state of `onlineBisectionStrategy` lies inside `InRestrictedSpace k α`
(both `α`-balanced and having at most `2 * k` cut-edges). -/
theorem onlineBisectionStrategy_inRestrictedSpace (hn : Even n) {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 1 + 1 / (k : ℝ) ≤ α) {m : (onlineBisectionStrategy hn hk hα).Mem}
    (r : ZMod n) (hm : (onlineBisectionStrategy hn hk hα).ValidMem m)
    {m' : (onlineBisectionStrategy hn hk hα).Mem}
    (hm' : m' ∈ ((onlineBisectionStrategy hn hk hα).step m r).support) :
    InRestrictedSpace k α ((onlineBisectionStrategy hn hk hα).project m') := by
  let hcard := two_le_card_restrictedState (n := n) (k := k) (α := α) hn hk hα
  cases m with
  | start c₀ =>
    unfold onlineBisectionStrategy at hm' ⊢
    dsimp only at hm' ⊢
    rw [PMF.mem_support_bind_iff] at hm'
    rcases hm' with ⟨T, hT, hm'⟩
    have hwf : T.IsWellFormed := (frtPMF_valid hcard hT).1
    simp only [hwf, ↓reduceDIte, PMF.mem_support_map_iff] at hm'
    rcases hm' with ⟨y, _, rfl⟩
    exact y.prop
  | running T st x =>
    have h : T.IsWellFormed ∧ st.Valid := ⟨hm.1, hm.2.1⟩
    unfold onlineBisectionStrategy at hm' ⊢
    dsimp only at hm' ⊢
    simp only [h.1, h.2, and_self, ↓reduceDIte] at hm'
    rw [PMF.mem_support_map_iff] at hm'
    rcases hm' with ⟨y, _, rfl⟩
    exact y.prop

private theorem onlineBisectionStrategy_expectedCostFrom_running
    (hn : Even n) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 1 + 1 / (k : ℝ) ≤ α)
    {T : HST (RestrictedState n k α)} (hwf : T.IsWellFormed)
    (st : HSTState T) (hv : st.Valid) (x : RestrictedState n k α) (reqs : List (ZMod n)) :
    (onlineBisectionStrategy hn hk hα).expectedCostFrom (.running T st x) reqs =
      hstWalkExpectedCostFrom hwf (fun u c v ↦ c u + dist u v) st hv x
        (reqs.map bisectionCostVec) := by
  induction reqs generalizing st hv x with
  | nil =>
    rw [List.map_nil, hstWalkExpectedCostFrom_nil]
    exact BehavioralStrategy.expectedCostFrom_nil (onlineBisectionStrategy hn hk hα)
      (.running T st x)
  | cons r rs ih =>
    rw [List.map_cons, hstWalkExpectedCostFrom_cons]
    change (∑' m', (onlineBisectionStrategy hn hk hα).step (.running T st x) r m' *
      ((((onlineBisectionProblem n α).stepCost x.val r
          ((onlineBisectionStrategy hn hk hα).project m') : ℕ) : ℝ≥0∞) +
        (onlineBisectionStrategy hn hk hα).expectedCostFrom m' rs)) = _
    have hstep :
        (onlineBisectionStrategy hn hk hα).step (.running T st x) r =
        (hstCoupling st (hstStep hwf st hv (bisectionCostVec r)).1 hv
            (hstStep_valid hwf st hv (bisectionCostVec r)) x).map
          (fun y ↦ .running T (hstStep hwf st hv (bisectionCostVec r)).1 y) := by
      unfold onlineBisectionStrategy
      dsimp only
      simp only [hwf, hv, and_self, ↓reduceDIte]
    rw [hstep, Cslib.Probability.PMF.tsum_map_mul]
    refine tsum_congr fun y ↦ ?_
    congr 1
    have hcost :
        (((onlineBisectionProblem n α).stepCost x.val r y.val : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (bisectionCostVec r x + dist x y) := by
      change ((hitCost x.val r + recolorCost x.val y.val : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((hitCost x.val r : ℝ) + (recolorCost x.val y.val : ℝ))
      rw [← Nat.cast_add, ENNReal.ofReal_natCast]
    have hproj2 :
        (onlineBisectionStrategy hn hk hα).project
          (.running T (hstStep hwf st hv (bisectionCostVec r)).1 y) = y.val := rfl
    rw [hproj2, hcost, ih]

private theorem onlineBisectionStrategy_expectedCost_le
    (hn : Even n) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 1 + 1 / (k : ℝ) ≤ α)
    {c₀ : Coloring n} (hc₀ : IsBalanced 1 c₀) (reqs : List (ZMod n)) :
    let hcard := two_le_card_restrictedState (n := n) (k := k) (α := α) hn hk hα
    let x₀ : RestrictedState n k α := ⟨rebalanceColoring k c₀, by
      obtain ⟨_, _, hcard_reb, hbal_reb⟩ := rebalanceColoring_spec hn hk hc₀
      exact (inRestrictedSpace_iff k α _).mpr
        ⟨isBalanced_mono hα hbal_reb, hcard_reb.trans_le (min_le_left _ _)⟩⟩
    (onlineBisectionStrategy hn hk hα).expectedCost c₀ reqs ≤
      ENNReal.ofReal (2 * (n : ℝ)) +
        frtMtsExpectedCost hcard (fun u c v ↦ c u + dist u v) x₀ (reqs.map bisectionCostVec) := by
  dsimp only
  set hcard := two_le_card_restrictedState (n := n) (k := k) (α := α) hn hk hα
  set x₀ : RestrictedState n k α := ⟨rebalanceColoring k c₀, by
    obtain ⟨_, _, hcard_reb, hbal_reb⟩ := rebalanceColoring_spec hn hk hc₀
    exact (inRestrictedSpace_iff k α _).mpr
      ⟨isBalanced_mono hα hbal_reb, hcard_reb.trans_le (min_le_left _ _)⟩⟩
  cases reqs with
  | nil =>
    change (0 : ℝ≥0∞) ≤ _
    exact zero_le
  | cons r rs =>
    change (∑' m', (onlineBisectionStrategy hn hk hα).step (.start c₀) r m' *
      ((((onlineBisectionProblem n α).stepCost c₀ r
          ((onlineBisectionStrategy hn hk hα).project m') : ℕ) : ℝ≥0∞) +
        (onlineBisectionStrategy hn hk hα).expectedCostFrom m' rs)) ≤ _
    have hstep0 :
        (onlineBisectionStrategy hn hk hα).step (.start c₀) r =
        (frtPMF hcard).bind (fun T ↦
          let _ : DecidablePred (HST.IsWellFormed (S := RestrictedState n k α)) :=
            Classical.decPred _
          if hwf : T.IsWellFormed then
            let st₀ := initHSTState T x₀
            let hv₀ := initHSTState_valid hwf x₀
            let st₁ := (hstStep hwf st₀ hv₀ (bisectionCostVec r)).1
            let hv₁ := hstStep_valid hwf st₀ hv₀ (bisectionCostVec r)
            (hstCoupling st₀ st₁ hv₀ hv₁ x₀).map fun y ↦ .running T st₁ y
          else PMF.pure (.start c₀)) := by
      unfold onlineBisectionStrategy
      dsimp only
      simp only [hc₀, ↓reduceDIte]
      rfl
    rw [hstep0, Cslib.Probability.PMF.tsum_bind_mul, frtMtsExpectedCost_eq]
    let _ : DecidablePred (HST.IsWellFormed (S := RestrictedState n k α)) := Classical.decPred _
    have hpt : ∀ T : HST (RestrictedState n k α),
        frtPMF hcard T *
          (∑' m',
            (if hwf : T.IsWellFormed then
              let st₀ := initHSTState T x₀
              let hv₀ := initHSTState_valid hwf x₀
              let st₁ := (hstStep hwf st₀ hv₀ (bisectionCostVec r)).1
              let hv₁ := hstStep_valid hwf st₀ hv₀ (bisectionCostVec r)
              (hstCoupling st₀ st₁ hv₀ hv₁ x₀).map fun y ↦ .running T st₁ y
            else PMF.pure (.start c₀)) m' *
              ((((onlineBisectionProblem n α).stepCost c₀ r
                  ((onlineBisectionStrategy hn hk hα).project m') : ℕ) : ℝ≥0∞) +
                (onlineBisectionStrategy hn hk hα).expectedCostFrom m' rs)) ≤
        frtPMF hcard T * ENNReal.ofReal (2 * (n : ℝ)) +
        frtPMF hcard T *
          (if hwf : T.IsWellFormed then
            hstWalkExpectedCostFrom hwf (fun u c v ↦ c u + dist u v)
              (initHSTState T x₀) (initHSTState_valid hwf x₀) x₀
              ((r :: rs).map bisectionCostVec)
          else 0) := by
      intro T
      by_cases hT : T ∈ (frtPMF hcard).support
      · have hwf : T.IsWellFormed := (frtPMF_valid hcard hT).1
        simp only [hwf, ↓reduceDIte, Cslib.Probability.PMF.tsum_map_mul]
        rw [List.map_cons, hstWalkExpectedCostFrom_cons, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        set st₀ := initHSTState T x₀
        set hv₀ := initHSTState_valid hwf x₀
        set st₁ := (hstStep hwf st₀ hv₀ (bisectionCostVec r)).1
        set hv₁ := hstStep_valid hwf st₀ hv₀ (bisectionCostVec r)
        have hstep_y : ∀ y : RestrictedState n k α,
            hstCoupling st₀ st₁ hv₀ hv₁ x₀ y *
              ((((onlineBisectionProblem n α).stepCost c₀ r y.val : ℕ) : ℝ≥0∞) +
                (onlineBisectionStrategy hn hk hα).expectedCostFrom (.running T st₁ y) rs) ≤
            hstCoupling st₀ st₁ hv₀ hv₁ x₀ y * ENNReal.ofReal (2 * (n : ℝ)) +
            hstCoupling st₀ st₁ hv₀ hv₁ x₀ y *
              (ENNReal.ofReal (bisectionCostVec r x₀ + dist x₀ y) +
                hstWalkExpectedCostFrom hwf (fun u c v ↦ c u + dist u v) st₁ hv₁ y
                  (rs.map bisectionCostVec)) := by
          intro y
          rw [onlineBisectionStrategy_expectedCostFrom_running hn hk hα hwf st₁ hv₁ y rs, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← add_assoc]
          refine add_le_add ?_ le_rfl
          have h1 := hitCost_le_add_recolorCost c₀ x₀.val r
          have h2 := recolorCost_triangle c₀ x₀.val y.val
          have h3 := recolorCost_le_n c₀ x₀.val
          have hle_nat :
              hitCost c₀ r + recolorCost c₀ y.val ≤
                2 * n + (hitCost x₀.val r + recolorCost x₀.val y.val) := by omega
          have hle_real : ((hitCost c₀ r + recolorCost c₀ y.val : ℕ) : ℝ) ≤
              2 * (n : ℝ) + (bisectionCostVec r x₀ + dist x₀ y) := by
            rw [restrictedState_dist_eq]
            dsimp only [bisectionCostVec]
            exact_mod_cast hle_nat
          change ((hitCost c₀ r + recolorCost c₀ y.val : ℕ) : ℝ≥0∞) ≤ _
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_add (by positivity)
              (add_nonneg (bisectionCostVec_nonneg r x₀) dist_nonneg)]
          exact ENNReal.ofReal_le_ofReal hle_real
        calc ∑' y, hstCoupling st₀ st₁ hv₀ hv₁ x₀ y *
              ((((onlineBisectionProblem n α).stepCost c₀ r y.val : ℕ) : ℝ≥0∞) +
                (onlineBisectionStrategy hn hk hα).expectedCostFrom (.running T st₁ y) rs)
            ≤ ∑' y, (hstCoupling st₀ st₁ hv₀ hv₁ x₀ y * ENNReal.ofReal (2 * (n : ℝ)) +
                hstCoupling st₀ st₁ hv₀ hv₁ x₀ y *
                  (ENNReal.ofReal (bisectionCostVec r x₀ + dist x₀ y) +
                    hstWalkExpectedCostFrom hwf (fun u c v ↦ c u + dist u v) st₁ hv₁ y
                      (rs.map bisectionCostVec))) := tsum_le_tsum hstep_y
          _ = ENNReal.ofReal (2 * (n : ℝ)) +
              ∑' y, hstCoupling st₀ st₁ hv₀ hv₁ x₀ y *
                (ENNReal.ofReal (bisectionCostVec r x₀ + dist x₀ y) +
                  hstWalkExpectedCostFrom hwf (fun u c v ↦ c u + dist u v) st₁ hv₁ y
                    (rs.map bisectionCostVec)) := by
              rw [tsum_add, ENNReal.tsum_mul_right, (hstCoupling st₀ st₁ hv₀ hv₁ x₀).tsum_coe,
                one_mul]
      · rw [(PMF.apply_eq_zero_iff (frtPMF hcard) T).mpr hT]
        simp
    have hsum := tsum_le_tsum hpt
    rw [tsum_add, ENNReal.tsum_mul_right, (frtPMF hcard).tsum_coe, one_mul] at hsum
    exact hsum

private lemma mtsOfflineCost_le_two_mul_schedule {k : ℕ} {α : ℝ}
    (x₀ : RestrictedState n k α) (reqs : List (ZMod n)) (states : List (Coloring n))
    (hlen : states.length = reqs.length) (hmem : ∀ c ∈ states, InRestrictedSpace k α c) :
    ∃ zs : List (RestrictedState n k α),
      zs.length = reqs.length ∧
      mtsOfflineCost x₀ (reqs.map bisectionCostVec) zs ≤
        2 * ((scheduleHitCost x₀.val reqs states +
          scheduleRecolorCost x₀.val reqs states : ℕ) : ℝ) := by
  induction reqs generalizing x₀ states with
  | nil =>
    cases states with
    | nil => exact ⟨[], rfl, by simp [mtsOfflineCost_nil]⟩
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases states with
    | nil => simp at hlen
    | cons c cs =>
      have hc : InRestrictedSpace k α c := hmem c List.mem_cons_self
      have hcs : ∀ d ∈ cs, InRestrictedSpace k α d := fun d hd ↦ hmem d (List.mem_cons_of_mem c hd)
      let x₁ : RestrictedState n k α := ⟨c, hc⟩
      obtain ⟨zs', hzs'_len, hzs'_le⟩ := ih x₁ cs (by simpa using hlen) hcs
      refine ⟨x₁ :: zs', by simpa using hzs'_len, ?_⟩
      rw [List.map_cons, mtsOfflineCost_cons, scheduleHitCost_cons, scheduleRecolorCost_cons]
      have hhit : hitCost c r ≤ hitCost x₀.val r + recolorCost x₀.val c := by
        have h1 := hitCost_le_add_recolorCost c x₀.val r
        rw [recolorCost_comm] at h1
        exact h1
      have hstep : dist x₀ x₁ + bisectionCostVec r x₁ ≤
          2 * ((hitCost x₀.val r + recolorCost x₀.val c : ℕ) : ℝ) := by
        rw [restrictedState_dist_eq]
        dsimp only [bisectionCostVec, x₁]
        have hnat : recolorCost x₀.val c + hitCost c r ≤
            2 * (hitCost x₀.val r + recolorCost x₀.val c) := by omega
        exact_mod_cast hnat
      push_cast at hstep hzs'_le ⊢
      linarith

/-- **Theorem `thm:online`** (`main.tex:264-268, 926-932`): for every even $n \ge 2$, integer
$k \ge 1$, and $\alpha \ge 1 + 1/k$, there exists a behavioral randomized online algorithm
$\mathrm{OB} \in \mathcal{A}^k_\alpha$ (given explicitly by `onlineBisectionStrategy`) and a
constant $\beta \ge 0$ depending only on $(n, k, \alpha)$ such that for every $1$-balanced initial
coloring $c_0$, every request sequence $\sigma$, and every valid offline schedule
$\mathrm{OFF} \in \mathcal{A}^k_\alpha$,
$$\mathbb{E}[\mathrm{OB}(\sigma)] \le
  4608000 \cdot k^2 (\ln n)^2 \cdot \mathrm{OFF}(\sigma) + \beta.$$ -/
theorem thm_online (hn : Even n) (hn2 : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 1 + 1 / (k : ℝ) ≤ α) :
    ∃ (B : BehavioralStrategy (onlineBisectionProblem n α)) (β : ℝ),
      0 ≤ β ∧
      (∀ {m} (r : ZMod n), B.ValidMem m →
        ∀ m' ∈ (B.step m r).support, InRestrictedSpace k α (B.project m')) ∧
      ∀ (c₀ : Coloring n), IsBalanced 1 c₀ →
        ∀ (reqs : List (ZMod n)) (offStates : List (Coloring n)),
          IsValidClassSchedule k α (rebalanceColoring k c₀) reqs offStates →
          B.expectedCost c₀ reqs ≤
            ENNReal.ofReal (4608000 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) *
              (classScheduleCost c₀ (rebalanceColoring k c₀) reqs offStates : ℝ≥0∞) +
            ENNReal.ofReal β := by
  let hcard := two_le_card_restrictedState (n := n) (k := k) (α := α) hn hk hα
  obtain ⟨β_mts, hβ_mts_nn, hfrt⟩ :=
    frtMtsExpectedCost_le_of_stepCost_le (S := RestrictedState n k α) hcard
  refine ⟨onlineBisectionStrategy hn hk hα, 2 * (n : ℝ) + 2 * β_mts, by positivity,
    fun r hm m' hm' ↦ onlineBisectionStrategy_inRestrictedSpace hn hk hα r hm hm', ?_⟩
  intro c₀ hc₀ reqs offStates hoff
  rw [isValidClassSchedule_iff] at hoff
  obtain ⟨hinit_in, hlen, hmem⟩ := hoff
  let x₀ : RestrictedState n k α := ⟨rebalanceColoring k c₀, hinit_in⟩
  have hwalk := onlineBisectionStrategy_expectedCost_le hn hk hα hc₀ reqs
  obtain ⟨zs, hzs_len, hzs_le⟩ := mtsOfflineCost_le_two_mul_schedule x₀ reqs offStates hlen hmem
  have hreqs_nn : ∀ c ∈ reqs.map bisectionCostVec, ∀ x : RestrictedState n k α, 0 ≤ c x := by
    intro c hc x
    rcases List.mem_map.mp hc with ⟨r, _, rfl⟩
    exact bisectionCostVec_nonneg r x
  have hstep_dom : ∀ c ∈ reqs.map bisectionCostVec, ∀ u v : RestrictedState n k α,
      c u + dist u v ≤ 2 * (dist u v + c v) := by
    intro c hc u v
    rcases List.mem_map.mp hc with ⟨r, _, rfl⟩
    rw [restrictedState_dist_eq]
    dsimp only [bisectionCostVec]
    have h1 := hitCost_le_add_recolorCost u.val v.val r
    have hnat : hitCost u.val r + recolorCost u.val v.val ≤
        2 * (recolorCost u.val v.val + hitCost v.val r) := by omega
    exact_mod_cast hnat
  have hbound := hfrt (stepCost := fun u c v ↦ c u + dist u v) (α := 2) (by norm_num)
    x₀ x₀ (reqs.map bisectionCostVec) hreqs_nn hstep_dom zs (by simpa using hzs_len)
  have hlog_bd := one_add_log_card_restrictedState_le (n := n) (k := k) (α := α) hn hn2 hk hα
  have hlog_nn : 0 ≤ 1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card (RestrictedState n k α) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Fintype.card (RestrictedState n k α))
    linarith [Real.log_nonneg h1]
  have hsq : (1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ)) ^ 2 ≤
      225 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := mul_self_le_mul_self hlog_nn hlog_bd
    nlinarith
  have hsched_le : ((scheduleHitCost x₀.val reqs offStates +
      scheduleRecolorCost x₀.val reqs offStates : ℕ) : ℝ) ≤
      (classScheduleCost c₀ (rebalanceColoring k c₀) reqs offStates : ℝ) := by
    rw [classScheduleCost_eq]
    dsimp only [x₀]
    exact_mod_cast (by omega :
      scheduleHitCost (rebalanceColoring k c₀) reqs offStates +
          scheduleRecolorCost (rebalanceColoring k c₀) reqs offStates ≤
        recolorCost c₀ (rebalanceColoring k c₀) +
          scheduleHitCost (rebalanceColoring k c₀) reqs offStates +
          scheduleRecolorCost (rebalanceColoring k c₀) reqs offStates)
  have hreal_bound :
      2 * (n : ℝ) +
        2 * (5120 * (1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ)) ^ 2 *
          mtsOfflineCost x₀ (reqs.map bisectionCostVec) zs + β_mts) ≤
      4608000 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
        (classScheduleCost c₀ (rebalanceColoring k c₀) reqs offStates : ℝ) +
        (2 * (n : ℝ) + 2 * β_mts) := by
    have hmts_nn : 0 ≤ mtsOfflineCost x₀ (reqs.map bisectionCostVec) zs :=
      mtsOfflineCost_nonneg x₀ (reqs.map bisectionCostVec) hreqs_nn zs
    have hcoeff_nn : 0 ≤ 4608000 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by positivity
    have h1 : 10240 * (1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ)) ^ 2 *
        mtsOfflineCost x₀ (reqs.map bisectionCostVec) zs ≤
        10240 * (225 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) *
          (2 * (classScheduleCost c₀ (rebalanceColoring k c₀) reqs offStates : ℝ)) := by
      have ha : 10240 * (1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ)) ^ 2 ≤
          10240 * (225 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by linarith
      exact mul_le_mul ha (by linarith) hmts_nn (by positivity)
    linarith
  have hfrt_nn : 0 ≤ 2 * (5120 * (1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ)) ^ 2 *
      mtsOfflineCost x₀ (reqs.map bisectionCostVec) zs + β_mts) := by
    have := mtsOfflineCost_nonneg x₀ (reqs.map bisectionCostVec) hreqs_nn zs
    positivity
  calc (onlineBisectionStrategy hn hk hα).expectedCost c₀ reqs
      ≤ ENNReal.ofReal (2 * (n : ℝ)) +
          frtMtsExpectedCost hcard (fun u c v ↦ c u + dist u v) x₀ (reqs.map bisectionCostVec) :=
        hwalk
    _ ≤ ENNReal.ofReal (2 * (n : ℝ)) +
          ENNReal.ofReal
            (2 * (5120 * (1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ)) ^ 2 *
              mtsOfflineCost x₀ (reqs.map bisectionCostVec) zs + β_mts)) :=
        add_le_add le_rfl hbound
    _ = ENNReal.ofReal (2 * (n : ℝ) +
          2 * (5120 * (1 + Real.log (Fintype.card (RestrictedState n k α) : ℝ)) ^ 2 *
            mtsOfflineCost x₀ (reqs.map bisectionCostVec) zs + β_mts)) :=
        (ENNReal.ofReal_add (by positivity) hfrt_nn).symm
    _ ≤ ENNReal.ofReal (4608000 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 *
          (classScheduleCost c₀ (rebalanceColoring k c₀) reqs offStates : ℝ) +
          (2 * (n : ℝ) + 2 * β_mts)) :=
        ENNReal.ofReal_le_ofReal hreal_bound
    _ = ENNReal.ofReal (4608000 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) *
          (classScheduleCost c₀ (rebalanceColoring k c₀) reqs offStates : ℝ≥0∞) +
        ENNReal.ofReal (2 * (n : ℝ) + 2 * β_mts) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- Lift a behavioral strategy for `onlineBisectionProblem n α₁` to any larger augmentation
factor `α₂ ≥ α₁`, preserving expected costs identically. -/
noncomputable abbrev liftBehavioralStrategy {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (B : BehavioralStrategy (onlineBisectionProblem n α₁)) :
    BehavioralStrategy (onlineBisectionProblem n α₂) where
  Mem := B.Mem
  ValidMem := B.ValidMem
  project := B.project
  init := B.init
  step := B.step
  valid_init hs₀ := B.valid_init hs₀
  valid_step r hm m' hm' :=
    ⟨(B.valid_step r hm m' hm').1, isBalanced_mono hα (B.valid_step r hm m' hm').2⟩

private theorem liftBehavioralStrategy_expectedCost {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (B : BehavioralStrategy (onlineBisectionProblem n α₁)) (c₀ : Coloring n)
    (reqs : List (ZMod n)) :
    (liftBehavioralStrategy hα B).expectedCost c₀ reqs = B.expectedCost c₀ reqs := by
  have hfrom : ∀ (m : B.Mem) (rs : List (ZMod n)),
      (liftBehavioralStrategy hα B).expectedCostFrom m rs = B.expectedCostFrom m rs := by
    intro m rs
    induction rs generalizing m with
    | nil =>
      exact (BehavioralStrategy.expectedCostFrom_nil (liftBehavioralStrategy hα B) m).trans
        (BehavioralStrategy.expectedCostFrom_nil B m).symm
    | cons r rs ih =>
      change (∑' m', B.step m r m' *
          ((((hitCost (B.project m) r + recolorCost (B.project m) (B.project m')) : ℕ) : ℝ≥0∞) +
            (liftBehavioralStrategy hα B).expectedCostFrom m' rs)) =
        ∑' m', B.step m r m' *
          ((((hitCost (B.project m) r + recolorCost (B.project m) (B.project m')) : ℕ) : ℝ≥0∞) +
            B.expectedCostFrom m' rs)
      refine tsum_congr fun m' ↦ ?_
      rw [ih m']
  exact hfrom (B.init c₀) reqs

/-- **Corollary `col:main`** (`main.tex:270-289`): for every even $n \ge 2$ and every
$\varepsilon \in (0, 1/2]$, there exists a $(3/2 + \varepsilon)$-augmented behavioral randomized
online algorithm for online bisection with ring demands on $n$ nodes that is
$O(\varepsilon^{-3} \cdot \log^2 n)$-competitive against every $1$-balanced offline schedule
$\mathrm{OPT}$ (explicitly with competitive ratio $147456000 \cdot \varepsilon^{-3} (\ln n)^2$
and finite additive constant $\beta \ge 0$ independent of $c_0$, $\sigma$, and $\mathrm{OPT}$). -/
theorem col_main (hn : Even n) (hn2 : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (B : BehavioralStrategy (onlineBisectionProblem n ((3 : ℝ) / 2 + ε))) (β : ℝ),
      0 ≤ β ∧
      ∀ (c₀ : Coloring n), IsBalanced 1 c₀ →
        ∀ (reqs : List (ZMod n)) (optStates : List (Coloring n)),
          (onlineBisectionProblem n 1).ValidSchedule c₀ reqs optStates →
          B.expectedCost c₀ reqs ≤
            ENNReal.ofReal (147456000 * ε⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 2) *
              ((onlineBisectionProblem n 1).scheduleCost c₀ reqs optStates : ℝ≥0∞) +
            ENNReal.ofReal β := by
  let k : ℕ := Nat.ceil ε⁻¹
  have hεinv_ge2 : (2 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]
    linarith
  have hk_ge2 : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ (k : ℝ) := hεinv_ge2.trans (Nat.le_ceil ε⁻¹)
    exact_mod_cast h1
  have hk : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinvk_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1 : ε⁻¹ ≤ (k : ℝ) := Nat.le_ceil ε⁻¹
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    rw [mul_inv_cancel₀ hε0.ne'] at h2
    linarith
  have hk_le : (k : ℝ) ≤ 2 * ε⁻¹ := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ε⁻¹)
    linarith
  let α : ℝ := (3 : ℝ) / 2 + 1 / (k : ℝ)
  have hα_lb : 1 + 1 / (k : ℝ) ≤ α := by dsimp only [α]; linarith
  have hα_ub : α ≤ (3 : ℝ) / 2 + ε := by dsimp only [α]; linarith
  obtain ⟨B₀, β_onl, hβ_onl_nn, _, honline⟩ := thm_online (n := n) hn hn2 hk hα_lb
  let β_main : ℝ :=
    4608000 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 * ((3 : ℝ) / 2 * (n : ℝ)) + β_onl
  refine ⟨liftBehavioralStrategy hα_ub B₀, β_main, by positivity, ?_⟩
  intro c₀ hc₀ reqs optStates hopt_valid
  obtain ⟨offAlg, hoff⟩ := thm_offline (n := n) hn hn2 hk hc₀
  obtain ⟨hoff_valid, hoff_le⟩ := hoff reqs
  have hoff_opt := hoff_le optStates hopt_valid
  have honl_bound := honline c₀ hc₀ reqs (offAlg reqs) hoff_valid
  rw [liftBehavioralStrategy_expectedCost]
  set C₁ : ℝ := 4608000 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
    have : 3 * k + 1 ≤ 4 * k := by omega
    exact_mod_cast this
  have hratio_le : C₁ * ((3 * k + 1 : ℕ) : ℝ) ≤ 147456000 * ε⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 2 := by
    have hk3 : (k : ℝ) ^ 3 ≤ 8 * ε⁻¹ ^ 3 := by
      have h1 : (k : ℝ) ^ 3 ≤ (2 * ε⁻¹) ^ 3 :=
        pow_le_pow_left₀ hk_pos.le hk_le 3
      linarith
    have hlog_sq_nn : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hk3 hlog_sq_nn
    have hstep1 : C₁ * ((3 * k + 1 : ℕ) : ℝ) ≤ C₁ * (4 * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left h3k_le hC₁_nn
    have halg : C₁ * (4 * (k : ℝ)) = 18432000 * (k : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [C₁]; ring
    linarith
  set optCost : ℕ := (onlineBisectionProblem n 1).scheduleCost c₀ reqs optStates
  set offCost : ℕ := classScheduleCost c₀ (rebalanceColoring k c₀) reqs (offAlg reqs)
  have hreal_final :
      C₁ * (offCost : ℝ) + β_onl ≤
        147456000 * ε⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 2 * (optCost : ℝ) + β_main := by
    have h1 := mul_le_mul_of_nonneg_left hoff_opt hC₁_nn
    have h2 := mul_le_mul_of_nonneg_right hratio_le (Nat.cast_nonneg optCost)
    dsimp only [β_main]
    linarith
  calc B₀.expectedCost c₀ reqs
      ≤ ENNReal.ofReal C₁ * (offCost : ℝ≥0∞) + ENNReal.ofReal β_onl := honl_bound
    _ = ENNReal.ofReal (C₁ * (offCost : ℝ) + β_onl) := by
        rw [ENNReal.ofReal_add (by positivity) hβ_onl_nn,
          ENNReal.ofReal_mul hC₁_nn, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal
          (147456000 * ε⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 2 * (optCost : ℝ) + β_main) :=
        ENNReal.ofReal_le_ofReal hreal_final
    _ = ENNReal.ofReal (147456000 * ε⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ 2) * (optCost : ℝ≥0∞) +
        ENNReal.ofReal β_main := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end OnlineStrategy

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete alternating `1`-balanced coloring on the `8`-cycle with `8` cut-edges
(strictly exceeding `2 * k = 4` for `k = 2`). -/
private def witnessAltColoring8 : Coloring 8 :=
  fun v ↦ decide (v.val % 2 = 0)

private lemma witnessAltColoring8_balanced : IsBalanced 1 witnessAltColoring8 := by
  rw [isBalanced_one_iff (by decide : Even 8)]
  have hcard : redCount witnessAltColoring8 = 4 := by
    rw [redCount_eq_card]
    decide
  have hsum := redCount_add_blueCount witnessAltColoring8
  omega

private lemma witnessAltColoring8_cutEdges_card : (cutEdges witnessAltColoring8).card = 8 := by
  have h : cutEdges witnessAltColoring8 =
      Finset.univ.filter
        (fun v : ZMod 8 ↦ witnessAltColoring8 v ≠ witnessAltColoring8 (v + 1)) := by
    ext v; simp [mem_cutEdges_iff]
  rw [h]
  decide

/-- Joint non-vacuity witness for `lem_rebalancing`: on `n = 8, k = 2`, the alternating
`1`-balanced cut-edge set has `8 > 2 * 2` cut-edges and strictly reduces to `4` cut-edges. -/
theorem witness_lem_rebalancing :
    ∃ (C : Finset (ZMod 8)),
      IsValidCutSet C ∧ IsBalancedCut 1 C ∧ 2 * 2 < C.card ∧
        IsValidCutSet (globalRebalance 2 C) ∧
        globalRebalance 2 C ⊆ C ∧
        (globalRebalance 2 C).card = 4 ∧
        IsBalancedCut (1 + 1 / (2 : ℝ)) (globalRebalance 2 C) := by
  refine ⟨cutEdges witnessAltColoring8, cutEdges_even witnessAltColoring8,
    (isBalanced_iff_isBalancedCut 1 witnessAltColoring8).mp witnessAltColoring8_balanced, ?_, ?_⟩
  · rw [witnessAltColoring8_cutEdges_card]; omega
  · obtain ⟨hsub, hv, hcard, hbal⟩ :=
      lem_rebalancing (n := 8) (by decide : Even 8) (k := 2) (by omega)
        (cutEdges_even witnessAltColoring8)
        ((isBalanced_iff_isBalancedCut 1 witnessAltColoring8).mp witnessAltColoring8_balanced)
    rw [witnessAltColoring8_cutEdges_card] at hcard
    exact ⟨hv, hsub, by simpa using hcard, hbal⟩

/-- Joint non-vacuity witness for `thm_offline`, `thm_online`, and `col_main`: on `n = 8, k = 2`
and `ε = 1 / 3`, there exists a `1`-balanced initial coloring with `8` cut-edges and a nonempty
request sequence `[0, 1]` jointly satisfying all hypotheses of `col_main`. -/
theorem witness_col_main :
    ∃ (c₀ : Coloring 8)
      (B : BehavioralStrategy (onlineBisectionProblem 8 ((3 : ℝ) / 2 + 1 / 3))) (β : ℝ),
      0 ≤ β ∧
      IsBalanced 1 c₀ ∧
      (cutEdges c₀).card = 8 ∧
      (onlineBisectionProblem 8 1).ValidSchedule c₀
        [(0 : ZMod 8), (1 : ZMod 8)] [c₀, c₀] ∧
      B.expectedCost c₀ [(0 : ZMod 8), (1 : ZMod 8)] ≤
        ENNReal.ofReal (147456000 * ((1 : ℝ) / 3)⁻¹ ^ 3 * (Real.log (8 : ℝ)) ^ 2) *
          ((onlineBisectionProblem 8 1).scheduleCost c₀
            [(0 : ZMod 8), (1 : ZMod 8)] [c₀, c₀] : ℝ≥0∞) +
        ENNReal.ofReal β := by
  obtain ⟨B, β, hβ, hmain⟩ :=
    col_main (n := 8) (by decide : Even 8) (by omega : 2 ≤ 8)
      (ε := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hsched :
      (onlineBisectionProblem 8 1).ValidSchedule witnessAltColoring8
        [(0 : ZMod 8), (1 : ZMod 8)] [witnessAltColoring8, witnessAltColoring8] :=
    ⟨witnessAltColoring8_balanced, ⟨witnessAltColoring8_balanced, trivial⟩⟩
  exact ⟨witnessAltColoring8, B, β, hβ, witnessAltColoring8_balanced,
    witnessAltColoring8_cutEdges_card, hsched,
    hmain witnessAltColoring8 witnessAltColoring8_balanced _ _ hsched⟩

end NonVacuityWitnesses

end Papers.arxiv_2602_10337

end
