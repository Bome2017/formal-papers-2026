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

public import Papers.arxiv_2602_10337.HST
public import Papers.arxiv_2602_10337.FRT
public import Papers.arxiv_2602_10337.StarPotentials
public import Papers.arxiv_2602_10337.UnfairStar
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recursive HST-MTS Algorithm and $O(\log^2 |S|)$-Competitive Finite MTS

Self-contained unconditional formalization of the Bubeck–Cohen–Lee–Lee [SODA 2019]
$O(\log^2 |S|)$-competitive randomized algorithm for Metrical Task Systems (MTS) on arbitrary
finite metric spaces $(S, d)$ with $|S| \ge 2$, combining:

1. The discrete-grid FRT $8$-HST probabilistic embedding (`FRT.lean`), and
2. A recursive fractional HST-MTS algorithm built from the discrete-time unfair-star mirror
   descent step (`UnfairStar.lean`) together with an exact recursive $\ell_1$ tree-coupling
   Markov kernel `hstCoupling` realizing the fractional marginals as an integral randomized walk.

## Main definitions

* `Papers.arxiv_2602_10337.HSTState`: recursive fractional probability state attached to an HST.
* `Papers.arxiv_2602_10337.hstStep`: single-request recursive fractional HST-MTS update.
* `Papers.arxiv_2602_10337.hstCoupling`: exact recursive $\ell_1$ coupling `PMF S` preserving
  the leaf probability marginals `leafProb`.
* `Papers.arxiv_2602_10337.hstWalkExpectedCostFrom`: backward-recursive expected cost in
  `ℝ≥0∞` of the coupled randomized tree walk.
* `Papers.arxiv_2602_10337.frtMtsExpectedCost`: expected cost averaged over `frtPMF`.

## Main results

* `Papers.arxiv_2602_10337.hstWalkExpectedCost_init_le`: $256(1 + \ln |S|)$-competitiveness
  on any fixed well-formed $8$-separated HST.
* `Papers.arxiv_2602_10337.bubeck_mts_competitive`: unconditional
  $5120(1 + \ln |S|)^2$-competitiveness (and `bubeck_mts_competitive_log_sq`:
  $46080(\ln |S|)^2$) on any finite metric space `(S, d)` with `2 ≤ |S|`.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2602_10337

variable {S : Type}

/-! ### Child Lookup and Star Parameters at an Internal HST Node -/

/-- Index of the child subtree in `cs` whose leaf set contains `x`, if any. -/
def findChild [DecidableEq S] : (cs : List (HST S)) → S → Option (Fin cs.length)
  | [], _ => none
  | c :: cs, x =>
    if x ∈ c.leaves then some ⟨0, Nat.succ_pos _⟩
    else (findChild cs x).map Fin.succ

theorem findChild_eq_some_iff [DecidableEq S] {cs : List (HST S)}
    (hpw : cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.leaves c₂.leaves)) (x : S) (i : Fin cs.length) :
    findChild cs x = some i ↔ x ∈ cs[i].leaves := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons c rest ih =>
    rw [List.pairwise_cons] at hpw
    unfold findChild
    rcases i with ⟨val, hlt⟩
    cases val with
    | zero =>
      simp only [Fin.getElem_fin, List.getElem_cons_zero]
      by_cases hx : x ∈ c.leaves
      · simp [hx]
      · simp only [hx, ↓reduceIte, iff_false]
        cases hfc : findChild rest x with
        | none => simp
        | some j => simp [Fin.ext_iff]
    | succ j =>
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hlt
      simp only [Fin.getElem_fin, List.getElem_cons_succ]
      by_cases hx : x ∈ c.leaves
      · simp only [hx, ↓reduceIte, Option.some.injEq, Fin.ext_iff]
        constructor
        · intro h; omega
        · intro hxj
          exact absurd hxj
            (Finset.disjoint_left.mp (hpw.1 rest[j] (List.getElem_mem hj)) hx)
      · simp only [hx, ↓reduceIte, Option.map_eq_some_iff]
        constructor
        · rintro ⟨j', hj', heq⟩
          have hjj : j' = ⟨j, hj⟩ := Fin.ext (Nat.succ.inj (congrArg Fin.val heq))
          rw [hjj] at hj'
          exact (ih hpw.2 ⟨j, hj⟩).mp hj'
        · intro hxj
          exact ⟨⟨j, hj⟩, (ih hpw.2 ⟨j, hj⟩).mpr hxj, rfl⟩

theorem findChild_eq_none_iff [DecidableEq S] (cs : List (HST S)) (x : S) :
    findChild cs x = none ↔ ∀ c ∈ cs, x ∉ c.leaves := by
  induction cs with
  | nil => simp [findChild]
  | cons c rest ih =>
    unfold findChild
    by_cases hx : x ∈ c.leaves
    · simp [hx]
    · simp [hx, ih]

theorem findChild_of_mem_leaves [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : (HST.node w cs).IsWellFormed) {x : S} (hx : x ∈ (HST.node w cs).leaves) :
    ∃ i : Fin cs.length, findChild cs x = some i ∧ x ∈ cs[i].leaves := by
  rw [HST.mem_leaves_node] at hx
  rcases hx with ⟨c, hc, hxc⟩
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  have hpw := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.2
  refine ⟨⟨idx, hidx⟩, (findChild_eq_some_iff hpw x ⟨idx, hidx⟩).mpr hxc, hxc⟩

/-- Target competitive ratio $R(T) = 256 (1 + \ln |T|)$ of an HST. -/
noncomputable def hstRatio (T : HST S) : ℝ :=
  256 * (1 + Real.log (T.leafCount : ℝ))

theorem hstRatio_eq (T : HST S) : hstRatio T = 256 * (1 + Real.log (T.leafCount : ℝ)) := by rfl

theorem hstRatio_ge_256 [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed) :
    256 ≤ hstRatio T := by
  have h1 : (1 : ℝ) ≤ (T.leafCount : ℝ) := by exact_mod_cast HST.leafCount_pos hwf
  have hlog : 0 ≤ Real.log (T.leafCount : ℝ) := Real.log_nonneg h1
  unfold hstRatio; linarith

theorem hstRatio_pos [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed) :
    0 < hstRatio T := lt_of_lt_of_le (by norm_num) (hstRatio_ge_256 hwf)

private lemma sum_fin_list_nat (l : List ℕ) : (∑ i : Fin l.length, l[i]) = l.sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, List.sum_cons]
    exact congrArg (a + ·) ih

/-- Unfair-star parameters induced by a well-formed internal node of an HST. -/
def starDataOfNode [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : (HST.node w cs).IsWellFormed) : StarData cs.length where
  hd := ((HST.isWellFormed_node_iff w cs).mp hwf).2.1
  n := fun i ↦ cs[i].leafCount
  hn := fun i ↦
    HST.leafCount_pos (((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1 cs[i]
      (List.getElem_mem i.isLt))
  W := w
  hW := ((HST.isWellFormed_node_iff w cs).mp hwf).1

theorem starDataOfNode_N [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : (HST.node w cs).IsWellFormed) :
    (starDataOfNode hwf).N = (HST.node w cs).leafCount := by
  rw [StarData.N_eq_sum, HST.leafCount_node]
  have hlen : (cs.map HST.leafCount).length = cs.length := List.length_map ..
  have h1 := sum_fin_list_nat (cs.map HST.leafCount)
  rw [← h1]
  refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i ↦ ?_
  simp [starDataOfNode]

theorem starDataOfNode_R [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : (HST.node w cs).IsWellFormed) :
    (starDataOfNode hwf).R = hstRatio (HST.node w cs) := by
  rw [StarData.R_eq, starDataOfNode_N, hstRatio_eq]

theorem starDataOfNode_r [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : (HST.node w cs).IsWellFormed) (i : Fin cs.length) :
    (starDataOfNode hwf).r i = hstRatio cs[i] := by
  rw [StarData.r_eq, hstRatio_eq]; rfl

theorem starDataOfNode_W [DecidableEq S] {w : ℝ} {cs : List (HST S)}
    (hwf : (HST.node w cs).IsWellFormed) :
    (starDataOfNode hwf).W = w := by rfl

/-! ### Recursive Fractional State, Marginal Probabilities, and Step Update -/

/-- Recursive fractional probability state attached to an HST. Stores observed and internal
simplex distributions `(p_obs, p_int)` at each internal node together with child states. -/
inductive HSTState {S : Type} : HST S → Type
  | leaf {x : S} : HSTState (.leaf x)
  | node {w : ℝ} {cs : List (HST S)}
      (p_obs p_int : Fin cs.length → ℝ)
      (children : (i : Fin cs.length) → HSTState cs[i]) :
      HSTState (.node w cs)

namespace HSTState

/-- Validity invariant: every internal node holds two probability simplex vectors and valid child
states. -/
def Valid : {T : HST S} → HSTState T → Prop
  | _, .leaf => True
  | _, .node p_obs p_int ch => IsSimplex p_obs ∧ IsSimplex p_int ∧ ∀ i, (ch i).Valid

end HSTState

/-- Initial fractional state concentrated deterministically at leaf `x₀` (when `x₀ ∈ T.leaves`). -/
def initHSTState [DecidableEq S] : (T : HST S) → S → HSTState T
  | .leaf _, _ => .leaf
  | .node _ cs, x₀ =>
    let p : Fin cs.length → ℝ :=
      match findChild cs x₀ with
      | some i₀ => basisVec i₀
      | none => if h : 0 < cs.length then basisVec ⟨0, h⟩ else fun _ ↦ 0
    .node p p (fun i ↦ initHSTState cs[i] x₀)
termination_by T => sizeOf T
decreasing_by
  have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
  have hlt := List.sizeOf_lt_of_mem hmem
  simp only [HST.node.sizeOf_spec]
  omega

theorem initHSTState_valid [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed) (x₀ : S) :
    (initHSTState T x₀).Valid := by
  match T with
  | .leaf x =>
    unfold initHSTState; trivial
  | .node w cs =>
    unfold initHSTState
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    have hlen : 2 ≤ cs.length := ((HST.isWellFormed_node_iff w cs).mp hwf).2.1
    have hp : IsSimplex (match findChild cs x₀ with
        | some i₀ => basisVec i₀
        | none => if h : 0 < cs.length then basisVec ⟨0, h⟩ else fun _ ↦ 0) := by
      cases findChild cs x₀ with
      | some i₀ => exact basisVec_isSimplex i₀
      | none =>
        have hpos : 0 < cs.length := by omega
        simp only [hpos, ↓reduceDIte]
        exact basisVec_isSimplex ⟨0, hpos⟩
    exact ⟨hp, hp, fun i ↦ initHSTState_valid (hwf_cs cs[i] (List.getElem_mem i.isLt)) x₀⟩
termination_by sizeOf T
decreasing_by
  have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
  have hlt := List.sizeOf_lt_of_mem hmem
  simp only [HST.node.sizeOf_spec]
  omega

/-- Product leaf probability induced by the observed distributions `p_obs` of an `HSTState`. -/
def leafProb [DecidableEq S] : {T : HST S} → HSTState T → S → ℝ
  | .leaf x, .leaf, y => if y = x then 1 else 0
  | .node _ cs, .node p_obs _ ch, y => ∑ i : Fin cs.length, p_obs i * leafProb (ch i) y

theorem leafProb_nonneg [DecidableEq S] {T : HST S} (st : HSTState T) (hv : st.Valid) (y : S) :
    0 ≤ leafProb st y := by
  induction st with
  | leaf =>
    simp only [leafProb]; split_ifs <;> norm_num
  | node p_obs _ ch ih =>
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv.1.1 i) (ih i (hv.2.2 i))

theorem leafProb_eq_zero_of_not_mem [DecidableEq S] {T : HST S} (st : HSTState T)
    {y : S} (hy : y ∉ T.leaves) : leafProb st y = 0 := by
  induction st with
  | @leaf x =>
    have hne : y ≠ x := fun h ↦ hy (by rw [HST.leaves_leaf, Finset.mem_singleton]; exact h)
    simp [leafProb, hne]
  | @node w cs p_obs _ ch ih =>
    simp only [leafProb]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hyi : y ∉ cs[i].leaves := fun h ↦
      hy ((HST.mem_leaves_node w cs y).mpr ⟨cs[i], List.getElem_mem i.isLt, h⟩)
    rw [ih i hyi, mul_zero]

theorem leafProb_sum_eq_one [Fintype S] [DecidableEq S] {T : HST S} (st : HSTState T)
    (hv : st.Valid) : (∑ y : S, leafProb st y) = 1 := by
  induction st with
  | leaf =>
    simp [leafProb]
  | node p_obs _ ch ih =>
    simp only [leafProb]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin _, (∑ y : S, p_obs i * leafProb (ch i) y) = p_obs i := fun i ↦ by
      rw [← Finset.mul_sum, ih i (hv.2.2 i), mul_one]
    simp_rw [hterm]
    exact hv.1.2

theorem leafProb_initHSTState [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    {x₀ : S} (hx₀ : x₀ ∈ T.leaves) (y : S) :
    leafProb (initHSTState T x₀) y = if y = x₀ then 1 else 0 := by
  match T with
  | .leaf x =>
    rw [HST.mem_leaves_leaf] at hx₀
    subst hx₀
    unfold initHSTState; rfl
  | .node w cs =>
    obtain ⟨i₀, hfc, hxi₀⟩ := findChild_of_mem_leaves hwf hx₀
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    unfold initHSTState
    simp only [hfc, leafProb]
    rw [Finset.sum_eq_single i₀]
    · simp only [basisVec_apply, ↓reduceIte, one_mul]
      exact leafProb_initHSTState (hwf_cs cs[i₀] (List.getElem_mem i₀.isLt)) hxi₀ y
    · intro j _ hjne
      simp [basisVec_apply, hjne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
termination_by sizeOf T
decreasing_by
  have hmem : cs[i₀] ∈ cs := List.getElem_mem i₀.isLt
  have hlt := List.sizeOf_lt_of_mem hmem
  simp only [HST.node.sizeOf_spec]
  omega

/-- Single-request recursive fractional HST-MTS update returning `(st', totalCost_u)`. -/
noncomputable def hstStep [DecidableEq S] :
    {T : HST S} → (hwf : T.IsWellFormed) → (st : HSTState T) → st.Valid → (S → ℝ) →
      HSTState T × ℝ
  | .leaf x, _, .leaf, _, c => (.leaf, c x)
  | .node w cs, hwf, .node p_obs p_int ch, hv, c =>
    let S_node := starDataOfNode hwf
    let hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    let rec_out := fun i : Fin cs.length ↦
      hstStep (hwf_cs cs[i] (List.getElem_mem i.isLt)) (ch i) (hv.2.2 i) c
    let childCost := fun i : Fin cs.length ↦ (rec_out i).2
    let star_out := S_node.starStep p_int hv.2.1 childCost
    let p_obs' := star_out.1.1
    let p_int' := star_out.2.1
    let ch' := fun i : Fin cs.length ↦ (rec_out i).1
    (.node p_obs' p_int' ch',
      (∑ i : Fin cs.length, p_obs' i * childCost i) + w * l1Dist p_obs p_obs')

theorem hstStep_valid [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (st : HSTState T) (hv : st.Valid) (c : S → ℝ) :
    (hstStep hwf st hv c).1.Valid := by
  induction st with
  | leaf => trivial
  | @node w cs p_obs p_int ch ih =>
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    simp only [hstStep, HSTState.Valid]
    refine ⟨?_, ?_, fun i ↦ ih i (hwf_cs cs[i] (List.getElem_mem i.isLt)) (hv.2.2 i)⟩
    · exact ((starDataOfNode hwf).starStep p_int hv.2.1 _).1.2
    · exact ((starDataOfNode hwf).starStep p_int hv.2.1 _).2.2

theorem hstStep_cost_nonneg [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (st : HSTState T) (hv : st.Valid) {c : S → ℝ} (hc : ∀ x : S, 0 ≤ c x) :
    0 ≤ (hstStep hwf st hv c).2 := by
  induction st with
  | @leaf x => exact hc x
  | @node w cs p_obs p_int ch ih =>
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    have hw : 0 < w := ((HST.isWellFormed_node_iff w cs).mp hwf).1
    simp only [hstStep]
    refine add_nonneg ?_ (mul_nonneg hw.le (l1Dist_nonneg _ _))
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (((starDataOfNode hwf).starStep p_int hv.2.1 _).1.2.1 i)
      (ih i (hwf_cs cs[i] (List.getElem_mem i.isLt)) (hv.2.2 i))

/-! ### Unified Tree Potential, Bounds, Stay Step, and Switch Step -/

/-- Unified recursive potential $\Phi(T, \mathrm{st}, z)$ combining the Bregman divergence,
shifted logarithmic movement potential, excess splitting potential, and amplified child
potential along the root-to-$z$ path. -/
noncomputable def totalPot [DecidableEq S] :
    {T : HST S} → (hwf : T.IsWellFormed) → HSTState T → S → ℝ
  | .leaf _, _, .leaf, _ => 0
  | .node w cs, hwf, .node p_obs p_int ch, z =>
    match findChild cs z with
    | none => 0
    | some k =>
      let S_node := starDataOfNode hwf
      let hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
      S_node.bregman p_int (basisVec k) +
        (100 : ℝ) / 39 * S_node.psiPotShift p_int +
        S_node.excessPot p_obs p_int +
        (S_node.R / S_node.r k) *
          totalPot (hwf_cs cs[k] (List.getElem_mem k.isLt)) (ch k) z

theorem totalPot_nonneg [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (st : HSTState T) (hv : st.Valid) (z : S) :
    0 ≤ totalPot hwf st z := by
  induction st with
  | leaf => exact le_rfl
  | @node w cs p_obs p_int ch ih =>
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    simp only [totalPot]
    cases hfc : findChild cs z with
    | none => exact le_rfl
    | some k =>
      set S_node := starDataOfNode hwf
      have h1 : 0 ≤ S_node.bregman p_int (basisVec k) :=
        S_node.bregman_nonneg hv.2.1 (basisVec_isSimplex k)
      have h2 : 0 ≤ (100 : ℝ) / 39 * S_node.psiPotShift p_int :=
        mul_nonneg (by norm_num) (S_node.psiPotShift_nonneg hv.2.1.1)
      have h3 : 0 ≤ S_node.excessPot p_obs p_int := S_node.excessPot_nonneg p_obs p_int
      have h4 : 0 ≤ (S_node.R / S_node.r k) *
          totalPot (hwf_cs cs[k] (List.getElem_mem k.isLt)) (ch k) z :=
        mul_nonneg (div_nonneg S_node.R_pos.le (S_node.r_pos k).le)
          (ih k (hwf_cs cs[k] (List.getElem_mem k.isLt)) (hv.2.2 k))
      linarith

theorem totalPot_le [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (hsep : T.IsTauSeparated 8) (st : HSTState T) (hv : st.Valid) (z : S) :
    totalPot hwf st z ≤ 2 * hstRatio T * T.rootWeight := by
  induction st with
  | leaf => simp [totalPot]
  | @node w cs p_obs p_int ch ih =>
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    have hw : 0 < w := ((HST.isWellFormed_node_iff w cs).mp hwf).1
    have hsep_cs := (HST.isTauSeparated_node_iff 8 w cs).mp hsep
    simp only [totalPot]
    rw [HST.rootWeight_node]
    cases hfc : findChild cs z with
    | none =>
      have hR := hstRatio_pos hwf
      positivity
    | some k =>
      set S_node := starDataOfNode hwf
      have hR_eq : S_node.R = hstRatio (HST.node w cs) := starDataOfNode_R hwf
      have hr_eq : S_node.r k = hstRatio cs[k] := starDataOfNode_r hwf k
      have hW_eq : S_node.W = w := starDataOfNode_W hwf
      have hbreg : S_node.bregman p_int (basisVec k) ≤ (7 : ℝ) / 16 * S_node.R * w := by
        simpa [hW_eq] using S_node.bregman_eVec_le hv.2.1 k
      have hpsi : (100 : ℝ) / 39 * S_node.psiPotShift p_int ≤ (1 : ℝ) / 4 * S_node.R * w := by
        simpa [hW_eq] using S_node.psiPotShift_le hv.2.1
      have hexc : S_node.excessPot p_obs p_int ≤ (1 : ℝ) / 128 * S_node.R * w := by
        simpa [hW_eq] using S_node.excessPot_le hv.1 hv.2.1
      have hcw_le : cs[k].rootWeight ≤ w / 8 := by
        cases hck : cs[k] with
        | leaf _ => rw [HST.rootWeight_leaf]; linarith
        | node w' cs' =>
          rw [HST.rootWeight_node]
          exact (hsep_cs cs[k] (List.getElem_mem k.isLt)).2 w' cs' hck
      have hch_ih : totalPot (hwf_cs cs[k] (List.getElem_mem k.isLt)) (ch k) z ≤
          2 * S_node.r k * (w / 8) := by
        have h1 := ih k (hwf_cs cs[k] (List.getElem_mem k.isLt))
          (hsep_cs cs[k] (List.getElem_mem k.isLt)).1 (hv.2.2 k)
        rw [← hr_eq] at h1
        have h2 : 2 * S_node.r k * cs[k].rootWeight ≤ 2 * S_node.r k * (w / 8) :=
          mul_le_mul_of_nonneg_left hcw_le (by linarith [S_node.r_pos k])
        linarith
      have hch_mul : (S_node.R / S_node.r k) *
          totalPot (hwf_cs cs[k] (List.getElem_mem k.isLt)) (ch k) z ≤
          (1 : ℝ) / 4 * S_node.R * w := by
        have h1 := mul_le_mul_of_nonneg_left hch_ih
          (div_nonneg S_node.R_pos.le (S_node.r_pos k).le)
        have h2 : (S_node.R / S_node.r k) * (2 * S_node.r k * (w / 8)) =
            (1 : ℝ) / 4 * S_node.R * w := by
          field_simp [(S_node.r_pos k).ne']
          ring
        linarith
      have hRw_nn : 0 ≤ S_node.R * w := mul_nonneg S_node.R_pos.le hw.le
      rw [← hR_eq]
      linarith

theorem totalPot_stay [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (st : HSTState T) (hv : st.Valid) {c : S → ℝ} (hc : ∀ x : S, 0 ≤ c x)
    {z : S} (hz : z ∈ T.leaves) :
    (hstStep hwf st hv c).2 + totalPot hwf (hstStep hwf st hv c).1 z - totalPot hwf st z ≤
      hstRatio T * c z := by
  induction st with
  | @leaf x =>
    rw [HST.mem_leaves_leaf] at hz
    subst hz
    simp only [hstStep, totalPot]
    have hR : 1 ≤ hstRatio (HST.leaf z) := (by norm_num : (1 : ℝ) ≤ 256).trans (hstRatio_ge_256 hwf)
    have hcz := hc z
    nlinarith
  | @node w cs p_obs p_int ch ih =>
    obtain ⟨k, hfc, hzk⟩ := findChild_of_mem_leaves hwf hz
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    set S_node := starDataOfNode hwf
    let rec_out := fun i : Fin cs.length ↦
      hstStep (hwf_cs cs[i] (List.getElem_mem i.isLt)) (ch i) (hv.2.2 i) c
    let childCost := fun i : Fin cs.length ↦ (rec_out i).2
    have hchild_nn : ∀ i : Fin cs.length, 0 ≤ childCost i := fun i ↦
      hstStep_cost_nonneg (hwf_cs cs[i] (List.getElem_mem i.isLt)) (ch i) (hv.2.2 i) hc
    have hstar := S_node.starStep_spec (p_obs := p_obs) hv.2.1 hchild_nn k
    have hch_stay := ih k (hwf_cs cs[k] (List.getElem_mem k.isLt)) (hv.2.2 k) hzk
    have hR_eq : S_node.R = hstRatio (HST.node w cs) := starDataOfNode_R hwf
    have hr_eq : S_node.r k = hstRatio cs[k] := starDataOfNode_r hwf k
    have hW_eq : S_node.W = w := starDataOfNode_W hwf
    have hch_scaled :
        S_node.R * (childCost k / S_node.r k) +
          (S_node.R / S_node.r k) *
            totalPot (hwf_cs cs[k] (List.getElem_mem k.isLt)) (rec_out k).1 z -
          (S_node.R / S_node.r k) *
            totalPot (hwf_cs cs[k] (List.getElem_mem k.isLt)) (ch k) z ≤
        S_node.R * c z := by
      rw [← hr_eq] at hch_stay
      have hmul := mul_le_mul_of_nonneg_left hch_stay
        (div_nonneg S_node.R_pos.le (S_node.r_pos k).le)
      have h1 : (S_node.R / S_node.r k) * (S_node.r k * c z) = S_node.R * c z := by
        field_simp [(S_node.r_pos k).ne']
      have h2 : (S_node.R / S_node.r k) * childCost k = S_node.R * (childCost k / S_node.r k) := by
        ring
      linarith
    simp only [hstStep, totalPot, hfc]
    dsimp only at hstar ⊢
    rw [← hR_eq]
    rw [hW_eq] at hstar
    linarith

theorem totalPot_switch [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (hsep : T.IsTauSeparated 8) (st : HSTState T) (hv : st.Valid)
    {z₁ z₂ : S} (hz₁ : z₁ ∈ T.leaves) (hz₂ : z₂ ∈ T.leaves) :
    totalPot hwf st z₂ - totalPot hwf st z₁ ≤ hstRatio T * T.hstDist z₁ z₂ := by
  induction st with
  | leaf => simp [totalPot]
  | @node w cs p_obs p_int ch ih =>
    obtain ⟨k₁, hfc₁, hzk₁⟩ := findChild_of_mem_leaves hwf hz₁
    obtain ⟨k₂, hfc₂, hzk₂⟩ := findChild_of_mem_leaves hwf hz₂
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    have hpw := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.2
    have hsep_cs := (HST.isTauSeparated_node_iff 8 w cs).mp hsep
    by_cases hkeq : k₁ = k₂
    · subst hkeq
      simp only [totalPot, hfc₁, hfc₂]
      set S_node := starDataOfNode hwf
      have hR_eq : S_node.R = hstRatio (HST.node w cs) := starDataOfNode_R hwf
      have hr_eq : S_node.r k₁ = hstRatio cs[k₁] := starDataOfNode_r hwf k₁
      have hdist_eq : (HST.node w cs).hstDist z₁ z₂ = cs[k₁].hstDist z₁ z₂ :=
        HST.hstDist_node_of_same_child hwf (List.getElem_mem k₁.isLt) hzk₁ hzk₂
      have hch_sw := ih k₁ (hwf_cs cs[k₁] (List.getElem_mem k₁.isLt))
        (hsep_cs cs[k₁] (List.getElem_mem k₁.isLt)).1 (hv.2.2 k₁) hzk₁ hzk₂
      rw [← hr_eq] at hch_sw
      have hmul := mul_le_mul_of_nonneg_left hch_sw
        (div_nonneg S_node.R_pos.le (S_node.r_pos k₁).le)
      have halg : (S_node.R / S_node.r k₁) * (S_node.r k₁ * cs[k₁].hstDist z₁ z₂) =
          S_node.R * cs[k₁].hstDist z₁ z₂ := by
        field_simp [(S_node.r_pos k₁).ne']
      rw [hdist_eq, ← hR_eq]
      linarith
    · have hdisj : Disjoint cs[k₁].leaves cs[k₂].leaves := by
        rcases lt_or_gt_of_ne (fun h ↦ hkeq (Fin.ext h)) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hpw k₁.val k₂.val k₁.isLt k₂.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hpw k₂.val k₁.val k₂.isLt k₁.isLt hgt).symm
      have hdist_eq : (HST.node w cs).hstDist z₁ z₂ = 2 * w :=
        HST.hstDist_node_of_diff_child hwf (List.getElem_mem k₁.isLt) (List.getElem_mem k₂.isLt)
          hdisj hzk₁ hzk₂
      have hle2 := totalPot_le hwf hsep (.node p_obs p_int ch) hv z₂
      have hnn1 := totalPot_nonneg hwf (.node p_obs p_int ch) hv z₁
      rw [HST.rootWeight_node] at hle2
      rw [hdist_eq]
      linarith

/-! ### Exact Recursive $\ell_1$ Tree Coupling and Marginal Preservation -/

private lemma sum_max_sub_eq {d : ℕ} {P Q : Fin d → ℝ} (hP : IsSimplex P) (hQ : IsSimplex Q) :
    (∑ i : Fin d, max (Q i - P i) 0) = (1 : ℝ) / 2 * l1Dist P Q ∧
    (∑ i : Fin d, max (P i - Q i) 0) = (1 : ℝ) / 2 * l1Dist P Q := by
  have h1 : ∀ i : Fin d, max (Q i - P i) 0 - max (P i - Q i) 0 = Q i - P i := by
    intro i
    by_cases h : P i ≤ Q i
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have h2 : ∀ i : Fin d, max (Q i - P i) 0 + max (P i - Q i) 0 = |Q i - P i| := by
    intro i
    by_cases h : P i ≤ Q i
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [abs_of_neg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have hdiff : (∑ i : Fin d, max (Q i - P i) 0) - (∑ i : Fin d, max (P i - Q i) 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc (∑ i : Fin d, (max (Q i - P i) 0 - max (P i - Q i) 0))
        = ∑ i : Fin d, (Q i - P i) := Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = (∑ i : Fin d, Q i) - ∑ i : Fin d, P i := Finset.sum_sub_distrib ..
      _ = 0 := by rw [hQ.2, hP.2, sub_self]
  have hadd : (∑ i : Fin d, max (Q i - P i) 0) + (∑ i : Fin d, max (P i - Q i) 0) = l1Dist P Q := by
    rw [← Finset.sum_add_distrib, l1Dist_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ h2 i
  constructor <;> linarith

/-- Real-valued recursive Markov transition kernel `transProb st st' x y` coupling `leafProb st`
to `leafProb st'` with expected ultrametric distance at most `fracMove st st'`. -/
noncomputable def transProb [DecidableEq S] :
    {T : HST S} → HSTState T → HSTState T → S → S → ℝ
  | .leaf a, .leaf, .leaf, _, y => if y = a then 1 else 0
  | .node w cs, .node P _ ch, .node Q Q_int ch', x, y =>
    match findChild cs x with
    | none => leafProb (HSTState.node (w := w) Q Q_int ch') y
    | some i₀ =>
      let α : ℝ := if P i₀ = 0 then 0 else min (P i₀) (Q i₀) / P i₀
      let Δ : ℝ := ∑ j : Fin cs.length, max (Q j - P j) 0
      let jumpProb : ℝ :=
        if Δ = 0 then leafProb (HSTState.node (w := w) Q Q_int ch') y
        else ∑ j : Fin cs.length, (max (Q j - P j) 0 / Δ) * leafProb (ch' j) y
      α * transProb (ch i₀) (ch' i₀) x y + (1 - α) * jumpProb

private lemma stayAlpha_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let α : ℝ := if a = 0 then 0 else min a b / a
    0 ≤ α ∧ α ≤ 1 ∧ a * α = min a b ∧ a * (1 - α) = max (a - b) 0 := by
  dsimp only
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte, le_rfl, zero_le_one, mul_zero, sub_zero, mul_one, true_and]
    constructor
    · exact (min_eq_left hb).symm
    · exact (max_eq_right (by linarith)).symm
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    simp only [ha0, ↓reduceIte]
    have hmin_nn : 0 ≤ min a b := le_min ha hb
    have hmin_le : min a b ≤ a := min_le_left a b
    refine ⟨div_nonneg hmin_nn hapos.le, (div_le_one hapos).mpr hmin_le, ?_, ?_⟩
    · field_simp [ha0]
    · have hsub : a * (1 - min a b / a) = a - min a b := by field_simp [ha0]
      rw [hsub]
      by_cases hab : a ≤ b
      · rw [min_eq_left hab, max_eq_right (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem transProb_nonneg [DecidableEq S] {T : HST S} (st st' : HSTState T)
    (hv : st.Valid) (hv' : st'.Valid) (x y : S) :
    0 ≤ transProb st st' x y := by
  induction st with
  | leaf =>
    cases st'; simp only [transProb]; split_ifs <;> norm_num
  | @node w cs P _ ch ih =>
    cases st' with
    | node Q Q_int ch' =>
      set stNode' : HSTState (HST.node w cs) := .node Q Q_int ch'
      simp only [stNode', transProb]
      cases hfc : findChild cs x with
      | none =>
        exact leafProb_nonneg stNode' hv' y
      | some i₀ =>
        dsimp only
        have hα := stayAlpha_bounds (hv.1.1 i₀) (hv'.1.1 i₀)
        have h1 : 0 ≤ transProb (ch i₀) (ch' i₀) x y := ih i₀ (ch' i₀) (hv.2.2 i₀) (hv'.2.2 i₀)
        have hΔ_nn : 0 ≤ ∑ j : Fin _, max (Q j - P j) 0 :=
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
        have hjump : 0 ≤ (if (∑ j : Fin _, max (Q j - P j) 0) = 0 then
            leafProb stNode' y
            else ∑ j : Fin _,
              (max (Q j - P j) 0 / (∑ j : Fin _, max (Q j - P j) 0)) * leafProb (ch' j) y) := by
          split_ifs
          · exact leafProb_nonneg stNode' hv' y
          · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg
              (div_nonneg (le_max_right _ _) hΔ_nn) (leafProb_nonneg (ch' j) (hv'.2.2 j) y)
        exact add_nonneg (mul_nonneg hα.1 h1) (mul_nonneg (by linarith [hα.2.1]) hjump)

theorem transProb_eq_zero_of_not_mem [DecidableEq S] {T : HST S} (st st' : HSTState T)
    {x y : S} (hy : y ∉ T.leaves) : transProb st st' x y = 0 := by
  induction st with
  | @leaf a =>
    cases st'
    have hne : y ≠ a := fun h ↦ hy (by rw [HST.leaves_leaf, Finset.mem_singleton]; exact h)
    simp [transProb, hne]
  | @node w cs P _ ch ih =>
    cases st' with
    | node Q Q_int ch' =>
      set stNode' : HSTState (HST.node w cs) := .node Q Q_int ch'
      simp only [stNode', transProb]
      have hy_ch : ∀ j : Fin cs.length, y ∉ cs[j].leaves := fun j h ↦
        hy ((HST.mem_leaves_node w cs y).mpr ⟨cs[j], List.getElem_mem j.isLt, h⟩)
      have hlp0 : leafProb stNode' y = 0 := leafProb_eq_zero_of_not_mem stNode' hy
      cases findChild cs x with
      | none => exact hlp0
      | some i₀ =>
        dsimp only
        rw [ih i₀ (ch' i₀) (hy_ch i₀), mul_zero, zero_add]
        have hjump0 : (if (∑ j : Fin cs.length, max (Q j - P j) 0) = 0 then
            leafProb stNode' y
            else ∑ j : Fin cs.length,
              (max (Q j - P j) 0 / (∑ j : Fin cs.length, max (Q j - P j) 0)) *
                leafProb (ch' j) y) = 0 := by
          split_ifs
          · exact hlp0
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [leafProb_eq_zero_of_not_mem (ch' j) (hy_ch j), mul_zero]
        rw [hjump0, mul_zero]

theorem transProb_sum_eq_one [Fintype S] [DecidableEq S] {T : HST S}
    (st st' : HSTState T) (hv : st.Valid) (hv' : st'.Valid) (x : S) :
    (∑ y : S, transProb st st' x y) = 1 := by
  induction st with
  | leaf =>
    cases st'; simp [transProb]
  | @node w cs P _ ch ih =>
    cases st' with
    | node Q Q_int ch' =>
      set stNode' : HSTState (HST.node w cs) := .node Q Q_int ch'
      simp only [stNode', transProb]
      have hlp1 : (∑ y : S, leafProb stNode' y) = 1 := leafProb_sum_eq_one stNode' hv'
      cases findChild cs x with
      | none => exact hlp1
      | some i₀ =>
        dsimp only
        set α : ℝ := if P i₀ = 0 then 0 else min (P i₀) (Q i₀) / P i₀
        set Δ : ℝ := ∑ j : Fin cs.length, max (Q j - P j) 0
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [ih i₀ (ch' i₀) (hv.2.2 i₀) (hv'.2.2 i₀)]
        have hjump1 : (∑ y : S, if Δ = 0 then leafProb stNode' y
            else ∑ j : Fin cs.length, (max (Q j - P j) 0 / Δ) * leafProb (ch' j) y) = 1 := by
          by_cases hΔ : Δ = 0
          · simp only [hΔ, ↓reduceIte]; exact hlp1
          · simp only [hΔ, ↓reduceIte]
            rw [Finset.sum_comm]
            have hterm : ∀ j : Fin cs.length,
                (∑ y : S, (max (Q j - P j) 0 / Δ) * leafProb (ch' j) y) =
                  max (Q j - P j) 0 / Δ := fun j ↦ by
              rw [← Finset.mul_sum, leafProb_sum_eq_one (ch' j) (hv'.2.2 j), mul_one]
            simp_rw [hterm, ← Finset.sum_div]
            exact div_self hΔ
        rw [hjump1]
        ring

theorem transProb_marginal [Fintype S] [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (st st' : HSTState T) (hv : st.Valid) (hv' : st'.Valid) (y : S) :
    (∑ x : S, leafProb st x * transProb st st' x y) = leafProb st' y := by
  induction st with
  | @leaf a =>
    cases st'
    simp [leafProb, transProb]
  | @node w cs P P_int ch ih =>
    cases st' with
    | node Q Q_int ch' =>
      set stNode : HSTState (HST.node w cs) := .node P P_int ch
      set stNode' : HSTState (HST.node w cs) := .node Q Q_int ch'
      have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
      have hpw := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.2
      set Δ : ℝ := ∑ j : Fin cs.length, max (Q j - P j) 0
      set jumpVal : ℝ :=
        if Δ = 0 then leafProb stNode' y
        else ∑ j : Fin cs.length, (max (Q j - P j) 0 / Δ) * leafProb (ch' j) y
      have hdecomp :
          (∑ x : S, leafProb stNode x * transProb stNode stNode' x y) =
          ∑ i : Fin cs.length, P i * ∑ x : S, leafProb (ch i) x * transProb stNode stNode' x y := by
        simp only [stNode, leafProb]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_assoc ..
      rw [hdecomp]
      have hchild_term : ∀ i : Fin cs.length,
          P i * (∑ x : S, leafProb (ch i) x * transProb stNode stNode' x y) =
            min (P i) (Q i) * leafProb (ch' i) y + max (P i - Q i) 0 * jumpVal := by
        intro i
        have hα := stayAlpha_bounds (hv.1.1 i) (hv'.1.1 i)
        set α : ℝ := if P i = 0 then 0 else min (P i) (Q i) / P i
        have hinner :
            (∑ x : S, leafProb (ch i) x * transProb stNode stNode' x y) =
            α * leafProb (ch' i) y + (1 - α) * jumpVal := by
          have hpt : ∀ x : S,
              leafProb (ch i) x * transProb stNode stNode' x y =
              leafProb (ch i) x * (α * transProb (ch i) (ch' i) x y + (1 - α) * jumpVal) := by
            intro x
            by_cases hx : x ∈ cs[i].leaves
            · have hfc : findChild cs x = some i := (findChild_eq_some_iff hpw x i).mpr hx
              simp only [stNode, stNode', transProb, hfc]
              rfl
            · rw [leafProb_eq_zero_of_not_mem (ch i) hx, zero_mul, zero_mul]
          simp_rw [hpt, mul_add]
          rw [Finset.sum_add_distrib]
          have hs1 : (∑ x : S, leafProb (ch i) x * (α * transProb (ch i) (ch' i) x y)) =
              α * leafProb (ch' i) y := by
            have : ∀ x : S, leafProb (ch i) x * (α * transProb (ch i) (ch' i) x y) =
                α * (leafProb (ch i) x * transProb (ch i) (ch' i) x y) := fun _ ↦ by ring
            simp_rw [this, ← Finset.mul_sum]
            rw [ih i (hwf_cs cs[i] (List.getElem_mem i.isLt)) (ch' i) (hv.2.2 i) (hv'.2.2 i)]
          have hs2 : (∑ x : S, leafProb (ch i) x * ((1 - α) * jumpVal)) = (1 - α) * jumpVal := by
            rw [← Finset.sum_mul, leafProb_sum_eq_one (ch i) (hv.2.2 i), one_mul]
          rw [hs1, hs2]
        rw [hinner]
        have hmul1 : P i * (α * leafProb (ch' i) y + (1 - α) * jumpVal) =
            (P i * α) * leafProb (ch' i) y + (P i * (1 - α)) * jumpVal := by ring
        rw [hmul1, hα.2.2.1, hα.2.2.2]
      simp_rw [hchild_term, Finset.sum_add_distrib, ← Finset.sum_mul]
      obtain ⟨hΔ1, hΔ2⟩ := sum_max_sub_eq hv.1 hv'.1
      have hsum_neg : (∑ i : Fin cs.length, max (P i - Q i) 0) = Δ := by
        dsimp only [Δ]; linarith
      rw [hsum_neg]
      have hjump_mul :
          Δ * jumpVal = ∑ j : Fin cs.length, max (Q j - P j) 0 * leafProb (ch' j) y := by
        by_cases hΔ0 : Δ = 0
        · rw [hΔ0, zero_mul]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hle : max (Q j - P j) 0 ≤ Δ :=
            Finset.single_le_sum (f := fun j ↦ max (Q j - P j) 0)
              (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)
          have h0 : max (Q j - P j) 0 = 0 := le_antisymm (by linarith) (le_max_right _ _)
          rw [h0, zero_mul]
        · dsimp only [jumpVal]
          simp only [hΔ0, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hΔ0]
      rw [hjump_mul, ← Finset.sum_add_distrib]
      simp only [stNode', leafProb]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_iq : min (P i) (Q i) + max (Q i - P i) 0 = Q i := by
        by_cases h : P i ≤ Q i
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      rw [← add_mul, hsum_iq]

/-- Recursive fractional movement cost between two states on the same HST. -/
def fracMove : {T : HST S} → HSTState T → HSTState T → ℝ
  | .leaf _, .leaf, .leaf => 0
  | .node w cs, .node P _ ch, .node Q _ ch' =>
    w * l1Dist P Q + ∑ i : Fin cs.length, Q i * fracMove (ch i) (ch' i)

theorem fracMove_nonneg [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (st st' : HSTState T) (hv' : st'.Valid) :
    0 ≤ fracMove st st' := by
  induction st with
  | leaf => cases st'; exact le_rfl
  | @node w cs P _ ch ih =>
    cases st' with
    | node Q _ ch' =>
      have hw : 0 < w := ((HST.isWellFormed_node_iff w cs).mp hwf).1
      have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
      simp only [fracMove]
      exact add_nonneg (mul_nonneg hw.le (l1Dist_nonneg P Q))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv'.1.1 i)
          (ih i (hwf_cs cs[i] (List.getElem_mem i.isLt)) (ch' i) (hv'.2.2 i)))

theorem expMove_le_fracMove [Fintype S] [DecidableEq S] {T : HST S}
    (hwf : T.IsWellFormed) (hsep : T.IsTauSeparated 8)
    (st st' : HSTState T) (hv : st.Valid) (hv' : st'.Valid) :
    (∑ x : S, leafProb st x * ∑ y : S, transProb st st' x y * T.hstDist x y) ≤
      fracMove st st' := by
  induction st with
  | leaf =>
    cases st'; simp [fracMove]
  | @node w cs P P_int ch ih =>
    cases st' with
    | node Q Q_int ch' =>
      set stNode : HSTState (HST.node w cs) := .node P P_int ch
      set stNode' : HSTState (HST.node w cs) := .node Q Q_int ch'
      have hw : 0 < w := ((HST.isWellFormed_node_iff w cs).mp hwf).1
      have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
      have hpw := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.2
      have hsep_cs := (HST.isTauSeparated_node_iff 8 w cs).mp hsep
      set Δ : ℝ := ∑ j : Fin cs.length, max (Q j - P j) 0
      let jumpProb : S → ℝ := fun y ↦
        if Δ = 0 then leafProb stNode' y
        else ∑ j : Fin cs.length, (max (Q j - P j) 0 / Δ) * leafProb (ch' j) y
      have hjump_nn : ∀ y : S, 0 ≤ jumpProb y := fun y ↦ by
        dsimp only [jumpProb]
        split_ifs
        · exact leafProb_nonneg stNode' hv' y
        · have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
            (div_nonneg (le_max_right _ _) hΔ_nn) (leafProb_nonneg (ch' j) (hv'.2.2 j) y)
      have hjump_sum : (∑ y : S, jumpProb y) = 1 := by
        dsimp only [jumpProb]
        by_cases hΔ : Δ = 0
        · simp only [hΔ, ↓reduceIte]
          exact leafProb_sum_eq_one stNode' hv'
        · simp only [hΔ, ↓reduceIte]
          rw [Finset.sum_comm]
          have hterm : ∀ j : Fin cs.length,
              (∑ y : S, (max (Q j - P j) 0 / Δ) * leafProb (ch' j) y) =
                max (Q j - P j) 0 / Δ := fun j ↦ by
            rw [← Finset.mul_sum, leafProb_sum_eq_one (ch' j) (hv'.2.2 j), mul_one]
          simp_rw [hterm, ← Finset.sum_div]
          exact div_self hΔ
      have hdecomp :
          (∑ x : S, leafProb stNode x *
            ∑ y : S, transProb stNode stNode' x y * (HST.node w cs).hstDist x y) =
          ∑ i : Fin cs.length, P i * ∑ x : S, leafProb (ch i) x *
            ∑ y : S, transProb stNode stNode' x y * (HST.node w cs).hstDist x y := by
        simp only [stNode, leafProb]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun y _ ↦ mul_assoc ..
      rw [hdecomp]
      have hchild_le : ∀ i : Fin cs.length,
          P i * (∑ x : S, leafProb (ch i) x *
              ∑ y : S, transProb stNode stNode' x y * (HST.node w cs).hstDist x y) ≤
            Q i * fracMove (ch i) (ch' i) + max (P i - Q i) 0 * (2 * w) := by
        intro i
        have hα := stayAlpha_bounds (hv.1.1 i) (hv'.1.1 i)
        set α : ℝ := if P i = 0 then 0 else min (P i) (Q i) / P i
        have hinner_le :
            (∑ x : S, leafProb (ch i) x *
              ∑ y : S, transProb stNode stNode' x y * (HST.node w cs).hstDist x y) ≤
            α * fracMove (ch i) (ch' i) + (1 - α) * (2 * w) := by
          have hpt : ∀ x : S,
              leafProb (ch i) x *
                (∑ y : S, transProb stNode stNode' x y * (HST.node w cs).hstDist x y) ≤
              leafProb (ch i) x *
                (α * (∑ y : S, transProb (ch i) (ch' i) x y * cs[i].hstDist x y) +
                  (1 - α) * (2 * w)) := by
            intro x
            by_cases hx : x ∈ cs[i].leaves
            · have hfc : findChild cs x = some i := (findChild_eq_some_iff hpw x i).mpr hx
              refine mul_le_mul_of_nonneg_left ?_ (leafProb_nonneg (ch i) (hv.2.2 i) x)
              have hsplit : (∑ y : S, transProb stNode stNode' x y *
                  (HST.node w cs).hstDist x y) =
                α * (∑ y : S, transProb (ch i) (ch' i) x y * (HST.node w cs).hstDist x y) +
                (1 - α) * (∑ y : S, jumpProb y * (HST.node w cs).hstDist x y) := by
                have hterm : ∀ y : S,
                    transProb stNode stNode' x y * (HST.node w cs).hstDist x y =
                    α * (transProb (ch i) (ch' i) x y * (HST.node w cs).hstDist x y) +
                    (1 - α) * (jumpProb y * (HST.node w cs).hstDist x y) := by
                  intro y
                  simp only [stNode, stNode', transProb, hfc]; ring
                simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [hsplit]
              refine add_le_add ?_ ?_
              · apply le_of_eq
                congr 1
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                by_cases hy : y ∈ cs[i].leaves
                · rw [HST.hstDist_node_of_same_child hwf (List.getElem_mem i.isLt) hx hy]; rfl
                · rw [transProb_eq_zero_of_not_mem (ch i) (ch' i) hy, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ?_ (by linarith [hα.2.1])
                calc ∑ y : S, jumpProb y * (HST.node w cs).hstDist x y
                    ≤ ∑ y : S, jumpProb y * (2 * w) := Finset.sum_le_sum fun y _ ↦
                      mul_le_mul_of_nonneg_left
                        (HST.hstDist_le_two_mul_weight (by norm_num : (1 : ℝ) ≤ 8) hwf hsep x y)
                        (hjump_nn y)
                  _ = 2 * w := by rw [← Finset.sum_mul, hjump_sum, one_mul]
            · rw [leafProb_eq_zero_of_not_mem (ch i) hx, zero_mul, zero_mul]
          calc (∑ x : S, leafProb (ch i) x *
                ∑ y : S, transProb stNode stNode' x y * (HST.node w cs).hstDist x y)
              ≤ ∑ x : S, leafProb (ch i) x *
                (α * (∑ y : S, transProb (ch i) (ch' i) x y * cs[i].hstDist x y) +
                  (1 - α) * (2 * w)) := Finset.sum_le_sum fun x _ ↦ hpt x
            _ = α * (∑ x : S, leafProb (ch i) x *
                  ∑ y : S, transProb (ch i) (ch' i) x y * cs[i].hstDist x y) +
                (1 - α) * (2 * w) := by
                simp_rw [mul_add, Finset.sum_add_distrib]
                congr 1
                · have : ∀ x : S, leafProb (ch i) x *
                      (α * ∑ y : S, transProb (ch i) (ch' i) x y * cs[i].hstDist x y) =
                    α * (leafProb (ch i) x *
                      ∑ y : S, transProb (ch i) (ch' i) x y * cs[i].hstDist x y) := fun _ ↦ by ring
                  simp_rw [this, ← Finset.mul_sum]
                · rw [← Finset.sum_mul, leafProb_sum_eq_one (ch i) (hv.2.2 i), one_mul]
            _ ≤ α * fracMove (ch i) (ch' i) + (1 - α) * (2 * w) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left
                    (ih i (hwf_cs cs[i] (List.getElem_mem i.isLt))
                      (hsep_cs cs[i] (List.getElem_mem i.isLt)).1 (ch' i) (hv.2.2 i) (hv'.2.2 i))
                    hα.1)
                  le_rfl
        have hmul := mul_le_mul_of_nonneg_left hinner_le (hv.1.1 i)
        have hlin : P i * (α * fracMove (ch i) (ch' i) + (1 - α) * (2 * w)) =
            (P i * α) * fracMove (ch i) (ch' i) + (P i * (1 - α)) * (2 * w) := by ring
        rw [hlin, hα.2.2.1, hα.2.2.2] at hmul
        have hmin_le : min (P i) (Q i) * fracMove (ch i) (ch' i) ≤ Q i * fracMove (ch i) (ch' i) :=
          mul_le_mul_of_nonneg_right (min_le_right (P i) (Q i))
            (fracMove_nonneg (hwf_cs cs[i] (List.getElem_mem i.isLt)) (ch i) (ch' i) (hv'.2.2 i))
        linarith
      obtain ⟨_, hΔ2⟩ := sum_max_sub_eq hv.1 hv'.1
      calc ∑ i : Fin cs.length, P i * ∑ x : S, leafProb (ch i) x *
            ∑ y : S, transProb stNode stNode' x y * (HST.node w cs).hstDist x y
          ≤ ∑ i : Fin cs.length, (Q i * fracMove (ch i) (ch' i) + max (P i - Q i) 0 * (2 * w)) :=
            Finset.sum_le_sum fun i _ ↦ hchild_le i
        _ = (∑ i : Fin cs.length, Q i * fracMove (ch i) (ch' i)) +
              (∑ i : Fin cs.length, max (P i - Q i) 0) * (2 * w) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = fracMove stNode stNode' := by
            rw [hΔ2]; simp only [stNode, stNode', fracMove]; ring

theorem fracMove_add_expServ_le_hstStep [Fintype S] [DecidableEq S] {T : HST S}
    (hwf : T.IsWellFormed) (st : HSTState T) (hv : st.Valid) (c : S → ℝ) :
    fracMove st (hstStep hwf st hv c).1 + ∑ y : S, leafProb (hstStep hwf st hv c).1 y * c y ≤
      (hstStep hwf st hv c).2 := by
  induction st with
  | @leaf x =>
    simp [hstStep, fracMove, leafProb]
  | @node w cs p_obs p_int ch ih =>
    have hwf_cs := ((HST.isWellFormed_node_iff w cs).mp hwf).2.2.1
    simp only [hstStep, fracMove, leafProb]
    set S_node := starDataOfNode hwf
    let rec_out := fun i : Fin cs.length ↦
      hstStep (hwf_cs cs[i] (List.getElem_mem i.isLt)) (ch i) (hv.2.2 i) c
    let childCost := fun i : Fin cs.length ↦ (rec_out i).2
    let p_obs' := (S_node.starStep p_int hv.2.1 childCost).1.1
    have hp_obs' : IsSimplex p_obs' := (S_node.starStep p_int hv.2.1 childCost).1.2
    have hserv : (∑ y : S, (∑ i : Fin cs.length, p_obs' i * leafProb (rec_out i).1 y) * c y) =
        ∑ i : Fin cs.length, p_obs' i * ∑ y : S, leafProb (rec_out i).1 y * c y := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_assoc ..
    rw [hserv]
    have hsum_le :
        (∑ i : Fin cs.length, p_obs' i * fracMove (ch i) (rec_out i).1) +
          (∑ i : Fin cs.length, p_obs' i * ∑ y : S, leafProb (rec_out i).1 y * c y) ≤
        ∑ i : Fin cs.length, p_obs' i * childCost i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (ih i (hwf_cs cs[i] (List.getElem_mem i.isLt)) (hv.2.2 i)) (hp_obs'.1 i)
    linarith

/-- Exact recursive $\ell_1$ tree-coupling Markov kernel `PMF S` realizing the one-step
fractional transition `st ↦ st'`. -/
noncomputable def hstCoupling [Fintype S] [DecidableEq S] {T : HST S}
    (st st' : HSTState T) (hv : st.Valid) (hv' : st'.Valid) (x : S) : PMF S :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (transProb st st' x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ transProb_nonneg st st' hv hv' x y),
      transProb_sum_eq_one st st' hv hv' x, ENNReal.ofReal_one])

theorem hstCoupling_apply [Fintype S] [DecidableEq S] {T : HST S}
    (st st' : HSTState T) (hv : st.Valid) (hv' : st'.Valid) (x y : S) :
    hstCoupling st st' hv hv' x y = ENNReal.ofReal (transProb st st' x y) := by rfl

theorem hstCoupling_support_subset_leaves [Fintype S] [DecidableEq S] {T : HST S}
    (st st' : HSTState T) (hv : st.Valid) (hv' : st'.Valid) (x : S) :
    ∀ y ∈ (hstCoupling st st' hv hv' x).support, y ∈ T.leaves := by
  intro y hy
  by_contra hnot
  rw [PMF.mem_support_iff, hstCoupling_apply, transProb_eq_zero_of_not_mem st st' hnot,
    ENNReal.ofReal_zero] at hy
  exact hy rfl

/-! ### Multi-Step HST Walk Expected Cost and Fixed-HST Competitiveness -/

/-- Offline MTS cost on a fixed HST `T` from initial leaf `z₀` across cost vectors `reqs` and
offline states `zs`. -/
def hstOfflineCost [DecidableEq S] (T : HST S) : S → List (S → ℝ) → List S → ℝ
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | z₀, c :: cs, z₁ :: zs => T.hstDist z₀ z₁ + c z₁ + hstOfflineCost T z₁ cs zs

theorem hstOfflineCost_nonneg [DecidableEq S] {T : HST S} (hwf : T.IsWellFormed)
    (z₀ : S) (reqs : List (S → ℝ)) (hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x) (zs : List S) :
    0 ≤ hstOfflineCost T z₀ reqs zs := by
  induction reqs generalizing z₀ zs with
  | nil => exact le_rfl
  | cons c cs ih =>
    cases zs with
    | nil => exact le_rfl
    | cons z₁ zs' =>
      dsimp only [hstOfflineCost]
      have hd := HST.hstDist_nonneg hwf z₀ z₁
      have hc := hreqs c List.mem_cons_self z₁
      have hrest := ih z₁ (fun d hd' ↦ hreqs d (List.mem_cons_of_mem c hd')) zs'
      linarith

/-- Backward-recursive expected cost in `ℝ≥0∞` of the coupled HST walk with per-step cost
function `stepCost : S → (S → ℝ) → S → ℝ`. -/
noncomputable def hstWalkExpectedCostFrom [Fintype S] [DecidableEq S]
    {T : HST S} (hwf : T.IsWellFormed) (stepCost : S → (S → ℝ) → S → ℝ) :
    (st : HSTState T) → st.Valid → S → List (S → ℝ) → ℝ≥0∞
  | _, _, _, [] => 0
  | st, hv, x, c :: cs =>
    let st' := (hstStep hwf st hv c).1
    let hv' := hstStep_valid hwf st hv c
    ∑' y, hstCoupling st st' hv hv' x y *
      (ENNReal.ofReal (stepCost x c y) + hstWalkExpectedCostFrom hwf stepCost st' hv' y cs)

theorem hstWalkExpectedCostFrom_nil [Fintype S] [DecidableEq S] {T : HST S}
    (hwf : T.IsWellFormed) (stepCost : S → (S → ℝ) → S → ℝ)
    (st : HSTState T) (hv : st.Valid) (x : S) :
    hstWalkExpectedCostFrom hwf stepCost st hv x [] = 0 := by rfl

theorem hstWalkExpectedCostFrom_cons [Fintype S] [DecidableEq S] {T : HST S}
    (hwf : T.IsWellFormed) (stepCost : S → (S → ℝ) → S → ℝ)
    (st : HSTState T) (hv : st.Valid) (x : S) (c : S → ℝ) (cs : List (S → ℝ)) :
    hstWalkExpectedCostFrom hwf stepCost st hv x (c :: cs) =
      ∑' y, hstCoupling st (hstStep hwf st hv c).1 hv (hstStep_valid hwf st hv c) x y *
        (ENNReal.ofReal (stepCost x c y) +
          hstWalkExpectedCostFrom hwf stepCost (hstStep hwf st hv c).1
            (hstStep_valid hwf st hv c) y cs) := by rfl

theorem hstWalkExpectedCostFrom_mono_scale [Fintype S] [DecidableEq S] {T : HST S}
    (hwf : T.IsWellFormed) {stepCost₁ stepCost₂ : S → (S → ℝ) → S → ℝ}
    {α : ℝ} (hα : 0 ≤ α)
    (st : HSTState T) (hv : st.Valid) (x : S) (hx : x ∈ T.leaves)
    (reqs : List (S → ℝ))
    (hle : ∀ c ∈ reqs, ∀ u ∈ T.leaves, ∀ v ∈ T.leaves, stepCost₁ u c v ≤ α * stepCost₂ u c v) :
    hstWalkExpectedCostFrom hwf stepCost₁ st hv x reqs ≤
      ENNReal.ofReal α * hstWalkExpectedCostFrom hwf stepCost₂ st hv x reqs := by
  induction reqs generalizing st hv x with
  | nil => simp [hstWalkExpectedCostFrom]
  | cons c cs ih =>
    rw [hstWalkExpectedCostFrom_cons, hstWalkExpectedCostFrom_cons, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y ↦ ?_
    by_cases hy : y ∈ T.leaves
    · have h1 : ENNReal.ofReal (stepCost₁ x c y) ≤
          ENNReal.ofReal α * ENNReal.ofReal (stepCost₂ x c y) := by
        rw [← ENNReal.ofReal_mul hα]
        exact ENNReal.ofReal_le_ofReal (hle c List.mem_cons_self x hx y hy)
      have h2 := ih (hstStep hwf st hv c).1 (hstStep_valid hwf st hv c) y hy
        (fun d hd ↦ hle d (List.mem_cons_of_mem c hd))
      calc hstCoupling st (hstStep hwf st hv c).1 hv (hstStep_valid hwf st hv c) x y *
            (ENNReal.ofReal (stepCost₁ x c y) +
              hstWalkExpectedCostFrom hwf stepCost₁ (hstStep hwf st hv c).1
                (hstStep_valid hwf st hv c) y cs)
          ≤ hstCoupling st (hstStep hwf st hv c).1 hv (hstStep_valid hwf st hv c) x y *
            (ENNReal.ofReal α * ENNReal.ofReal (stepCost₂ x c y) +
              ENNReal.ofReal α * hstWalkExpectedCostFrom hwf stepCost₂ (hstStep hwf st hv c).1
                (hstStep_valid hwf st hv c) y cs) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) zero_le
        _ = ENNReal.ofReal α *
            (hstCoupling st (hstStep hwf st hv c).1 hv (hstStep_valid hwf st hv c) x y *
            (ENNReal.ofReal (stepCost₂ x c y) +
              hstWalkExpectedCostFrom hwf stepCost₂ (hstStep hwf st hv c).1
                (hstStep_valid hwf st hv c) y cs)) := by
            rw [← mul_add, mul_left_comm]
    · have h0 : hstCoupling st (hstStep hwf st hv c).1 hv (hstStep_valid hwf st hv c) x y = 0 := by
        rw [hstCoupling_apply, transProb_eq_zero_of_not_mem st (hstStep hwf st hv c).1 hy,
          ENNReal.ofReal_zero]
      rw [h0]
      simp

/-- Distributional HST competitiveness invariant: starting from marginal `leafProb st`, the
expected HST walk cost is at most `hstRatio T * hstOfflineCost + totalPot`. -/
theorem hstWalkExpectedCostDist_le [Fintype S] [DecidableEq S]
    {T : HST S} (hwf : T.IsWellFormed) (hsep : T.IsTauSeparated 8)
    (st : HSTState T) (hv : st.Valid)
    (reqs : List (S → ℝ)) (hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x)
    (z₀ : S) (hz₀ : z₀ ∈ T.leaves) (zs : List S)
    (hzs_len : zs.length = reqs.length) (hzs_mem : ∀ z ∈ zs, z ∈ T.leaves) :
    (∑ x : S, ENNReal.ofReal (leafProb st x) *
      hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y) st hv x reqs) ≤
    ENNReal.ofReal (hstRatio T * hstOfflineCost T z₀ reqs zs + totalPot hwf st z₀) := by
  induction reqs generalizing st hv z₀ zs with
  | nil =>
    simp [hstWalkExpectedCostFrom]
  | cons c cs ih =>
    cases zs with
    | nil => simp at hzs_len
    | cons z₁ zs' =>
      have hc : ∀ x : S, 0 ≤ c x := hreqs c List.mem_cons_self
      have hcs : ∀ d ∈ cs, ∀ x : S, 0 ≤ d x := fun d hd ↦ hreqs d (List.mem_cons_of_mem c hd)
      have hz₁ : z₁ ∈ T.leaves := hzs_mem z₁ List.mem_cons_self
      have hzs'_mem : ∀ z ∈ zs', z ∈ T.leaves := fun z hz ↦ hzs_mem z (List.mem_cons_of_mem z₁ hz)
      have hzs'_len : zs'.length = cs.length := by simpa using hzs_len
      set st' := (hstStep hwf st hv c).1
      set hv' := hstStep_valid hwf st hv c
      set uCost := (hstStep hwf st hv c).2
      have hstep_split :
          (∑ x : S, ENNReal.ofReal (leafProb st x) *
            hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y) st hv x (c :: cs)) =
          (∑ x : S, ENNReal.ofReal (leafProb st x) *
            ∑ y : S, hstCoupling st st' hv hv' x y * ENNReal.ofReal (T.hstDist x y + c y)) +
          (∑ y : S, ENNReal.ofReal (leafProb st' y) *
            hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y) st' hv' y cs) := by
        have h1 : ∀ x : S,
            hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y) st hv x (c :: cs) =
            (∑ y : S, hstCoupling st st' hv hv' x y * ENNReal.ofReal (T.hstDist x y + c y)) +
            (∑ y : S, hstCoupling st st' hv hv' x y *
              hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y) st' hv' y cs) := by
          intro x
          rw [hstWalkExpectedCostFrom_cons, tsum_fintype]
          simp_rw [mul_add, Finset.sum_add_distrib]
          rfl
        simp_rw [h1, mul_add, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hmarg : (∑ x : S, ENNReal.ofReal (leafProb st x) * hstCoupling st st' hv hv' x y) =
            ENNReal.ofReal (leafProb st' y) := by
          simp_rw [hstCoupling_apply, ← ENNReal.ofReal_mul (leafProb_nonneg st hv _)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
              mul_nonneg (leafProb_nonneg st hv x) (transProb_nonneg st st' hv hv' x y)),
            transProb_marginal hwf st st' hv hv' y]
        rw [← hmarg, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc ..).symm
      have himm_le :
          (∑ x : S, ENNReal.ofReal (leafProb st x) *
            ∑ y : S, hstCoupling st st' hv hv' x y * ENNReal.ofReal (T.hstDist x y + c y)) ≤
          ENNReal.ofReal uCost := by
        have hreal_eq :
            (∑ x : S, ENNReal.ofReal (leafProb st x) *
              ∑ y : S, hstCoupling st st' hv hv' x y * ENNReal.ofReal (T.hstDist x y + c y)) =
            ENNReal.ofReal (∑ x : S, leafProb st x *
              ∑ y : S, transProb st st' x y * (T.hstDist x y + c y)) := by
          have hinner : ∀ x : S,
              (∑ y : S, hstCoupling st st' hv hv' x y * ENNReal.ofReal (T.hstDist x y + c y)) =
              ENNReal.ofReal (∑ y : S, transProb st st' x y * (T.hstDist x y + c y)) := by
            intro x
            simp_rw [hstCoupling_apply,
              ← ENNReal.ofReal_mul (transProb_nonneg st st' hv hv' x _)]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg
              (transProb_nonneg st st' hv hv' x y)
              (add_nonneg (HST.hstDist_nonneg hwf x y) (hc y)))]
          simp_rw [hinner, ← ENNReal.ofReal_mul (leafProb_nonneg st hv _)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg (leafProb_nonneg st hv x)
            (Finset.sum_nonneg fun y _ ↦ mul_nonneg (transProb_nonneg st st' hv hv' x y)
              (add_nonneg (HST.hstDist_nonneg hwf x y) (hc y))))]
        rw [hreal_eq]
        apply ENNReal.ofReal_le_ofReal
        have hsplit_real :
            (∑ x : S, leafProb st x * ∑ y : S, transProb st st' x y * (T.hstDist x y + c y)) =
            (∑ x : S, leafProb st x * ∑ y : S, transProb st st' x y * T.hstDist x y) +
            (∑ y : S, leafProb st' y * c y) := by
          have h1 : ∀ x : S,
              (∑ y : S, transProb st st' x y * (T.hstDist x y + c y)) =
              (∑ y : S, transProb st st' x y * T.hstDist x y) +
                ∑ y : S, transProb st st' x y * c y := fun x ↦ by
            simp_rw [mul_add, Finset.sum_add_distrib]
          simp_rw [h1, mul_add, Finset.sum_add_distrib]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← transProb_marginal hwf st st' hv hv' y, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc ..).symm
        rw [hsplit_real]
        have hmv := expMove_le_fracMove hwf hsep st st' hv hv'
        have hst := fracMove_add_expServ_le_hstStep hwf st hv c
        linarith
      have hih := ih st' hv' hcs z₁ hz₁ zs' hzs'_len hzs'_mem
      have hsw := totalPot_switch hwf hsep st hv hz₀ hz₁
      have hstay := totalPot_stay hwf st hv hc hz₁
      have hu_nn : 0 ≤ uCost := hstStep_cost_nonneg hwf st hv hc
      have hrest_nn : 0 ≤ hstRatio T * hstOfflineCost T z₁ cs zs' + totalPot hwf st' z₁ :=
        add_nonneg (mul_nonneg (hstRatio_pos hwf).le (hstOfflineCost_nonneg hwf z₁ cs hcs zs'))
          (totalPot_nonneg hwf st' hv' z₁)
      rw [hstep_split]
      refine (add_le_add himm_le hih).trans ?_
      rw [← ENNReal.ofReal_add hu_nn hrest_nn]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [hstOfflineCost]; linarith)

/-- Fixed-$8$-HST $256(1 + \ln |T|)$-competitiveness starting deterministically at `x₀ ∈ T.leaves`
against any offline schedule starting at any `z₀ ∈ T.leaves`. -/
theorem hstWalkExpectedCost_init_le [Fintype S] [DecidableEq S]
    {T : HST S} (hwf : T.IsWellFormed) (hsep : T.IsTauSeparated 8)
    (x₀ z₀ : S) (hx₀ : x₀ ∈ T.leaves) (hz₀ : z₀ ∈ T.leaves)
    (reqs : List (S → ℝ)) (hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x)
    (zs : List S) (hzs_len : zs.length = reqs.length) (hzs_mem : ∀ z ∈ zs, z ∈ T.leaves) :
    hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y)
      (initHSTState T x₀) (initHSTState_valid hwf x₀) x₀ reqs ≤
    ENNReal.ofReal (hstRatio T * hstOfflineCost T z₀ reqs zs +
      2 * hstRatio T * T.rootWeight) := by
  have hdist := hstWalkExpectedCostDist_le hwf hsep (initHSTState T x₀)
    (initHSTState_valid hwf x₀) reqs hreqs z₀ hz₀ zs hzs_len hzs_mem
  have hcollapse :
      (∑ x : S, ENNReal.ofReal (leafProb (initHSTState T x₀) x) *
        hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y)
          (initHSTState T x₀) (initHSTState_valid hwf x₀) x reqs) =
      hstWalkExpectedCostFrom hwf (fun x c y ↦ T.hstDist x y + c y)
        (initHSTState T x₀) (initHSTState_valid hwf x₀) x₀ reqs := by
    rw [Finset.sum_eq_single x₀]
    · rw [leafProb_initHSTState hwf hx₀ x₀]
      simp
    · intro y _ hyne
      rw [leafProb_initHSTState hwf hx₀ y]
      simp [hyne]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  rw [hcollapse] at hdist
  refine hdist.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [totalPot_le hwf hsep (initHSTState T x₀) (initHSTState_valid hwf x₀) z₀]

/-! ### Unconditional $O(\log^2 |S|)$-Competitive Finite MTS (Bubeck–Cohen–Lee–Lee) -/

/-- Offline MTS cost on a metric space `(S, d)` from initial state `z₀` across cost vectors `reqs`
and offline states `zs`. -/
def mtsOfflineCost [MetricSpace S] : S → List (S → ℝ) → List S → ℝ
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | z₀, c :: cs, z₁ :: zs => dist z₀ z₁ + c z₁ + mtsOfflineCost z₁ cs zs

@[simp]
theorem mtsOfflineCost_nil [MetricSpace S] (z₀ : S) (zs : List S) :
    mtsOfflineCost z₀ [] zs = 0 := by rfl

@[simp]
theorem mtsOfflineCost_cons [MetricSpace S] (z₀ z₁ : S) (c : S → ℝ) (cs : List (S → ℝ))
    (zs : List S) :
    mtsOfflineCost z₀ (c :: cs) (z₁ :: zs) = dist z₀ z₁ + c z₁ + mtsOfflineCost z₁ cs zs := by rfl

theorem mtsOfflineCost_nonneg [MetricSpace S] (z₀ : S)
    (reqs : List (S → ℝ)) (hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x) (zs : List S) :
    0 ≤ mtsOfflineCost z₀ reqs zs := by
  induction reqs generalizing z₀ zs with
  | nil => exact le_rfl
  | cons c cs ih =>
    cases zs with
    | nil => exact le_rfl
    | cons z₁ zs' =>
      dsimp only [mtsOfflineCost]
      have hd : 0 ≤ dist z₀ z₁ := dist_nonneg
      have hc := hreqs c List.mem_cons_self z₁
      have hrest := ih z₁ (fun d hd' ↦ hreqs d (List.mem_cons_of_mem c hd')) zs'
      linarith

/-- Expected cost in `ℝ≥0∞` of the FRT + HST-MTS randomized algorithm with per-step cost function
`stepCost : S → (S → ℝ) → S → ℝ`. -/
noncomputable def frtMtsExpectedCost [Fintype S] [DecidableEq S] [MetricSpace S]
    (hcard : 2 ≤ Fintype.card S) (stepCost : S → (S → ℝ) → S → ℝ)
    (x₀ : S) (reqs : List (S → ℝ)) : ℝ≥0∞ :=
  let _ : DecidablePred (HST.IsWellFormed (S := S)) := Classical.decPred _
  ∑' T : HST S, frtPMF hcard T *
    if hwf : T.IsWellFormed then
      hstWalkExpectedCostFrom hwf stepCost
        (initHSTState T x₀) (initHSTState_valid hwf x₀) x₀ reqs
    else 0

theorem frtMtsExpectedCost_eq [Fintype S] [DecidableEq S] [MetricSpace S]
    (hcard : 2 ≤ Fintype.card S) (stepCost : S → (S → ℝ) → S → ℝ)
    (x₀ : S) (reqs : List (S → ℝ)) :
    let _ : DecidablePred (HST.IsWellFormed (S := S)) := Classical.decPred _
    frtMtsExpectedCost hcard stepCost x₀ reqs =
      ∑' T : HST S, frtPMF hcard T *
        if hwf : T.IsWellFormed then
          hstWalkExpectedCostFrom hwf stepCost
            (initHSTState T x₀) (initHSTState_valid hwf x₀) x₀ reqs
        else 0 := by rfl

private theorem frtPMF_expected_hstOfflineCost [Fintype S] [DecidableEq S] [MetricSpace S]
    (hcard : 2 ≤ Fintype.card S) (z₀ : S)
    (reqs : List (S → ℝ)) (hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x) (zs : List S) :
    (∑' T : HST S, frtPMF hcard T * ENNReal.ofReal (hstOfflineCost T z₀ reqs zs)) ≤
      ENNReal.ofReal (20 * (1 + Real.log (Fintype.card S : ℝ)) * mtsOfflineCost z₀ reqs zs) := by
  have h20_ge1 : (1 : ℝ) ≤ 20 * (1 + Real.log (Fintype.card S : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card S)
    linarith [Real.log_nonneg h1]
  induction reqs generalizing z₀ zs with
  | nil => simp [hstOfflineCost, mtsOfflineCost]
  | cons c cs ih =>
    cases zs with
    | nil => simp [hstOfflineCost, mtsOfflineCost]
    | cons z₁ zs' =>
      have hc : ∀ x : S, 0 ≤ c x := hreqs c List.mem_cons_self
      have hcs : ∀ d ∈ cs, ∀ x : S, 0 ≤ d x := fun d hd ↦ hreqs d (List.mem_cons_of_mem c hd)
      have hsplit : ∀ T : HST S,
          frtPMF hcard T * ENNReal.ofReal (hstOfflineCost T z₀ (c :: cs) (z₁ :: zs')) =
          frtPMF hcard T * ENNReal.ofReal (T.hstDist z₀ z₁) +
          frtPMF hcard T * ENNReal.ofReal (c z₁) +
          frtPMF hcard T * ENNReal.ofReal (hstOfflineCost T z₁ cs zs') := by
        intro T
        by_cases hT : T ∈ (frtPMF hcard).support
        · have hwf := (frtPMF_valid hcard hT).1
          dsimp only [hstOfflineCost]
          rw [ENNReal.ofReal_add (add_nonneg (HST.hstDist_nonneg hwf z₀ z₁) (hc z₁))
              (hstOfflineCost_nonneg hwf z₁ cs hcs zs'),
            ENNReal.ofReal_add (HST.hstDist_nonneg hwf z₀ z₁) (hc z₁), mul_add, mul_add]
        · rw [(PMF.apply_eq_zero_iff (frtPMF hcard) T).mpr hT]
          simp
      simp_rw [hsplit]
      rw [tsum_add, tsum_add]
      have h1 := frtPMF_expected_stretch hcard z₀ z₁
      have h2 : (∑' T : HST S, frtPMF hcard T * ENNReal.ofReal (c z₁)) ≤
          ENNReal.ofReal (20 * (1 + Real.log (Fintype.card S : ℝ)) * c z₁) := by
        rw [ENNReal.tsum_mul_right, (frtPMF hcard).tsum_coe, one_mul]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hc z₁])
      have ha_nn : 0 ≤ 20 * (1 + Real.log (Fintype.card S : ℝ)) * dist z₀ z₁ :=
        mul_nonneg (by linarith) dist_nonneg
      have hb_nn : 0 ≤ 20 * (1 + Real.log (Fintype.card S : ℝ)) * c z₁ :=
        mul_nonneg (by linarith) (hc z₁)
      have hc_nn : 0 ≤ 20 * (1 + Real.log (Fintype.card S : ℝ)) * mtsOfflineCost z₁ cs zs' :=
        mul_nonneg (by linarith) (mtsOfflineCost_nonneg z₁ cs hcs zs')
      refine (add_le_add (add_le_add h1 h2) (ih z₁ hcs zs')).trans_eq ?_
      rw [← ENNReal.ofReal_add ha_nn hb_nn,
        ← ENNReal.ofReal_add (add_nonneg ha_nn hb_nn) hc_nn]
      congr 1; dsimp only [mtsOfflineCost]; ring

/-- Scaled-cost version of the FRT + HST-MTS competitiveness theorem, supporting any per-step
cost function dominated by `α * (dist x y + c y)` (such as hit-before-move bisection with
`α = 2` or standard MTS with `α = 1`). -/
theorem frtMtsExpectedCost_le_of_stepCost_le [Fintype S] [DecidableEq S] [MetricSpace S]
    (hcard : 2 ≤ Fintype.card S) :
    ∃ β : ℝ, 0 ≤ β ∧
      ∀ {stepCost : S → (S → ℝ) → S → ℝ} {α : ℝ} (_hα : 0 ≤ α)
        (x₀ z₀ : S) (reqs : List (S → ℝ)) (_hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x)
        (_hle : ∀ c ∈ reqs, ∀ u v : S, stepCost u c v ≤ α * (dist u v + c v))
        (zs : List S) (_hzs_len : zs.length = reqs.length),
        frtMtsExpectedCost hcard stepCost x₀ reqs ≤
          ENNReal.ofReal (α * (5120 * (1 + Real.log (Fintype.card S : ℝ)) ^ 2 *
            mtsOfflineCost z₀ reqs zs + β)) := by
  obtain ⟨Wmax, hWmax_nn, hWmax⟩ := frtPMF_rootWeight_bounded (S := S) hcard
  set R_S : ℝ := 256 * (1 + Real.log (Fintype.card S : ℝ))
  have hlog_nn : 0 ≤ 1 + Real.log (Fintype.card S : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card S)
    linarith [Real.log_nonneg h1]
  have hRS_nn : 0 ≤ R_S := by dsimp only [R_S]; positivity
  refine ⟨2 * R_S * Wmax, by positivity, ?_⟩
  intro stepCost α hα x₀ z₀ reqs hreqs hle zs hzs_len
  unfold frtMtsExpectedCost
  let _ : DecidablePred (HST.IsWellFormed (S := S)) := Classical.decPred _
  have hpt : ∀ T : HST S,
      frtPMF hcard T *
        (if hwf : T.IsWellFormed then
          hstWalkExpectedCostFrom hwf stepCost
            (initHSTState T x₀) (initHSTState_valid hwf x₀) x₀ reqs
        else 0) ≤
      ENNReal.ofReal α * (ENNReal.ofReal R_S *
        (frtPMF hcard T * ENNReal.ofReal (hstOfflineCost T z₀ reqs zs))) +
      ENNReal.ofReal α * (frtPMF hcard T * ENNReal.ofReal (2 * R_S * Wmax)) := by
    intro T
    by_cases hT : T ∈ (frtPMF hcard).support
    · obtain ⟨hwf, hsep, hleaves, hdom⟩ := frtPMF_valid hcard hT
      have hx₀ : x₀ ∈ T.leaves := by rw [hleaves]; exact Finset.mem_univ x₀
      have hz₀ : z₀ ∈ T.leaves := by rw [hleaves]; exact Finset.mem_univ z₀
      have hzs_mem : ∀ z ∈ zs, z ∈ T.leaves := fun z _ ↦ by rw [hleaves]; exact Finset.mem_univ z
      have hratio_eq : hstRatio T = R_S := by
        rw [hstRatio_eq, HST.leafCount_eq_card_leaves hwf, hleaves, Finset.card_univ]
      have hstep_le : ∀ c ∈ reqs, ∀ u ∈ T.leaves, ∀ v ∈ T.leaves,
          stepCost u c v ≤ α * (T.hstDist u v + c v) := fun c hc u _ v _ ↦
        (hle c hc u v).trans (mul_le_mul_of_nonneg_left (add_le_add (hdom u v) le_rfl) hα)
      have hmono := hstWalkExpectedCostFrom_mono_scale hwf hα (initHSTState T x₀)
        (initHSTState_valid hwf x₀) x₀ hx₀ reqs hstep_le
      have hinit := hstWalkExpectedCost_init_le hwf hsep x₀ z₀ hx₀ hz₀ reqs hreqs zs hzs_len hzs_mem
      rw [hratio_eq] at hinit
      have hw_le : 2 * R_S * T.rootWeight ≤ 2 * R_S * Wmax :=
        mul_le_mul_of_nonneg_left (hWmax T hT) (by positivity)
      have hcomb : hstWalkExpectedCostFrom hwf stepCost
          (initHSTState T x₀) (initHSTState_valid hwf x₀) x₀ reqs ≤
          ENNReal.ofReal α * (ENNReal.ofReal R_S * ENNReal.ofReal (hstOfflineCost T z₀ reqs zs) +
            ENNReal.ofReal (2 * R_S * Wmax)) := by
        refine hmono.trans (mul_le_mul_of_nonneg_left (hinit.trans ?_) zero_le)
        have hoff_nn : 0 ≤ hstOfflineCost T z₀ reqs zs := hstOfflineCost_nonneg hwf z₀ reqs hreqs zs
        calc ENNReal.ofReal (R_S * hstOfflineCost T z₀ reqs zs + 2 * R_S * T.rootWeight)
            ≤ ENNReal.ofReal (R_S * hstOfflineCost T z₀ reqs zs + 2 * R_S * Wmax) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal R_S * ENNReal.ofReal (hstOfflineCost T z₀ reqs zs) +
              ENNReal.ofReal (2 * R_S * Wmax) := by
              rw [ENNReal.ofReal_add (mul_nonneg hRS_nn hoff_nn) (by positivity),
                ENNReal.ofReal_mul hRS_nn]
      simp only [hwf, ↓reduceDIte]
      refine (mul_le_mul_of_nonneg_left hcomb zero_le).trans_eq (by ring)
    · rw [(PMF.apply_eq_zero_iff (frtPMF hcard) T).mpr hT]
      simp
  have hsum := tsum_le_tsum hpt
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, (frtPMF hcard).tsum_coe, one_mul] at hsum
  have hoff_exp := frtPMF_expected_hstOfflineCost hcard z₀ reqs hreqs zs
  have hoff_nn := mtsOfflineCost_nonneg z₀ reqs hreqs zs
  refine hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hoff_exp zero_le) zero_le) le_rfl).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hRS_nn, ← mul_add,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hα]
  congr 1; dsimp only [R_S]; ring

/-- **Unconditional Finite-MTS Competitiveness (Bubeck–Cohen–Lee–Lee [SODA 2019])**:
on every finite metric space `(S, d)` with `2 ≤ |S|`, the FRT + unfair-star HST-MTS randomized
algorithm is `5120 * (1 + log |S|)^2`-competitive against an oblivious adversary (for any pair of
initial states `x₀, z₀`). -/
theorem bubeck_mts_competitive [Fintype S] [DecidableEq S] [MetricSpace S]
    (hcard : 2 ≤ Fintype.card S) :
    ∃ β : ℝ, 0 ≤ β ∧
      ∀ (x₀ z₀ : S) (reqs : List (S → ℝ)) (_hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x)
        (zs : List S) (_hzs_len : zs.length = reqs.length),
        frtMtsExpectedCost hcard (fun x c y ↦ dist x y + c y) x₀ reqs ≤
          ENNReal.ofReal (5120 * (1 + Real.log (Fintype.card S : ℝ)) ^ 2 *
            mtsOfflineCost z₀ reqs zs + β) := by
  obtain ⟨β, hβ, hmain⟩ := frtMtsExpectedCost_le_of_stepCost_le (S := S) hcard
  refine ⟨β, hβ, fun x₀ z₀ reqs hreqs zs hzs_len ↦ ?_⟩
  have h := hmain (stepCost := fun x c y ↦ dist x y + c y) (α := 1) (by norm_num)
    x₀ z₀ reqs hreqs (fun _ _ _ _ ↦ by linarith) zs hzs_len
  simpa using h

/-- Pure $O(\log^2 |S|)$ form of `bubeck_mts_competitive`: for `2 ≤ |S|`,
$5120(1 + \ln |S|)^2 \le 46080 (\ln |S|)^2$. -/
theorem bubeck_mts_competitive_log_sq [Fintype S] [DecidableEq S] [MetricSpace S]
    (hcard : 2 ≤ Fintype.card S) :
    ∃ β : ℝ, 0 ≤ β ∧
      ∀ (x₀ z₀ : S) (reqs : List (S → ℝ)) (_hreqs : ∀ c ∈ reqs, ∀ x : S, 0 ≤ c x)
        (zs : List S) (_hzs_len : zs.length = reqs.length),
        frtMtsExpectedCost hcard (fun x c y ↦ dist x y + c y) x₀ reqs ≤
          ENNReal.ofReal (46080 * (Real.log (Fintype.card S : ℝ)) ^ 2 *
            mtsOfflineCost z₀ reqs zs + β) := by
  obtain ⟨β, hβ, hmain⟩ := bubeck_mts_competitive (S := S) hcard
  refine ⟨β, hβ, fun x₀ z₀ reqs hreqs zs hzs_len ↦ ?_⟩
  refine (hmain x₀ z₀ reqs hreqs zs hzs_len).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (Fintype.card S : ℝ) := by
    have h2le : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hcard
    have h1 := Real.log_le_log (by norm_num) h2le
    have h2 := Real.log_two_gt_d9
    linarith
  have hsq : (1 + Real.log (Fintype.card S : ℝ)) ^ 2 ≤
      9 * (Real.log (Fintype.card S : ℝ)) ^ 2 := by nlinarith
  have hoff_nn := mtsOfflineCost_nonneg z₀ reqs hreqs zs
  nlinarith

end Papers.arxiv_2602_10337

end
