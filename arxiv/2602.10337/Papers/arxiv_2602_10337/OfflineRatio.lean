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

public import Papers.arxiv_2602_10337.OfflineStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline Algorithm Approximation Ratio

Formalization of Section 3.5 (`lem:lb_potential`, `lem:opt_lb`, `thm:offline`,
`main.tex:255-258, 827-912`) of *Online Bisection with Ring Demands* (`arXiv:2602.10337`).

## Main definitions

* `Papers.arxiv_2602_10337.offChaseList`: multi-node chasing of a sequence of single-node
  recolorings of `OPT` using `offSingleStep`.
* `Papers.arxiv_2602_10337.offRequestStep`: per-request response of `OFF` (chase `OPT`'s
  recolorings, then invoke `rebalanceColoring` if `(3/2 + 1/k)`-balance is violated).
* `Papers.arxiv_2602_10337.offFollowSchedule`: full offline trajectory of `OFF` in
  $\mathcal{A}^k_\alpha$ following a given $1$-balanced schedule `optStates`.
* `Papers.arxiv_2602_10337.optimalOfflineAlg`: the offline algorithm $\mathrm{OFF} \in
  \mathcal{A}^k_\alpha$ (taking a minimum-cost $1$-balanced schedule for $\sigma$ and following it).

## Main results

* `Papers.arxiv_2602_10337.lem_lb_potential`: Lemma `lem:lb_potential` (`main.tex:833-836`):
  whenever `OPT` is $1$-balanced, $\mathrm{less}(\mathrm{cut}(\mathrm{OFF})) + \phi \ge n/2$.
* `Papers.arxiv_2602_10337.lem_opt_lb`: Lemma `lem:opt_lb` (`main.tex:854-857`): for every
  completed phase $p$ (ending in a triggered global rebalancing),
  $\mathrm{OFF}_{\mathrm{REC}}(p) + \Delta_p \phi \ge n / (2k)$.
* `Papers.arxiv_2602_10337.lem_opt_lb_incomplete_phase_counterexample`: counterexample witness
  showing that an incomplete final phase (without rebalancing) can have
  $\mathrm{OFF}_{\mathrm{REC}}(p) + \Delta_p \phi = 0 < n/(2k)$.
* `Papers.arxiv_2602_10337.thm_offline`: Theorem `thm:offline` (`main.tex:255-258, 887-912`):
  for every $k \ge 1$ and $\alpha = 3/2 + 1/k$, there exists an offline algorithm
  $\mathrm{OFF} \in \mathcal{A}^k_\alpha$ satisfying
  $\mathrm{OFF}(\sigma) \le (3k + 1) \cdot \mathrm{OPT}(\sigma) + \frac{3}{2} n$ for every input
  $\sigma$ and every $1$-balanced schedule $\mathrm{OPT}$.
-/

public section

namespace Papers.arxiv_2602_10337

open Cslib.DataStructure.Online

section OfflineAnalysis

variable {n : ℕ} [NeZero n]

/-- **Lemma `lem:lb_potential`** (`main.tex:833-836`): whenever `OPT` is $1$-balanced (for even
`n`) and $\mathrm{cut}(\mathrm{OFF}) \subseteq \mathrm{cut}(\mathrm{OPT})$, we have
$\mathrm{less}(\mathrm{cut}(\mathrm{OFF})) + \phi \ge n / 2$. -/
theorem lem_lb_potential (hn : Even n) {opt off : Coloring n}
    (hbal : IsBalanced 1 opt) (hsub : cutEdges off ⊆ cutEdges opt) :
    n / 2 ≤ lessCount off + potential opt off := by
  obtain ⟨hopt_r, hopt_b⟩ := (isBalanced_one_iff hn opt).mp hbal
  let zRR := (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = true).card
  let zRB := (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = false).card
  let zBR := (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = true).card
  let zBB := (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = false).card
  have split_card : ∀ (p q : ZMod n → Prop) [DecidablePred p] [DecidablePred q],
      (Finset.univ.filter p).card =
        (Finset.univ.filter fun v ↦ p v ∧ q v).card +
          (Finset.univ.filter fun v ↦ p v ∧ ¬q v).card := by
    intro p q _ _
    have hdisj : Disjoint (Finset.univ.filter fun v ↦ p v ∧ q v)
        (Finset.univ.filter fun v ↦ p v ∧ ¬q v) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2
    have hunion : Finset.univ.filter p =
        (Finset.univ.filter fun v ↦ p v ∧ q v) ∪
          (Finset.univ.filter fun v ↦ p v ∧ ¬q v) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : redCount opt = zRR + zRB := by
    rw [redCount_eq_card]
    simpa [zRR, zRB, Bool.not_eq_true] using
      split_card (fun v ↦ opt v = true) (fun v ↦ off v = true)
  have h2 : blueCount opt = zBR + zBB := by
    rw [blueCount_eq_card]
    simpa [zBR, zBB, Bool.not_eq_true] using
      split_card (fun v ↦ opt v = false) (fun v ↦ off v = true)
  have h3 : redCount off = zRR + zBR := by
    rw [redCount_eq_card]
    have hs := split_card (fun v ↦ off v = true) (fun v ↦ opt v = true)
    have ha : (Finset.univ.filter fun v : ZMod n ↦ off v = true ∧ opt v = true) =
        (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = true) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    have hb : (Finset.univ.filter fun v : ZMod n ↦ off v = true ∧ ¬opt v = true) =
        (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = true) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      exact and_comm
    rw [ha, hb] at hs; exact hs
  have h4 : blueCount off = zRB + zBB := by
    rw [blueCount_eq_card]
    have hs := split_card (fun v ↦ off v = false) (fun v ↦ opt v = true)
    have ha : (Finset.univ.filter fun v : ZMod n ↦ off v = false ∧ opt v = true) =
        (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = false) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    have hb : (Finset.univ.filter fun v : ZMod n ↦ off v = false ∧ ¬opt v = true) =
        (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = false) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      exact and_comm
    rw [ha, hb] at hs; exact hs
  have h5 : (diffSet opt off).card = zRB + zBR := by
    have hdisj : Disjoint (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = false)
        (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = true) := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; simp [h1.1] at h2
    have hunion : diffSet opt off =
        (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = false) ∪
          (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = true) := by
      ext v
      simp only [mem_diffSet_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases opt v <;> cases off v <;> decide
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have h6 : (sameSet opt off).card = zRR + zBB := by
    have hdisj : Disjoint (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = true)
        (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = false) := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp at h1 h2; simp [h1.1] at h2
    have hunion : sameSet opt off =
        (Finset.univ.filter fun v : ZMod n ↦ opt v = true ∧ off v = true) ∪
          (Finset.univ.filter fun v : ZMod n ↦ opt v = false ∧ off v = false) := by
      ext v
      simp only [mem_sameSet_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases opt v <;> cases off v <;> decide
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [lessCount_eq_min, potential_eq_min hsub, h3, h4, h5, h6]
  omega

/-- **Lemma `lem:opt_lb`** (`main.tex:854-857`): for any completed phase $p$ starting at a
$(1 + 1/k)$-balanced coloring `off_b` (with $\mathrm{cut}(\mathrm{off}_b) \subseteq
\mathrm{cut}(\mathrm{opt}_b)$) and ending right before rebalancing at `off_e` (where
$(3/2 + 1/k)$-balance is violated while `opt_e` is $1$-balanced and
$\mathrm{cut}(\mathrm{off}_e) \subseteq \mathrm{cut}(\mathrm{opt}_e)$), any accumulated phase
recoloring cost `mc_off ≥ recolorCost off_b off_e` satisfies
$\mathrm{mc\_off} + (\phi(\mathrm{opt}_e, \mathrm{off}_e) - \phi(\mathrm{opt}_b, \mathrm{off}_b))
\ge n / (2k)$. -/
theorem lem_opt_lb (hn : Even n) {k : ℕ} (hk : 1 ≤ k)
    {opt_b off_b opt_e off_e : Coloring n}
    (hsub_b : cutEdges off_b ⊆ cutEdges opt_b)
    (hbal_b : IsBalanced (1 + 1 / (k : ℝ)) off_b)
    (hsub_e : cutEdges off_e ⊆ cutEdges opt_e)
    (hopt_e : IsBalanced 1 opt_e)
    (hunbal_e : ¬IsBalanced ((3 : ℝ) / 2 + 1 / (k : ℝ)) off_e)
    {mc_off : ℕ} (hmc : recolorCost off_b off_e ≤ mc_off) :
    (n : ℝ) / (2 * (k : ℝ)) ≤
      (mc_off : ℝ) + ((potential opt_e off_e : ℝ) - (potential opt_b off_b : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Step 1: bounds on lessCount off_b and lessCount off_e
  have hless_b : (n : ℝ) / 2 - (n : ℝ) / (2 * (k : ℝ)) ≤ (lessCount off_b : ℝ) := by
    have h := (isBalanced_iff_lessCount (1 + 1 / (k : ℝ)) off_b).mp hbal_b
    have halg : (n : ℝ) - (1 + 1 / (k : ℝ)) * ((n : ℝ) / 2) =
        (n : ℝ) / 2 - (n : ℝ) / (2 * (k : ℝ)) := by
      field_simp; ring
    linarith
  have hless_e : (lessCount off_e : ℝ) < (n : ℝ) / 4 - (n : ℝ) / (2 * (k : ℝ)) := by
    have h := mt (isBalanced_iff_lessCount ((3 : ℝ) / 2 + 1 / (k : ℝ)) off_e).mpr hunbal_e
    push Not at h
    have halg : (n : ℝ) - ((3 : ℝ) / 2 + 1 / (k : ℝ)) * ((n : ℝ) / 2) =
        (n : ℝ) / 4 - (n : ℝ) / (2 * (k : ℝ)) := by
      field_simp; ring
    linarith
  -- Step 2: mc_off ≥ lessCount off_b - lessCount off_e
  have hmc_ge : (lessCount off_b : ℝ) - (lessCount off_e : ℝ) ≤ (mc_off : ℝ) := by
    have hnat : lessCount off_b ≤ lessCount off_e + mc_off := by
      rw [lessCount_eq_min, lessCount_eq_min]
      by_cases hrb : redCount off_e ≤ blueCount off_e
      · rw [min_eq_left hrb]
        calc min (redCount off_b) (blueCount off_b)
            ≤ redCount off_b := min_le_left _ _
          _ ≤ redCount off_e + recolorCost off_b off_e := redCount_sub_le_recolorCost off_b off_e
          _ ≤ redCount off_e + mc_off := Nat.add_le_add_left hmc _
      · rw [min_eq_right (le_of_not_ge hrb)]
        calc min (redCount off_b) (blueCount off_b)
            ≤ blueCount off_b := min_le_right _ _
          _ ≤ blueCount off_e + recolorCost off_b off_e := blueCount_sub_le_recolorCost off_b off_e
          _ ≤ blueCount off_e + mc_off := Nat.add_le_add_left hmc _
    have hreal : (lessCount off_b : ℝ) ≤ (lessCount off_e : ℝ) + (mc_off : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- Step 3: potential change Δ_p φ ≥ - lessCount off_e
  have hpot_e : (n : ℝ) / 2 - (lessCount off_e : ℝ) ≤ (potential opt_e off_e : ℝ) := by
    have hnat := lem_lb_potential hn hopt_e hsub_e
    rcases hn with ⟨m, hm⟩
    have hdiv : n / 2 = m := by omega
    have hreal : (m : ℝ) ≤ (lessCount off_e : ℝ) + (potential opt_e off_e : ℝ) := by
      rw [hdiv] at hnat; exact_mod_cast hnat
    have hnreal : (n : ℝ) / 2 = (m : ℝ) := by rw [hm]; push_cast; ring
    linarith
  have hpot_b : (potential opt_b off_b : ℝ) ≤ (n : ℝ) / 2 := by
    have h2 := two_mul_potential_le hsub_b
    have hreal : (2 : ℝ) * (potential opt_b off_b : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  linarith

/-- Formalization-notes counterexample for the boundary phrasing of Lemma `lem:opt_lb`
(`main.tex:854-857`): for an incomplete final phase in which global rebalancing is not triggered
(here on $n = 4$ nodes with $k = 3$ and an empty phase), $\mathrm{OFF}_{\mathrm{REC}}(p) = 0$ and
$\Delta_p \phi = 0$, strictly violating $\mathrm{OFF}_{\mathrm{REC}}(p) + \Delta_p \phi \ge
n / (2k)$. -/
theorem lem_opt_lb_incomplete_phase_counterexample :
    ∃ (n k : ℕ) (_ : NeZero n), Even n ∧ 2 ≤ n ∧ 1 ≤ k ∧
      ∃ (opt off : Coloring n),
        IsBalanced 1 opt ∧
        MaintainsCutInvariants k opt off ∧
        IsBalanced ((3 : ℝ) / 2 + 1 / (k : ℝ)) off ∧
        (0 : ℝ) + ((potential opt off : ℝ) - (potential opt off : ℝ)) <
          (n : ℝ) / (2 * (k : ℝ)) := by
  refine ⟨4, 3, inferInstance, ⟨2, rfl⟩, by omega, by omega, ?_⟩
  let c : Coloring 4 := fun v ↦ decide (v.val < 2)
  have hbal : IsBalanced 1 c := by
    rw [isBalanced_one_iff ⟨2, rfl⟩ c]
    constructor <;> [rw [redCount_eq_card]; rw [blueCount_eq_card]] <;> decide
  have hcut_card : (cutEdges c).card = 2 := by
    have heq : cutEdges c = Finset.univ.filter (fun e : ZMod 4 ↦ c e ≠ c (e + 1)) := by
      ext e; simp [mem_cutEdges_iff]
    rw [heq]; decide
  refine ⟨c, c, hbal, ?_, ?_, by norm_num⟩
  · rw [maintainsCutInvariants_iff]
    exact ⟨Finset.Subset.rfl, by omega⟩
  · exact isBalanced_mono (by norm_num) hbal

/-! ### Multi-node chasing and full offline algorithm `OFF` -/

/-- Sequentially chase a list `ws` of single-node flips performed by `OPT`, returning the final
`OFF` coloring together with the sum of step-by-step recoloring costs. -/
def offChaseList (k : ℕ) (opt off : Coloring n) : List (ZMod n) → Coloring n × ℕ
  | [] => (off, 0)
  | w :: ws =>
    let off₁ := offSingleStep k opt off w
    let res := offChaseList k (flipNode opt w) off₁ ws
    (res.1, recolorCost off off₁ + res.2)

omit [NeZero n] in
private lemma foldl_flipNode_nodup (opt : Coloring n) :
    ∀ ws : List (ZMod n), ws.Nodup →
      ws.foldl flipNode opt = flipSet opt ws.toFinset := by
  intro ws
  induction ws generalizing opt with
  | nil =>
    intro _
    simp
  | cons w ws ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨hw, hnd'⟩
    rw [List.foldl_cons, ih (flipNode opt w) hnd', flipNode_eq_flipSet, flipSet_flipSet]
    congr 1
    ext v
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.mem_toFinset, List.mem_cons]
    by_cases hv : v = w
    · subst hv; simp [hw]
    · simp [hv]

private theorem offChaseList_spec (hn : 2 ≤ n) (k : ℕ) :
    ∀ (ws : List (ZMod n)) (opt off : Coloring n),
      MaintainsCutInvariants k opt off →
      let res := offChaseList k opt off ws
      let opt' := ws.foldl flipNode opt
      MaintainsCutInvariants k opt' res.1 ∧
        recolorCost off res.1 ≤ res.2 ∧
        (res.2 : ℤ) + (potential opt' res.1 : ℤ) - (potential opt off : ℤ) ≤ (ws.length : ℤ) := by
  intro ws
  induction ws with
  | nil =>
    intro opt off hinv
    simp only [offChaseList, List.foldl_nil, recolorCost_self, List.length_nil]
    exact ⟨hinv, le_rfl, by omega⟩
  | cons w ws ih =>
    intro opt off hinv
    have hinv₁ := offSingleStep_maintainsCutInvariants hn hinv w
    have hstep := cor_step hn hinv w
    obtain ⟨hinv₂, htri, hamort⟩ := ih (flipNode opt w) (offSingleStep k opt off w) hinv₁
    simp only [offChaseList, List.foldl_cons, List.length_cons]
    refine ⟨hinv₂, ?_, ?_⟩
    · exact (recolorCost_triangle off (offSingleStep k opt off w) _).trans
        (Nat.add_le_add_left htri _)
    · omega

/-- Chase a full transition `opt → opt'` of `OPT` by listing `diffSet opt opt'` in deterministic
order and running `offChaseList`. -/
def offChaseTransition (k : ℕ) (opt opt' off : Coloring n) : Coloring n × ℕ :=
  offChaseList k opt off (sortedCutEdges (diffSet opt opt'))

theorem offChaseTransition_spec (hn : 2 ≤ n) (k : ℕ) {opt opt' off : Coloring n}
    (hinv : MaintainsCutInvariants k opt off) :
    let res := offChaseTransition k opt opt' off
    MaintainsCutInvariants k opt' res.1 ∧
      recolorCost off res.1 ≤ res.2 ∧
      (res.2 : ℤ) + (potential opt' res.1 : ℤ) - (potential opt off : ℤ) ≤
        (recolorCost opt opt' : ℤ) := by
  unfold offChaseTransition
  set ws := sortedCutEdges (diffSet opt opt')
  have hnd : ws.Nodup := sortedCutEdges_nodup _
  have hlen : ws.length = recolorCost opt opt' := by
    rw [length_sortedCutEdges, card_diffSet_eq_recolorCost]
  have htoFinset : ws.toFinset = diffSet opt opt' := by
    ext v
    simp only [List.mem_toFinset, ws, mem_sortedCutEdges_iff]
  have hfold : ws.foldl flipNode opt = opt' := by
    rw [foldl_flipNode_nodup opt ws hnd, htoFinset]
    funext v
    simp only [flipSet_apply, mem_diffSet_iff]
    cases h1 : opt v <;> cases h2 : opt' v <;> simp
  have hspec := offChaseList_spec hn k ws opt off hinv
  rw [hfold, hlen] at hspec
  exact hspec

/-- One request step of `OFF` responding to `OPT` moving from `opt` to `opt'`: chase `opt → opt'`
via `offChaseTransition`, then invoke `rebalanceColoring k opt'` if `(3/2 + 1/k)`-balance is
violated. -/
noncomputable def offRequestStep (k : ℕ) (opt opt' off : Coloring n) : Coloring n :=
  let off_mid := (offChaseTransition k opt opt' off).1
  let α : ℝ := (3 : ℝ) / 2 + 1 / (k : ℝ)
  let _ : Decidable (IsBalanced α off_mid) := Classical.propDecidable _
  if IsBalanced α off_mid then off_mid else rebalanceColoring k opt'

/-- Full offline state sequence of `OFF` in $\mathcal{A}^k_\alpha$ following a given $1$-balanced
offline schedule `optStates` starting from `opt` (with current `OFF` state `off`). -/
noncomputable def offFollowSchedule (k : ℕ) :
    Coloring n → Coloring n → List (Coloring n) → List (Coloring n)
  | _, _, [] => []
  | opt, off, opt' :: opts =>
    let off' := offRequestStep k opt opt' off
    off' :: offFollowSchedule k opt' off' opts

private theorem offFollowSchedule_length (k : ℕ) (opt off : Coloring n)
    (optStates : List (Coloring n)) :
    (offFollowSchedule k opt off optStates).length = optStates.length := by
  induction optStates generalizing opt off with
  | nil => rfl
  | cons opt' opts ih =>
    simp only [offFollowSchedule, List.length_cons, ih]

/-- Core phase-inductive cost bound for `offFollowSchedule`: tracks an open phase starting at
`(opt_b, off_b)` with accumulated phase recoloring cost `mc_off` and `OPT` recoloring cost
`mc_opt`. -/
private theorem offFollowSchedule_phase_bound (hn : Even n) (hn2 : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    ∀ (reqs : List (ZMod n)) (optStates : List (Coloring n))
      (opt_b off_b opt off : Coloring n) (mc_off mc_opt : ℕ),
      (onlineBisectionProblem n 1).ValidSchedule opt reqs optStates →
      MaintainsCutInvariants k opt_b off_b →
      IsBalanced (1 + 1 / (k : ℝ)) off_b →
      MaintainsCutInvariants k opt off →
      IsBalanced ((3 : ℝ) / 2 + 1 / (k : ℝ)) off →
      recolorCost off_b off ≤ mc_off →
      (mc_off : ℤ) + (potential opt off : ℤ) - (potential opt_b off_b : ℤ) ≤ (mc_opt : ℤ) →
      let offStates := offFollowSchedule k opt off optStates
      (∀ c ∈ offStates, InRestrictedSpace k ((3 : ℝ) / 2 + 1 / (k : ℝ)) c) ∧
        ((scheduleHitCost off reqs offStates : ℝ) +
            (scheduleRecolorCost off reqs offStates : ℝ) + (mc_off : ℝ) -
            (potential opt_b off_b : ℝ)) ≤
          ((3 * k + 1 : ℕ) : ℝ) *
            (((onlineBisectionProblem n 1).scheduleCost opt reqs optStates : ℝ) +
              (mc_opt : ℝ)) := by
  intro reqs
  induction reqs with
  | nil =>
    intro optStates opt_b off_b opt off mc_off mc_opt hsched _ _ hinv _ _ hamort
    cases optStates with
    | cons _ _ => cases hsched
    | nil =>
      simp only [offFollowSchedule, List.not_mem_nil, false_implies, implies_true, true_and,
        scheduleHitCost_nil, scheduleRecolorCost_nil, Problem.scheduleCost, Nat.cast_zero]
      have hamort_r : (mc_off : ℝ) + (potential opt off : ℝ) - (potential opt_b off_b : ℝ) ≤
          (mc_opt : ℝ) := by exact_mod_cast hamort
      have hpot_nn : (0 : ℝ) ≤ (potential opt off : ℝ) := by positivity
      have hmc_nn : (0 : ℝ) ≤ (mc_opt : ℝ) := by positivity
      have h3k : (1 : ℝ) ≤ ((3 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * k + 1)
      nlinarith
  | cons r rs ih =>
    intro optStates opt_b off_b opt off mc_off mc_opt hsched hinv_b hbal_b hinv hbal htri hamort
    cases optStates with
    | nil => cases hsched
    | cons opt' opts =>
      have hopt'_bal : IsBalanced 1 opt' := hsched.1
      have hrest : (onlineBisectionProblem n 1).ValidSchedule opt' rs opts := hsched.2
      have hsub_cur : cutEdges off ⊆ cutEdges opt := ((maintainsCutInvariants_iff ..).mp hinv).1
      have hsub_b : cutEdges off_b ⊆ cutEdges opt_b := ((maintainsCutInvariants_iff ..).mp hinv_b).1
      have hhit_le : hitCost off r ≤ hitCost opt r := hitCost_le_of_cutEdges_subset hsub_cur r
      set chase := offChaseTransition k opt opt' off
      set off_mid := chase.1
      set step_mc := chase.2
      obtain ⟨hinv_mid, htri_mid, hamort_mid⟩ :=
        offChaseTransition_spec hn2 k (opt' := opt') hinv
      have hinv_mid' := (maintainsCutInvariants_iff ..).mp hinv_mid
      set α : ℝ := (3 : ℝ) / 2 + 1 / (k : ℝ)
      have hα_ge : (1 : ℝ) + 1 / (k : ℝ) ≤ α := by dsimp only [α]; linarith
      by_cases hmid_bal : IsBalanced α off_mid
      · -- No global rebalancing triggered: stay in the same open phase
        have hoff'_eq : offRequestStep k opt opt' off = off_mid := by
          unfold offRequestStep
          dsimp only
          have hmb : IsBalanced ((3 : ℝ) / 2 + 1 / (k : ℝ))
              (offChaseTransition k opt opt' off).1 := hmid_bal
          simp only [hmb, ↓reduceIte]; rfl
        have htri' : recolorCost off_b off_mid ≤ mc_off + step_mc :=
          (recolorCost_triangle off_b off off_mid).trans (Nat.add_le_add htri htri_mid)
        have hamort' : ((mc_off + step_mc : ℕ) : ℤ) + (potential opt' off_mid : ℤ) -
            (potential opt_b off_b : ℤ) ≤ ((mc_opt + recolorCost opt opt' : ℕ) : ℤ) := by
          dsimp only [off_mid, step_mc, chase]
          push_cast; omega
        obtain ⟨hmem_rest, hcost_rest⟩ :=
          ih opts opt_b off_b opt' off_mid (mc_off + step_mc) (mc_opt + recolorCost opt opt')
            hrest hinv_b hbal_b hinv_mid hmid_bal htri' hamort'
        simp only [offFollowSchedule, hoff'_eq, List.mem_cons]
        refine ⟨?_, ?_⟩
        · rintro c (rfl | hc)
          · exact (inRestrictedSpace_iff ..).mpr ⟨hmid_bal, hinv_mid'.2.trans_le (min_le_left _ _)⟩
          · exact hmem_rest c hc
        · rw [scheduleHitCost_cons, scheduleRecolorCost_cons,
            scheduleCost_eq_hit_add_recolor, scheduleHitCost_cons, scheduleRecolorCost_cons]
          rw [scheduleCost_eq_hit_add_recolor] at hcost_rest
          push_cast at hcost_rest ⊢
          have hhit_r : (hitCost off r : ℝ) ≤ (hitCost opt r : ℝ) := by exact_mod_cast hhit_le
          have htri_r : (recolorCost off off_mid : ℝ) ≤ (step_mc : ℝ) := by exact_mod_cast htri_mid
          have h3k : (1 : ℝ) ≤ 3 * (k : ℝ) + 1 := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hhit_nn : (0 : ℝ) ≤ (hitCost opt r : ℝ) := by positivity
          nlinarith
      · -- Global rebalancing triggered at end of phase!
        set off_reb := rebalanceColoring k opt'
        have hoff'_eq : offRequestStep k opt opt' off = off_reb := by
          unfold offRequestStep
          dsimp only
          have hmb : ¬IsBalanced ((3 : ℝ) / 2 + 1 / (k : ℝ))
              (offChaseTransition k opt opt' off).1 := hmid_bal
          simp only [hmb, ↓reduceIte]; rfl
        obtain ⟨_, hsub_reb, hcard_reb, hbal_reb1⟩ := rebalanceColoring_spec hn hk hopt'_bal
        have hinv_reb : MaintainsCutInvariants k opt' off_reb :=
          (maintainsCutInvariants_iff ..).mpr ⟨hsub_reb, hcard_reb⟩
        have hbal_reb : IsBalanced α off_reb := isBalanced_mono hα_ge hbal_reb1
        -- Phase lower bound via lem_opt_lb
        have htri_phase : recolorCost off_b off_mid ≤ mc_off + step_mc :=
          (recolorCost_triangle off_b off off_mid).trans (Nat.add_le_add htri htri_mid)
        have hphase_lb := lem_opt_lb hn hk hsub_b hbal_b hinv_mid'.1 hopt'_bal hmid_bal htri_phase
        -- Phase upper bound via amortized step inequality
        have hphase_ub :
            ((mc_off + step_mc : ℕ) : ℝ) +
                ((potential opt' off_mid : ℝ) - (potential opt_b off_b : ℝ)) ≤
              ((mc_opt + recolorCost opt opt' : ℕ) : ℝ) := by
          have hint : ((mc_off + step_mc : ℕ) : ℤ) + (potential opt' off_mid : ℤ) -
              (potential opt_b off_b : ℤ) ≤ ((mc_opt + recolorCost opt opt' : ℕ) : ℤ) := by
            dsimp only [off_mid, step_mc, chase]
            push_cast; omega
          have hreal : ((mc_off + step_mc : ℕ) : ℝ) + (potential opt' off_mid : ℝ) -
              (potential opt_b off_b : ℝ) ≤ ((mc_opt + recolorCost opt opt' : ℕ) : ℝ) := by
            exact_mod_cast hint
          linarith
        -- Rebalancing cost ≤ n, and new potential ≤ n / 2
        have hreb_cost : recolorCost off off_reb ≤ step_mc + n :=
          (recolorCost_triangle off off_mid off_reb).trans
            (Nat.add_le_add htri_mid (recolorCost_le_n off_mid off_reb))
        have hpot_reb : (potential opt' off_reb : ℝ) ≤ (n : ℝ) / 2 := by
          have h2 := two_mul_potential_le hsub_reb
          have : (2 : ℝ) * (potential opt' off_reb : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
          linarith
        -- Start a fresh phase at (opt', off_reb) with mc_off = 0, mc_opt = 0
        obtain ⟨hmem_rest, hcost_rest⟩ :=
          ih opts opt' off_reb opt' off_reb 0 0 hrest hinv_reb hbal_reb1 hinv_reb hbal_reb
            (by simp) (by simp)
        simp only [offFollowSchedule, hoff'_eq, List.mem_cons]
        refine ⟨?_, ?_⟩
        · rintro c (rfl | hc)
          · exact (inRestrictedSpace_iff ..).mpr ⟨hbal_reb, hcard_reb.trans_le (min_le_left _ _)⟩
          · exact hmem_rest c hc
        · rw [scheduleHitCost_cons, scheduleRecolorCost_cons,
            scheduleCost_eq_hit_add_recolor, scheduleHitCost_cons, scheduleRecolorCost_cons]
          rw [scheduleCost_eq_hit_add_recolor] at hcost_rest
          push_cast at hcost_rest ⊢
          have hhit_r : (hitCost off r : ℝ) ≤ (hitCost opt r : ℝ) := by exact_mod_cast hhit_le
          have hreb_r : (recolorCost off off_reb : ℝ) ≤ (step_mc : ℝ) + (n : ℝ) := by
            exact_mod_cast hreb_cost
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have h3n2 : (3 : ℝ) / 2 * (n : ℝ) ≤ (3 * (k : ℝ)) *
              (((mc_off : ℝ) + (step_mc : ℝ)) +
                ((potential opt' off_mid : ℝ) - (potential opt_b off_b : ℝ))) := by
            have hmul := mul_le_mul_of_nonneg_left hphase_lb (by positivity : (0 : ℝ) ≤ 3 * (k : ℝ))
            have heq : (3 * (k : ℝ)) * ((n : ℝ) / (2 * (k : ℝ))) = (3 : ℝ) / 2 * (n : ℝ) := by
              field_simp
            rw [heq] at hmul
            simpa [Nat.cast_add] using hmul
          have hphase_ub' :
              ((mc_off : ℝ) + (step_mc : ℝ)) +
                  ((potential opt' off_mid : ℝ) - (potential opt_b off_b : ℝ)) ≤
                (mc_opt : ℝ) + (recolorCost opt opt' : ℝ) := by
            simpa [Nat.cast_add] using hphase_ub
          have hhit_nn : (0 : ℝ) ≤ (hitCost opt r : ℝ) := by positivity
          nlinarith

/-- For a fixed `1`-balanced initial coloring `c₀` and request sequence `reqs`, there exists a
minimum-cost valid `1`-balanced schedule. -/
theorem exists_optimal_balanced_schedule {c₀ : Coloring n} (hc₀ : IsBalanced 1 c₀)
    (reqs : List (ZMod n)) :
    ∃ optStar : List (Coloring n),
      (onlineBisectionProblem n 1).ValidSchedule c₀ reqs optStar ∧
      ∀ optStates : List (Coloring n),
        (onlineBisectionProblem n 1).ValidSchedule c₀ reqs optStates →
        (onlineBisectionProblem n 1).scheduleCost c₀ reqs optStar ≤
          (onlineBisectionProblem n 1).scheduleCost c₀ reqs optStates := by
  let S : Set ℕ := { m | ∃ optStates, (onlineBisectionProblem n 1).ValidSchedule c₀ reqs optStates ∧
    (onlineBisectionProblem n 1).scheduleCost c₀ reqs optStates = m }
  have hne : S.Nonempty := by
    refine ⟨(onlineBisectionProblem n 1).scheduleCost c₀ reqs (List.replicate reqs.length c₀),
      List.replicate reqs.length c₀, ?_, rfl⟩
    induction reqs with
    | nil => trivial
    | cons r rs ih => exact ⟨hc₀, ih⟩
  obtain ⟨optStar, hvalid, hcost⟩ := Nat.sInf_mem hne
  refine ⟨optStar, hvalid, fun optStates hv ↦ ?_⟩
  rw [hcost]
  exact Nat.sInf_le ⟨optStates, hv, rfl⟩

/-- The offline algorithm $\mathrm{OFF} \in \mathcal{A}^k_\alpha$ of Theorem `thm:offline`,
choosing a minimum-cost $1$-balanced schedule for `reqs` and chasing it via `offFollowSchedule`. -/
noncomputable def optimalOfflineAlg (k : ℕ) (c₀ : Coloring n) (hc₀ : IsBalanced 1 c₀)
    (reqs : List (ZMod n)) : List (Coloring n) :=
  let optStar := (exists_optimal_balanced_schedule hc₀ reqs).choose
  offFollowSchedule k c₀ (rebalanceColoring k c₀) optStar

/-- **Theorem `thm:offline`** (`main.tex:255-258, 887-912`): for every even $n \ge 2$, integer
$k \ge 1$, $\alpha = 3/2 + 1/k$, and $1$-balanced initial coloring $c_0$, there exists an offline
algorithm $\mathrm{OFF} \in \mathcal{A}^k_\alpha$ (given explicitly by `optimalOfflineAlg`) such
that for every input sequence $\sigma$ and every valid $1$-balanced offline schedule $\mathrm{OPT}$,
$$\mathrm{OFF}(\sigma) \le (3k + 1) \cdot \mathrm{OPT}(\sigma) + \frac{3}{2} n.$$ -/
theorem thm_offline (hn : Even n) (hn2 : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    {c₀ : Coloring n} (hc₀ : IsBalanced 1 c₀) :
    ∃ offAlg : List (ZMod n) → List (Coloring n),
      ∀ (reqs : List (ZMod n)),
        IsValidClassSchedule k ((3 : ℝ) / 2 + 1 / (k : ℝ))
          (rebalanceColoring k c₀) reqs (offAlg reqs) ∧
        ∀ (optStates : List (Coloring n)),
          (onlineBisectionProblem n 1).ValidSchedule c₀ reqs optStates →
          (classScheduleCost c₀ (rebalanceColoring k c₀) reqs (offAlg reqs) : ℝ) ≤
            ((3 * k + 1 : ℕ) : ℝ) *
              ((onlineBisectionProblem n 1).scheduleCost c₀ reqs optStates : ℝ) +
              (3 : ℝ) / 2 * (n : ℝ) := by
  refine ⟨optimalOfflineAlg k c₀ hc₀, fun reqs ↦ ?_⟩
  set off₀ := rebalanceColoring k c₀
  set optStar := (exists_optimal_balanced_schedule hc₀ reqs).choose
  have hstar_spec := (exists_optimal_balanced_schedule hc₀ reqs).choose_spec
  have hstar_valid : (onlineBisectionProblem n 1).ValidSchedule c₀ reqs optStar := hstar_spec.1
  have hstar_opt : ∀ optStates,
      (onlineBisectionProblem n 1).ValidSchedule c₀ reqs optStates →
      (onlineBisectionProblem n 1).scheduleCost c₀ reqs optStar ≤
        (onlineBisectionProblem n 1).scheduleCost c₀ reqs optStates := hstar_spec.2
  obtain ⟨_, hsub₀, hcard₀, hbal₀1⟩ := rebalanceColoring_spec hn hk hc₀
  have hinv₀ : MaintainsCutInvariants k c₀ off₀ :=
    (maintainsCutInvariants_iff ..).mpr ⟨hsub₀, hcard₀⟩
  have hα_ge : (1 : ℝ) + 1 / (k : ℝ) ≤ (3 : ℝ) / 2 + 1 / (k : ℝ) := by linarith
  have hbal₀ : IsBalanced ((3 : ℝ) / 2 + 1 / (k : ℝ)) off₀ := isBalanced_mono hα_ge hbal₀1
  obtain ⟨hmem_all, hbound⟩ :=
    offFollowSchedule_phase_bound hn hn2 hk reqs optStar c₀ off₀ c₀ off₀ 0 0
      hstar_valid hinv₀ hbal₀1 hinv₀ hbal₀ (by simp) (by simp)
  have hlen_opt : optStar.length = reqs.length := hstar_valid.length_eq
  constructor
  · rw [isValidClassSchedule_iff]
    refine ⟨(inRestrictedSpace_iff ..).mpr ⟨hbal₀, hcard₀.trans_le (min_le_left _ _)⟩, ?_, hmem_all⟩
    change (offFollowSchedule k c₀ off₀ optStar).length = reqs.length
    rw [offFollowSchedule_length, hlen_opt]
  · intro optStates hopt_valid
    have hopt_le : ((onlineBisectionProblem n 1).scheduleCost c₀ reqs optStar : ℝ) ≤
        ((onlineBisectionProblem n 1).scheduleCost c₀ reqs optStates : ℝ) := by
      exact_mod_cast hstar_opt optStates hopt_valid
    have hinit_rec : (recolorCost c₀ off₀ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast recolorCost_le_n c₀ off₀
    have hinit_pot : (potential c₀ off₀ : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 := two_mul_potential_le hsub₀
      have : (2 : ℝ) * (potential c₀ off₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hbound' :
        (scheduleHitCost off₀ reqs (offFollowSchedule k c₀ off₀ optStar) : ℝ) +
            (scheduleRecolorCost off₀ reqs (offFollowSchedule k c₀ off₀ optStar) : ℝ) -
            (potential c₀ off₀ : ℝ) ≤
          ((3 * k + 1 : ℕ) : ℝ) *
            ((onlineBisectionProblem n 1).scheduleCost c₀ reqs optStar : ℝ) := by
      simpa using hbound
    rw [classScheduleCost_eq]
    change ((recolorCost c₀ off₀ +
        scheduleHitCost off₀ reqs (offFollowSchedule k c₀ off₀ optStar) +
        scheduleRecolorCost off₀ reqs (offFollowSchedule k c₀ off₀ optStar) : ℕ) : ℝ) ≤ _
    push_cast at hbound' ⊢
    have h3k_nn : (0 : ℝ) ≤ 3 * (k : ℝ) + 1 := by positivity
    nlinarith

end OfflineAnalysis

end Papers.arxiv_2602_10337

end
