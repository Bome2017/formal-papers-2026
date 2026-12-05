module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Deng, Samuel McCauley, Aidin
   Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg,
   "Incremental Strongly Connected Components with Predictions", arXiv:2604.26062,
   https://arxiv.org/abs/2604.26062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26062.Defs
public import Papers.arxiv_2604_26062.SubproblemTree

import Mathlib.Data.Finset.Card

/-!
# Prediction Error Invariants, Combining-Time Perturbation, and Rebuild Bounds

This module formalizes Lemmas 4.1, 4.3, and 4.4 from Section 4 of
*Incremental Strongly Connected Components with Predictions* (`arXiv:2604.26062`), together
with the per-subproblem and per-level counting bounds used in the proof of Theorem 1.1:

- `updating_predictions` and `updating_predictions_between` (Lemma 4.3,
  `lem:updating_predictions`): updating $\hat{\sigma}_{t-1} \to \hat{\sigma}_t$ preserves
  the maximum error bound $\eta$, and $|i_{t_1}(e) - i_{t_2}(e)| \le 2\eta$.
- `combining_time_changing` (Lemma 4.4, `lem:combining_time_changing`): for any vertex pair
  $(u, v)$ and time $t$, $C_{u,v}(\hat{\sigma}_t) \in [C_{u,v}(\hat{\sigma}_0) - 2\eta,
  C_{u,v}(\hat{\sigma}_0) + 2\eta]$.
- `buildStartDepth`, `isBuiltAtStep`, `isRebuiltAtStep`, and `rebuild_edges` (Lemma 4.1,
  `lem:rebuild_edges`): any rebuilt subproblem $[\ell, r]$ with midpoint $x$ is triggered by
  an edge whose current predicted arrival time $\hat{t} = i_{t-1}(e_t)$ lies in
  $[x, x + \eta] \cup [r, r + \eta]$ (and whose true arrival time $t$ lies in
  $(x - \eta, x] \cup (r - \eta, r]$).
- Exact rebuild-count bounds (`card_rebuilds_le`, `card_rebuilds_le_of_r_eq`,
  `card_builds_le`, `card_builds_le_of_r_eq`) and the two per-level counting lemmas
  (`card_subproblems_near_combiningTime`, `card_steps_near_combiningTime`) for Theorem 1.1.
-/

public section

namespace Papers.arxiv_2604_26062

/-! ### Lemma 4.3 (`lem:updating_predictions`): online prediction error preservation -/

/-- **Lemma 4.3** (`lem:updating_predictions`, part 1): if the initial prediction
$\hat{\sigma}_0$ has maximum error at most $\eta$, then every updated prediction
$\hat{\sigma}_t$ also has maximum error at most $\eta$. -/
theorem updating_predictions {m η : ℕ} {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) :
    ∀ t : ℕ, HasMaxError (updatedPred π₀ t) η
  | 0 => by rw [updatedPred_zero]; exact hη
  | t + 1 => by
    have ih := updating_predictions hη t
    by_cases htm : t < m
    · rw [updatedPred_succ_of_lt π₀ htm]
      set π := updatedPred π₀ t
      have hge : (⟨t, htm⟩ : Fin m) ≤ π ⟨t, htm⟩ := le_updatedPred_self π₀ htm
      have ht_err : (π ⟨t, htm⟩).val - t ≤ η := by
        have h := ih.edgeError_le ⟨t, htm⟩
        rw [edgeError_eq_dist_val, Nat.dist] at h
        simp only at h
        omega
      apply HasMaxError.of_forall
      intro e
      rw [edgeError_eq_dist_val, updateStep_apply_of_le π hge]
      by_cases he : π e = π ⟨t, htm⟩
      · have he' : e = ⟨t, htm⟩ := π.injective he
        subst he'
        rw [shiftToFront_self]
        simp [Nat.dist]
      · by_cases hmid : (⟨t, htm⟩ : Fin m) ≤ π e ∧ π e < π ⟨t, htm⟩
        · rw [shiftToFront_of_mem ⟨t, htm⟩ (π ⟨t, htm⟩) hge hmid.1 hmid.2]
          have hpe_ge : t ≤ (π e).val := hmid.1
          have hpe_lt : (π e).val < (π ⟨t, htm⟩).val := hmid.2
          have he_gt : t < e.val := by
            by_contra hle
            push Not at hle
            rcases Nat.lt_or_eq_of_le hle with hlt | heq
            · have hfix : π e = e := updatedPred_agrees_prefix π₀ t e hlt
              rw [hfix] at hpe_ge
              omega
            · exact he (congrArg π (Fin.ext heq))
          have hih := ih.edgeError_le e
          rw [edgeError_eq_dist_val, Nat.dist] at hih
          rw [Nat.dist]
          omega
        · rcases lt_or_gt_of_ne he with hlt | hgt
          · have hlt' : π e < ⟨t, htm⟩ := by
              by_contra hnot
              push Not at hnot
              exact hmid ⟨hnot, hlt⟩
            rw [shiftToFront_of_lt ⟨t, htm⟩ (π ⟨t, htm⟩) hge hlt']
            simpa [edgeError_eq_dist_val] using ih.edgeError_le e
          · rw [shiftToFront_of_gt ⟨t, htm⟩ (π ⟨t, htm⟩) hge hgt]
            simpa [edgeError_eq_dist_val] using ih.edgeError_le e
    · rw [updatedPred_succ_of_ge π₀ htm]
      exact ih

/-- **Lemma 4.3** (`lem:updating_predictions`, part 2): for any two time steps $t_1, t_2$
and any edge $e$, the predicted positions of $e$ in $\hat{\sigma}_{t_1}$ and
$\hat{\sigma}_{t_2}$ differ by at most $2\eta$. -/
theorem updating_predictions_between {m η : ℕ} {π₀ : Equiv.Perm (Fin m)}
    (hη : HasMaxError π₀ η) (t₁ t₂ : ℕ) (e : Fin m) :
    Nat.dist (predPos (updatedPred π₀ t₁) e) (predPos (updatedPred π₀ t₂) e) ≤ 2 * η := by
  have h1 := (updating_predictions hη t₁).edgeError_le e
  have h2 := (updating_predictions hη t₂).edgeError_le e
  rw [edgeError_eq_dist, Nat.dist] at h1 h2
  rw [Nat.dist]
  omega

/-- Consequence of Lemma 4.3: at step `t`, the predicted arrival time $\hat{t}$ of edge `t`
in $\hat{\sigma}_{t-1}$ satisfies $\hat{t} \le i(e_t) + \eta$. -/
theorem predictedArrival_le_truePos_add {m η : ℕ} {π₀ : Equiv.Perm (Fin m)}
    (hη : HasMaxError π₀ η) (t : Fin m) :
    predictedArrival π₀ t ≤ truePos t + η := by
  have h := (updating_predictions hη t.val).edgeError_le t
  rw [edgeError_eq_dist, Nat.dist] at h
  rw [predictedArrival_eq]
  omega

/-! ### Lemma 4.4 (`lem:combining_time_changing`): combining time perturbation -/

private theorem combiningTime_le_add_of_dist_le {V : Type*} {m d : ℕ}
    (σ : Fin m → V × V) {π₁ π₂ : Equiv.Perm (Fin m)}
    (hdist : ∀ e : Fin m, Nat.dist (predPos π₁ e) (predPos π₂ e) ≤ d)
    {u v : V} {c₁ c₂ : ℕ}
    (hc₁ : combiningTime σ π₁ u v = some c₁) (hc₂ : combiningTime σ π₂ u v = some c₂) :
    c₂ ≤ c₁ + d := by
  have hsub : prefixDigraph σ π₁ c₁ ≤ prefixDigraph σ π₂ (c₁ + d) := by
    apply prefixDigraph_le_of_predPos_le
    intro e he
    have hd := hdist e
    rw [Nat.dist] at hd
    omega
  have hscc1 : SameSCC (prefixDigraph σ π₁ c₁) u v :=
    ((combiningTime_eq_some_iff σ π₁ u v c₁).1 hc₁).1
  have hscc2 : SameSCC (prefixDigraph σ π₂ (c₁ + d)) u v := sameSCC_mono hsub hscc1
  obtain ⟨c', hc', hle⟩ := (sameSCC_prefixDigraph_iff σ π₂ (c₁ + d) u v).1 hscc2
  rw [hc₂] at hc'
  have : c' = c₂ := Option.some.inj hc'.symm
  omega

/-- **Lemma 4.4** (`lem:combining_time_changing`, `ℕ` form): for any pair of vertices
$u, v$ and any time $t$, if $C_{u,v}(\hat{\sigma}_0) = c_0$ and
$C_{u,v}(\hat{\sigma}_t) = c_t$, then $c_0 \le c_t + 2\eta$ and $c_t \le c_0 + 2\eta$. -/
theorem combining_time_changing_nat {V : Type*} {m η : ℕ} (σ : Fin m → V × V)
    {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) (u v : V) (t : ℕ) {c₀ cₜ : ℕ}
    (hc₀ : combiningTime σ π₀ u v = some c₀)
    (hcₜ : combiningTime σ (updatedPred π₀ t) u v = some cₜ) :
    c₀ ≤ cₜ + 2 * η ∧ cₜ ≤ c₀ + 2 * η := by
  constructor
  · exact combiningTime_le_add_of_dist_le σ
      (fun e ↦ by
        simpa [updatedPred_zero] using updating_predictions_between hη t 0 e)
      hcₜ hc₀
  · exact combiningTime_le_add_of_dist_le σ
      (fun e ↦ by
        simpa [updatedPred_zero] using updating_predictions_between hη 0 t e)
      hc₀ hcₜ

/-- **Lemma 4.4** (`lem:combining_time_changing`, `ℤ` interval form): for any pair of
vertices $u, v$ and any $\hat{\sigma}_t$, $C_{u,v}(\hat{\sigma}_t) \in
[C_{u,v}(\hat{\sigma}_0) - 2\eta, C_{u,v}(\hat{\sigma}_0) + 2\eta]$. -/
theorem combining_time_changing {V : Type*} {m η : ℕ} (σ : Fin m → V × V)
    {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η) (u v : V) (t : ℕ) {c₀ cₜ : ℕ}
    (hc₀ : combiningTime σ π₀ u v = some c₀)
    (hcₜ : combiningTime σ (updatedPred π₀ t) u v = some cₜ) :
    (c₀ : ℤ) - 2 * η ≤ cₜ ∧ (cₜ : ℤ) ≤ c₀ + 2 * η := by
  have ⟨h1, h2⟩ := combining_time_changing_nat σ hη u v t hc₀ hcₜ
  omega

/-! ### Rebuild schedule and Lemma 4.1 (`lem:rebuild_edges`) -/

/-- Starting depth along `pathTo m (t.val + 1)` from which the Learned IncSCC algorithm
builds subproblems at 0-indexed step `t : Fin m` (1-indexed time $s = t + 1$):
- At `s = 1`: if $\hat{t} = 1$, no subproblems need to be built (`(pathTo m 1).length`);
  if $\hat{t} > 1$, rebuild from $\mathrm{LCA}(1, \hat{t})$ down to leaf `(0, 1]`.
- At `s ≥ 2`: let $P = \mathrm{LCA}(s - 1, s)$ (which has midpoint $s - 1$).
  - If $\hat{t} \le P.r$, $P$ and its ancestors remain valid under $\hat{\sigma}_s$, so
    we build only from $P$'s right child (depth `lcaDepth m (s - 1) s + 1`, first-time build).
  - If $P.r < \hat{t}$, we rebuild from $\mathrm{LCA}(s, \hat{t})$ down to leaf `(s - 1, s]`. -/
def buildStartDepth {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) : ℕ :=
  let s := truePos t
  let tHat := predictedArrival π₀ t
  if t.val = 0 then
    if tHat = 1 then (pathTo m 1).length
    else lcaDepth m 1 tHat
  else
    let P := lca m (s - 1) s
    if tHat ≤ P.r then lcaDepth m (s - 1) s + 1
    else lcaDepth m s tHat

/-- Equation for `buildStartDepth` at `t.val = 0` when predicted arrival is `1`. -/
theorem buildStartDepth_zero_exact {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : Fin m}
    (ht0 : t.val = 0) (h1 : predictedArrival π₀ t = 1) :
    buildStartDepth π₀ t = (pathTo m 1).length := by
  simp [buildStartDepth, ht0, h1]

/-- Equation for `buildStartDepth` at `t.val = 0` when predicted arrival is `≠ 1`. -/
theorem buildStartDepth_zero_ne {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : Fin m}
    (ht0 : t.val = 0) (h1 : predictedArrival π₀ t ≠ 1) :
    buildStartDepth π₀ t = lcaDepth m 1 (predictedArrival π₀ t) := by
  simp [buildStartDepth, ht0, h1]

/-- Equation for `buildStartDepth` at `t.val ≠ 0` when `predictedArrival π₀ t ≤ P.r`. -/
theorem buildStartDepth_pos_le {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : Fin m}
    (ht0 : t.val ≠ 0) (hle : predictedArrival π₀ t ≤ (lca m t.val (truePos t)).r) :
    buildStartDepth π₀ t = lcaDepth m t.val (truePos t) + 1 := by
  have hs : truePos t - 1 = t.val := by rw [truePos_eq_val_add_one]; omega
  simp [buildStartDepth, ht0, hs, hle]

/-- Equation for `buildStartDepth` at `t.val ≠ 0` when `(lca m t.val (truePos t)).r < tHat`. -/
theorem buildStartDepth_pos_gt {m : ℕ} (π₀ : Equiv.Perm (Fin m)) {t : Fin m}
    (ht0 : t.val ≠ 0) (hgt : ¬ predictedArrival π₀ t ≤ (lca m t.val (truePos t)).r) :
    buildStartDepth π₀ t = lcaDepth m (truePos t) (predictedArrival π₀ t) := by
  have hs : truePos t - 1 = t.val := by rw [truePos_eq_val_add_one]; omega
  simp [buildStartDepth, ht0, hs, hgt]

/-- Predicate asserting that the depth-`d` subproblem on `pathTo m (truePos t)` is built
at step `t : Fin m`. -/
def isBuiltAtStep {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) (d : ℕ) : Prop :=
  buildStartDepth π₀ t ≤ d ∧ d < (pathTo m (truePos t)).length

/-- Predicate asserting that the depth-`d` subproblem on `pathTo m (truePos t)` is
**rebuilt** due to a prediction error ($\hat{t} > t$) at step `t : Fin m`, i.e., lies on
the path from $\mathrm{LCA}(t, \hat{t})$ to $t$. -/
def isRebuiltAtStep {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) (d : ℕ) : Prop :=
  truePos t < predictedArrival π₀ t ∧
    lcaDepth m (truePos t) (predictedArrival π₀ t) ≤ d ∧
    d < (pathTo m (truePos t)).length

/-- Depth bound extracted from `isBuiltAtStep`. -/
theorem isBuiltAtStep.lt_length {m : ℕ} {π₀ : Equiv.Perm (Fin m)} {t : Fin m} {d : ℕ}
    (hb : isBuiltAtStep π₀ t d) : d < (pathTo m (truePos t)).length :=
  hb.2

/-- Lower depth bound extracted from `isBuiltAtStep`. -/
theorem isBuiltAtStep.ge_start {m : ℕ} {π₀ : Equiv.Perm (Fin m)} {t : Fin m} {d : ℕ}
    (hb : isBuiltAtStep π₀ t d) : buildStartDepth π₀ t ≤ d :=
  hb.1

/-- Depth bound extracted from `isRebuiltAtStep`. -/
theorem isRebuiltAtStep.lt_length {m : ℕ} {π₀ : Equiv.Perm (Fin m)} {t : Fin m} {d : ℕ}
    (hr : isRebuiltAtStep π₀ t d) : d < (pathTo m (truePos t)).length :=
  hr.2.2

/-- Characterization of `isBuiltAtStep`. -/
theorem isBuiltAtStep_iff {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) (d : ℕ) :
    isBuiltAtStep π₀ t d ↔ buildStartDepth π₀ t ≤ d ∧ d < (pathTo m (truePos t)).length :=
  Iff.rfl

/-- Characterization of `isRebuiltAtStep`. -/
theorem isRebuiltAtStep_iff {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) (d : ℕ) :
    isRebuiltAtStep π₀ t d ↔
      truePos t < predictedArrival π₀ t ∧
        lcaDepth m (truePos t) (predictedArrival π₀ t) ≤ d ∧
        d < (pathTo m (truePos t)).length :=
  Iff.rfl

/-- When `2 ≤ s ≤ m`, `tHat ≤ m`, and `(lca m (s - 1) s).r < tHat`, the LCA of `s` and
`tHat` sits strictly above `lca m (s - 1) s` (`lcaDepth m s tHat < lcaDepth m (s - 1) s`). -/
theorem lcaDepth_lt_of_gt_r {m s tHat : ℕ} (hs2 : 2 ≤ s) (hsm : s ≤ m)
    (htm : tHat ≤ m) (hgt : (lca m (s - 1) s).r < tHat) :
    lcaDepth m s tHat < lcaDepth m (s - 1) s := by
  obtain ⟨_, _, _, heqP, _, _, _⟩ :=
    lca_spec (m := m) (t₁ := s - 1) (t₂ := s) (by omega) (by omega) (by omega) hsm
  have hPpos : 1 ≤ tHat := by
    have hm : 0 < m := by omega
    have hmem : (lca m (s - 1) s).inInterval s := by
      obtain ⟨_, _, _, heqP', hpre, _, _⟩ :=
        lca_spec (m := m) (t₁ := s - 1) (t₂ := s) (by omega) (by omega) (by omega) hsm
      obtain ⟨_, _, heq, _, hin⟩ := hpre (lcaDepth m (s - 1) s) le_rfl
      rwa [heq, heqP'] at hin
    have := (Subproblem.inInterval_imp_closed hmem).2
    omega
  obtain ⟨_, _, _, _, hpre, _, _⟩ :=
    lca_spec (m := m) (t₁ := s) (t₂ := tHat) (by omega) hsm hPpos htm
  by_contra hge
  push Not at hge
  obtain ⟨_, _, _, _, hin⟩ := hpre (lcaDepth m (s - 1) s) hge
  rw [heqP] at hin
  have hcl := Subproblem.inInterval_imp_closed hin
  omega

/-- Every subproblem built at step `t : Fin m` is either a prediction-error rebuild
(`isRebuiltAtStep`) or a first-time build (having `I.l = t.val > 0`). -/
theorem isBuiltAtStep_cases {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) {d : ℕ}
    (hb : isBuiltAtStep π₀ t d) :
    isRebuiltAtStep π₀ t d ∨
      (0 < t.val ∧ ((pathTo m (truePos t))[d]'hb.lt_length).l = t.val) := by
  rcases hb with ⟨hd_ge, hd_lt⟩
  unfold buildStartDepth at hd_ge
  dsimp only at hd_ge
  have hs_le : truePos t ≤ m := truePos_le t
  have ht_ge : truePos t ≤ predictedArrival π₀ t := truePos_le_predictedArrival π₀ t
  by_cases ht0 : t.val = 0
  · simp only [ht0, ↓reduceIte] at hd_ge
    have hs1 : truePos t = 1 := by rw [truePos_eq_val_add_one, ht0]
    by_cases h1 : predictedArrival π₀ t = 1
    · simp only [h1, ↓reduceIte] at hd_ge
      rw [hs1] at hd_lt
      omega
    · simp only [h1, ↓reduceIte] at hd_ge
      left
      refine ⟨by omega, ?_, hd_lt⟩
      simpa [hs1] using hd_ge
  · simp only [ht0, ↓reduceIte] at hd_ge
    split_ifs at hd_ge with hr
    · right
      refine ⟨by omega, ?_⟩
      have hl := pathTo_l_eq_pred_of_gt_lcaDepth (m := m) (t := truePos t)
        (by rw [truePos_eq_val_add_one]; omega) hs_le (by omega) hd_lt
      rw [hl, truePos_eq_val_add_one]
      omega
    · left
      have hlt : truePos t < predictedArrival π₀ t := by
        have hmem : (lca m (truePos t - 1) (truePos t)).inInterval (truePos t) := by
          obtain ⟨_, _, _, heq, hpre, _, _⟩ :=
            lca_spec (m := m) (t₁ := truePos t - 1) (t₂ := truePos t)
              (by rw [truePos_eq_val_add_one]; omega) (by omega) (truePos_pos t) hs_le
          obtain ⟨_, _, heq', _, hin⟩ := hpre (lcaDepth m (truePos t - 1) (truePos t)) le_rfl
          rwa [heq', heq] at hin
        have := (Subproblem.inInterval_imp_closed hmem).2
        omega
      exact ⟨hlt, hd_ge, hd_lt⟩

/-- **Lemma 4.1** (`lem:rebuild_edges`): if a subproblem $[\ell, r]$ with midpoint $x$ is
rebuilt at time $t$ (under the active prediction $\hat{\sigma}_{t-1}$ with maximum error
$\eta$), then the predicted arrival time $\hat{t} = i_{t-1}(e_t)$ of $e_t$ lies in
$[x, x + \eta]$ or in $[r, r + \eta]$ (and moreover $t \in (x - \eta, x]$ or
$t \in (r - \eta, r]$). -/
theorem rebuild_edges {m η : ℕ} {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η)
    (t : Fin m) {d : ℕ} (hr : isRebuiltAtStep π₀ t d) :
    let I := (pathTo m (truePos t))[d]'hr.lt_length
    let s := truePos t
    let tHat := predictedArrival π₀ t
    (I.mid ≤ tHat ∧ tHat ≤ I.mid + η ∧ s ≤ I.mid ∧ I.mid < tHat ∧ I.mid ≤ s + η) ∨
      (I.r ≤ tHat ∧ tHat ≤ I.r + η ∧ s ≤ I.r ∧ I.r < tHat ∧ I.r ≤ s + η) := by
  dsimp only
  rcases hr with ⟨hst, hd_ge, hd_lt⟩
  have hs1 : 1 ≤ truePos t := truePos_pos t
  have hsm : truePos t ≤ m := truePos_le t
  have htm : predictedArrival π₀ t ≤ m := predictedArrival_le π₀ t
  have herr : predictedArrival π₀ t ≤ truePos t + η := predictedArrival_le_truePos_add hη t
  obtain ⟨_, _, heqA, _, _, hsplit, _⟩ :=
    lca_spec (m := m) (t₁ := truePos t) (t₂ := predictedArrival π₀ t) hs1 hsm (by omega) htm
  obtain ⟨_, hs_le_mid, hmid_lt_tHat⟩ := hsplit hst
  rcases Nat.eq_or_lt_of_le hd_ge with heq | hgt
  · left
    have hI : (pathTo m (truePos t))[d]'hd_lt = lca m (truePos t) (predictedArrival π₀ t) := by
      subst heq
      exact heqA
    rw [hI]
    exact ⟨le_of_lt hmid_lt_tHat, by omega, hs_le_mid, hmid_lt_tHat, by omega⟩
  · right
    have hr_le : ((pathTo m (truePos t))[d]'hd_lt).r ≤
        (lca m (truePos t) (predictedArrival π₀ t)).mid :=
      pathTo_r_le_lca_mid hs1 hsm htm hst hgt hd_lt
    have hin : ((pathTo m (truePos t))[d]'hd_lt).inInterval (truePos t) :=
      pathTo_mem_inInterval hsm (List.getElem_mem hd_lt)
    have hs_le_r : truePos t ≤ ((pathTo m (truePos t))[d]'hd_lt).r :=
      (Subproblem.inInterval_imp_closed hin).2
    exact ⟨by omega, by omega, hs_le_r, by omega, by omega⟩

private theorem card_filter_window_le {m η : ℕ} (b : ℕ) (S : Finset (Fin m))
    (hS : ∀ t ∈ S, truePos t ≤ b ∧ b < truePos t + η) : S.card ≤ η := by
  have hinj : Set.InjOn (fun t : Fin m ↦ b - truePos t) (S : Set (Fin m)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hS t₁ ht₁
    have h2 := hS t₂ ht₂
    apply Fin.ext
    dsimp only at heq
    rw [truePos_eq_val_add_one] at h1 h2 heq
    rw [truePos_eq_val_add_one] at heq
    omega
  have hmap : S.image (fun t : Fin m ↦ b - truePos t) ⊆ Finset.range η := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have h := hS t ht
    rw [Finset.mem_range]
    omega
  calc
    S.card = (S.image (fun t : Fin m ↦ b - truePos t)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range η).card := Finset.card_le_card hmap
    _ = η := Finset.card_range η

/-- Number of prediction-error rebuilds of any fixed subproblem `I` across all steps
`t : Fin m` is at most `2 * η`. -/
theorem card_rebuilds_le {m η : ℕ} {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η)
    (I : Subproblem) (T : Finset (Fin m))
    (hT : ∀ t ∈ T, ∃ d, ∃ (hr : isRebuiltAtStep π₀ t d),
      (pathTo m (truePos t))[d]'hr.lt_length = I) :
    T.card ≤ 2 * η := by
  classical
  set T₁ := T.filter fun t : Fin m ↦ truePos t ≤ I.mid ∧ I.mid < truePos t + η
  set T₂ := T.filter fun t : Fin m ↦ truePos t ≤ I.r ∧ I.r < truePos t + η
  have hsub : T ⊆ T₁ ∪ T₂ := by
    intro t ht
    rw [Finset.mem_union]
    obtain ⟨d, hr, hI⟩ := hT t ht
    have hreb := rebuild_edges hη t hr
    rw [hI] at hreb
    have herr := predictedArrival_le_truePos_add hη t
    rcases hreb with ⟨_, _, h1, h2, _⟩ | ⟨_, _, h1, h2, _⟩
    · left; exact Finset.mem_filter.2 ⟨ht, h1, by omega⟩
    · right; exact Finset.mem_filter.2 ⟨ht, h1, by omega⟩
  have h1 : T₁.card ≤ η := card_filter_window_le I.mid T₁ (fun t ht ↦ (Finset.mem_filter.1 ht).2)
  have h2 : T₂.card ≤ η := card_filter_window_le I.r T₂ (fun t ht ↦ (Finset.mem_filter.1 ht).2)
  calc
    T.card ≤ (T₁ ∪ T₂).card := Finset.card_le_card hsub
    _ ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
    _ ≤ η + η := Nat.add_le_add h1 h2
    _ = 2 * η := by omega

/-- For any subproblem `I` with `I.r = m` (rightmost branch), Case 2 (`I.r < tHat`) cannot
occur because `tHat ≤ m`, so `I` is rebuilt at most `η` times. -/
theorem card_rebuilds_le_of_r_eq {m η : ℕ} {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η)
    {I : Subproblem} (hrm : I.r = m) (T : Finset (Fin m))
    (hT : ∀ t ∈ T, ∃ d, ∃ (hr : isRebuiltAtStep π₀ t d),
      (pathTo m (truePos t))[d]'hr.lt_length = I) :
    T.card ≤ η := by
  apply card_filter_window_le I.mid T
  intro t ht
  obtain ⟨d, hr, hI⟩ := hT t ht
  have hreb := rebuild_edges hη t hr
  rw [hI] at hreb
  have htm := predictedArrival_le π₀ t
  have herr := predictedArrival_le_truePos_add hη t
  rcases hreb with ⟨_, _, h1, h2, _⟩ | ⟨_, _, _, h2, _⟩
  · exact ⟨h1, by omega⟩
  · omega

/-- Total number of steps `t : Fin m` at which a fixed subproblem `I` is built (including
any first-time build for `I.l > 0`) is at most `2 * η + 1`. -/
theorem card_builds_le {m η : ℕ} {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η)
    (I : Subproblem) (T : Finset (Fin m))
    (hT : ∀ t ∈ T, ∃ d, ∃ (hb : isBuiltAtStep π₀ t d),
      (pathTo m (truePos t))[d]'hb.lt_length = I) :
    T.card ≤ 2 * η + 1 := by
  classical
  set R := T.filter fun t : Fin m ↦
    ∃ d, ∃ (hr : isRebuiltAtStep π₀ t d), (pathTo m (truePos t))[d]'hr.lt_length = I
  set F := T.filter fun t : Fin m ↦ t.val = I.l
  have hsub : T ⊆ R ∪ F := by
    intro t ht
    rw [Finset.mem_union]
    obtain ⟨d, hb, hI⟩ := hT t ht
    rcases isBuiltAtStep_cases π₀ t hb with hr | ⟨_, hl⟩
    · left; exact Finset.mem_filter.2 ⟨ht, d, hr, hI⟩
    · right
      rw [hI] at hl
      exact Finset.mem_filter.2 ⟨ht, hl.symm⟩
  have hF : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    rw [Finset.mem_filter] at ht₁ ht₂
    exact Fin.ext (ht₁.2.trans ht₂.2.symm)
  calc
    T.card ≤ (R ∪ F).card := Finset.card_le_card hsub
    _ ≤ R.card + F.card := Finset.card_union_le R F
    _ ≤ 2 * η + 1 := Nat.add_le_add
        (card_rebuilds_le hη I R (fun t ht ↦ (Finset.mem_filter.1 ht).2)) hF

/-- For a subproblem `I` with `I.r = m`, total builds across steps `t : Fin m` is at most
`η + 1`. -/
theorem card_builds_le_of_r_eq {m η : ℕ} {π₀ : Equiv.Perm (Fin m)} (hη : HasMaxError π₀ η)
    {I : Subproblem} (hrm : I.r = m) (T : Finset (Fin m))
    (hT : ∀ t ∈ T, ∃ d, ∃ (hb : isBuiltAtStep π₀ t d),
      (pathTo m (truePos t))[d]'hb.lt_length = I) :
    T.card ≤ η + 1 := by
  classical
  set R := T.filter fun t : Fin m ↦
    ∃ d, ∃ (hr : isRebuiltAtStep π₀ t d), (pathTo m (truePos t))[d]'hr.lt_length = I
  set F := T.filter fun t : Fin m ↦ t.val = I.l
  have hsub : T ⊆ R ∪ F := by
    intro t ht
    rw [Finset.mem_union]
    obtain ⟨d, hb, hI⟩ := hT t ht
    rcases isBuiltAtStep_cases π₀ t hb with hr | ⟨_, hl⟩
    · left; exact Finset.mem_filter.2 ⟨ht, d, hr, hI⟩
    · right
      rw [hI] at hl
      exact Finset.mem_filter.2 ⟨ht, hl.symm⟩
  have hF : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t₁ ht₁ t₂ ht₂
    rw [Finset.mem_filter] at ht₁ ht₂
    exact Fin.ext (ht₁.2.trans ht₂.2.symm)
  calc
    T.card ≤ (R ∪ F).card := Finset.card_le_card hsub
    _ ≤ R.card + F.card := Finset.card_union_le R F
    _ ≤ η + 1 := Nat.add_le_add
        (card_rebuilds_le_of_r_eq hη hrm R (fun t ht ↦ (Finset.mem_filter.1 ht).2)) hF

/-! ### Per-level counting lemmas for Theorem 1.1 -/

private theorem chain_gap_ge {w : ℕ} :
    ∀ (L : List Subproblem),
      (∀ I ∈ L, I.l + w ≤ I.r) →
      L.Pairwise (fun I J ↦ I.r ≤ J.l) →
      ∀ (h2 : 2 ≤ L.length),
        (L.length - 2) * w + (L[0]'(by omega)).r ≤ (L[L.length - 1]'(by omega)).l
  | [], _, _, h2 => by simp at h2
  | [_], _, _, h2 => by simp at h2
  | [I, J], _, hp, _ => by
    simp only [List.length_cons, List.length_nil, Nat.sub_self, zero_mul, zero_add,
      List.getElem_cons_zero, List.getElem_cons_succ]
    exact (List.pairwise_cons.1 hp).1 J List.mem_cons_self
  | I :: J :: K :: rest, hw, hp, _ => by
    have hIJ : I.r ≤ J.l := (List.pairwise_cons.1 hp).1 J List.mem_cons_self
    have hwJ : J.l + w ≤ J.r := hw J (List.mem_cons_of_mem I List.mem_cons_self)
    have hrec := chain_gap_ge (J :: K :: rest)
      (fun X hX ↦ hw X (List.mem_cons_of_mem I hX))
      (List.pairwise_cons.1 hp).2 (by simp)
    have hlast : (I :: J :: K :: rest)[(I :: J :: K :: rest).length - 1]'(by simp) =
        (J :: K :: rest)[(J :: K :: rest).length - 1]'(by simp) := by
      simp only [List.length_cons]
      rfl
    rw [hlast]
    have hhead1 : (I :: J :: K :: rest)[0]'(by simp) = I := rfl
    have hhead2 : (J :: K :: rest)[0]'(by simp) = J := rfl
    rw [hhead1]
    rw [hhead2] at hrec
    have hlen1 : (I :: J :: K :: rest).length - 2 = rest.length + 1 := by simp
    have hlen2 : (J :: K :: rest).length - 2 = rest.length := by simp
    rw [hlen1]
    rw [hlen2] at hrec
    have hmul : (rest.length + 1) * w = rest.length * w + w := Nat.succ_mul rest.length w
    omega

/-- **Depth-$d$ wide-level counting lemma** (Proof of Theorem 1.1, case $r - \ell \ge \eta$):
at any depth `d` where `η ≤ m / 2 ^ d`, at most **5** subproblems `I` in `InTree m d` can
satisfy `∃ c, I.inInterval c ∧ c₀ ≤ c + 2 * η ∧ c ≤ c₀ + 2 * η`. -/
theorem card_subproblems_near_combiningTime {m d η c₀ : ℕ}
    (hwide : η ≤ m / 2 ^ d) (S : Finset Subproblem)
    (hS : ∀ I ∈ S, InTree m d I ∧ ∃ c, I.inInterval c ∧ c₀ ≤ c + 2 * η ∧ c ≤ c₀ + 2 * η) :
    S.card ≤ 5 := by
  by_cases h2 : S.card < 2
  · omega
  push Not at h2
  let leSub : Subproblem → Subproblem → Bool := fun I J ↦ decide (I.l ≤ J.l)
  let L := S.toList.mergeSort leSub
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList leSub
  have hlen : L.length = S.card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hnodup : L.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList S)
  have hmem_L : ∀ I, I ∈ L ↔ I ∈ S := fun I ↦ by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted : L.Pairwise (fun I J ↦ leSub I J = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [leSub, decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b ↦ by
        simp only [leSub, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a.l b.l)
      S.toList
  have hdisj_pw : L.Pairwise (fun I J ↦ I.r ≤ J.l) := by
    have hall : ∀ I ∈ L, InTree m d I := fun I hI ↦ (hS I ((hmem_L I).1 hI)).1
    have haux : ∀ M : List Subproblem,
        M.Pairwise (fun I J ↦ leSub I J = true) → M.Nodup → (∀ I ∈ M, InTree m d I) →
        M.Pairwise (fun I J ↦ I.r ≤ J.l) := by
      intro M
      induction M with
      | nil => intro _ _ _; exact List.Pairwise.nil
      | cons I rest ih =>
        intro hs hnd ha
        rw [List.pairwise_cons] at hs ⊢
        rw [List.nodup_cons] at hnd
        refine ⟨?_, ih hs.2 hnd.2 (fun X hX ↦ ha X (List.mem_cons_of_mem I hX))⟩
        intro J hJ
        have hI := ha I List.mem_cons_self
        have hJ' := ha J (List.mem_cons_of_mem I hJ)
        have hne : I ≠ J := fun heq ↦ hnd.1 (heq ▸ hJ)
        have hle : I.l ≤ J.l := by
          have := hs.1 J hJ
          simpa [leSub] using this
        rcases InTree.eq_or_disjoint hI hJ' with heq | h12 | h21
        · exact absurd heq hne
        · exact h12
        · exfalso
          have := hJ'.bounds.1
          omega
    exact haux L hsorted hnodup hall
  have hwidths : ∀ I ∈ L, I.l + η ≤ I.r := by
    intro I hI
    have htr := (hS I ((hmem_L I).1 hI)).1
    have hw := le_trans hwide htr.width_bounds.1
    have hb := htr.bounds.1
    rw [Subproblem.width_eq] at hw
    omega
  have hgap := chain_gap_ge L hwidths hdisj_pw (by omega)
  set I₀ := L[0]'(by omega)
  set Ik := L[L.length - 1]'(by omega)
  have hI₀_mem : I₀ ∈ S := (hmem_L I₀).1 (List.getElem_mem _)
  have hIk_mem : Ik ∈ S := (hmem_L Ik).1 (List.getElem_mem _)
  obtain ⟨hI₀_tree, c₁, hc₁_in, hc₁_lo, _⟩ := hS I₀ hI₀_mem
  obtain ⟨hIk_tree, c₂, hc₂_in, _, hc₂_hi⟩ := hS Ik hIk_mem
  have hI₀_r : c₁ ≤ I₀.r := (Subproblem.inInterval_imp_closed hc₁_in).2
  have hI₀_pos : 0 < I₀.r := by have := hI₀_tree.bounds.1; omega
  have hIk_l_pos : 0 < Ik.l := by omega
  have hIk_l_lt : Ik.l < c₂ := by
    have hl0 : Ik.l ≠ 0 := by omega
    rw [Subproblem.inInterval_iff] at hc₂_in
    simp only [hl0, ↓reduceIte] at hc₂_in
    exact hc₂_in.1
  have hbound : (L.length - 2) * η + 1 ≤ 4 * η := by omega
  have hlt : L.length - 2 < 4 := by
    by_contra hge
    push Not at hge
    have : 4 * η ≤ (L.length - 2) * η := Nat.mul_le_mul_right η hge
    omega
  omega

/-- **Depth-$d$ narrow-level counting lemma** (Proof of Theorem 1.1, case $r - \ell < \eta$):
at any depth `d` where `m / 2 ^ d < η` (so every depth-`d` subproblem has width `≤ η`),
the number of steps `t : Fin m` whose depth-`d` subproblem on `pathTo m (truePos t)`
contains a value `c` within `2 * η` of `c₀` is at most `6 * η`. -/
theorem card_steps_near_combiningTime {m d η c₀ : ℕ} (hm : 0 < m) (hnarrow : m / 2 ^ d < η)
    (T : Finset (Fin m))
    (hT : ∀ t ∈ T, ∃ (hd : d < (pathTo m (truePos t)).length) (c : ℕ),
      ((pathTo m (truePos t))[d]'hd).inInterval c ∧
      c₀ ≤ c + 2 * η ∧ c ≤ c₀ + 2 * η) :
    T.card ≤ 6 * η := by
  have hbounds : ∀ t ∈ T, c₀ < truePos t + 3 * η ∧ truePos t ≤ c₀ + 3 * η := by
    intro t ht
    obtain ⟨hd, c, hc_in, hc_lo, hc_hi⟩ := hT t ht
    set I := (pathTo m (truePos t))[d]'hd
    have htree : InTree m d I := pathTo_getElem_inTree hm hd
    have hw : I.width ≤ η := by
      have := htree.width_le_div_succ
      omega
    have ht_in : I.inInterval (truePos t) :=
      pathTo_mem_inInterval (truePos_le t) (List.getElem_mem hd)
    rw [Subproblem.inInterval_iff_of_pos (truePos_pos t)] at ht_in
    have hc_cl := Subproblem.inInterval_imp_closed hc_in
    rw [Subproblem.width_eq] at hw
    omega
  have hinj : Set.InjOn (fun t : Fin m ↦ c₀ + 3 * η - truePos t) (T : Set (Fin m)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hb₁ := hbounds t₁ ht₁
    have hb₂ := hbounds t₂ ht₂
    apply Fin.ext
    simp only at heq
    rw [truePos_eq_val_add_one] at hb₁ hb₂ heq
    rw [truePos_eq_val_add_one] at heq
    omega
  have hmap : T.image (fun t : Fin m ↦ c₀ + 3 * η - truePos t) ⊆ Finset.range (6 * η) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have hb := hbounds t ht
    rw [Finset.mem_range]
    omega
  calc
    T.card = (T.image (fun t : Fin m ↦ c₀ + 3 * η - truePos t)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (6 * η)).card := Finset.card_le_card hmap
    _ = 6 * η := Finset.card_range (6 * η)

end Papers.arxiv_2604_26062
