module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2602_04378/README.md.
-/

public import Papers.arxiv_2602_04378.StableBounds

import Mathlib.Tactic.Positivity

/-!
# Backward-Forward Trajectory Construction and Residual Lower Bounds

We formalize the backward-forward trajectory construction that produces arbitrarily long monotone
contraction sequences and `Ω(1 / t²)` squared residual lower bounds for Frank-Wolfe on Euclidean
balls:

- **Backward trajectory construction and `1 / t²` residual lower bound (`backwardTerminalEps`,
  `backwardInitPoint`, `backwardIter`, `backwardStopHorizon`, `constructedStartState`)**: starting
  at `ε = 1 / (10 + 8 / 3 T)`, the backward iterates cross `r = 1 / 10` in finite time; the last
  sub-threshold iterate `constructedStartState T` satisfies `T ≤ backwardStopHorizon T`,
  `1 / 18 ≤ r₀ ≤ 1 / 10`, `F^[t](r₀, s₀) = G^[T̂ - t](u₀, v₀)` for `t ≤ T̂`, the telescoping bound
  `r₀ / (1 + 8 / 3 r₀ t) ≤ r_t`, the explicit `9 / 3844 / t² ≤ r_t²` lower bound for `1 ≤ t ≤ T`,
  and strictly increasing contraction factors `s_t < s_{t+1}` across `0 ≤ t < T`.

## Main declarations

- **Terminal initialization and backward iteration**:
  `Papers.arxiv_2602_04378.backwardTerminalEps`,
  `Papers.arxiv_2602_04378.backwardTerminalEps_def`,
  `Papers.arxiv_2602_04378.backwardTerminalEps_pos`,
  `Papers.arxiv_2602_04378.backwardTerminalEps_le_tenth`,
  `Papers.arxiv_2602_04378.backwardInitPoint`,
  `Papers.arxiv_2602_04378.backwardInitPoint_def`,
  `Papers.arxiv_2602_04378.backwardIter`, `Papers.arxiv_2602_04378.backwardIter_def`,
  `Papers.arxiv_2602_04378.backwardIter_zero`,
  `Papers.arxiv_2602_04378.backwardIter_succ`,
  `Papers.arxiv_2602_04378.exists_gt_tenth_backwardIter`.
- **Stopping horizon and constructed start state**:
  `Papers.arxiv_2602_04378.backwardStopHorizon`,
  `Papers.arxiv_2602_04378.backwardStopHorizon_def`,
  `Papers.arxiv_2602_04378.constructedStartState`,
  `Papers.arxiv_2602_04378.constructedStartState_def`,
  `Papers.arxiv_2602_04378.le_backwardStopHorizon`,
  `Papers.arxiv_2602_04378.constructedStartState_mem_backwardDomain`,
  `Papers.arxiv_2602_04378.constructedStartState_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.one_eighteenth_le_constructedStartState_fst`,
  `Papers.arxiv_2602_04378.constructedStartState_fst_le_tenth`.
- **Forward trajectory correspondence, residual lower bounds, and contraction monotonicity**:
  `Papers.arxiv_2602_04378.forwardMap_iterate_constructedStartState`,
  `Papers.arxiv_2602_04378.forwardMap_iterate_constructedStartState_mem_backwardDomain`,
  `Papers.arxiv_2602_04378.forwardMap_iterate_constructedStartState_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.five_twelfths_le_forwardMap_iterate_constructedStartState_snd`,
  `Papers.arxiv_2602_04378.residual_lower_bound_constructedStartState`,
  `Papers.arxiv_2602_04378.sq_residual_lower_bound_constructedStartState`,
  `Papers.arxiv_2602_04378.strict_mono_contraction_constructedStartState`,
  `Papers.arxiv_2602_04378.mono_contraction_constructedStartState`,
  `Papers.arxiv_2602_04378.exists_strict_monotone_contraction_rates`,
  `Papers.arxiv_2602_04378.exists_monotone_contraction_rates`.

## Source correspondence

Anchored to `main.tex` (Section 4) and
`appendix.tex` (Appendix C):
- `\label{alg:backward_reconstruction}`, and the phase-space
  core of `\label{thm:lower_bound_shortstepFW}`: `backwardTerminalEps`, `backwardInitPoint`,
  `backwardIter`, `exists_gt_tenth_backwardIter`, `backwardStopHorizon`, `constructedStartState`,
  `le_backwardStopHorizon`, `constructedStartState_mem_backwardDomain`,
  `one_eighteenth_le_constructedStartState_fst`, `forwardMap_iterate_constructedStartState`,
  `residual_lower_bound_constructedStartState`, `sq_residual_lower_bound_constructedStartState`.
- `\label{cor: monotone contraction rates}`: `strict_mono_contraction_constructedStartState`,
  `mono_contraction_constructedStartState`, `exists_strict_monotone_contraction_rates`,
  `exists_monotone_contraction_rates`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_04378

section BackwardTrajectory

/-! ### Backward reconstruction trajectory, stopping horizon, and residual lower bounds -/

/-- Terminal residual `ε(T) = 1 / (10 + 8 / 3 T)` used to initialize the backward trajectory
construction for target horizon `T : ℕ`. -/
noncomputable def backwardTerminalEps (T : ℕ) : ℝ :=
  1 / (10 + (T : ℝ) * (8 / 3))

/-- Definitional unfolding of `backwardTerminalEps`. -/
theorem backwardTerminalEps_def (T : ℕ) :
    backwardTerminalEps T = 1 / (10 + (T : ℝ) * (8 / 3)) := by
  unfold backwardTerminalEps
  rfl

/-- The terminal residual `backwardTerminalEps T` is strictly positive for every `T : ℕ`. -/
theorem backwardTerminalEps_pos (T : ℕ) : 0 < backwardTerminalEps T := by
  rw [backwardTerminalEps_def]
  positivity

/-- The terminal residual `backwardTerminalEps T` never exceeds `1 / 10`. -/
theorem backwardTerminalEps_le_tenth (T : ℕ) : backwardTerminalEps T ≤ 1 / 10 := by
  rw [backwardTerminalEps_def]
  have hT : 0 ≤ (T : ℝ) * (8 / 3) := by positivity
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Terminal phase-space point `(ε, 1 - 4 / 3 ε + 2 ε²)` from which the backward pass starts. -/
noncomputable def backwardInitPoint (ε : ℝ) : ℝ × ℝ :=
  (ε, 1 - 4 / 3 * ε + 2 * ε ^ 2)

/-- Definitional unfolding of `backwardInitPoint`. -/
theorem backwardInitPoint_def (ε : ℝ) :
    backwardInitPoint ε = (ε, 1 - 4 / 3 * ε + 2 * ε ^ 2) := by
  unfold backwardInitPoint
  rfl

/-- `k`-th backward phase-space iterate `(u_k, v_k) = G^[k](ε, 1 - 4 / 3 ε + 2 ε²)`. -/
noncomputable def backwardIter (ε : ℝ) (k : ℕ) : ℝ × ℝ :=
  backwardMap^[k] (backwardInitPoint ε)

/-- Definitional unfolding of `backwardIter`. -/
theorem backwardIter_def (ε : ℝ) (k : ℕ) :
    backwardIter ε k = backwardMap^[k] (backwardInitPoint ε) := by
  unfold backwardIter
  rfl

@[simp, grind =]
theorem backwardIter_zero (ε : ℝ) : backwardIter ε 0 = backwardInitPoint ε := by
  unfold backwardIter
  rfl

@[simp, grind =]
theorem backwardIter_succ (ε : ℝ) (k : ℕ) :
    backwardIter ε (k + 1) = backwardMap (backwardIter ε k) := by
  rw [backwardIter_def, backwardIter_def, Function.iterate_succ_apply']

private lemma backwardIter_invariant {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) :
    ∀ k : ℕ, (∀ j < k, (backwardIter ε j).1 ≤ 1 / 10) →
      0 < (backwardIter ε k).1 ∧
        ∃ c ∈ Set.Icc (1 : ℝ) (5 / 2),
          (backwardIter ε k).2 =
            1 - 4 / 3 * (backwardIter ε k).1 + c * (backwardIter ε k).1 ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [backwardIter_zero, backwardInitPoint_def]
    exact ⟨hε.1, 2, by norm_num, rfl⟩
  | succ k ih =>
    intro hle
    have hk_prev : ∀ j < k, (backwardIter ε j).1 ≤ 1 / 10 :=
      fun j hj ↦ hle j (Nat.lt_succ_of_lt hj)
    rcases ih hk_prev with ⟨hu_pos, c, hc, hv_eq⟩
    have hu_le : (backwardIter ε k).1 ≤ 1 / 10 := hle k (Nat.lt_succ_self k)
    have hu_mem : (backwardIter ε k).1 ∈ Set.Ioc (0 : ℝ) (1 / 10) := ⟨hu_pos, hu_le⟩
    have h_eq_pair :
        backwardIter ε k =
          ((backwardIter ε k).1,
            1 - 4 / 3 * (backwardIter ε k).1 + c * (backwardIter ε k).1 ^ 2) :=
      Prod.ext rfl hv_eq
    rcases exists_quadCoeff_backwardMap_of_stable hu_mem hc with ⟨_, hG_mem, c', hc', hv'_eq⟩
    rw [backwardIter_succ, h_eq_pair]
    exact ⟨fst_pos_of_mem_forwardDomain hG_mem, c', hc', hv'_eq⟩

private lemma backwardMap_inv_step_of_stable {u c : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    let p' := backwardMap (u, 1 - 4 / 3 * u + c * u ^ 2)
    5 / 9 ≤ p'.2 ∧ p'.1 ≤ 9 / 50 ∧ 1 / u - 8 / 3 ≤ 1 / p'.1 := by
  intro p'
  rcases exists_quadCoeff_backwardMap_of_stable hu hc with ⟨_, hG_mem, c', hc', hv'⟩
  have hu'_pos : 0 < p'.1 := fst_pos_of_mem_forwardDomain hG_mem
  have hv'_ge_quad : 1 - 4 / 3 * p'.1 + p'.1 ^ 2 ≤ p'.2 := by
    have h_sq : 1 * p'.1 ^ 2 ≤ c' * p'.1 ^ 2 :=
      mul_le_mul_of_nonneg_right hc'.1 (sq_nonneg p'.1)
    change 1 - 4 / 3 * p'.1 + p'.1 ^ 2 ≤ (backwardMap (u, 1 - 4 / 3 * u + c * u ^ 2)).2
    linarith
  have hv'_ge_59 : 5 / 9 ≤ p'.2 := by
    have h_comp : 1 - 4 / 3 * p'.1 + p'.1 ^ 2 = (p'.1 - 2 / 3) ^ 2 + 5 / 9 := by ring
    have h_sq0 : 0 ≤ (p'.1 - 2 / 3) ^ 2 := sq_nonneg _
    linarith
  have hv'_pos : 0 < p'.2 := by linarith
  have hp'_fst_eq : p'.1 = u / p'.2 := by
    dsimp [p']
    rw [backwardMap_fst, backwardMap_snd]
  have hu'_le : p'.1 ≤ 9 / 50 := by
    rw [hp'_fst_eq, div_le_iff₀ hv'_pos]
    linarith [hu.2]
  refine ⟨hv'_ge_59, hu'_le, ?_⟩
  have hv'_ge_lin : 1 - 4 / 3 * p'.1 ≤ p'.2 := by
    have h_sq0 : 0 ≤ p'.1 ^ 2 := sq_nonneg _
    linarith
  have h_lin_pos : 0 < 1 - 4 / 3 * p'.1 := by linarith
  have h_ratio : p'.2 / u = 1 / p'.1 := by
    rw [hp'_fst_eq]
    field_simp [hu.1.ne', hv'_pos.ne']
  have h_inv_u : (1 - 4 / 3 * p'.1) / u ≤ 1 / p'.1 := by
    rw [← h_ratio]
    exact div_le_div_of_nonneg_right hv'_ge_lin hu.1.le
  have h_step : 1 / u ≤ (1 / p'.1) * (1 + 8 / 3 * p'.1) := by
    have h1 : 1 / u ≤ (1 / p'.1) / (1 - 4 / 3 * p'.1) := by
      rw [le_div_iff₀ h_lin_pos]
      have h_mul : (1 / u) * (1 - 4 / 3 * p'.1) = (1 - 4 / 3 * p'.1) / u := by ring
      linarith
    refine h1.trans ?_
    rw [div_le_iff₀ h_lin_pos]
    have h_prod :
        1 / p'.1 * (1 + 8 / 3 * p'.1) * (1 - 4 / 3 * p'.1) - 1 / p'.1 =
          4 / 3 * (1 - 8 / 3 * p'.1) := by
      field_simp [hu'_pos.ne']
      ring
    linarith
  have h_expand : (1 / p'.1) * (1 + 8 / 3 * p'.1) = 1 / p'.1 + 8 / 3 := by
    field_simp [hu'_pos.ne']
  linarith

/-- Finite termination of the backward pass: for every `ε ∈ (0, 1 / 10]`, there exists an iterate
`K : ℕ` whose residual exceeds `1 / 10`. -/
theorem exists_gt_tenth_backwardIter {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 10)) :
    ∃ K : ℕ, (1 : ℝ) / 10 < (backwardIter ε K).1 := by
  by_contra h_all
  push Not at h_all
  have h_inv_step :
      ∀ k : ℕ, 1 / (backwardIter ε (k + 1)).1 ≤ 1 / (backwardIter ε k).1 - 1 := by
    intro k
    have hk_prev : ∀ j < k, (backwardIter ε j).1 ≤ 1 / 10 := fun j _ ↦ h_all j
    rcases backwardIter_invariant hε k hk_prev with ⟨hu_pos, c, hc, hv_eq⟩
    have hk1_prev : ∀ j < k + 1, (backwardIter ε j).1 ≤ 1 / 10 := fun j _ ↦ h_all j
    rcases backwardIter_invariant hε (k + 1) hk1_prev with ⟨hu'_pos, c', hc', hv'_eq⟩
    have hu'_le : (backwardIter ε (k + 1)).1 ≤ 1 / 10 := h_all (k + 1)
    let u := (backwardIter ε k).1
    let u' := (backwardIter ε (k + 1)).1
    let v' := (backwardIter ε (k + 1)).2
    have hv'_le : v' ≤ 1 - u' := by
      have h_c_u' : c' * u' ^ 2 ≤ (5 / 2) * (1 / 10) * u' := by
        calc
          c' * u' ^ 2 = (c' * u') * u' := by ring
          _ ≤ (5 / 2 * (1 / 10)) * u' :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hc'.2 hu'_le hu'_pos.le (by norm_num)) hu'_pos.le
      dsimp only [u', v'] at h_c_u' ⊢
      linarith
    have hv'_pos : 0 < v' := by
      have h_eq_k : backwardIter ε k = (u, 1 - 4 / 3 * u + c * u ^ 2) := Prod.ext rfl hv_eq
      have hp : backwardIter ε k ∈ backwardDomain := by
        rw [h_eq_k]
        exact stable_mem_backwardDomain ⟨hu_pos, h_all k⟩ hc
      have h512 : (5 : ℝ) / 12 ≤ v' := by
        dsimp [v']
        rw [backwardIter_succ]
        exact five_twelfths_le_backwardMap_snd hp
      linarith
    have hu'_eq : u' = u / v' := by
      dsimp [u', v']
      rw [backwardIter_succ, backwardMap_fst, backwardMap_snd]
    have hu_lt_u' : u ≤ u' := by
      have hv'_le_one : v' ≤ 1 := by linarith
      have hu_eq : u = u' * v' := by rw [hu'_eq, div_mul_cancel₀ _ hv'_pos.ne']
      have hu'_v' : u' * v' ≤ u' * 1 := mul_le_mul_of_nonneg_left hv'_le_one hu'_pos.le
      linarith
    have h_inv_eq : 1 / u' = v' / u := by
      rw [hu'_eq]
      field_simp [hu_pos.ne', hv'_pos.ne']
    calc
      1 / u' = v' / u := h_inv_eq
      _ ≤ (1 - u') / u := div_le_div_of_nonneg_right hv'_le hu_pos.le
      _ = 1 / u - u' / u := by ring
      _ ≤ 1 / u - 1 := by
        have h_one : 1 ≤ u' / u := (one_le_div hu_pos).mpr hu_lt_u'
        linarith
  have h_tele : ∀ k : ℕ, 1 / (backwardIter ε k).1 ≤ 1 / ε - (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      rw [backwardIter_zero, backwardInitPoint_def, Nat.cast_zero, sub_zero]
    | succ k ih =>
      have hstep := h_inv_step k
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hk_prev : ∀ j < K, (backwardIter ε j).1 ≤ 1 / 10 := fun j _ ↦ h_all j
  have huK_pos : 0 < (backwardIter ε K).1 := (backwardIter_invariant hε K hk_prev).1
  have h_pos_inv : 0 < 1 / (backwardIter ε K).1 := one_div_pos.mpr huK_pos
  have h_le_neg := h_tele K
  linarith

/-- Stopping horizon `T̂` of the backward trajectory initialized at `backwardTerminalEps T`,
defined as `K - 1` where `K ≥ 1` is the first backward iteration whose residual strictly exceeds
`1 / 10`. -/
noncomputable def backwardStopHorizon (T : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (exists_gt_tenth_backwardIter
      ⟨backwardTerminalEps_pos T, backwardTerminalEps_le_tenth T⟩) - 1

/-- Definitional unfolding of `backwardStopHorizon`. -/
theorem backwardStopHorizon_def (T : ℕ) :
    backwardStopHorizon T =
      (by
        classical
        exact Nat.find (exists_gt_tenth_backwardIter
          ⟨backwardTerminalEps_pos T, backwardTerminalEps_le_tenth T⟩) - 1) := by
  unfold backwardStopHorizon
  rfl

/-- Constructed forward initial state `(r₀, s₀) = (u_{T̂}, v_{T̂})` obtained at the stopping
horizon `backwardStopHorizon T`. -/
noncomputable def constructedStartState (T : ℕ) : ℝ × ℝ :=
  backwardIter (backwardTerminalEps T) (backwardStopHorizon T)

/-- Definitional unfolding of `constructedStartState`. -/
theorem constructedStartState_def (T : ℕ) :
    constructedStartState T = backwardIter (backwardTerminalEps T) (backwardStopHorizon T) := by
  unfold constructedStartState
  rfl

private lemma backwardStopHorizon_spec (T : ℕ) :
    (∀ k ≤ backwardStopHorizon T, (backwardIter (backwardTerminalEps T) k).1 ≤ 1 / 10) ∧
      (1 : ℝ) / 10 < (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 := by
  classical
  have hε : backwardTerminalEps T ∈ Set.Ioc (0 : ℝ) (1 / 10) :=
    ⟨backwardTerminalEps_pos T, backwardTerminalEps_le_tenth T⟩
  let hex := exists_gt_tenth_backwardIter hε
  set K := Nat.find hex
  have hK_spec : (1 : ℝ) / 10 < (backwardIter (backwardTerminalEps T) K).1 := Nat.find_spec hex
  have hK_pos : 1 ≤ K := by
    by_contra hK0
    have h0 : K = 0 := by omega
    rw [h0, backwardIter_zero, backwardInitPoint_def] at hK_spec
    linarith [backwardTerminalEps_le_tenth T]
  have h_sub_add : backwardStopHorizon T + 1 = K := by
    rw [backwardStopHorizon_def]
    change K - 1 + 1 = K
    omega
  refine ⟨?_, ?_⟩
  · intro k hk
    have hk_lt : k < K := by omega
    exact le_of_not_gt (Nat.find_min hex hk_lt)
  · rwa [h_sub_add]

private lemma backwardIter_terminal_invariant (T : ℕ) {k : ℕ} (hk : k ≤ backwardStopHorizon T) :
    (backwardIter (backwardTerminalEps T) k).1 ∈ Set.Ioc (0 : ℝ) (1 / 10) ∧
      backwardIter (backwardTerminalEps T) k ∈ backwardDomain ∧
      ∃ c ∈ Set.Icc (1 : ℝ) (5 / 2),
        backwardIter (backwardTerminalEps T) k =
          ((backwardIter (backwardTerminalEps T) k).1,
            1 - 4 / 3 * (backwardIter (backwardTerminalEps T) k).1 +
              c * (backwardIter (backwardTerminalEps T) k).1 ^ 2) := by
  have hε : backwardTerminalEps T ∈ Set.Ioc (0 : ℝ) (1 / 10) :=
    ⟨backwardTerminalEps_pos T, backwardTerminalEps_le_tenth T⟩
  have hspec := backwardStopHorizon_spec T
  have hk_prev : ∀ j < k, (backwardIter (backwardTerminalEps T) j).1 ≤ 1 / 10 :=
    fun j hj ↦ hspec.1 j (by omega)
  rcases backwardIter_invariant hε k hk_prev with ⟨hu_pos, c, hc, hv_eq⟩
  have hu_le : (backwardIter (backwardTerminalEps T) k).1 ≤ 1 / 10 := hspec.1 k hk
  have h_eq_k :
      backwardIter (backwardTerminalEps T) k =
        ((backwardIter (backwardTerminalEps T) k).1,
          1 - 4 / 3 * (backwardIter (backwardTerminalEps T) k).1 +
            c * (backwardIter (backwardTerminalEps T) k).1 ^ 2) :=
    Prod.ext rfl hv_eq
  have hp : backwardIter (backwardTerminalEps T) k ∈ backwardDomain := by
    rw [h_eq_k]
    exact stable_mem_backwardDomain ⟨hu_pos, hu_le⟩ hc
  exact ⟨⟨hu_pos, hu_le⟩, hp, c, hc, h_eq_k⟩

private lemma backwardIter_inv_step (T : ℕ) {k : ℕ} (hk : k ≤ backwardStopHorizon T) :
    1 / (backwardIter (backwardTerminalEps T) k).1 - 8 / 3 ≤
      1 / (backwardIter (backwardTerminalEps T) (k + 1)).1 := by
  rcases backwardIter_terminal_invariant T hk with ⟨hu_mem, _, c, hc, h_eq⟩
  rw [backwardIter_succ, h_eq]
  exact (backwardMap_inv_step_of_stable hu_mem hc).2.2

/-- The stopping horizon `backwardStopHorizon T` is always at least the target horizon `T`. -/
theorem le_backwardStopHorizon (T : ℕ) : T ≤ backwardStopHorizon T := by
  have h_tele :
      ∀ m ≤ backwardStopHorizon T + 1,
        1 / backwardTerminalEps T - 8 / 3 * (m : ℝ) ≤
          1 / (backwardIter (backwardTerminalEps T) m).1 := by
    intro m hm
    induction m with
    | zero =>
      rw [backwardIter_zero, backwardInitPoint_def, Nat.cast_zero, mul_zero, sub_zero]
    | succ m ih =>
      have hm_le : m ≤ backwardStopHorizon T := by omega
      have h_prev := ih (by omega)
      have h_step := backwardIter_inv_step T hm_le
      push_cast
      linarith
  by_contra h_lt
  push Not at h_lt
  have hm_le_T : backwardStopHorizon T + 1 ≤ T := by omega
  have h_bound := h_tele (backwardStopHorizon T + 1) (le_refl _)
  have h_eps_inv : 1 / backwardTerminalEps T = 10 + (T : ℝ) * (8 / 3) := by
    rw [backwardTerminalEps_def, one_div_one_div]
  have h_cast : ((backwardStopHorizon T + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hm_le_T
  have h_ten : 10 ≤ 1 / (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 := by
    linarith
  rcases backwardIter_terminal_invariant T (le_refl (backwardStopHorizon T)) with
    ⟨_, hp_hat, _, _, _⟩
  have hu_next_pos :
      0 < (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 := by
    rw [backwardIter_succ]
    exact fst_pos_of_mem_forwardDomain (backwardMap_mem_forwardDomain hp_hat)
  have hu_next_le :
      (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 ≤ 1 / 10 := by
    rw [le_div_iff₀ (by norm_num)]
    rw [le_div_iff₀ hu_next_pos] at h_ten
    linarith
  linarith [(backwardStopHorizon_spec T).2]

/-- The constructed initial state `constructedStartState T` lies in `backwardDomain`. -/
theorem constructedStartState_mem_backwardDomain (T : ℕ) :
    constructedStartState T ∈ backwardDomain :=
  (backwardIter_terminal_invariant T (le_refl _)).2.1

/-- The constructed initial state `constructedStartState T` lies in `forwardDomain`. -/
theorem constructedStartState_mem_forwardDomain (T : ℕ) :
    constructedStartState T ∈ forwardDomain :=
  backwardDomain_subset_forwardDomain (constructedStartState_mem_backwardDomain T)

/-- Uniform positive lower bound `1 / 18 ≤ (constructedStartState T).1` independent of the target
horizon `T`. -/
theorem one_eighteenth_le_constructedStartState_fst (T : ℕ) :
    (1 : ℝ) / 18 ≤ (constructedStartState T).1 := by
  rcases backwardIter_terminal_invariant T (le_refl _) with ⟨hu_mem, _, c, hc, h_eq⟩
  have hv_next_ge :
      5 / 9 ≤ (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).2 := by
    rw [backwardIter_succ, h_eq]
    exact (backwardMap_inv_step_of_stable hu_mem hc).1
  have hu_next_gt :
      (1 : ℝ) / 10 < (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 :=
    (backwardStopHorizon_spec T).2
  have hv_next_pos :
      0 < (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).2 := by linarith
  have hu_next_eq :
      (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 =
        (constructedStartState T).1 /
          (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).2 := by
    rw [backwardIter_succ, backwardMap_fst, backwardMap_snd, constructedStartState_def]
  have h_mul_eq :
      (constructedStartState T).1 =
        (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 *
          (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).2 := by
    rw [hu_next_eq, div_mul_cancel₀ _ hv_next_pos.ne']
  have h_prod :
      (1 / 10 : ℝ) * (5 / 9) ≤
        (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).1 *
          (backwardIter (backwardTerminalEps T) (backwardStopHorizon T + 1)).2 :=
    mul_le_mul hu_next_gt.le hv_next_ge (by norm_num) (by linarith)
  linarith

/-- Upper bound `(constructedStartState T).1 ≤ 1 / 10` at the stopping horizon. -/
theorem constructedStartState_fst_le_tenth (T : ℕ) :
    (constructedStartState T).1 ≤ 1 / 10 :=
  (backwardIter_terminal_invariant T (le_refl _)).1.2

/-- Exact forward-backward trajectory correspondence: for every `t ≤ backwardStopHorizon T`,
`t` forward steps from `constructedStartState T` recover the `(T̂ - t)`-th backward iterate. -/
theorem forwardMap_iterate_constructedStartState (T : ℕ) {t : ℕ}
    (ht : t ≤ backwardStopHorizon T) :
    forwardMap^[t] (constructedStartState T) =
      backwardIter (backwardTerminalEps T) (backwardStopHorizon T - t) := by
  induction t with
  | zero =>
    rw [Function.iterate_zero_apply, Nat.sub_zero, constructedStartState_def]
  | succ t ih =>
    have ht_le : t ≤ backwardStopHorizon T := by omega
    rw [Function.iterate_succ_apply', ih ht_le]
    have h_idx : backwardStopHorizon T - t = (backwardStopHorizon T - (t + 1)) + 1 := by omega
    rw [h_idx, backwardIter_succ]
    have hk_le : backwardStopHorizon T - (t + 1) ≤ backwardStopHorizon T := by omega
    exact forwardMap_backwardMap (backwardIter_terminal_invariant T hk_le).2.1

/-- For every `t ≤ backwardStopHorizon T`, the forward iterate
`forwardMap^[t] (constructedStartState T)` lies in `backwardDomain`. -/
theorem forwardMap_iterate_constructedStartState_mem_backwardDomain (T : ℕ) {t : ℕ}
    (ht : t ≤ backwardStopHorizon T) :
    forwardMap^[t] (constructedStartState T) ∈ backwardDomain := by
  rw [forwardMap_iterate_constructedStartState T ht]
  exact (backwardIter_terminal_invariant T (by omega)).2.1

/-- For every `t ≤ backwardStopHorizon T`, the forward iterate
`forwardMap^[t] (constructedStartState T)` lies in `forwardDomain`. -/
theorem forwardMap_iterate_constructedStartState_mem_forwardDomain (T : ℕ) {t : ℕ}
    (ht : t ≤ backwardStopHorizon T) :
    forwardMap^[t] (constructedStartState T) ∈ forwardDomain :=
  backwardDomain_subset_forwardDomain
    (forwardMap_iterate_constructedStartState_mem_backwardDomain T ht)

/-- For every `t ≤ backwardStopHorizon T`, the contraction factor at step `t` along the constructed
trajectory is at least `5 / 12` (and in particular strictly positive). -/
theorem five_twelfths_le_forwardMap_iterate_constructedStartState_snd (T : ℕ) {t : ℕ}
    (ht : t ≤ backwardStopHorizon T) :
    (5 : ℝ) / 12 ≤ (forwardMap^[t] (constructedStartState T)).2 := by
  rw [forwardMap_iterate_constructedStartState T ht]
  rcases backwardIter_terminal_invariant T (by omega : backwardStopHorizon T - t ≤
    backwardStopHorizon T) with ⟨hu_mem, _, c, hc, h_eq⟩
  have hv_eq := congrArg Prod.snd h_eq
  dsimp only at hv_eq
  rw [hv_eq]
  have hc_pos : 0 ≤ c * (backwardIter (backwardTerminalEps T) (backwardStopHorizon T - t)).1 ^ 2 :=
    mul_nonneg (by linarith [hc.1]) (sq_nonneg _)
  linarith [hu_mem.2]

/-- Telescoping lower bound on the `t`-th forward residual from `constructedStartState T`: for all
`t ≤ backwardStopHorizon T`, `r₀ / (1 + 8 / 3 r₀ t) ≤ r_t`. -/
theorem residual_lower_bound_constructedStartState (T : ℕ) {t : ℕ}
    (ht : t ≤ backwardStopHorizon T) :
    (constructedStartState T).1 / (1 + 8 / 3 * (constructedStartState T).1 * (t : ℝ)) ≤
      (forwardMap^[t] (constructedStartState T)).1 := by
  have h_tele :
      ∀ d ≤ backwardStopHorizon T,
        ∀ k, k + d ≤ backwardStopHorizon T →
          1 / (backwardIter (backwardTerminalEps T) k).1 ≤
            1 / (backwardIter (backwardTerminalEps T) (k + d)).1 + 8 / 3 * (d : ℝ) := by
    intro d hd
    induction d with
    | zero =>
      intro k _
      simp
    | succ d ih =>
      intro k hkd
      have hd_le : d ≤ backwardStopHorizon T := by omega
      have h1 := ih hd_le k (by omega)
      have h2 := backwardIter_inv_step T (by omega : k + d ≤ backwardStopHorizon T)
      have h_add : k + (d + 1) = (k + d) + 1 := by omega
      rw [h_add]
      push_cast
      linarith
  rw [forwardMap_iterate_constructedStartState T ht]
  have h_sum : (backwardStopHorizon T - t) + t = backwardStopHorizon T := by omega
  have h_inv := h_tele t ht (backwardStopHorizon T - t) (by omega)
  rw [h_sum, ← constructedStartState_def] at h_inv
  have hr0_pos : 0 < (constructedStartState T).1 :=
    (backwardIter_terminal_invariant T (le_refl _)).1.1
  have hut_pos : 0 < (backwardIter (backwardTerminalEps T) (backwardStopHorizon T - t)).1 :=
    (backwardIter_terminal_invariant T (by omega)).1.1
  have hden_pos : 0 < 1 + 8 / 3 * (constructedStartState T).1 * (t : ℝ) := by positivity
  have h_rhs_eq :
      1 / (constructedStartState T).1 + 8 / 3 * (t : ℝ) =
        (1 + 8 / 3 * (constructedStartState T).1 * (t : ℝ)) / (constructedStartState T).1 := by
    field_simp [hr0_pos.ne']
  rw [h_rhs_eq] at h_inv
  rw [div_le_iff₀ hden_pos]
  rw [div_le_div_iff₀ hut_pos hr0_pos] at h_inv
  linarith

/-- Uniform `Ω(1 / t²)` squared-residual lower bound: for every target horizon `T : ℕ` and step
`1 ≤ t ≤ T`, `(9 / 3844) / t² ≤ ((F^[t](constructedStartState T))₁)²`. -/
theorem sq_residual_lower_bound_constructedStartState (T : ℕ) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (9 : ℝ) / 3844 / (t : ℝ) ^ 2 ≤ ((forwardMap^[t] (constructedStartState T)).1) ^ 2 := by
  have ht_hat : t ≤ backwardStopHorizon T := htT.trans (le_backwardStopHorizon T)
  have h_res := residual_lower_bound_constructedStartState T ht_hat
  have hr0_ge : (1 : ℝ) / 18 ≤ (constructedStartState T).1 :=
    one_eighteenth_le_constructedStartState_fst T
  have hr0_pos : 0 < (constructedStartState T).1 := by linarith
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hden_pos : 0 < 1 + 8 / 3 * (constructedStartState T).1 * (t : ℝ) := by positivity
  have h_base :
      (3 : ℝ) / (62 * (t : ℝ)) ≤
        (constructedStartState T).1 / (1 + 8 / 3 * (constructedStartState T).1 * (t : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have h_diff :
        (constructedStartState T).1 * (62 * (t : ℝ)) -
            3 * (1 + 8 / 3 * (constructedStartState T).1 * (t : ℝ)) =
          54 * (constructedStartState T).1 * (t : ℝ) - 3 := by ring
    have h_prod : (1 / 18 : ℝ) * 1 ≤ (constructedStartState T).1 * (t : ℝ) :=
      mul_le_mul hr0_ge ht_real zero_le_one hr0_pos.le
    linarith
  have h_rt_ge : (3 : ℝ) / (62 * (t : ℝ)) ≤ (forwardMap^[t] (constructedStartState T)).1 :=
    h_base.trans h_res
  have h_sq :
      ((3 : ℝ) / (62 * (t : ℝ))) ^ 2 ≤ ((forwardMap^[t] (constructedStartState T)).1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_rt_ge 2
  have h_lhs : ((3 : ℝ) / (62 * (t : ℝ))) ^ 2 = (9 : ℝ) / 3844 / (t : ℝ) ^ 2 := by ring
  rwa [← h_lhs]

/-- Strict monotonicity of the contraction rates along the constructed forward trajectory: for
every `t < backwardStopHorizon T`, `(F^[t](r₀, s₀))₂ < (F^[t + 1](r₀, s₀))₂`. -/
theorem strict_mono_contraction_constructedStartState (T : ℕ) {t : ℕ}
    (ht : t < backwardStopHorizon T) :
    (forwardMap^[t] (constructedStartState T)).2 <
      (forwardMap^[t + 1] (constructedStartState T)).2 := by
  have ht_le : t ≤ backwardStopHorizon T := by omega
  have ht1_le : t + 1 ≤ backwardStopHorizon T := by omega
  rw [forwardMap_iterate_constructedStartState T ht_le,
    forwardMap_iterate_constructedStartState T ht1_le]
  set k := backwardStopHorizon T - (t + 1)
  have h_idx : backwardStopHorizon T - t = k + 1 := by omega
  rw [h_idx, backwardIter_succ]
  have hk_le : k ≤ backwardStopHorizon T := by omega
  rcases backwardIter_terminal_invariant T hk_le with ⟨hu_mem, _, c, hc, h_eq⟩
  rw [h_eq]
  exact backwardMap_snd_lt_of_stable hu_mem hc

/-- Non-strict monotonicity of the contraction rates along the constructed forward trajectory for
all `t < T`. -/
theorem mono_contraction_constructedStartState (T : ℕ) {t : ℕ} (ht : t < T) :
    (forwardMap^[t] (constructedStartState T)).2 ≤
      (forwardMap^[t + 1] (constructedStartState T)).2 :=
  (strict_mono_contraction_constructedStartState T
    (ht.trans_le (le_backwardStopHorizon T))).le

/-- Arbitrarily long strictly monotone contraction phases: for every horizon `T : ℕ`, there exists
an initial state `p₀ ∈ forwardDomain` whose forward iterates remain in `forwardDomain` up to step
`T` and satisfy strictly increasing contraction factors `(F^[t] p₀)₂ < (F^[t + 1] p₀)₂` for all
`t < T`. -/
theorem exists_strict_monotone_contraction_rates (T : ℕ) :
    ∃ p₀ ∈ forwardDomain,
      (∀ t ≤ T, forwardMap^[t] p₀ ∈ forwardDomain) ∧
      ∀ t < T, (forwardMap^[t] p₀).2 < (forwardMap^[t + 1] p₀).2 :=
  ⟨constructedStartState T, constructedStartState_mem_forwardDomain T,
    fun _ ht ↦ forwardMap_iterate_constructedStartState_mem_forwardDomain T
      (ht.trans (le_backwardStopHorizon T)),
    fun _ ht ↦ strict_mono_contraction_constructedStartState T
      (ht.trans_le (le_backwardStopHorizon T))⟩

/-- Arbitrarily long monotone contraction phases: for every horizon `T : ℕ`, there exists an
initial state `p₀ ∈ forwardDomain` such that `(F^[t] p₀)₂ ≤ (F^[t + 1] p₀)₂` for all `t < T`. -/
theorem exists_monotone_contraction_rates (T : ℕ) :
    ∃ p₀ ∈ forwardDomain, ∀ t < T, (forwardMap^[t] p₀).2 ≤ (forwardMap^[t + 1] p₀).2 :=
  ⟨constructedStartState T, constructedStartState_mem_forwardDomain T,
    fun _ ht ↦ mono_contraction_constructedStartState T ht⟩

end BackwardTrajectory

end Papers.arxiv_2602_04378
