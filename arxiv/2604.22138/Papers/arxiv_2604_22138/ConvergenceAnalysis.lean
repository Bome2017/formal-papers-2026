module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil and César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   Jhojan A. Rodriguez-Gil and César A. Uribe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.BenignRegime

/-!
# Deterministic Trajectory and Weight Convergence on the Good Initialization Event

This module formalizes the deterministic inductive trajectory analysis and parameter-space weight
convergence of Section 5 (`\label{section_proof_main_result}`, Theorem 1
`\label{theorem_main_result}`, Eqs. `\label{eq_constants}`–`\label{eq_descent_chain}`, Steps 1–4)
of Jhojan A. Rodriguez-Gil and César A. Uribe, *Training Dynamics and Induced Preconditioning of
ReLU Policy Gradient for Scalar LQR* (`arXiv:2604.22138v2`,
`main.tex`, up to `\end{document}`), proved entirely under standard
Lean axioms:

- Step 1 weight-space and backbone-mass bounds (`backbonePosSet_neuron_norm_le`,
  `backboneNegSet_neuron_norm_le`, `geom_sum_sqrt_rate_le`, `posSideMass_ge_of_backbone`,
  `negSideMass_ge_of_backbone`, `abs_residualGain1_le_half`, `abs_residualGain2_le_half`).
- Step 2 physical safe-set invariance (`mem_safeSet_succ_of_inward`) via the inward-pointing
  policy-gradient update (`\label{eq_inward_update}`).
- Step 3 single-step controller drift (`effectiveGains_step_norm_le`) and excess-cost contraction
  (`cost_gap_succ_le`).
- Step 4 closing induction (`deterministic_pg_convergence_on_goodInitEvent`): under `IsBenignScale`,
  an admissible width-free step size `η` satisfying `IsAdmissibleStepSize`, and `goodInitEvent` for
  any width `m > 0`, every iterate `effectiveGains K₀ w_k v_k` stays inside `safeSet a b δ` while
  both excess cost and squared controller error decay geometrically with rate
  `benignRate α_K s S V β η ε`.
- Weight convergence (`weights_converge_to_optimal_of_goodInitEvent`): summable Euclidean weight
  increments, convergence `(w_k, v_k) → (w_lim, v_lim)`, and continuity of `effectiveGains K₀`
  yielding `effectiveGains K₀ w_lim v_lim = optimalTwoGain a b q r γ`.

## Main declarations

- `Papers.«arxiv-2604.22138».deterministic_pg_convergence_on_goodInitEvent`,
  `Papers.«arxiv-2604.22138».weights_converge_to_optimal_of_goodInitEvent`.

## Source correspondence

- `main.tex` (Section 5 `\label{section_proof_main_result}`,
  Theorem 1 `\label{theorem_main_result}`, Eqs. `\label{eq_constants}`–`\label{eq_descent_chain}`,
  Steps 1–4): `deterministic_pg_convergence_on_goodInitEvent`,
  `weights_converge_to_optimal_of_goodInitEvent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real Topology ProbabilityTheory
open scoped Matrix BigOperators InnerProductSpace

namespace Papers.arxiv_2604_22138

private lemma backbonePosSet_neuron_norm_le {m : ℕ} {w₀ v₀ : Fin m → ℝ} {s S V β : ℝ}
    (hm : 0 < m) (hs : 0 < s) (hβ : 0 < β)
    {j : Fin m} (hj : j ∈ backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V) :
    Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) ≤ benignBackboneRadius S V β / Real.sqrt m := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  have hτ_pos : 0 < benignTau s β := by
    rw [benignTau_def]
    exact mul_pos hs (Real.sqrt_pos.mpr hβ)
  have hmem := (mem_backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V j).mp hj
  have hw0_sq : w₀ j ^ 2 ≤ (benignUpperW S β / Real.sqrt m) ^ 2 := by
    have habs : |w₀ j| ≤ benignUpperW S β / Real.sqrt m :=
      abs_le.mpr ⟨by linarith [div_nonneg hτ_pos.le hsm_pos.le], hmem.2.1⟩
    rw [← sq_abs (w₀ j)]
    exact sq_le_sq' (by linarith [abs_nonneg (w₀ j)]) habs
  have hv0_sq : v₀ j ^ 2 ≤ (V / Real.sqrt m) ^ 2 := by
    rw [← sq_abs (v₀ j)]
    exact sq_le_sq' (by linarith [abs_nonneg (v₀ j)]) hmem.2.2
  have hsum_sq : w₀ j ^ 2 + v₀ j ^ 2 ≤ (benignBackboneRadius S V β / Real.sqrt m) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hm_real.le, benignBackboneRadius_def, Real.sq_sqrt (by positivity)]
    rw [div_pow, Real.sq_sqrt hm_real.le] at hw0_sq hv0_sq
    linarith [add_div (benignUpperW S β ^ 2) (V ^ 2) (m : ℝ)]
  calc
    Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) ≤
        Real.sqrt ((benignBackboneRadius S V β / Real.sqrt m) ^ 2) :=
      Real.sqrt_le_sqrt hsum_sq
    _ = benignBackboneRadius S V β / Real.sqrt m :=
      Real.sqrt_sq (by rw [benignBackboneRadius_def]; positivity)

private lemma backboneNegSet_neuron_norm_le {m : ℕ} {w₀ v₀ : Fin m → ℝ} {s S V β : ℝ}
    (hm : 0 < m) (hs : 0 < s) (hβ : 0 < β)
    {j : Fin m} (hj : j ∈ backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V) :
    Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) ≤ benignBackboneRadius S V β / Real.sqrt m := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  have hτ_pos : 0 < benignTau s β := by
    rw [benignTau_def]
    exact mul_pos hs (Real.sqrt_pos.mpr hβ)
  have hmem := (mem_backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V j).mp hj
  have hw0_sq : w₀ j ^ 2 ≤ (benignUpperW S β / Real.sqrt m) ^ 2 := by
    have habs : |w₀ j| ≤ benignUpperW S β / Real.sqrt m := by
      have hneg_eq :
          -benignUpperW S β / Real.sqrt m = -(benignUpperW S β / Real.sqrt m) := by ring
      have hneg_tau : -benignTau s β / Real.sqrt m = -(benignTau s β / Real.sqrt m) := by ring
      have hw_nonpos : w₀ j ≤ 0 := by
        linarith [hmem.2.1, hneg_tau, div_nonneg hτ_pos.le hsm_pos.le]
      have hlow : -(benignUpperW S β / Real.sqrt m) ≤ w₀ j := by linarith [hmem.1, hneg_eq]
      exact abs_le.mpr ⟨hlow, by linarith⟩
    rw [← sq_abs (w₀ j)]
    exact sq_le_sq' (by linarith [abs_nonneg (w₀ j)]) habs
  have hv0_sq : v₀ j ^ 2 ≤ (V / Real.sqrt m) ^ 2 := by
    rw [← sq_abs (v₀ j)]
    exact sq_le_sq' (by linarith [abs_nonneg (v₀ j)]) hmem.2.2
  have hsum_sq : w₀ j ^ 2 + v₀ j ^ 2 ≤ (benignBackboneRadius S V β / Real.sqrt m) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hm_real.le, benignBackboneRadius_def, Real.sq_sqrt (by positivity)]
    rw [div_pow, Real.sq_sqrt hm_real.le] at hw0_sq hv0_sq
    linarith [add_div (benignUpperW S β ^ 2) (V ^ 2) (m : ℝ)]
  calc
    Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) ≤
        Real.sqrt ((benignBackboneRadius S V β / Real.sqrt m) ^ 2) :=
      Real.sqrt_le_sqrt hsum_sq
    _ = benignBackboneRadius S V β / Real.sqrt m :=
      Real.sqrt_sq (by rw [benignBackboneRadius_def]; positivity)

private lemma geom_sum_sqrt_rate_le {ρ_m u : ℝ} (hρ0 : 0 ≤ ρ_m) (hρ1 : ρ_m < 1)
    (hu : 0 < u) (hdef : ρ_m = 1 - u) (n : ℕ) :
    ∑ t ∈ Finset.range n, (Real.sqrt ρ_m) ^ t ≤ 2 / u := by
  have hs0 : 0 ≤ Real.sqrt ρ_m := Real.sqrt_nonneg ρ_m
  have hs1 : Real.sqrt ρ_m < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hρ0 hρ1
  have hmul_sum : (∑ t ∈ Finset.range n, (Real.sqrt ρ_m) ^ t) * (1 - Real.sqrt ρ_m) =
      1 - (Real.sqrt ρ_m) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ']
      ring
  have hle1 : (∑ t ∈ Finset.range n, (Real.sqrt ρ_m) ^ t) * (1 - Real.sqrt ρ_m) ≤ 1 := by
    rw [hmul_sum]
    linarith [pow_nonneg hs0 n]
  have hprod : (1 - Real.sqrt ρ_m) * (1 + Real.sqrt ρ_m) = u := by
    have hsq : Real.sqrt ρ_m ^ 2 = ρ_m := Real.sq_sqrt hρ0
    nlinarith
  have h2 : (∑ t ∈ Finset.range n, (Real.sqrt ρ_m) ^ t) * u ≤ 2 := by
    calc
      (∑ t ∈ Finset.range n, (Real.sqrt ρ_m) ^ t) * u
          = ((∑ t ∈ Finset.range n, (Real.sqrt ρ_m) ^ t) * (1 - Real.sqrt ρ_m)) *
              (1 + Real.sqrt ρ_m) := by rw [← hprod]; ring
      _ ≤ 1 * (1 + Real.sqrt ρ_m) :=
            mul_le_mul_of_nonneg_right hle1 (by linarith)
      _ ≤ 2 := by linarith
  exact (le_div_iff₀ hu).mpr h2

private lemma posSideMass_ge_of_backbone {m : ℕ} {w v w₀ v₀ : Fin m → ℝ} {s S V β ε : ℝ}
    (hm : 0 < m) (hs : 0 < s) (hβ : 0 < β)
    (hcard : benignBackboneFrac s S V β ε * m ≤
      ((backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V).card : ℝ))
    (hw : ∀ j ∈ backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V,
      benignTau s β / (2 * Real.sqrt m) ≤ w j) :
    benignMassLower s S V β ε ≤ posSideMass w v := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_pos : 0 < benignTau s β := by
    rw [benignTau_def]
    exact mul_pos hs (Real.sqrt_pos.mpr hβ)
  have hτ_div_nn : 0 ≤ benignTau s β ^ 2 / (4 * (m : ℝ)) := by positivity
  have hsub : backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V ⊆ posIndexSet w := by
    intro j hj
    rw [mem_posIndexSet]
    exact (div_pos hτ_pos (by positivity : 0 < 2 * Real.sqrt m)).trans_le (hw j hj)
  rw [posSideMass_def]
  calc
    benignMassLower s S V β ε
        = (benignBackboneFrac s S V β ε * m) * (benignTau s β ^ 2 / (4 * (m : ℝ))) := by
          rw [benignMassLower_def]
          field_simp [hm_real.ne']
    _ ≤ ((backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V).card : ℝ) *
          (benignTau s β ^ 2 / (4 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard hτ_div_nn
    _ = ∑ _j ∈ backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V,
          (benignTau s β ^ 2 / (4 * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ backbonePosSet w₀ v₀ (benignTau s β) (benignUpperW S β) V,
          (w j ^ 2 + v j ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hwj := hw j hj
          have hw_sq : benignTau s β ^ 2 / (4 * (m : ℝ)) ≤ w j ^ 2 := by
            have h1 : (benignTau s β / (2 * Real.sqrt m)) ^ 2 ≤ w j ^ 2 :=
              sq_le_sq'
                (by linarith [div_nonneg hτ_pos.le (by positivity : 0 ≤ 2 * Real.sqrt m)]) hwj
            rw [div_pow, mul_pow, Real.sq_sqrt hm_real.le] at h1
            linarith [show benignTau s β ^ 2 / (2 ^ 2 * (m : ℝ)) =
              benignTau s β ^ 2 / (4 * (m : ℝ)) by ring]
          linarith [sq_nonneg (v j)]
    _ ≤ ∑ j ∈ posIndexSet w, (w j ^ 2 + v j ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private lemma negSideMass_ge_of_backbone {m : ℕ} {w v w₀ v₀ : Fin m → ℝ} {s S V β ε : ℝ}
    (hm : 0 < m) (hs : 0 < s) (hβ : 0 < β)
    (hcard : benignBackboneFrac s S V β ε * m ≤
      ((backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V).card : ℝ))
    (hw : ∀ j ∈ backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V,
      w j ≤ -(benignTau s β / (2 * Real.sqrt m))) :
    benignMassLower s S V β ε ≤ negSideMass w v := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_pos : 0 < benignTau s β := by
    rw [benignTau_def]
    exact mul_pos hs (Real.sqrt_pos.mpr hβ)
  have hτ_div_nn : 0 ≤ benignTau s β ^ 2 / (4 * (m : ℝ)) := by positivity
  have hsub : backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V ⊆ negIndexSet w := by
    intro j hj
    rw [mem_negIndexSet]
    exact (hw j hj).trans_lt
      (neg_lt_zero.mpr (div_pos hτ_pos (by positivity : 0 < 2 * Real.sqrt m)))
  rw [negSideMass_def]
  calc
    benignMassLower s S V β ε
        = (benignBackboneFrac s S V β ε * m) * (benignTau s β ^ 2 / (4 * (m : ℝ))) := by
          rw [benignMassLower_def]
          field_simp [hm_real.ne']
    _ ≤ ((backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V).card : ℝ) *
          (benignTau s β ^ 2 / (4 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard hτ_div_nn
    _ = ∑ _j ∈ backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V,
          (benignTau s β ^ 2 / (4 * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ backboneNegSet w₀ v₀ (benignTau s β) (benignUpperW S β) V,
          (w j ^ 2 + v j ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hwj := hw j hj
          have hw_sq : benignTau s β ^ 2 / (4 * (m : ℝ)) ≤ w j ^ 2 := by
            have h1 : (benignTau s β / (2 * Real.sqrt m)) ^ 2 ≤ (-w j) ^ 2 :=
              sq_le_sq' (by linarith [div_nonneg hτ_pos.le (by positivity : 0 ≤ 2 * Real.sqrt m)])
                (by linarith)
            rw [div_pow, mul_pow, Real.sq_sqrt hm_real.le, neg_sq] at h1
            linarith [show benignTau s β ^ 2 / (2 ^ 2 * (m : ℝ)) =
              benignTau s β ^ 2 / (4 * (m : ℝ)) by ring]
          linarith [sq_nonneg (v j)]
    _ ≤ ∑ j ∈ negIndexSet w, (w j ^ 2 + v j ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private lemma abs_residualGain1_le_half_mass {m : ℕ} (w v : Fin m → ℝ) :
    |residualGain1 w v| ≤ posSideMass w v / 2 := by
  rw [residualGain1_def]
  calc
    |∑ j ∈ posIndexSet w, v j * w j|
        ≤ ∑ j ∈ posIndexSet w, |v j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ posIndexSet w, ((w j ^ 2 + v j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have : 0 ≤ (|w j| - |v j|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (w j), sq_abs (v j)]
    _ = posSideMass w v / 2 := by
          rw [posSideMass_def, ← Finset.sum_div]

private lemma abs_residualGain1_le_half {m : ℕ} {w v : Fin m → ℝ} {G_star : ℝ}
    (hG : posSideMass w v ≤ G_star) :
    |residualGain1 w v| ≤ G_star / 2 :=
  (abs_residualGain1_le_half_mass w v).trans (by linarith)

private lemma abs_residualGain2_le_half_mass {m : ℕ} (w v : Fin m → ℝ) :
    |residualGain2 w v| ≤ negSideMass w v / 2 := by
  rw [residualGain2_def]
  calc
    |∑ j ∈ negIndexSet w, v j * w j|
        ≤ ∑ j ∈ negIndexSet w, |v j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ negIndexSet w, ((w j ^ 2 + v j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have : 0 ≤ (|w j| - |v j|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (w j), sq_abs (v j)]
    _ = negSideMass w v / 2 := by
          rw [negSideMass_def, ← Finset.sum_div]

private lemma abs_residualGain2_le_half {m : ℕ} {w v : Fin m → ℝ} {G_star : ℝ}
    (hG : negSideMass w v ≤ G_star) :
    |residualGain2 w v| ≤ G_star / 2 :=
  (abs_residualGain2_le_half_mass w v).trans (by linarith)

private lemma abs_apply_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_twoGain_eq, sq_abs]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [abs_nonneg (x i), norm_nonneg x]

private lemma quad_fourth_bound {a b M x y : ℝ}
    (ha : a ^ 2 ≤ M ^ 2) (hb : b ^ 2 ≤ M ^ 2) :
    (a * x ^ 2) ^ 2 + (b * y ^ 2) ^ 2 ≤ M ^ 2 * (x ^ 2 + y ^ 2) ^ 2 := by
  have h1 : a ^ 2 * (x ^ 2) ^ 2 ≤ M ^ 2 * (x ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have h2 : b ^ 2 * (y ^ 2) ^ 2 ≤ M ^ 2 * (y ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hM0 : 0 ≤ M ^ 2 := sq_nonneg M
  have hsum : (x ^ 2) ^ 2 + (y ^ 2) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 2 := by
    nlinarith [sq_nonneg x, sq_nonneg y]
  calc
    (a * x ^ 2) ^ 2 + (b * y ^ 2) ^ 2
        = a ^ 2 * (x ^ 2) ^ 2 + b ^ 2 * (y ^ 2) ^ 2 := by ring
    _ ≤ M ^ 2 * ((x ^ 2) ^ 2 + (y ^ 2) ^ 2) := by linarith
    _ ≤ M ^ 2 * (x ^ 2 + y ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsum hM0

private lemma effectiveGains_step_norm_le {K₀ : ℝ} {m : ℕ} {w w_next v v_next : Fin m → ℝ}
    {g : EuclideanSpace ℝ (Fin 2)} {η G_star G_max Xi_star : ℝ}
    (hη0 : 0 ≤ η) (hG0 : 0 ≤ G_star)
    (hG1 : posSideMass w v ≤ G_star) (hG2 : negSideMass w v ≤ G_star)
    (hK1 : |residualGain1 w v| ≤ G_star / 2) (hK2 : |residualGain2 w v| ≤ G_star / 2)
    (hg_max : ‖g‖ ≤ G_max) (hηG : η * G_max ≤ 1)
    (he_norm : ‖crossingError K₀ w w_next v_next‖ ≤ 2 * Real.sqrt 2 * η * Xi_star * ‖g‖) :
    ‖twoGain
        (-η * posSideMass w v * g 0 + η ^ 2 * residualGain1 w v * g 0 ^ 2)
        (-η * negSideMass w v * g 1 + η ^ 2 * residualGain2 w v * g 1 ^ 2) +
      crossingError K₀ w w_next v_next‖ ≤
      η * ((3 / 2 : ℝ) * G_star + 2 * Real.sqrt 2 * Xi_star) * ‖g‖ := by
  let u₁ := twoGain (posSideMass w v * g 0) (negSideMass w v * g 1)
  let u₂ := twoGain (residualGain1 w v * g 0 ^ 2) (residualGain2 w v * g 1 ^ 2)
  have hdecomp : twoGain
      (-η * posSideMass w v * g 0 + η ^ 2 * residualGain1 w v * g 0 ^ 2)
      (-η * negSideMass w v * g 1 + η ^ 2 * residualGain2 w v * g 1 ^ 2) =
      (-η) • u₁ + (η ^ 2) • u₂ := by
    ext i
    fin_cases i <;> simp [u₁, u₂, twoGain] <;> ring
  have hu₁_norm : ‖u₁‖ ≤ G_star * ‖g‖ := by
    have hsq : ‖u₁‖ ^ 2 ≤ (G_star * ‖g‖) ^ 2 := by
      rw [norm_sq_twoGain_eq, mul_pow, norm_sq_twoGain_eq]
      dsimp [u₁]
      rw [mul_pow, mul_pow]
      have h0 : posSideMass w v ^ 2 ≤ G_star ^ 2 :=
        sq_le_sq' (by linarith [posSideMass_nonneg w v]) hG1
      have h1 : negSideMass w v ^ 2 ≤ G_star ^ 2 :=
        sq_le_sq' (by linarith [negSideMass_nonneg w v]) hG2
      nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    nlinarith [norm_nonneg u₁, mul_nonneg hG0 (norm_nonneg g)]
  have hu₂_norm : ‖u₂‖ ≤ (G_star / 2) * ‖g‖ ^ 2 := by
    have hsq : ‖u₂‖ ^ 2 ≤ ((G_star / 2) * ‖g‖ ^ 2) ^ 2 := by
      rw [norm_sq_twoGain_eq, mul_pow, norm_sq_twoGain_eq]
      dsimp [u₂]
      have h0 : residualGain1 w v ^ 2 ≤ (G_star / 2) ^ 2 := by
        rw [← sq_abs (residualGain1 w v)]
        exact sq_le_sq' (by linarith [abs_nonneg (residualGain1 w v)]) hK1
      have h1 : residualGain2 w v ^ 2 ≤ (G_star / 2) ^ 2 := by
        rw [← sq_abs (residualGain2 w v)]
        exact sq_le_sq' (by linarith [abs_nonneg (residualGain2 w v)]) hK2
      exact quad_fourth_bound h0 h1
    nlinarith [norm_nonneg u₂, mul_nonneg (by positivity : 0 ≤ G_star / 2) (sq_nonneg ‖g‖)]
  have hη2_u2 : η ^ 2 * ‖u₂‖ ≤ η * (G_star / 2) * ‖g‖ := by
    calc
      η ^ 2 * ‖u₂‖ ≤ η ^ 2 * ((G_star / 2) * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu₂_norm (sq_nonneg η)
      _ = η * (G_star / 2) * (η * ‖g‖) * ‖g‖ := by ring
      _ ≤ η * (G_star / 2) * 1 * ‖g‖ := by
            have hηg : η * ‖g‖ ≤ 1 := (mul_le_mul_of_nonneg_left hg_max hη0).trans hηG
            gcongr
      _ = η * (G_star / 2) * ‖g‖ := by ring
  calc
    ‖twoGain
        (-η * posSideMass w v * g 0 + η ^ 2 * residualGain1 w v * g 0 ^ 2)
        (-η * negSideMass w v * g 1 + η ^ 2 * residualGain2 w v * g 1 ^ 2) +
      crossingError K₀ w w_next v_next‖
        = ‖((-η) • u₁ + (η ^ 2) • u₂) + crossingError K₀ w w_next v_next‖ := by rw [hdecomp]
    _ ≤ ‖(-η) • u₁ + (η ^ 2) • u₂‖ + ‖crossingError K₀ w w_next v_next‖ := norm_add_le _ _
    _ ≤ ‖(-η) • u₁‖ + ‖(η ^ 2) • u₂‖ + ‖crossingError K₀ w w_next v_next‖ := by
          gcongr
          exact norm_add_le _ _
    _ = η * ‖u₁‖ + η ^ 2 * ‖u₂‖ + ‖crossingError K₀ w w_next v_next‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_neg, abs_of_nonneg hη0, abs_of_nonneg (sq_nonneg η)]
    _ ≤ η * (G_star * ‖g‖) + η * (G_star / 2) * ‖g‖ +
          2 * Real.sqrt 2 * η * Xi_star * ‖g‖ := by gcongr
    _ = η * ((3 / 2 : ℝ) * G_star + 2 * Real.sqrt 2 * Xi_star) * ‖g‖ := by ring

private lemma abs_inward_coord_succ_le
    {a b r η δ ζ d₀ σmin_sq σD_sq R_max G_star G_max lamStar Xi_star : ℝ}
    {K_cur K_next K_hat d_i R_i G_i Ktilde_i g_i e_i g_norm e_norm : ℝ}
    (hr : 0 < r) (hη0 : 0 ≤ η) (hd₀ : 0 < d₀) (hζ : 0 ≤ ζ)
    (hlam0 : 0 ≤ lamStar) (hσmin0 : 0 ≤ σmin_sq) (hXi0 : 0 ≤ Xi_star)
    (hd_ge : σmin_sq ≤ d_i) (hd_le : d_i ≤ σD_sq / d₀)
    (hR_ge : r ≤ R_i) (hR_le : R_i ≤ R_max)
    (hG_ge : lamStar ≤ G_i) (hG_le : G_i ≤ G_star)
    (hKtilde : |Ktilde_i| ≤ G_i / 2)
    (hg_le : |g_i| ≤ g_norm) (hg_max : g_norm ≤ G_max) (hηG : η * G_max ≤ 1)
    (he_abs : |e_i| ≤ e_norm)
    (he_norm : e_norm ≤ 2 * Real.sqrt 2 * η * Xi_star * g_norm)
    (hstep : K_next - K_cur = -η * G_i * g_i + η ^ 2 * Ktilde_i * g_i ^ 2 + e_i)
    (hg_fac : g_i = 2 * d_i * R_i * (K_cur - K_hat))
    (hcur : |a + b * K_cur| ≤ 1 - δ / 2)
    (htgt : |a + b * K_hat| ≤ (1 - δ / 2) - ζ)
    (hη_cap : 3 * η * σD_sq * R_max * G_star / d₀ ≤ 1)
    (h_bXi : 2 * Real.sqrt 2 * |b| * G_max * Xi_star ≤ σmin_sq * r * lamStar * ζ) :
    |a + b * K_next| ≤ 1 - δ / 2 := by
  set Dhat := G_i - η * Ktilde_i * g_i
  have hηg : η * |g_i| ≤ 1 := by
    have h1 : η * |g_i| ≤ η * G_max := mul_le_mul_of_nonneg_left (hg_le.trans hg_max) hη0
    exact h1.trans hηG
  have hcorr_abs : |η * Ktilde_i * g_i| ≤ G_i / 2 := by
    calc
      |η * Ktilde_i * g_i| = (η * |g_i|) * |Ktilde_i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hη0]; ring
      _ ≤ 1 * (G_i / 2) :=
            mul_le_mul hηg hKtilde (abs_nonneg Ktilde_i) zero_le_one
      _ = G_i / 2 := one_mul _
  have hD_ge : lamStar / 2 ≤ Dhat := by
    have h1 : G_i / 2 ≤ Dhat := by linarith [(abs_le.mp hcorr_abs).2]
    linarith
  have hD_le : Dhat ≤ (3 / 2 : ℝ) * G_star := by
    have h1 : Dhat ≤ (3 / 2 : ℝ) * G_i := by linarith [(abs_le.mp hcorr_abs).1]
    linarith
  have hG_nn : 0 ≤ G_i := hlam0.trans hG_ge
  have hd_nn : 0 ≤ d_i := hσmin0.trans hd_ge
  have hR_nn : 0 ≤ R_i := hr.le.trans hR_ge
  have hD_nn : 0 ≤ Dhat := (by positivity : 0 ≤ lamStar / 2).trans hD_ge
  set t := 2 * η * d_i * R_i * Dhat
  have ht_ge : η * σmin_sq * r * lamStar ≤ t := by
    calc
      η * σmin_sq * r * lamStar = 2 * η * σmin_sq * r * (lamStar / 2) := by ring
      _ ≤ 2 * η * d_i * R_i * Dhat := by gcongr
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ η * σmin_sq * r * lamStar).trans ht_ge
  have hσD0 : 0 ≤ σD_sq := by
    have := mul_le_mul_of_nonneg_right (hd_nn.trans hd_le) hd₀.le
    rw [zero_mul, div_mul_cancel₀ _ hd₀.ne'] at this
    exact this
  have hRmax0 : 0 ≤ R_max := hR_nn.trans hR_le
  have ht1 : t ≤ 1 := by
    calc
      t = 2 * η * d_i * R_i * Dhat := rfl
      _ ≤ 2 * η * (σD_sq / d₀) * R_max * ((3 / 2 : ℝ) * G_star) := by gcongr
      _ = 3 * η * σD_sq * R_max * G_star / d₀ := by ring
      _ ≤ 1 := hη_cap
  have hid : a + b * K_next = (1 - t) * (a + b * K_cur) + t * (a + b * K_hat) + b * e_i := by
    have hK_eq : K_next = K_cur - η * Dhat * g_i + e_i := by
      dsimp [Dhat]
      linarith
    rw [hK_eq, hg_fac]
    dsimp [t]
    ring
  have herr_le : |b * e_i| ≤ t * ζ := by
    have hgn0 : 0 ≤ g_norm := (abs_nonneg g_i).trans hg_le
    calc
      |b * e_i| = |b| * |e_i| := abs_mul b e_i
      _ ≤ |b| * e_norm := mul_le_mul_of_nonneg_left he_abs (abs_nonneg b)
      _ ≤ |b| * (2 * Real.sqrt 2 * η * Xi_star * g_norm) := by gcongr
      _ ≤ |b| * (2 * Real.sqrt 2 * η * Xi_star * G_max) := by gcongr
      _ = η * (2 * Real.sqrt 2 * |b| * G_max * Xi_star) := by ring
      _ ≤ η * (σmin_sq * r * lamStar * ζ) := mul_le_mul_of_nonneg_left h_bXi hη0
      _ = (η * σmin_sq * r * lamStar) * ζ := by ring
      _ ≤ t * ζ := mul_le_mul_of_nonneg_right ht_ge hζ
  rw [hid]
  calc
    |(1 - t) * (a + b * K_cur) + t * (a + b * K_hat) + b * e_i|
        ≤ |(1 - t) * (a + b * K_cur) + t * (a + b * K_hat)| + |b * e_i| := abs_add_le _ _
    _ ≤ (|(1 - t) * (a + b * K_cur)| + |t * (a + b * K_hat)|) + |b * e_i| := by
          gcongr
          exact abs_add_le _ _
    _ = (1 - t) * |a + b * K_cur| + t * |a + b * K_hat| + |b * e_i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    _ ≤ (1 - t) * (1 - δ / 2) + t * ((1 - δ / 2) - ζ) + t * ζ := by gcongr
    _ = 1 - δ / 2 := by ring

private lemma mem_safeSet_succ_of_inward
    {a b q r γ σ₁Sq σ₂Sq K₀ δ δ₀ η G_star G_max lamStar Xi_star : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ : 0 < δ) (hδ_lt : δ < δ₀)
    (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    (hη0 : 0 ≤ η) (hlam0 : 0 ≤ lamStar) (hXi0 : 0 ≤ Xi_star)
    {m : ℕ} {w w_next v v_next : Fin m → ℝ} {μ_next : EuclideanSpace ℝ (Fin 2)}
    (hμ_safe : effectiveGains K₀ w v ∈ safeSet a b δ)
    (hG1_ge : lamStar ≤ posSideMass w v) (hG2_ge : lamStar ≤ negSideMass w v)
    (hG1_le : posSideMass w v ≤ G_star) (hG2_le : negSideMass w v ≤ G_star)
    (hg_max : ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)‖ ≤ G_max)
    (hηG : η * G_max ≤ 1)
    (he_norm : ‖crossingError K₀ w w_next v_next‖ ≤
      2 * Real.sqrt 2 * η * Xi_star *
        ‖policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)‖)
    (hμ_step : μ_next - effectiveGains K₀ w v =
      twoGain
        (-η * posSideMass w v *
            policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v) 0 +
          η ^ 2 * residualGain1 w v *
            policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v) 0 ^ 2)
        (-η * negSideMass w v *
            policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v) 1 +
          η ^ 2 * residualGain2 w v *
            policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v) 1 ^ 2) +
        crossingError K₀ w w_next v_next)
    (hη_cap : 3 * η * totalSecondMoment σ₁Sq σ₂Sq * maxInwardRate a b q r γ δ * G_star /
      (1 - γ * (1 - δ / 2) ^ 2) ≤ 1)
    (h_bXi : 2 * Real.sqrt 2 * |b| * G_max * Xi_star ≤
      minSecondMoment σ₁Sq σ₂Sq * r * lamStar * optimalStabilityMargin a b q r γ δ) :
    μ_next ∈ safeSet a b δ := by
  set μ := effectiveGains K₀ w v
  set g := policyGrad a b q r γ σ₁Sq σ₂Sq μ
  have hδ1 : δ < 1 := by linarith [abs_nonneg (a + b * optimalGain a b q r γ)]
  have hδ2 : δ < 2 := by linarith
  have hM0 : 0 < 1 - δ / 2 := by linarith
  have hM1 : 1 - δ / 2 < 1 := by linarith
  have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := pow_le_one₀ hM0.le hM1.le
  have hd₀ : 0 < 1 - γ * (1 - δ / 2) ^ 2 := by
    have hle : γ * (1 - δ / 2) ^ 2 ≤ γ * 1 := mul_le_mul_of_nonneg_left hM2 hγ0.le
    linarith only [hle, hγ1]
  have ha := safeSet_contraction_lt_one hγ0.le hγ1 hδ hδ2 hμ_safe
  have hsafe := mem_safeSet.mp hμ_safe
  have hP := valueCoeff_bounds hb hq.le hr.le hγ0.le hγ1 hδ hδ2 hμ_safe
  have hd1_ge : minSecondMoment σ₁Sq σ₂Sq ≤ posOccupancyMoment a b γ ρ μ :=
    (minSecondMoment_le_left σ₁Sq σ₂Sq).trans
      (posOccupancyMoment_ge_of_mem_safeSet hρ hγ0.le hγ1 hδ hδ2 hμ_safe)
  have hd2_ge : minSecondMoment σ₁Sq σ₂Sq ≤ negOccupancyMoment a b γ ρ μ :=
    (minSecondMoment_le_right σ₁Sq σ₂Sq).trans
      (negOccupancyMoment_ge_of_mem_safeSet hρ hγ0.le hγ1 hδ hδ2 hμ_safe)
  have hd1_le := posOccupancyMoment_le hρ hγ0.le hγ1 hδ hδ2 hμ_safe
  have hd2_le := negOccupancyMoment_le hρ hγ0.le hγ1 hδ hδ2 hμ_safe
  have hR0_pos := inwardRate_pos hq.le hr hγ0.le ha.1 ha.2 0
  have hR1_pos := inwardRate_pos hq.le hr hγ0.le ha.1 ha.2 1
  have hγb2 : 0 ≤ γ * b ^ 2 := mul_nonneg hγ0.le (sq_nonneg b)
  have hR0_ge : r ≤ inwardRate a b q r γ μ 0 := by
    rw [inwardRate_zero]
    split_ifs
    · exact le_add_of_nonneg_right (mul_nonneg hγb2 (hq.le.trans hP.1))
    · exact le_add_of_nonneg_right (mul_nonneg hγb2 (hq.le.trans hP.2.1))
  have hR1_ge : r ≤ inwardRate a b q r γ μ 1 := by
    rw [inwardRate_one]
    split_ifs
    · exact le_add_of_nonneg_right (mul_nonneg hγb2 (hq.le.trans hP.2.1))
    · exact le_add_of_nonneg_right (mul_nonneg hγb2 (hq.le.trans hP.1))
  have hR0_le : inwardRate a b q r γ μ 0 ≤ maxInwardRate a b q r γ δ := by
    rw [maxInwardRate_def, inwardRate_zero]
    split_ifs <;> gcongr
    · exact hP.2.2.1
    · exact hP.2.2.2
  have hR1_le : inwardRate a b q r γ μ 1 ≤ maxInwardRate a b q r γ δ := by
    rw [maxInwardRate_def, inwardRate_one]
    split_ifs <;> gcongr
    · exact hP.2.2.2
    · exact hP.2.2.1
  have hζ_pos : 0 < optimalStabilityMargin a b q r γ δ :=
    optimalStabilityMargin_pos hδ hδ_lt hopt
  have htgt_bound (i : Fin 2) :
      |a + b * inwardTarget a b q r γ μ i| ≤
        (1 - δ / 2) - optimalStabilityMargin a b q r γ δ := by
    have h1 := abs_add_mul_inwardTarget_le hb hq hr hγ0 ha.1 ha.2 i
    rw [optimalStabilityMargin_def]
    linarith
  have hg0_fac := policyGrad_apply_zero_eq_inwardTarget hρ hγ0.le ha.1 ha.2 hR0_pos
  have hg1_fac := policyGrad_apply_one_eq_inwardTarget hρ hγ0.le ha.1 ha.2 hR1_pos
  have hstep0 : μ_next 0 - μ 0 =
      -η * posSideMass w v * g 0 + η ^ 2 * residualGain1 w v * g 0 ^ 2 +
        crossingError K₀ w w_next v_next 0 := by
    have h := congrArg (· 0) hμ_step
    simpa [μ, g] using h
  have hstep1 : μ_next 1 - μ 1 =
      -η * negSideMass w v * g 1 + η ^ 2 * residualGain2 w v * g 1 ^ 2 +
        crossingError K₀ w w_next v_next 1 := by
    have h := congrArg (· 1) hμ_step
    simpa [μ, g] using h
  have h0 : |a + b * μ_next 0| ≤ 1 - δ / 2 :=
    abs_inward_coord_succ_le hr hη0 hd₀ hζ_pos.le hlam0 hρ.minSecondMoment_pos.le hXi0
      hd1_ge hd1_le hR0_ge hR0_le hG1_ge hG1_le (abs_residualGain1_le_half_mass w v)
      (abs_apply_le_norm g 0) hg_max hηG (abs_apply_le_norm (crossingError K₀ w w_next v_next) 0)
      he_norm hstep0 hg0_fac hsafe.1 (htgt_bound 0) hη_cap h_bXi
  have h1 : |a + b * μ_next 1| ≤ 1 - δ / 2 :=
    abs_inward_coord_succ_le hr hη0 hd₀ hζ_pos.le hlam0 hρ.minSecondMoment_pos.le hXi0
      hd2_ge hd2_le hR1_ge hR1_le hG2_ge hG2_le (abs_residualGain2_le_half_mass w v)
      (abs_apply_le_norm g 1) hg_max hηG (abs_apply_le_norm (crossingError K₀ w w_next v_next) 1)
      he_norm hstep1 hg1_fac hsafe.2 (htgt_bound 1) hη_cap h_bXi
  rw [mem_safeSet]
  exact ⟨h0, h1⟩

private lemma cost_gap_succ_le {K₀ : ℝ} {m : ℕ} {w w_next v v_next : Fin m → ℝ}
    {μ_next gk : EuclideanSpace ℝ (Fin 2)}
    {L_μ η α_μ lamStar G_star G_max Xi_star L_star Δ_cur Δ_next : ℝ}
    (hη0 : 0 ≤ η) (hL0 : 0 ≤ L_μ) (hlam0 : 0 ≤ lamStar)
    (hG1_ge : lamStar ≤ posSideMass w v) (hG2_ge : lamStar ≤ negSideMass w v)
    (hK1 : |residualGain1 w v| ≤ G_star / 2) (hK2 : |residualGain2 w v| ≤ G_star / 2)
    (hg_max : ‖gk‖ ≤ G_max)
    (he_norm : ‖crossingError K₀ w w_next v_next‖ ≤ 2 * Real.sqrt 2 * η * Xi_star * ‖gk‖)
    (hstep_norm : ‖μ_next - effectiveGains K₀ w v‖ ≤ η * L_star * ‖gk‖)
    (hμ_step : μ_next - effectiveGains K₀ w v =
      twoGain
        (-η * posSideMass w v * gk 0 + η ^ 2 * residualGain1 w v * gk 0 ^ 2)
        (-η * negSideMass w v * gk 1 + η ^ 2 * residualGain2 w v * gk 1 ^ 2) +
        crossingError K₀ w w_next v_next)
    (hsmooth : Δ_next - Δ_cur ≤
      inner ℝ gk (μ_next - effectiveGains K₀ w v) +
        (L_μ / 2) * ‖μ_next - effectiveGains K₀ w v‖ ^ 2)
    (hpl : α_μ * Δ_cur ≤ (1 / 2 : ℝ) * ‖gk‖ ^ 2)
    (h_Xi : 2 * Real.sqrt 2 * Xi_star ≤ lamStar / 4)
    (hηC : η * ((1 / 2 : ℝ) * G_star * G_max + (L_μ / 2) * L_star ^ 2) ≤ lamStar / 4) :
    Δ_next ≤ (1 - η * lamStar * α_μ) * Δ_cur := by
  let u₁ := twoGain (posSideMass w v * gk 0) (negSideMass w v * gk 1)
  let u₂ := twoGain (residualGain1 w v * gk 0 ^ 2) (residualGain2 w v * gk 1 ^ 2)
  have hdecomp : μ_next - effectiveGains K₀ w v =
      (-η) • u₁ + (η ^ 2) • u₂ + crossingError K₀ w w_next v_next := by
    rw [hμ_step]
    ext i
    fin_cases i <;> simp [u₁, u₂, twoGain] <;> ring
  have hinner_decomp : inner ℝ gk (μ_next - effectiveGains K₀ w v) =
      -η * inner ℝ gk u₁ + η ^ 2 * inner ℝ gk u₂ +
        inner ℝ gk (crossingError K₀ w w_next v_next) := by
    rw [hdecomp, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  have hG0 : 0 ≤ G_star := by linarith [abs_nonneg (residualGain1 w v)]
  have hu1_ge : lamStar * ‖gk‖ ^ 2 ≤ inner ℝ gk u₁ := by
    rw [inner_twoGain_eq, norm_sq_twoGain_eq]
    dsimp [u₁]
    have h0 : lamStar * gk 0 ^ 2 ≤ gk 0 * (posSideMass w v * gk 0) := by
      nlinarith [sq_nonneg (gk 0)]
    have h1 : lamStar * gk 1 ^ 2 ≤ gk 1 * (negSideMass w v * gk 1) := by
      nlinarith [sq_nonneg (gk 1)]
    linarith
  have hu2_norm : ‖u₂‖ ≤ (G_star / 2) * ‖gk‖ ^ 2 := by
    have hsq : ‖u₂‖ ^ 2 ≤ ((G_star / 2) * ‖gk‖ ^ 2) ^ 2 := by
      rw [norm_sq_twoGain_eq, mul_pow, norm_sq_twoGain_eq]
      dsimp [u₂]
      have h0 : residualGain1 w v ^ 2 ≤ (G_star / 2) ^ 2 := by
        rw [← sq_abs (residualGain1 w v)]
        exact sq_le_sq' (by linarith [abs_nonneg (residualGain1 w v)]) hK1
      have h1 : residualGain2 w v ^ 2 ≤ (G_star / 2) ^ 2 := by
        rw [← sq_abs (residualGain2 w v)]
        exact sq_le_sq' (by linarith [abs_nonneg (residualGain2 w v)]) hK2
      exact quad_fourth_bound h0 h1
    nlinarith [norm_nonneg u₂, mul_nonneg (by positivity : 0 ≤ G_star / 2) (sq_nonneg ‖gk‖)]
  have hu2_le : η ^ 2 * inner ℝ gk u₂ ≤ η ^ 2 * ((G_star / 2) * G_max) * ‖gk‖ ^ 2 := by
    have hcs : inner ℝ gk u₂ ≤ ‖gk‖ * ‖u₂‖ := real_inner_le_norm _ _
    calc
      η ^ 2 * inner ℝ gk u₂ ≤ η ^ 2 * (‖gk‖ * ‖u₂‖) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg η)
      _ ≤ η ^ 2 * (‖gk‖ * ((G_star / 2) * ‖gk‖ ^ 2)) := by gcongr
      _ = η ^ 2 * (G_star / 2) * ‖gk‖ * ‖gk‖ ^ 2 := by ring
      _ ≤ η ^ 2 * (G_star / 2) * G_max * ‖gk‖ ^ 2 := by gcongr
      _ = η ^ 2 * ((G_star / 2) * G_max) * ‖gk‖ ^ 2 := by ring
  have he_in_le : inner ℝ gk (crossingError K₀ w w_next v_next) ≤
      2 * Real.sqrt 2 * η * Xi_star * ‖gk‖ ^ 2 := by
    have hcs : inner ℝ gk (crossingError K₀ w w_next v_next) ≤
        ‖gk‖ * ‖crossingError K₀ w w_next v_next‖ := real_inner_le_norm _ _
    calc
      inner ℝ gk (crossingError K₀ w w_next v_next)
          ≤ ‖gk‖ * (2 * Real.sqrt 2 * η * Xi_star * ‖gk‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left he_norm (norm_nonneg _))
      _ = 2 * Real.sqrt 2 * η * Xi_star * ‖gk‖ ^ 2 := by ring
  have hquad_le : (L_μ / 2) * ‖μ_next - effectiveGains K₀ w v‖ ^ 2 ≤
      η ^ 2 * ((L_μ / 2) * L_star ^ 2) * ‖gk‖ ^ 2 := by
    have hsq : ‖μ_next - effectiveGains K₀ w v‖ ^ 2 ≤ (η * L_star * ‖gk‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (μ_next - effectiveGains K₀ w v)]) hstep_norm
    calc
      (L_μ / 2) * ‖μ_next - effectiveGains K₀ w v‖ ^ 2 ≤
            (L_μ / 2) * (η * L_star * ‖gk‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = η ^ 2 * ((L_μ / 2) * L_star ^ 2) * ‖gk‖ ^ 2 := by ring
  have hΔ_diff : Δ_next - Δ_cur ≤ -(η * (lamStar / 2)) * ‖gk‖ ^ 2 := by
    calc
      Δ_next - Δ_cur ≤ inner ℝ gk (μ_next - effectiveGains K₀ w v) +
          (L_μ / 2) * ‖μ_next - effectiveGains K₀ w v‖ ^ 2 := hsmooth
      _ ≤ -(η * lamStar) * ‖gk‖ ^ 2 +
            η ^ 2 * ((G_star / 2) * G_max) * ‖gk‖ ^ 2 +
            2 * Real.sqrt 2 * η * Xi_star * ‖gk‖ ^ 2 +
            η ^ 2 * ((L_μ / 2) * L_star ^ 2) * ‖gk‖ ^ 2 := by
          rw [hinner_decomp]
          have h1 : -η * inner ℝ gk u₁ ≤ -(η * lamStar) * ‖gk‖ ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hu1_ge hη0]
          linarith
      _ = -η * (lamStar - 2 * Real.sqrt 2 * Xi_star -
            η * ((1 / 2 : ℝ) * G_star * G_max + (L_μ / 2) * L_star ^ 2)) * ‖gk‖ ^ 2 := by ring
      _ ≤ -η * (lamStar / 2) * ‖gk‖ ^ 2 := by
          have hcoeff : lamStar / 2 ≤ lamStar - 2 * Real.sqrt 2 * Xi_star -
              η * ((1 / 2 : ℝ) * G_star * G_max + (L_μ / 2) * L_star ^ 2) := by linarith
          have h1 := mul_le_mul_of_nonneg_left hcoeff hη0
          nlinarith [sq_nonneg ‖gk‖]
      _ = -(η * (lamStar / 2)) * ‖gk‖ ^ 2 := by ring
  have hmul_pl : η * lamStar * (α_μ * Δ_cur) ≤ η * lamStar * ((1 / 2 : ℝ) * ‖gk‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hpl (by positivity)
  have h1 : Δ_next - Δ_cur ≤ -(η * lamStar * ((1 / 2 : ℝ) * ‖gk‖ ^ 2)) := by
    linarith [hΔ_diff, show -(η * (lamStar / 2)) * ‖gk‖ ^ 2 =
      -(η * lamStar * ((1 / 2 : ℝ) * ‖gk‖ ^ 2)) by ring]
  linarith [h1, hmul_pl, show (1 - η * lamStar * α_μ) * Δ_cur =
    Δ_cur - η * lamStar * (α_μ * Δ_cur) by ring]

private lemma residualGain1_eq_sum_max {m : ℕ} (w v : Fin m → ℝ) :
    residualGain1 w v = ∑ j : Fin m, v j * max 0 (w j) := by
  rw [residualGain1_def]
  have hterm (j : Fin m) :
      v j * max 0 (w j) = if j ∈ posIndexSet w then v j * w j else 0 := by
    simp only [mem_posIndexSet]
    split_ifs with hj
    · rw [max_eq_right hj.le]
    · rw [max_eq_left (not_lt.mp hj), mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_mem, Finset.univ_inter]

private lemma residualGain2_eq_sum_max {m : ℕ} (w v : Fin m → ℝ) :
    residualGain2 w v = ∑ j : Fin m, -(v j * max 0 (-w j)) := by
  rw [residualGain2_def]
  have hterm (j : Fin m) :
      -(v j * max 0 (-w j)) = if j ∈ negIndexSet w then v j * w j else 0 := by
    simp only [mem_negIndexSet]
    split_ifs with hj
    · rw [max_eq_right (neg_nonneg.mpr hj.le)]
      ring
    · rw [max_eq_left (neg_nonpos.mpr (not_lt.mp hj)), mul_zero, neg_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_mem, Finset.univ_inter]

private lemma deterministic_pg_convergence_core
    {a b q r γ σ₁Sq σ₂Sq K₀ δ₀ δ L_K s S V β ε M_w M_v η : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ₀ : 0 < δ₀)
    (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    (hδ : 0 < δ) (hδ_lt : δ < δ₀) (hL0 : 0 < L_K)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_K * ‖μ₁ - μ₂‖)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbenign : IsBenignScale a b q r γ σ₁Sq σ₂Sq δ
      (maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ) (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
      (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ) (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K)
      s S V β ε M_w M_v)
    (hη : IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ
      (maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ) L_K (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
      (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ) (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K)
      s S V β ε M_w M_v η)
    {m : ℕ} (hm : 0 < m) {w₀ v₀ : Fin m → ℝ}
    (hgood : goodInitEvent a b K₀ δ
      (benignBackboneFrac s S V β ε) (benignTau s β) (benignUpperW S β) V
      (benignInitRadiusSq β ε)
      (badWThreshold (benignGradSumBound (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
        (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ)
        (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K) s S V β ε) V)
      M_w M_v w₀ v₀) :
    let μ_opt := optimalTwoGain a b q r γ
    let ρ_m := benignRate (plConstant a b q r γ σ₁Sq σ₂Sq ρ) s S V β η ε
    (0 ≤ ρ_m ∧ ρ_m < 1) ∧
      ∀ k : ℕ,
        let w_k := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k
        let v_k := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k
        let μ_k := effectiveGains K₀ w_k v_k
        μ_k ∈ safeSet a b δ ∧
          ∑ j : Fin m, (w_k j ^ 2 + v_k j ^ 2) ≤
            benignTotalMassBound (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
              (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ)
              (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K) s S V β ε ∧
          expectedCost a b q r γ ρ (twoGainPolicy μ_k) -
              expectedCost a b q r γ ρ (twoGainPolicy μ_opt) ≤
            ρ_m ^ k * (expectedCost a b q r γ ρ (twoGainPolicy (effectiveGains K₀ w₀ v₀)) -
              expectedCost a b q r γ ρ (twoGainPolicy μ_opt)) ∧
          ‖μ_k - μ_opt‖ ^ 2 ≤
            (ρ_m ^ k * (expectedCost a b q r γ ρ (twoGainPolicy (effectiveGains K₀ w₀ v₀)) -
                expectedCost a b q r γ ρ (twoGainPolicy μ_opt))) /
              ((r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq) := by
  dsimp only
  have hδ_le : δ ≤ δ₀ := hδ_lt.le
  have hδ1 : δ < 1 := by linarith [abs_nonneg (a + b * optimalGain a b q r γ)]
  have hδ2 : δ < 2 := by linarith
  have hM0 : 0 < 1 - δ / 2 := by linarith
  have hM1 : 1 - δ / 2 < 1 := by linarith
  have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := pow_le_one₀ hM0.le hM1.le
  have hd₀ : 0 < 1 - γ * (1 - δ / 2) ^ 2 := by
    have hle : γ * (1 - δ / 2) ^ 2 ≤ γ * 1 := mul_le_mul_of_nonneg_left hM2 hγ0.le
    linarith only [hle, hγ1]
  have hP_pos : 0 < riccatiCoeff a b q r γ := riccatiCoeff_pos (a := a) hb hq hr hγ0
  have hσD : 0 < σ₁Sq + σ₂Sq := add_pos hρ.1 hρ.2.1
  have htot_pos : 0 < totalSecondMoment σ₁Sq σ₂Sq := hρ.totalSecondMoment_pos
  have hmin_pos : 0 < minSecondMoment σ₁Sq σ₂Sq := hρ.minSecondMoment_pos
  set G_max := maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ
  set α_K := plConstant a b q r γ σ₁Sq σ₂Sq ρ
  set Δ_max := maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ
  set C_grad := gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K
  set τ := benignTau s β
  set W := benignUpperW S β
  set c := benignBackboneFrac s S V β ε
  set lamStar := benignMassLower s S V β ε
  set ρ_m := benignRate α_K s S V β η ε
  set B := benignGradSumBound α_K Δ_max C_grad s S V β ε
  set R_c := benignBackboneRadius S V β
  set R_sq := benignInitRadiusSq β ε
  set G_star := benignTotalMassBound α_K Δ_max C_grad s S V β ε
  set Xi_star := crossingMassBound B M_w M_v
  set L_star := benignDriftLip α_K Δ_max C_grad s S V β ε M_w M_v
  set μ_opt := optimalTwoGain a b q r γ
  rw [isBenignScale_iff] at hbenign
  dsimp only at hbenign
  rcases hbenign with ⟨_, h_eBB, h_Rc, h_Xi, h_bXi⟩
  rw [goodInitEvent_iff] at hgood
  rcases hgood with ⟨hμ₀_stab, hC₁_card, hC₂_card, hnorm₀, hMw₀, hMv₀⟩
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_real
  have hG_max_pos : 0 < G_max :=
    maxPolicyGradNorm_pos hb hq.le hr hγ0.le hγ1 hδ hδ2 hσD
  have hα_pos : 0 < α_K := plConstant_pos_of_margin hρ hb hq hr hγ0 hγ1 hδ₀ hopt
  have hΔ_max_pos : 0 < Δ_max := maxInitCostGap_pos hρ hb hq hr hγ0 hγ1 hδ hδ_lt hopt
  have hC_grad_pos : 0 < C_grad := gradUpperConst_pos hb hq hr hγ0 hρ.1 hρ.2.1 hL0
  have hlam_pos : 0 < lamStar := benignMassLower_pos hs0 hsS hV hβ hε1
  have hB_pos : 0 < B :=
    benignGradSumBound_pos hα_pos hΔ_max_pos hC_grad_pos hs0 hsS hV hβ hε1
  have hG_star_pos : 0 < G_star := benignTotalMassBound_pos hβ hε0.le
  have hR_max_pos : 0 < maxInwardRate a b q r γ δ :=
    maxInwardRate_pos hq.le hr hγ0.le hγ1 hδ hδ2
  have hC_star_pos :
      0 < benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v := by
    rw [benignSecondOrderConst_def]
    have h1 : 0 < (1 / 2 : ℝ) * G_star * G_max :=
      mul_pos (mul_pos (by norm_num) hG_star_pos) hG_max_pos
    have h2 : 0 ≤ (L_K / 2) * L_star ^ 2 :=
      mul_nonneg (div_nonneg hL0.le (by norm_num)) (sq_nonneg _)
    linarith only [h1, h2]
  have hη_pos : 0 < η := hη.pos
  have hη0 : 0 ≤ η := hη_pos.le
  have hηG : η * G_max ≤ 1 := hη.mul_maxGrad_le_one hG_max_pos
  have hη_pl : η * lamStar * α_K ≤ 1 := hη.mul_massLower_mul_pl_le_one hlam_pos hα_pos
  have hηC : η * ((1 / 2 : ℝ) * G_star * G_max + (L_K / 2) * L_star ^ 2) ≤ lamStar / 4 := by
    have h1 := hη.mul_secondOrderConst_le hC_star_pos
    rw [benignSecondOrderConst_def] at h1
    exact h1
  have hη_inward :
      3 * η * totalSecondMoment σ₁Sq σ₂Sq * maxInwardRate a b q r γ δ * G_star /
        (1 - γ * (1 - δ / 2) ^ 2) ≤ 1 :=
    hη.three_mul_totalSecondMoment_le hd₀ htot_pos hR_max_pos hG_star_pos
  have hτ_pos : 0 < τ := by
    dsimp only [τ]
    rw [benignTau_def]
    exact mul_pos hs0 (Real.sqrt_pos.mpr hβ)
  have hXi_star_nn : 0 ≤ Xi_star := by
    dsimp only [Xi_star]
    rw [crossingMassBound_def]
    have hMw_nn : 0 ≤ M_w := (initBadMassW_nonneg w₀ v₀ (badWThreshold B V)).trans hMw₀
    have hMv_nn : 0 ≤ M_v := (initBadMassV_nonneg w₀ v₀ V).trans hMv₀
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg hMw_nn hMv_nn)
  have hL_nn : 0 ≤ L_star := by
    dsimp only [L_star]
    rw [benignDriftLip_def]
    exact add_nonneg (mul_nonneg (by norm_num) hG_star_pos.le)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hXi_star_nn)
  have hρ_nn : 0 ≤ ρ_m := by
    dsimp only [ρ_m]
    rw [benignRate_def]
    linarith only [hη_pl]
  have hρ_lt_one : ρ_m < 1 := by
    dsimp only [ρ_m]
    rw [benignRate_def]
    have hprod : 0 < η * lamStar * α_K := mul_pos (mul_pos hη_pos hlam_pos) hα_pos
    linarith only [hprod]
  have hΔ₀_le :
      expectedCost a b q r γ ρ (twoGainPolicy (effectiveGains K₀ w₀ v₀)) -
        expectedCost a b q r γ ρ (twoGainPolicy μ_opt) ≤ Δ_max :=
    expectedCost_sub_optimal_le_maxInitCostGap hρ hb hq.le hr.le hγ0.le hγ1 hδ hδ2
      (stabilizingSet_subset_safeSet hδ.le hμ₀_stab)
  let w : ℕ → Fin m → ℝ := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
  let v : ℕ → Fin m → ℝ := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
  let μ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ effectiveGains K₀ (w t) (v t)
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ policyGrad a b q r γ σ₁Sq σ₂Sq (μ t)
  let Δ : ℕ → ℝ := fun t ↦
    expectedCost a b q r γ ρ (twoGainPolicy (μ t)) -
      expectedCost a b q r γ ρ (twoGainPolicy μ_opt)
  let Inv : ℕ → Prop := fun k ↦
    ∀ t ≤ k,
      μ t ∈ safeSet a b δ ∧
        ∑ j : Fin m, (w t j ^ 2 + v t j ^ 2) ≤ G_star ∧
        Δ t ≤ ρ_m ^ t * Δ 0 ∧
        (∀ j ∈ backbonePosSet w₀ v₀ τ W V, τ / (2 * Real.sqrt m) ≤ w t j) ∧
        (∀ j ∈ backboneNegSet w₀ v₀ τ W V, w t j ≤ -(τ / (2 * Real.sqrt m)))
  have hInv : ∀ k : ℕ, Inv k := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      refine ⟨stabilizingSet_subset_safeSet hδ.le hμ₀_stab, ?_, by simp, ?_, ?_⟩
      · have hexp_ge1 : 1 ≤ Real.exp (2 * B) := Real.one_le_exp (mul_nonneg zero_le_two hB_pos.le)
        dsimp only [G_star]
        rw [benignTotalMassBound_def]
        calc
          ∑ j : Fin m, (w 0 j ^ 2 + v 0 j ^ 2) ≤ R_sq := hnorm₀
          _ = 1 * R_sq := (one_mul _).symm
          _ ≤ Real.exp (2 * B) * R_sq :=
            mul_le_mul_of_nonneg_right hexp_ge1
              (by dsimp only [R_sq]; rw [benignInitRadiusSq_def]; positivity)
      · intro j hj
        rw [mem_backbonePosSet] at hj
        have h1 : τ / (2 * Real.sqrt m) ≤ τ / Real.sqrt m :=
          div_le_div_of_nonneg_left hτ_pos.le hsm_pos (by linarith only [hsm_pos])
        exact h1.trans hj.1
      · intro j hj
        rw [mem_backboneNegSet] at hj
        have h1 : -τ / Real.sqrt m ≤ -(τ / (2 * Real.sqrt m)) := by
          rw [neg_div]
          exact neg_le_neg
            (div_le_div_of_nonneg_left hτ_pos.le hsm_pos (by linarith only [hsm_pos]))
        exact hj.2.1.trans h1
    | succ k ih =>
      have hg_sq_le (t : ℕ) (ht : t ≤ k) : ‖g t‖ ^ 2 ≤ C_grad * Δ_max * ρ_m ^ t := by
        have h1 := policyGrad_norm_sq_le_gradUpperConst hρ hb hq hr hγ0 hγ1 hδ hδ2 hδ_le hopt
          hL0.le hLip (ih t ht).1
        have h2 : Δ t ≤ Δ_max * ρ_m ^ t := by
          calc
            Δ t ≤ ρ_m ^ t * Δ 0 := (ih t ht).2.2.1
            _ ≤ ρ_m ^ t * Δ_max := mul_le_mul_of_nonneg_left hΔ₀_le (pow_nonneg hρ_nn t)
            _ = Δ_max * ρ_m ^ t := mul_comm _ _
        calc
          ‖g t‖ ^ 2 ≤ C_grad * Δ t := h1
          _ ≤ C_grad * (Δ_max * ρ_m ^ t) := mul_le_mul_of_nonneg_left h2 hC_grad_pos.le
          _ = C_grad * Δ_max * ρ_m ^ t := by ring
      have hg_norm_le (t : ℕ) (ht : t ≤ k) :
          ‖g t‖ ≤ Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ t := by
        have hsq : ‖g t‖ ^ 2 ≤ (Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hC_grad_pos.le hΔ_max_pos.le), ← pow_mul,
            mul_comm t 2, pow_mul, Real.sq_sqrt hρ_nn]
          exact hg_sq_le t ht
        have hrhs_nn : 0 ≤ Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ t :=
          mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) t)
        exact (Real.sqrt_sq (norm_nonneg (g t))).symm.trans_le
          ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn))
      have hsum_g : η * ∑ t ∈ Finset.range (k + 1), ‖g t‖ ≤ B := by
        have hgeom := geom_sum_sqrt_rate_le hρ_nn hρ_lt_one
          (mul_pos (mul_pos hη_pos hlam_pos) hα_pos) (benignRate_def α_K s S V β η ε) (k + 1)
        calc
          η * ∑ t ∈ Finset.range (k + 1), ‖g t‖
              ≤ η * ∑ t ∈ Finset.range (k + 1),
                  (Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ t) := by
                gcongr with t ht
                exact hg_norm_le t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
          _ = η * Real.sqrt (C_grad * Δ_max) *
                ∑ t ∈ Finset.range (k + 1), (Real.sqrt ρ_m) ^ t := by
                rw [← Finset.mul_sum]; ring
          _ ≤ η * Real.sqrt (C_grad * Δ_max) * (2 / (η * lamStar * α_K)) := by gcongr
          _ = B := by
                dsimp only [B, lamStar]
                rw [benignGradSumBound_def]
                field_simp [hη_pos.ne', hlam_pos.ne', hα_pos.ne']
      have hXi_k : crossingMass (w k) (w (k + 1)) (v k) ≤ Xi_star :=
        crossingMass_le_bound hB_pos h_eBB hV hη0 hsum_g hMw₀ hMv₀ le_rfl
      have hnorm_succ : ∑ j : Fin m, (w (k + 1) j ^ 2 + v (k + 1) j ^ 2) ≤ G_star := by
        have hterm (j : Fin m) : w (k + 1) j ^ 2 + v (k + 1) j ^ 2 ≤
            Real.exp (2 * B) * (w₀ j ^ 2 + v₀ j ^ 2) := by
          have hr_j := neuron_norm_le_exp_mul hη0 hsum_g le_rfl j
          have hsq : Real.sqrt (w (k + 1) j ^ 2 + v (k + 1) j ^ 2) ^ 2 ≤
              (Real.exp B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_j 2
          rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow,
            Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ← Real.exp_nat_mul] at hsq
          push_cast at hsq
          exact hsq
        dsimp only [G_star]
        rw [benignTotalMassBound_def]
        calc
          ∑ j : Fin m, (w (k + 1) j ^ 2 + v (k + 1) j ^ 2)
              ≤ ∑ j : Fin m, (Real.exp (2 * B) * (w₀ j ^ 2 + v₀ j ^ 2)) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
          _ = Real.exp (2 * B) * ∑ j : Fin m, (w₀ j ^ 2 + v₀ j ^ 2) := by rw [← Finset.mul_sum]
          _ ≤ Real.exp (2 * B) * R_sq :=
                mul_le_mul_of_nonneg_left hnorm₀ (Real.exp_nonneg _)
      have hback_pos : ∀ j ∈ backbonePosSet w₀ v₀ τ W V,
          τ / (2 * Real.sqrt m) ≤ w (k + 1) j := by
        intro j hj
        have hmem := (mem_backbonePosSet w₀ v₀ τ W V j).mp hj
        have hr₀_le := backbonePosSet_neuron_norm_le hm hs0 hβ hj
        have hdrift := neuron_w_drift_le hη0 hsum_g le_rfl j
        have hdrift_le : |w (k + 1) j - w₀ j| ≤ τ / (2 * Real.sqrt m) := by
          calc
            |w (k + 1) j - w₀ j| ≤ Real.exp B * B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) := hdrift
            _ ≤ Real.exp B * B * (R_c / Real.sqrt m) := by gcongr
            _ = (Real.exp B * B * R_c) / Real.sqrt m := by ring
            _ ≤ (τ / 2) / Real.sqrt m := div_le_div_of_nonneg_right h_Rc hsm_pos.le
            _ = τ / (2 * Real.sqrt m) := by ring
        rw [abs_le] at hdrift_le
        have hhalf : τ / Real.sqrt m - τ / (2 * Real.sqrt m) = τ / (2 * Real.sqrt m) := by
          field_simp [hsm_pos.ne']; ring
        linarith only [hdrift_le.1, hmem.1, hhalf]
      have hback_neg : ∀ j ∈ backboneNegSet w₀ v₀ τ W V,
          w (k + 1) j ≤ -(τ / (2 * Real.sqrt m)) := by
        intro j hj
        have hmem := (mem_backboneNegSet w₀ v₀ τ W V j).mp hj
        have hr₀_le := backboneNegSet_neuron_norm_le hm hs0 hβ hj
        have hdrift := neuron_w_drift_le hη0 hsum_g le_rfl j
        have hdrift_le : |w (k + 1) j - w₀ j| ≤ τ / (2 * Real.sqrt m) := by
          calc
            |w (k + 1) j - w₀ j| ≤ Real.exp B * B * Real.sqrt (w₀ j ^ 2 + v₀ j ^ 2) := hdrift
            _ ≤ Real.exp B * B * (R_c / Real.sqrt m) := by gcongr
            _ = (Real.exp B * B * R_c) / Real.sqrt m := by ring
            _ ≤ (τ / 2) / Real.sqrt m := div_le_div_of_nonneg_right h_Rc hsm_pos.le
            _ = τ / (2 * Real.sqrt m) := by ring
        rw [abs_le] at hdrift_le
        have hhalf : -τ / Real.sqrt m + τ / (2 * Real.sqrt m) = -(τ / (2 * Real.sqrt m)) := by
          field_simp [hsm_pos.ne']; ring
        linarith only [hdrift_le.2, hmem.2.1, hhalf]
      have hG1_ge : lamStar ≤ posSideMass (w k) (v k) :=
        posSideMass_ge_of_backbone hm hs0 hβ hC₁_card (ih k le_rfl).2.2.2.1
      have hG2_ge : lamStar ≤ negSideMass (w k) (v k) :=
        negSideMass_ge_of_backbone hm hs0 hβ hC₂_card (ih k le_rfl).2.2.2.2
      have hG1_le : posSideMass (w k) (v k) ≤ G_star := by
        rw [posSideMass_def]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (ih k le_rfl).2.1
      have hG2_le : negSideMass (w k) (v k) ≤ G_star := by
        rw [negSideMass_def]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (ih k le_rfl).2.1
      have hK1_abs : |residualGain1 (w k) (v k)| ≤ G_star / 2 := abs_residualGain1_le_half hG1_le
      have hK2_abs : |residualGain2 (w k) (v k)| ≤ G_star / 2 := abs_residualGain2_le_half hG2_le
      have hgk_max : ‖g k‖ ≤ G_max :=
        norm_policyGrad_le_maxPolicyGradNorm hb hq.le hr.le hγ0.le hγ1 hδ hδ2 hρ.1.le hρ.2.1.le
          (ih k le_rfl).1
      have hw_succ : reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η (w k) (v k) = w (k + 1) :=
        (reluGradIterW_succ a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k).symm
      have hv_succ : reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η (w k) (v k) = v (k + 1) :=
        (reluGradIterV_succ a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k).symm
      have hμ_step : μ (k + 1) - μ k =
          twoGain
            (-η * posSideMass (w k) (v k) * g k 0 +
              η ^ 2 * residualGain1 (w k) (v k) * g k 0 ^ 2)
            (-η * negSideMass (w k) (v k) * g k 1 +
              η ^ 2 * residualGain2 (w k) (v k) * g k 1 ^ 2) +
            crossingError K₀ (w k) (w (k + 1)) (v (k + 1)) := by
        have hstep := effectiveGains_step_eq_coords a b q r γ σ₁Sq σ₂Sq K₀ η (w k) (v k)
        dsimp only at hstep
        change effectiveGains K₀ (w (k + 1)) (v (k + 1)) - μ k = _
        rw [← hw_succ, ← hv_succ, hstep]
        dsimp only [μ, g]
        ext i
        fin_cases i <;> simp [twoGain] <;> ring
      have he_norm : ‖crossingError K₀ (w k) (w (k + 1)) (v (k + 1))‖ ≤
          2 * Real.sqrt 2 * η * Xi_star * ‖g k‖ := by
        have h1 := norm_crossingError_le (a := a) (b := b) (q := q) (r := r) (γ := γ)
          (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (K₀ := K₀) hη0 hgk_max hηG (w := w k) (v := v k)
        rw [hw_succ, hv_succ] at h1
        calc
          ‖crossingError K₀ (w k) (w (k + 1)) (v (k + 1))‖
              ≤ 2 * Real.sqrt 2 * η * ‖g k‖ * crossingMass (w k) (w (k + 1)) (v k) := h1
          _ ≤ 2 * Real.sqrt 2 * η * ‖g k‖ * Xi_star := by gcongr
          _ = 2 * Real.sqrt 2 * η * Xi_star * ‖g k‖ := by ring
      have hstep_norm : ‖μ (k + 1) - μ k‖ ≤ η * L_star * ‖g k‖ := by
        rw [hμ_step]
        dsimp only [L_star]
        rw [benignDriftLip_def]
        exact effectiveGains_step_norm_le hη0 hG_star_pos.le hG1_le hG2_le hK1_abs hK2_abs
          hgk_max hηG he_norm
      have hμ_succ_safe : μ (k + 1) ∈ safeSet a b δ :=
        mem_safeSet_succ_of_inward hρ hb hq hr hγ0 hγ1 hδ hδ_lt hopt hη0 hlam_pos.le
          hXi_star_nn (ih k le_rfl).1 hG1_ge hG2_ge hG1_le hG2_le hgk_max hηG he_norm hμ_step
          hη_inward h_bXi
      have hΔ_succ : Δ (k + 1) ≤ ρ_m ^ (k + 1) * Δ 0 := by
        have hsmooth : Δ (k + 1) - Δ k ≤
            inner ℝ (g k) (μ (k + 1) - effectiveGains K₀ (w k) (v k)) +
              (L_K / 2) * ‖μ (k + 1) - effectiveGains K₀ (w k) (v k)‖ ^ 2 := by
          have h1 := expectedCost_sub_le_linear_add_quad hρ hγ0.le hγ1 hδ hδ2 hL0.le hLip
            (ih k le_rfl).1 hμ_succ_safe
          dsimp only [Δ, g, μ] at h1 ⊢
          linarith only [h1]
        have hpl := policyGrad_norm_sq_ge_pl hρ hb hq hr hγ0 hγ1 hδ hδ2 hδ_le hopt
          (ih k le_rfl).1
        have hΔ_step : Δ (k + 1) ≤ ρ_m * Δ k := by
          dsimp only [ρ_m]
          rw [benignRate_def]
          exact cost_gap_succ_le hη0 hL0.le hlam_pos.le hG1_ge hG2_ge hK1_abs hK2_abs hgk_max
            he_norm hstep_norm hμ_step hsmooth hpl h_Xi hηC
        calc
          Δ (k + 1) ≤ ρ_m * Δ k := hΔ_step
          _ ≤ ρ_m * (ρ_m ^ k * Δ 0) := mul_le_mul_of_nonneg_left (ih k le_rfl).2.2.1 hρ_nn
          _ = ρ_m ^ (k + 1) * Δ 0 := by rw [pow_succ']; ring
      intro t ht
      rcases Nat.of_le_succ ht with hle | rfl
      · exact ih t hle
      · exact ⟨hμ_succ_safe, hnorm_succ, hΔ_succ, hback_pos, hback_neg⟩
  refine ⟨⟨hρ_nn, hρ_lt_one⟩, fun k ↦ ?_⟩
  obtain ⟨hsafe_k, hnorm_k, hΔ_k, _, _⟩ := hInv k k le_rfl
  refine ⟨hsafe_k, hnorm_k, hΔ_k, ?_⟩
  have hquad := expectedCost_sub_optimal_ge hρ hb hq hr hγ0 hγ1 hδ hδ2 hδ_le hopt hsafe_k
  set c_opt := (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq
  have hc_opt : 0 < c_opt := by dsimp [c_opt]; positivity
  calc
    ‖μ k - μ_opt‖ ^ 2 = (c_opt * ‖μ k - μ_opt‖ ^ 2) / c_opt :=
          (mul_div_cancel_left₀ _ hc_opt.ne').symm
    _ ≤ Δ k / c_opt := div_le_div_of_nonneg_right hquad hc_opt.le
    _ ≤ (ρ_m ^ k * Δ 0) / c_opt := div_le_div_of_nonneg_right hΔ_k hc_opt.le

/-- **Deterministic inductive convergence on `goodInitEvent` (Section 5,
`section_proof_main_result`, Theorem 1 `theorem_main_result`, Steps 1–4)**: under
`IsBenignScale`, an admissible width-free step size `η` satisfying `IsAdmissibleStepSize`, and
`goodInitEvent` for width `m > 0`, along the entire ReLU policy-gradient trajectory `(w_k, v_k)`
the induced controller `effectiveGains K₀ w_k v_k` stays inside `safeSet a b δ` while both the
objective excess cost and squared controller error decay geometrically with factor
`benignRate (plConstant a b q r γ σ₁Sq σ₂Sq ρ) s S V β η ε`. -/
theorem deterministic_pg_convergence_on_goodInitEvent
    {a b q r γ σ₁Sq σ₂Sq K₀ δ₀ δ L_K s S V β ε M_w M_v η : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ₀ : 0 < δ₀)
    (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    (hδ : 0 < δ) (hδ_lt : δ < δ₀) (hL0 : 0 < L_K)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_K * ‖μ₁ - μ₂‖)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbenign : IsBenignScale a b q r γ σ₁Sq σ₂Sq δ
      (maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ) (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
      (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ) (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K)
      s S V β ε M_w M_v)
    (hη : IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ
      (maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ) L_K (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
      (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ) (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K)
      s S V β ε M_w M_v η)
    {m : ℕ} (hm : 0 < m) {w₀ v₀ : Fin m → ℝ}
    (hgood : goodInitEvent a b K₀ δ
      (benignBackboneFrac s S V β ε) (benignTau s β) (benignUpperW S β) V
      (benignInitRadiusSq β ε)
      (badWThreshold (benignGradSumBound (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
        (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ)
        (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K) s S V β ε) V)
      M_w M_v w₀ v₀) :
    let μ_opt := optimalTwoGain a b q r γ
    let ρ_m := benignRate (plConstant a b q r γ σ₁Sq σ₂Sq ρ) s S V β η ε
    ∀ k : ℕ,
      let w_k := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k
      let v_k := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k
      let μ_k := effectiveGains K₀ w_k v_k
      μ_k ∈ safeSet a b δ ∧
        expectedCost a b q r γ ρ (twoGainPolicy μ_k) -
            expectedCost a b q r γ ρ (twoGainPolicy μ_opt) ≤
          ρ_m ^ k * (expectedCost a b q r γ ρ (twoGainPolicy (effectiveGains K₀ w₀ v₀)) -
            expectedCost a b q r γ ρ (twoGainPolicy μ_opt)) ∧
        ‖μ_k - μ_opt‖ ^ 2 ≤
          (ρ_m ^ k * (expectedCost a b q r γ ρ (twoGainPolicy (effectiveGains K₀ w₀ v₀)) -
              expectedCost a b q r γ ρ (twoGainPolicy μ_opt))) /
            ((r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq) := by
  have hcore := (deterministic_pg_convergence_core hρ hb hq hr hγ0 hγ1 hδ₀ hopt hδ hδ_lt hL0 hLip
    hs0 hsS hV hβ hε0 hε1 hbenign hη hm hgood).2
  dsimp only at hcore ⊢
  intro k
  obtain ⟨hsafe, _, hgap, hdist⟩ := hcore k
  exact ⟨hsafe, hgap, hdist⟩

private lemma reluGradStep_sq_le {a b q r γ σ₁Sq σ₂Sq K₀ η : ℝ} {m : ℕ}
    (w v : Fin m → ℝ) (j : Fin m) :
    let g := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
    (reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j - w j) ^ 2 +
      (reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j - v j) ^ 2 ≤
      η ^ 2 * ‖g‖ ^ 2 * (w j ^ 2 + v j ^ 2) := by
  intro g
  have hw_diff : reluGradStepW a b q r γ σ₁Sq σ₂Sq K₀ η w v j - w j =
      -(η * reluCostGradW a b q r γ σ₁Sq σ₂Sq K₀ w v j) := by
    rw [reluGradStepW_def]
    ring
  have hv_diff : reluGradStepV a b q r γ σ₁Sq σ₂Sq K₀ η w v j - v j =
      -(η * reluCostGradV a b q r γ σ₁Sq σ₂Sq K₀ w v j) := by
    rw [reluGradStepV_def]
    ring
  rw [hw_diff, hv_diff, reluCostGradW_def, reluCostGradV_def]
  dsimp only [g]
  set gk := policyGrad a b q r γ σ₁Sq σ₂Sq (effectiveGains K₀ w v)
  have hg0_sq : gk 0 ^ 2 ≤ ‖gk‖ ^ 2 := by
    rw [norm_sq_twoGain_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hg1_sq : gk 1 ^ 2 ≤ ‖gk‖ ^ 2 := by
    rw [norm_sq_twoGain_eq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rcases lt_trichotomy (w j) 0 with hneg | hzero | hpos
  · have hnot : ¬ (0 < w j) := not_lt.mpr hneg.le
    simp only [hnot, hneg, ↓reduceIte]
    have h1 : (-(η * (v j * gk 1))) ^ 2 + (-(η * (w j * gk 1))) ^ 2 =
        η ^ 2 * gk 1 ^ 2 * (w j ^ 2 + v j ^ 2) := by ring
    rw [h1]
    have hnn : 0 ≤ η ^ 2 * (w j ^ 2 + v j ^ 2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc
      η ^ 2 * gk 1 ^ 2 * (w j ^ 2 + v j ^ 2)
          = gk 1 ^ 2 * (η ^ 2 * (w j ^ 2 + v j ^ 2)) := by ring
      _ ≤ ‖gk‖ ^ 2 * (η ^ 2 * (w j ^ 2 + v j ^ 2)) :=
            mul_le_mul_of_nonneg_right hg1_sq hnn
      _ = η ^ 2 * ‖gk‖ ^ 2 * (w j ^ 2 + v j ^ 2) := by ring
  · simp only [hzero, lt_self_iff_false, ↓reduceIte, mul_zero, neg_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  · simp only [hpos, ↓reduceIte]
    have h1 : (-(η * (v j * gk 0))) ^ 2 + (-(η * (w j * gk 0))) ^ 2 =
        η ^ 2 * gk 0 ^ 2 * (w j ^ 2 + v j ^ 2) := by ring
    rw [h1]
    have hnn : 0 ≤ η ^ 2 * (w j ^ 2 + v j ^ 2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc
      η ^ 2 * gk 0 ^ 2 * (w j ^ 2 + v j ^ 2)
          = gk 0 ^ 2 * (η ^ 2 * (w j ^ 2 + v j ^ 2)) := by ring
      _ ≤ ‖gk‖ ^ 2 * (η ^ 2 * (w j ^ 2 + v j ^ 2)) :=
            mul_le_mul_of_nonneg_right hg0_sq hnn
      _ = η ^ 2 * ‖gk‖ ^ 2 * (w j ^ 2 + v j ^ 2) := by ring

private lemma tendsto_of_summable_diff {x : ℕ → ℝ} (hx : Summable fun k : ℕ ↦ x (k + 1) - x k) :
    Tendsto x atTop (𝓝 (x 0 + ∑' k : ℕ, (x (k + 1) - x k))) := by
  have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (x (k + 1) - x k))
      atTop (𝓝 (∑' k : ℕ, (x (k + 1) - x k))) := hx.hasSum.tendsto_sum_nat
  have hlim_add : Tendsto (fun n : ℕ ↦ x 0 + ∑ k ∈ Finset.range n, (x (k + 1) - x k))
      atTop (𝓝 (x 0 + ∑' k : ℕ, (x (k + 1) - x k))) :=
    (tendsto_const_nhds (x := x 0)).add hsum_lim
  refine hlim_add.congr fun n ↦ ?_
  rw [Finset.sum_range_sub x n, add_sub_cancel]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_limit_of_summable_stepNorm {m : ℕ} {K₀ : ℝ}
    {w v : ℕ → Fin m → ℝ} {μ_opt : EuclideanSpace ℝ (Fin 2)}
    (hstep_summ : Summable fun k : ℕ ↦
      Real.sqrt (∑ j : Fin m, ((w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2)))
    (hμ_opt : Tendsto (fun k : ℕ ↦ effectiveGains K₀ (w k) (v k)) atTop (𝓝 μ_opt)) :
    ∃ w_lim v_lim : Fin m → ℝ,
      Tendsto w atTop (𝓝 w_lim) ∧
      Tendsto v atTop (𝓝 v_lim) ∧
      effectiveGains K₀ w_lim v_lim = μ_opt := by
  have hw_summ (j : Fin m) : Summable (fun k : ℕ ↦ w (k + 1) j - w k j) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hstep_summ)
    have hsq_j : (w (k + 1) j - w k j) ^ 2 ≤
        ∑ i : Fin m, ((w (k + 1) i - w k i) ^ 2 + (v (k + 1) i - v k i) ^ 2) :=
      (le_add_of_nonneg_right (sq_nonneg _)).trans
        (Finset.single_le_sum
          (f := fun i : Fin m ↦ (w (k + 1) i - w k i) ^ 2 + (v (k + 1) i - v k i) ^ 2)
          (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_j
  have hv_summ (j : Fin m) : Summable (fun k : ℕ ↦ v (k + 1) j - v k j) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      hstep_summ)
    have hsq_j : (v (k + 1) j - v k j) ^ 2 ≤
        ∑ i : Fin m, ((w (k + 1) i - w k i) ^ 2 + (v (k + 1) i - v k i) ^ 2) :=
      (le_add_of_nonneg_left (sq_nonneg _)).trans
        (Finset.single_le_sum
          (f := fun i : Fin m ↦ (w (k + 1) i - w k i) ^ 2 + (v (k + 1) i - v k i) ^ 2)
          (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_j
  let w_lim : Fin m → ℝ := fun j ↦ w 0 j + ∑' k : ℕ, (w (k + 1) j - w k j)
  let v_lim : Fin m → ℝ := fun j ↦ v 0 j + ∑' k : ℕ, (v (k + 1) j - v k j)
  have hw_coord (j : Fin m) : Tendsto (fun k ↦ w k j) atTop (𝓝 (w_lim j)) :=
    tendsto_of_summable_diff (hw_summ j)
  have hv_coord (j : Fin m) : Tendsto (fun k ↦ v k j) atTop (𝓝 (v_lim j)) :=
    tendsto_of_summable_diff (hv_summ j)
  have hw_lim : Tendsto w atTop (𝓝 w_lim) := tendsto_pi_nhds.mpr hw_coord
  have hv_lim : Tendsto v atTop (𝓝 v_lim) := tendsto_pi_nhds.mpr hv_coord
  have hK1_lim : Tendsto (fun k ↦ effectiveGain1 K₀ (w k) (v k))
      atTop (𝓝 (effectiveGain1 K₀ w_lim v_lim)) := by
    simp only [effectiveGain1_def, residualGain1_eq_sum_max]
    exact tendsto_const_nhds.add
      (tendsto_finset_sum_real Finset.univ fun j _ ↦
        (hv_coord j).mul (tendsto_const_nhds.max (hw_coord j)))
  have hK2_lim : Tendsto (fun k ↦ effectiveGain2 K₀ (w k) (v k))
      atTop (𝓝 (effectiveGain2 K₀ w_lim v_lim)) := by
    simp only [effectiveGain2_def, residualGain2_eq_sum_max]
    exact tendsto_const_nhds.add
      (tendsto_finset_sum_real Finset.univ fun j _ ↦
        ((hv_coord j).mul (tendsto_const_nhds.max (hw_coord j).neg)).neg)
  have h0_opt : Tendsto (fun k ↦ effectiveGain1 K₀ (w k) (v k)) atTop (𝓝 (μ_opt 0)) := by
    have h := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hμ_opt
    simpa [Function.comp_def, effectiveGains_apply_zero] using h
  have h1_opt : Tendsto (fun k ↦ effectiveGain2 K₀ (w k) (v k)) atTop (𝓝 (μ_opt 1)) := by
    have h := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousAt.tendsto.comp hμ_opt
    simpa [Function.comp_def, effectiveGains_apply_one] using h
  refine ⟨w_lim, v_lim, hw_lim, hv_lim, ?_⟩
  ext i
  fin_cases i
  · exact tendsto_nhds_unique hK1_lim h0_opt
  · exact tendsto_nhds_unique hK2_lim h1_opt

/-- **Parameter-space weight convergence on `goodInitEvent` (Section 5,
`section_proof_main_result`, Step 4)**: under the hypotheses of
`deterministic_pg_convergence_on_goodInitEvent`, the Euclidean weight increments are summable,
the iterates `(w_k, v_k)` converge to a limiting parameter pair `(w_lim, v_lim)`, and
`effectiveGains K₀ w_lim v_lim = optimalTwoGain a b q r γ`. -/
theorem weights_converge_to_optimal_of_goodInitEvent
    {a b q r γ σ₁Sq σ₂Sq K₀ δ₀ δ L_K s S V β ε M_w M_v η : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ₀ : 0 < δ₀)
    (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    (hδ : 0 < δ) (hδ_lt : δ < δ₀) (hL0 : 0 < L_K)
    (hLip : ∀ μ₁ ∈ safeSet a b δ, ∀ μ₂ ∈ safeSet a b δ,
      ‖policyGrad a b q r γ σ₁Sq σ₂Sq μ₁ - policyGrad a b q r γ σ₁Sq σ₂Sq μ₂‖ ≤
        L_K * ‖μ₁ - μ₂‖)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbenign : IsBenignScale a b q r γ σ₁Sq σ₂Sq δ
      (maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ) (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
      (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ) (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K)
      s S V β ε M_w M_v)
    (hη : IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ
      (maxPolicyGradNorm a b q r γ σ₁Sq σ₂Sq δ) L_K (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
      (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ) (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K)
      s S V β ε M_w M_v η)
    {m : ℕ} (hm : 0 < m) {w₀ v₀ : Fin m → ℝ}
    (hgood : goodInitEvent a b K₀ δ
      (benignBackboneFrac s S V β ε) (benignTau s β) (benignUpperW S β) V
      (benignInitRadiusSq β ε)
      (badWThreshold (benignGradSumBound (plConstant a b q r γ σ₁Sq σ₂Sq ρ)
        (maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ)
        (gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K) s S V β ε) V)
      M_w M_v w₀ v₀) :
    Summable (fun k : ℕ ↦
      Real.sqrt (∑ j : Fin m,
        ((reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ (k + 1) j -
            reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k j) ^ 2 +
          (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ (k + 1) j -
            reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀ k j) ^ 2))) ∧
      ∃ w_lim v_lim : Fin m → ℝ,
        Tendsto (reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀) atTop (𝓝 w_lim) ∧
        Tendsto (reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀) atTop (𝓝 v_lim) ∧
        effectiveGains K₀ w_lim v_lim = optimalTwoGain a b q r γ := by
  have hcore := deterministic_pg_convergence_core hρ hb hq hr hγ0 hγ1 hδ₀ hopt hδ hδ_lt hL0 hLip
    hs0 hsS hV hβ hε0 hε1 hbenign hη hm hgood
  dsimp only at hcore
  rcases hcore with ⟨⟨hρ_nn, hρ_lt_one⟩, htraj⟩
  set α_K := plConstant a b q r γ σ₁Sq σ₂Sq ρ
  set Δ_max := maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ
  set C_grad := gradUpperConst a b q r γ σ₁Sq σ₂Sq L_K
  set G_star := benignTotalMassBound α_K Δ_max C_grad s S V β ε
  set ρ_m := benignRate α_K s S V β η ε
  set μ_opt := optimalTwoGain a b q r γ
  have hδ2 : δ < 2 := by
    linarith only [hδ₀, hδ_lt, abs_nonneg (a + b * optimalGain a b q r γ), hopt]
  have hη0 : 0 ≤ η := hη.pos.le
  have hC_grad_pos : 0 < C_grad := gradUpperConst_pos hb hq hr hγ0 hρ.1 hρ.2.1 hL0
  have hG_star_pos : 0 < G_star := benignTotalMassBound_pos hβ hε0.le
  let w := reluGradIterW a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
  let v := reluGradIterV a b q r γ σ₁Sq σ₂Sq K₀ η w₀ v₀
  let μ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ effectiveGains K₀ (w k) (v k)
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ policyGrad a b q r γ σ₁Sq σ₂Sq (μ k)
  let Δ : ℕ → ℝ := fun k ↦
    expectedCost a b q r γ ρ (twoGainPolicy (μ k)) -
      expectedCost a b q r γ ρ (twoGainPolicy μ_opt)
  have hΔ₀_le : Δ 0 ≤ Δ_max :=
    expectedCost_sub_optimal_le_maxInitCostGap hρ hb hq.le hr.le hγ0.le hγ1 hδ hδ2 (htraj 0).1
  have hΔ₀_nn : 0 ≤ Δ 0 := by
    have hge := expectedCost_sub_optimal_ge hρ hb hq hr hγ0 hγ1 hδ hδ2 hδ_lt.le hopt (htraj 0).1
    have hP_pos := riccatiCoeff_pos (a := a) hb hq hr hγ0
    have hmin_pos := hρ.minSecondMoment_pos
    have hc_nn : 0 ≤ (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq :=
      mul_nonneg (add_nonneg hr.le (mul_nonneg (mul_nonneg hγ0.le (sq_nonneg b)) hP_pos.le))
        hmin_pos.le
    exact (mul_nonneg hc_nn (sq_nonneg _)).trans hge
  have hΔ_max_nn : 0 ≤ Δ_max := hΔ₀_nn.trans hΔ₀_le
  have hg_norm_le (k : ℕ) : ‖g k‖ ≤ Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k := by
    have h1 := policyGrad_norm_sq_le_gradUpperConst hρ hb hq hr hγ0 hγ1 hδ hδ2 hδ_lt.le hopt
      hL0.le hLip (htraj k).1
    have h2 : Δ k ≤ Δ_max * ρ_m ^ k := by
      calc
        Δ k ≤ ρ_m ^ k * Δ 0 := (htraj k).2.2.1
        _ ≤ ρ_m ^ k * Δ_max := mul_le_mul_of_nonneg_left hΔ₀_le (pow_nonneg hρ_nn k)
        _ = Δ_max * ρ_m ^ k := mul_comm _ _
    have hsq : ‖g k‖ ^ 2 ≤ (Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hC_grad_pos.le hΔ_max_nn), ← pow_mul, mul_comm k 2,
        pow_mul, Real.sq_sqrt hρ_nn]
      calc
        ‖g k‖ ^ 2 ≤ C_grad * Δ k := h1
        _ ≤ C_grad * (Δ_max * ρ_m ^ k) := mul_le_mul_of_nonneg_left h2 hC_grad_pos.le
        _ = C_grad * Δ_max * ρ_m ^ k := by ring
    have hrhs_nn : 0 ≤ Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k :=
      mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) k)
    exact (Real.sqrt_sq (norm_nonneg (g k))).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn))
  let stepNorm : ℕ → ℝ := fun k ↦
    Real.sqrt (∑ j : Fin m, ((w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2))
  have hstep_le (k : ℕ) :
      stepNorm k ≤ Real.sqrt G_star * η * Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k := by
    have hterm (j : Fin m) :
        (w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2 ≤
          η ^ 2 * ‖g k‖ ^ 2 * (w k j ^ 2 + v k j ^ 2) :=
      reluGradStep_sq_le (a := a) (b := b) (q := q) (r := r) (γ := γ)
        (σ₁Sq := σ₁Sq) (σ₂Sq := σ₂Sq) (K₀ := K₀) (η := η) (w k) (v k) j
    have hsum_sq :
        ∑ j : Fin m, ((w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2) ≤
          (Real.sqrt G_star * η * Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k) ^ 2 := by
      have h1 :
          ∑ j : Fin m, ((w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2) ≤
            η ^ 2 * ‖g k‖ ^ 2 * G_star := by
        calc
          ∑ j : Fin m, ((w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2)
              ≤ ∑ j : Fin m, (η ^ 2 * ‖g k‖ ^ 2 * (w k j ^ 2 + v k j ^ 2)) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
          _ = η ^ 2 * ‖g k‖ ^ 2 * ∑ j : Fin m, (w k j ^ 2 + v k j ^ 2) := by
                rw [← Finset.mul_sum]
          _ ≤ η ^ 2 * ‖g k‖ ^ 2 * G_star :=
                mul_le_mul_of_nonneg_left (htraj k).2.1 (mul_nonneg (sq_nonneg η) (sq_nonneg ‖g k‖))
      have h2 : η ^ 2 * ‖g k‖ ^ 2 * G_star ≤
          η ^ 2 * (Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k) ^ 2 * G_star := by
        have hg_sq : ‖g k‖ ^ 2 ≤ (Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hg_norm_le k) 2
        gcongr
      calc
        ∑ j : Fin m, ((w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2)
            ≤ η ^ 2 * (Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k) ^ 2 * G_star :=
              h1.trans h2
        _ = (Real.sqrt G_star * η * Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k) ^ 2 := by
              simp only [mul_pow, Real.sq_sqrt hG_star_pos.le]
              ring
    have hrhs_nn : 0 ≤ Real.sqrt G_star * η * Real.sqrt (C_grad * Δ_max) * (Real.sqrt ρ_m) ^ k :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg G_star) hη0)
        (Real.sqrt_nonneg (C_grad * Δ_max))) (pow_nonneg (Real.sqrt_nonneg ρ_m) k)
    exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq hrhs_nn)
  have hs1 : Real.sqrt ρ_m < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hρ_nn hρ_lt_one
  have hgeom_summ :
      Summable (fun k : ℕ ↦
        (Real.sqrt G_star * η * Real.sqrt (C_grad * Δ_max)) * (Real.sqrt ρ_m) ^ k) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg ρ_m) hs1).mul_left _
  have hstep_summ : Summable stepNorm :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
      (fun k ↦ (hstep_le k).trans_eq (by ring)) hgeom_summ
  set c_opt := (r + γ * b ^ 2 * riccatiCoeff a b q r γ) * minSecondMoment σ₁Sq σ₂Sq
  have hnorm_sq_lim : Tendsto (fun k : ℕ ↦ ‖μ k - μ_opt‖ ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (ρ_m ^ k * Δ 0) / c_opt) atTop (𝓝 ((0 * Δ 0) / c_opt)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt_one).mul_const (Δ 0)).div_const c_opt
    rw [zero_mul, zero_div] at hpow
    exact squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ (htraj k).2.2.2) hpow
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖μ k - μ_opt‖) atTop (𝓝 0) := by
    have hsqrt := hnorm_sq_lim.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hμ_opt : Tendsto μ atTop (𝓝 μ_opt) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
  exact ⟨hstep_summ, exists_limit_of_summable_stepNorm hstep_summ hμ_opt⟩

end Papers.arxiv_2604_22138
