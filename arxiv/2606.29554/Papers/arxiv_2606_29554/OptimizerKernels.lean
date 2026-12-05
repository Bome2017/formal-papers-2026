module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2606_29554.RegularAndLifted
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AdamW Impulse-Weight Kernel, Momentum Buffering, and Matched-Clock Scaling

Formalization of Sections 2–3 (AdamW replay, fixed-$\beta$ momentum versus heavy-ball,
frozen-$P$ impulse kernel `W_{r,K}^{(s,\beta)}`, Proposition 2, and matched-clock flattening)
and Appendices A.3–A.4 of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`).

## Main declarations

- `Papers.arxiv_2606_29554.momentumImpulseWeight`,
  `Papers.arxiv_2606_29554.momentumWarmWeight`,
  `Papers.arxiv_2606_29554.frozenMomentumDisp_eq`,
  `Papers.arxiv_2606_29554.heavyBallDisp`,
  `Papers.arxiv_2606_29554.one_sub_beta_smul_heavyBallDisp`,
  `Papers.arxiv_2606_29554.heavyBallImpulseWeight`,
  `Papers.arxiv_2606_29554.heavyBallDisp_eq`, and
  `Papers.arxiv_2606_29554.heavyBall_matchedDecay_quotient_tendsto`: Exact frozen-parameter
  first-order coefficients for fixed-$\beta$ normalized momentum and unnormalized heavy-ball, and
  non-flattening of heavy-ball under `\beta = e^{-a \eta}` (`sections/02_setup.tex:77-88`).
- `Papers.arxiv_2606_29554.adamWKernel` and `Papers.arxiv_2606_29554.adamWWarmCoeff`:
  Frozen-preconditioner AdamW impulse-weight kernel `W_{r,K}^{(s,\beta)}` and warmed-buffer
  coefficient `A_T^{(s,\beta)}` (`eq:W-kernel`).
- `Papers.arxiv_2606_29554.adamWKernel_pos` and
  `Papers.arxiv_2606_29554.adamWKernel_strictAnti`: Positivity and strict monotonicity in
  position `r` for `0 < \beta < 1`.
- `Papers.arxiv_2606_29554.frozenPFirstCoeff`,
  `Papers.arxiv_2606_29554.frozenP_first_order_expansion`,
  `Papers.arxiv_2606_29554.frozenP_balanced_contrast`,
  `Papers.arxiv_2606_29554.normalizedContrastCoeff`, and
  `Papers.arxiv_2606_29554.normalizedContrastCoeff_pos`: Frozen-$P$ first-order coefficient,
  balanced block contrast, and dimensionless coefficient `c_{K,s,\beta}`
  (`prop:first-order-kernel`, `eq:c1-word`, `eq:balanced-c1`, `eq:c-normalized`).
- `Papers.arxiv_2606_29554.adamWCoordUpdate` and
  `Papers.arxiv_2606_29554.adamWCoordUpdate_lip`: Coordinatewise Lipschitz regularity
  of the AdamW update map on the positive de-biased second-moment region
  (`sections/02_setup.tex:63-75`).
- `Papers.arxiv_2606_29554.matchedClockWeight`,
  `Papers.arxiv_2606_29554.matchedClockWeight_isBigO`,
  `Papers.arxiv_2606_29554.matchedClockExactKernel`,
  `Papers.arxiv_2606_29554.matchedClockExactKernel_eq_adamWKernel_of_mul`,
  `Papers.arxiv_2606_29554.matchedClockExactKernel_isBigO`, and
  `Papers.arxiv_2606_29554.matchedClockExactKernel_sub_matchedClockWeight`: Exact and
  constant-denominator matched-clock impulse weights, `O(\eta)` scaling as `\eta \to 0^+`,
  and `O(\eta^2)` approximation (`sections/03_first_order.tex:58-60`, Appendix A.3).

## Source correspondence

- `sections/02_setup.tex`: AdamW replay (`lines 63-75`), fixed-$\beta$ momentum and heavy-ball
  (`lines 77-87`).
- `sections/03_first_order.tex`: , ,
  , , , matched-clock
  restoration (`lines 58-60`).
- `appendix/A_proofs.tex`: Frozen-$P$ first-order kernel derivation (`lines 136-150`) and
  matched-clock kernel expansion (`lines 94-110`, `143-156`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Finset

section FixedBetaMomentum

variable {Domain : Type*} {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]

/-- Impulse weight `1 - \beta^{K - r}` (`0`-indexed `0 \le r < K`) for fixed-$\beta$ normalized
momentum `m^+ = \beta m + (1 - \beta) g_D(\theta)`, `\theta^+ = \theta - \eta m^+`
(`sections/02_setup.tex:84`). -/
def momentumImpulseWeight (β : ℝ) (r K : ℕ) : ℝ :=
  1 - β ^ (K - r)

theorem momentumImpulseWeight_def (β : ℝ) (r K : ℕ) :
    momentumImpulseWeight β r K = 1 - β ^ (K - r) := by
  rfl

/-- Warmed-buffer weight `\sum_{t=1}^K \beta^t` for fixed-$\beta$ momentum. -/
def momentumWarmWeight (β : ℝ) (K : ℕ) : ℝ :=
  ∑ t ∈ Finset.range K, β ^ (t + 1)

theorem momentumWarmWeight_def (β : ℝ) (K : ℕ) :
    momentumWarmWeight β K = ∑ t ∈ Finset.range K, β ^ (t + 1) := by
  rfl

/-- Frozen-parameter momentum recurrence `m_{t+1} = \beta m_t + (1 - \beta) g_{w_t}`. -/
def frozenMomentumStep (g : Domain → Θ) (β : ℝ) : List Domain → Θ → Θ
  | [], m => m
  | D :: w, m => frozenMomentumStep g β w (β • m + (1 - β) • g D)

theorem frozenMomentumStep_nil (g : Domain → Θ) (β : ℝ) (m : Θ) :
    frozenMomentumStep g β [] m = m := by
  rfl

theorem frozenMomentumStep_cons (g : Domain → Θ) (β : ℝ) (D : Domain) (w : List Domain) (m : Θ) :
    frozenMomentumStep g β (D :: w) m = frozenMomentumStep g β w (β • m + (1 - β) • g D) := by
  rfl

/-- Cumulative first-order displacement `-\sum_{t=1}^K m_t` of fixed-$\beta$ momentum along `w`. -/
def frozenMomentumDisp (g : Domain → Θ) (β : ℝ) : List Domain → Θ → Θ
  | [], _ => 0
  | D :: w, m =>
    let m' := β • m + (1 - β) • g D
    (-m') + frozenMomentumDisp g β w m'

theorem frozenMomentumDisp_nil (g : Domain → Θ) (β : ℝ) (m : Θ) :
    frozenMomentumDisp g β [] m = 0 := by
  rfl

theorem frozenMomentumDisp_cons (g : Domain → Θ) (β : ℝ) (D : Domain) (w : List Domain) (m : Θ) :
    frozenMomentumDisp g β (D :: w) m =
      (-(β • m + (1 - β) • g D)) + frozenMomentumDisp g β w (β • m + (1 - β) • g D) := by
  rfl

/-- Closed-form unrolling of the frozen-parameter momentum buffer (`appendix/A_proofs.tex:143`):
`m_K = \beta^K m_0 + (1 - \beta) \sum_{r : Fin K} \beta^{K - 1 - r} g_{w_r}`. -/
theorem frozenMomentumStep_eq (g : Domain → Θ) (β : ℝ) (m₀ : Θ) (w : List Domain) :
    frozenMomentumStep g β w m₀ =
      (β ^ w.length) • m₀ +
        (1 - β) • ∑ r : Fin w.length, (β ^ (w.length - 1 - r.1)) • g w[r] := by
  induction w generalizing m₀ with
  | nil => simp [frozenMomentumStep]
  | cons D w ih =>
    simp only [frozenMomentumStep, List.length_cons, ih, Fin.sum_univ_succ, Fin.getElem_fin,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_sub_cancel, Nat.sub_zero, smul_add, smul_smul, Finset.smul_sum]
    have hpow : β ^ w.length * β = β ^ (w.length + 1) := by ring
    have hpow2 : β ^ w.length * (1 - β) = (1 - β) * β ^ w.length := by ring
    have hidx : ∑ x : Fin w.length, ((1 - β) * β ^ (w.length - (x.1 + 1))) • g w[x.1] =
        ∑ x : Fin w.length, ((1 - β) * β ^ (w.length - 1 - x.1)) • g w[x.1] := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : w.length - (x.1 + 1) = w.length - 1 - x.1 := by omega
      rw [hx]
    rw [hpow, hpow2, hidx]
    abel

/-- **Fixed-$\beta$ momentum first-order coefficient** (`sections/02_setup.tex:84`):
`C_1^{\mathrm{mom}}(w) =`
`-(\sum_{t=1}^K \beta^t) m_0 - \sum_{r : Fin K} (1 - \beta^{K - r}) g_{w_r}`. -/
theorem frozenMomentumDisp_eq (g : Domain → Θ) (β : ℝ) (m₀ : Θ) (w : List Domain) :
    frozenMomentumDisp g β w m₀ =
      -(momentumWarmWeight β w.length) • m₀ -
        ∑ r : Fin w.length, (momentumImpulseWeight β r.1 w.length) • g w[r] := by
  induction w generalizing m₀ with
  | nil => simp [frozenMomentumDisp, momentumWarmWeight]
  | cons D w ih =>
    rw [frozenMomentumDisp, ih]
    have hwarm_eq : momentumWarmWeight β (w.length + 1) =
        β + ∑ t ∈ Finset.range w.length, β ^ (t + 1 + 1) := by
      unfold momentumWarmWeight
      rw [Finset.sum_range_succ', Nat.add_zero, pow_one, add_comm]
    have hwarm : (momentumWarmWeight β w.length) * β + β =
        momentumWarmWeight β (w.length + 1) := by
      rw [hwarm_eq]
      unfold momentumWarmWeight
      rw [Finset.sum_mul]
      have hterm : ∀ x ∈ Finset.range w.length, β ^ (x + 1) * β = β ^ (x + 1 + 1) := by
        intro x _
        ring
      rw [Finset.sum_congr rfl hterm]; ring
    have hcoeff0 : (1 - β) + (momentumWarmWeight β w.length) * (1 - β) =
        momentumImpulseWeight β 0 (w.length + 1) := by
      unfold momentumWarmWeight momentumImpulseWeight
      have hgeom : (∑ t ∈ Finset.range w.length, β ^ (t + 1)) * (1 - β) =
          β - β ^ (w.length + 1) := by
        rw [Finset.sum_mul]
        have hterm : ∀ t ∈ Finset.range w.length, β ^ (t + 1) * (1 - β) =
            β ^ (t + 1) - β ^ (t + 2) := fun t _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun t => β ^ (t + 1)) w.length]
        simp [pow_succ']
      rw [Nat.sub_zero]
      linarith
    have hsum_rhs : ∑ r : Fin (D :: w).length,
          (momentumImpulseWeight β r.1 (D :: w).length) • g (D :: w)[r] =
        (momentumImpulseWeight β 0 (w.length + 1)) • g D +
          ∑ i : Fin w.length, (momentumImpulseWeight β i.1 w.length) • g w[i.1] := by
      change (∑ r : Fin (w.length + 1),
        (momentumImpulseWeight β r.1 (w.length + 1)) • g (D :: w)[r.1]) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, momentumImpulseWeight, Nat.succ_sub_succ_eq_sub]
    have hwarm_len : momentumWarmWeight β (D :: w).length =
        momentumWarmWeight β (w.length + 1) := rfl
    rw [hwarm_len, hsum_rhs, ← hwarm, ← hcoeff0]
    simp only [smul_add, neg_add_rev, add_smul, smul_smul, neg_smul, neg_mul]
    abel

/-- Unnormalized heavy-ball first-order displacement
(`v^+ = \beta v + g_D`, `\theta^+ = \theta - \eta v^+`, `sections/02_setup.tex:86`). -/
def heavyBallDisp (g : Domain → Θ) (β : ℝ) : List Domain → Θ → Θ
  | [], _ => 0
  | D :: w, v =>
    let v' := β • v + g D
    (-v') + heavyBallDisp g β w v'

theorem heavyBallDisp_nil (g : Domain → Θ) (β : ℝ) (v : Θ) :
    heavyBallDisp g β [] v = 0 := by
  rfl

theorem heavyBallDisp_cons (g : Domain → Θ) (β : ℝ) (D : Domain) (w : List Domain) (v : Θ) :
    heavyBallDisp g β (D :: w) v = (-(β • v + g D)) + heavyBallDisp g β w (β • v + g D) := by
  rfl

/-- Relation between normalized fixed-$\beta$ momentum and unnormalized heavy-ball
(`sections/02_setup.tex:86`): `(1 - \beta) C_1^{\mathrm{HB}}(w) = C_1^{\mathrm{mom}}(w)` when
`m₀ = (1 - \beta) v₀`. -/
theorem one_sub_beta_smul_heavyBallDisp (g : Domain → Θ) (β : ℝ) (v₀ : Θ) (w : List Domain) :
    (1 - β) • heavyBallDisp g β w v₀ = frozenMomentumDisp g β w ((1 - β) • v₀) := by
  induction w generalizing v₀ with
  | nil => simp [heavyBallDisp, frozenMomentumDisp]
  | cons D w ih =>
    have hstep : (1 - β) • (β • v₀ + g D) = β • ((1 - β) • v₀) + (1 - β) • g D := by
      rw [smul_add, smul_smul, smul_smul, mul_comm (1 - β) β]
    simp only [heavyBallDisp, frozenMomentumDisp, smul_add, smul_neg, ih, hstep]

/-- Unnormalized heavy-ball impulse weight
`W_{r,K}^{\mathrm{HB}}(\beta) = \sum_{t=r}^{K-1} \beta^{t - r}` (`sections/02_setup.tex:86,88`). -/
def heavyBallImpulseWeight (β : ℝ) (r K : ℕ) : ℝ :=
  ∑ t ∈ Finset.Ico r K, β ^ (t - r)

theorem heavyBallImpulseWeight_def (β : ℝ) (r K : ℕ) :
    heavyBallImpulseWeight β r K = ∑ t ∈ Finset.Ico r K, β ^ (t - r) := by
  rfl

/-- Closed-form geometric sum for unnormalized heavy-ball impulse weights (`\beta \neq 1`,
`r \le K`): `W_{r,K}^{\mathrm{HB}}(\beta) = (1 - \beta^{K - r}) / (1 - \beta)`. -/
theorem heavyBallImpulseWeight_eq_div {β : ℝ} (hβ : β ≠ 1) {r K : ℕ} (hrK : r ≤ K) :
    heavyBallImpulseWeight β r K = (1 - β ^ (K - r)) / (1 - β) := by
  unfold heavyBallImpulseWeight
  have hshift : ∑ t ∈ Finset.Ico r K, β ^ (t - r) = ∑ j ∈ Finset.range (K - r), β ^ j := by
    refine Finset.sum_bij (fun t _ => t - r) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
    · intro t₁ ht₁ t₂ ht₂ h12; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
    · intro j hj; have hlt := Finset.mem_range.mp hj
      exact ⟨j + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hshift, geom_sum_eq hβ, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- **Unnormalized heavy-ball first-order coefficient** (`sections/02_setup.tex:86`):
`C_1^{\mathrm{HB}}(w) =`
`-(\sum_{t=1}^K \beta^t) v_0 - \sum_{r : Fin K} W_{r,K}^{\mathrm{HB}}(\beta) g_{w_r}`. -/
theorem heavyBallDisp_eq (g : Domain → Θ) (β : ℝ) (v₀ : Θ) (w : List Domain) :
    heavyBallDisp g β w v₀ =
      -(momentumWarmWeight β w.length) • v₀ -
        ∑ r : Fin w.length, (heavyBallImpulseWeight β r.1 w.length) • g w[r] := by
  induction w generalizing v₀ with
  | nil => simp [heavyBallDisp, momentumWarmWeight]
  | cons D w ih =>
    rw [heavyBallDisp, ih]
    have hwarm_eq : momentumWarmWeight β (w.length + 1) =
        β + ∑ t ∈ Finset.range w.length, β ^ (t + 1 + 1) := by
      unfold momentumWarmWeight
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hwarm : β • v₀ + (momentumWarmWeight β w.length) • (β • v₀) =
        (momentumWarmWeight β (w.length + 1)) • v₀ := by
      rw [smul_smul, ← add_smul, hwarm_eq]
      congr 1
      unfold momentumWarmWeight
      rw [Finset.sum_mul]
      have hterm : ∀ x ∈ Finset.range w.length, β ^ (x + 1) * β = β ^ (x + 1 + 1) := by
        intro x _
        ring
      rw [Finset.sum_congr rfl hterm]
    have hcoeff0 : 1 + momentumWarmWeight β w.length =
        heavyBallImpulseWeight β 0 (w.length + 1) := by
      unfold momentumWarmWeight heavyBallImpulseWeight
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ w.length), Nat.sub_zero, pow_zero]
      congr 1
      refine Finset.sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_range] at ht
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro t₁ _ t₂ _ h12; omega
      · intro t ht; simp only [Finset.mem_Ico] at ht
        exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; simp
    have hsum_rhs : ∑ r : Fin (D :: w).length,
          (heavyBallImpulseWeight β r.1 (D :: w).length) • g (D :: w)[r] =
        (heavyBallImpulseWeight β 0 (w.length + 1)) • g D +
          ∑ i : Fin w.length, (heavyBallImpulseWeight β i.1 w.length) • g w[i.1] := by
      change (∑ r : Fin (w.length + 1),
        (heavyBallImpulseWeight β r.1 (w.length + 1)) • g (D :: w)[r.1]) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      unfold heavyBallImpulseWeight
      refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Ico] at ht
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro t₁ ht₁ t₂ ht₂ h12; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
      · intro t ht; simp only [Finset.mem_Ico] at ht
        exact ⟨t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; simp only [Finset.mem_Ico] at ht
        rw [show t - 1 - i.1 = t - (i.1 + 1) by omega]
    have hwarm_len : momentumWarmWeight β (D :: w).length =
        momentumWarmWeight β (w.length + 1) := rfl
    rw [hwarm_len, hsum_rhs, ← hcoeff0, add_smul, one_smul]
    simp only [smul_add, neg_add_rev, neg_smul]
    rw [← hwarm]
    simp only [neg_add_rev]
    abel

/-- **Raw heavy-ball non-flattening under decay scaling** (`sections/02_setup.tex:88`):
Under `\beta = e^{-a \eta}` alone without `(1 - \beta)` normalization, each heavy-ball impulse
weight converges to `K - r` as `\eta \to 0` rather than shrinking as `O(\eta)`. -/
theorem heavyBallImpulseWeight_matchedDecay_tendsto (a : ℝ) (r K : ℕ) :
    Tendsto (fun η : ℝ => heavyBallImpulseWeight (Real.exp (-a * η)) r K) (nhds (0 : ℝ))
      (nhds ((Finset.Ico r K).card : ℝ)) := by
  unfold heavyBallImpulseWeight
  have hsum : ∀ s : Finset ℕ,
      Tendsto (fun η : ℝ => ∑ t ∈ s, (Real.exp (-a * η)) ^ (t - r)) (nhds (0 : ℝ))
        (nhds (s.card : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a' s ha' ih =>
      simp only [Finset.sum_insert ha', ha', not_false_eq_true, Finset.card_insert_of_notMem,
        Nat.cast_add, Nat.cast_one]
      rw [add_comm (s.card : ℝ) 1]
      have hterm : Tendsto (fun η : ℝ => (Real.exp (-a * η)) ^ (a' - r)) (nhds (0 : ℝ))
          (nhds (1 : ℝ)) := by
        have hmul : Tendsto (fun η : ℝ => -a * η) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
          have h1 : Tendsto (fun η : ℝ => a * η) (nhds (0 : ℝ)) (nhds 0) := by
            simpa using (tendsto_const_nhds (x := a)).mul
              (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0))
          simpa [neg_mul] using h1.neg
        simpa using ((Real.continuous_exp.tendsto 0).comp hmul).pow (a' - r)
      exact hterm.add ih
  exact hsum (Finset.Ico r K)

/-- **Raw heavy-ball non-flattening closed-form limit** (`sections/02_setup.tex:88`):
For `a > 0` and `r \le K`, the ratio `(1 - e^{-a \eta (K - r)}) / (1 - e^{-a \eta})`
converges to `K - r` as `\eta \to 0` (`\eta \ne 0`), canceling the `O(\eta)` flattening of
`1 - \beta^{K - r}` via the `1 / (1 - \beta)` heavy-ball gain. -/
theorem heavyBall_matchedDecay_quotient_tendsto {a : ℝ} (ha : 0 < a) {r K : ℕ} (hrK : r ≤ K) :
    Tendsto
      (fun η : ℝ => (1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ))) / (1 - Real.exp (-a * η)))
      (nhdsWithin 0 ({0}ᶜ)) (nhds ((K - r : ℕ) : ℝ)) := by
  have hlim : Tendsto (fun η : ℝ => heavyBallImpulseWeight (Real.exp (-a * η)) r K)
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds ((K - r : ℕ) : ℝ)) := by
    have hcard : ((Finset.Ico r K).card : ℝ) = ((K - r : ℕ) : ℝ) := by rw [Nat.card_Ico]
    rw [← hcard]
    exact (heavyBallImpulseWeight_matchedDecay_tendsto a r K).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : η ≠ 0)
  have hne : Real.exp (-a * η) ≠ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_injective.ne (mul_ne_zero (neg_ne_zero.mpr ha.ne') hη)
  rw [heavyBallImpulseWeight_eq_div hne hrK]
  congr 2
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end FixedBetaMomentum

section FrozenPAdamW

variable {Domain : Type*}

/-- Frozen-preconditioner AdamW impulse-weight kernel (`eq:W-kernel`):
`W_{r,K}^{(s,\beta)} = (1 - \beta) \sum_{t=r}^{K-1} \frac{\beta^{t - r}}{1 - \beta^{s + t + 1}}`
(for `0`-indexed `0 \le r < K`, corresponding to `1`-indexed `r + 1 \in \{1, \dots, K\}`). -/
noncomputable def adamWKernel (s : ℕ) (β : ℝ) (r K : ℕ) : ℝ :=
  (1 - β) * ∑ t ∈ Finset.Ico r K, β ^ (t - r) / (1 - β ^ (s + t + 1))

theorem adamWKernel_def (s : ℕ) (β : ℝ) (r K : ℕ) :
    adamWKernel s β r K =
      (1 - β) * ∑ t ∈ Finset.Ico r K, β ^ (t - r) / (1 - β ^ (s + t + 1)) := by
  rfl

/-- Warmed-buffer coefficient `A_T^{(s,\beta)} = \sum_{q=1}^T \frac{\beta^q}{1 - \beta^{s+q}}`
(`sections/03_first_order.tex:9`). -/
noncomputable def adamWWarmCoeff (s : ℕ) (β : ℝ) (T : ℕ) : ℝ :=
  ∑ q ∈ Finset.range T, β ^ (q + 1) / (1 - β ^ (s + q + 1))

theorem adamWWarmCoeff_def (s : ℕ) (β : ℝ) (T : ℕ) :
    adamWWarmCoeff s β T = ∑ q ∈ Finset.range T, β ^ (q + 1) / (1 - β ^ (s + q + 1)) := by
  rfl

/-- Positivity of `W_{r,K}^{(s,\beta)}` for `0 < \beta < 1` and `r < K`. -/
theorem adamWKernel_pos {s r K : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hrK : r < K) :
    0 < adamWKernel s β r K := by
  unfold adamWKernel
  refine mul_pos (sub_pos.mpr hβ1) ?_
  refine Finset.sum_pos (fun t _ => ?_) ⟨r, Finset.left_mem_Ico.mpr hrK⟩
  refine div_pos (pow_pos hβ0 _) (sub_pos.mpr ?_)
  exact pow_lt_one₀ hβ0.le hβ1 (by omega)

/-- Strict monotonicity of the AdamW kernel in position (`sections/03_first_order.tex:31`,
`appendix/A_proofs.tex:122`): for `0 < \beta < 1` and `r + 1 < K`,
`W_{r+1, K}^{(s,\beta)} < W_{r, K}^{(s,\beta)}`. -/
theorem adamWKernel_succ_lt {s r K : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hrK : r + 1 < K) :
    adamWKernel s β (r + 1) K < adamWKernel s β r K := by
  unfold adamWKernel
  refine mul_lt_mul_of_pos_left ?_ (sub_pos.mpr hβ1)
  let d : ℕ → ℝ := fun t => 1 / (1 - β ^ (s + t + 1))
  have hd_pos : ∀ t, 0 < d t := fun t =>
    one_div_pos.mpr (sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (by omega)))
  have hd_anti : ∀ t, d (t + 1) < d t := by
    intro t
    dsimp [d]
    refine one_div_lt_one_div_of_lt (sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (by omega))) ?_
    have : β ^ (s + (t + 1) + 1) < β ^ (s + t + 1) :=
      pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 (by omega)
    linarith
  have hreidx : ∑ t ∈ Finset.Ico (r + 1) K, β ^ (t - (r + 1)) / (1 - β ^ (s + t + 1)) =
      ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) * d (t + 1) := by
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
    · intro t₁ ht₁ t₂ ht₂ h; simp only [Finset.mem_Ico] at ht₁ ht₂; omega
    · intro u hu; simp only [Finset.mem_Ico] at hu
      exact ⟨u + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have ht1 : r + 1 ≤ t := (Finset.mem_Ico.mp ht).1
      have h1 : t - 1 + 1 = t := by omega
      have h2 : t - 1 - r = t - (r + 1) := by omega
      dsimp [d]
      rw [h1, h2]
      ring
  have hIco_r : Finset.Ico r K = insert (K - 1) (Finset.Ico r (K - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : K - 1 ∉ Finset.Ico r (K - 1) := by simp
  have hsum_eq : ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) / (1 - β ^ (s + t + 1)) =
      ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) * d t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [d]; ring
  have hlast : β ^ (K - 1 - r) / (1 - β ^ (s + (K - 1) + 1)) = β ^ (K - 1 - r) * d (K - 1) := by
    dsimp [d]; ring
  have hdiff : ∑ t ∈ Finset.Ico r K, β ^ (t - r) / (1 - β ^ (s + t + 1)) -
      ∑ t ∈ Finset.Ico (r + 1) K, β ^ (t - (r + 1)) / (1 - β ^ (s + t + 1)) =
      ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) * (d t - d (t + 1)) +
        β ^ (K - 1 - r) * d (K - 1) := by
    rw [hreidx, hIco_r, Finset.sum_insert hnotmem, hsum_eq, hlast]
    have hsub : ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) * d t -
        ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) * d (t + 1) =
        ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) * (d t - d (t + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    linarith
  have hpos_diff : 0 < ∑ t ∈ Finset.Ico r (K - 1), β ^ (t - r) * (d t - d (t + 1)) +
      β ^ (K - 1 - r) * d (K - 1) := by
    refine add_pos_of_nonneg_of_pos ?_ (mul_pos (pow_pos hβ0 _) (hd_pos (K - 1)))
    exact Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hβ0.le _) (sub_pos.mpr (hd_anti t)).le
  linarith

/-- Strict antitone property of `adamWKernel s β · K` on `Fin K`. -/
theorem adamWKernel_strictAnti {s K : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    StrictAntiOn (fun r : ℕ => adamWKernel s β r K) {r : ℕ | r < K} := by
  intro a ha b hb hab
  induction hab with
  | refl => exact adamWKernel_succ_lt hβ0 hβ1 hb
  | step h ih => exact lt_trans (adamWKernel_succ_lt hβ0 hβ1 hb) (ih (Nat.lt_of_succ_lt hb))

/-- Frozen-preconditioner first-order coefficient `C_1(w)` (`eq:c1-word`):
`C_1(w) = -A_K^{(s,\beta)} P_0 m_0 - \sum_{r : Fin K} W_{r,K}^{(s,\beta)} P_0 g_{w_r}`. -/
noncomputable def frozenPFirstCoeff {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) (m₀ : Θ) (w : List Domain) : Θ :=
  -(adamWWarmCoeff s β w.length) • (P₀ m₀) -
    ∑ r : Fin w.length, (adamWKernel s β r.1 w.length) • (P₀ (g w[r]))

theorem frozenPFirstCoeff_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) (m₀ : Θ) (w : List Domain) :
    frozenPFirstCoeff P₀ g s β m₀ w =
      -(adamWWarmCoeff s β w.length) • (P₀ m₀) -
        ∑ r : Fin w.length, (adamWKernel s β r.1 w.length) • (P₀ (g w[r])) := by
  rfl

/-- Unrolled frozen-preconditioner AdamW trajectory (`appendix/A_proofs.tex:137-149`):
`-\sum_{t=0}^{K-1} \frac{1}{1 - \beta^{s + t + 1}} P_0 m_{t+1}` equals `frozenPFirstCoeff`. -/
noncomputable def frozenPUnrolledDisp {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) : List Domain → Θ → Θ
  | [], _ => 0
  | D :: w, m =>
    let m' := β • m + (1 - β) • g D
    (-(1 / (1 - β ^ (s + 1)))) • (P₀ m') + frozenPUnrolledDisp P₀ g (s + 1) β w m'

theorem frozenPUnrolledDisp_nil {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) (m : Θ) :
    frozenPUnrolledDisp P₀ g s β [] m = 0 := by
  rfl

theorem frozenPUnrolledDisp_cons {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ)
    (D : Domain) (w : List Domain) (m : Θ) :
    frozenPUnrolledDisp P₀ g s β (D :: w) m =
      (-(1 / (1 - β ^ (s + 1)))) • (P₀ (β • m + (1 - β) • g D)) +
        frozenPUnrolledDisp P₀ g (s + 1) β w (β • m + (1 - β) • g D) := by
  rfl

/-- **Proposition 2 (part 1)** (`prop:first-order-kernel`, `eq:c1-word`,
`appendix/A_proofs.tex:136-149`):
Unrolling the first-moment buffer with frozen preconditioner `P₀` yields `frozenPFirstCoeff`. -/
theorem frozenP_first_order_expansion {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) (m₀ : Θ) (w : List Domain) :
    frozenPUnrolledDisp P₀ g s β w m₀ = frozenPFirstCoeff P₀ g s β m₀ w := by
  induction w generalizing s m₀ with
  | nil => simp [frozenPUnrolledDisp, frozenPFirstCoeff, adamWWarmCoeff]
  | cons D w ih =>
    rw [frozenPUnrolledDisp, ih]
    rw [frozenPFirstCoeff, frozenPFirstCoeff]
    have hPm : P₀ (β • m₀ + (1 - β) • g D) = β • P₀ m₀ + (1 - β) • P₀ (g D) := by
      rw [map_add, map_smul, map_smul]
    have hwarm_rhs : adamWWarmCoeff s β (w.length + 1) =
        β / (1 - β ^ (s + 1)) +
          ∑ q ∈ Finset.range w.length, β ^ (q + 1 + 1) / (1 - β ^ (s + (q + 1) + 1)) := by
      unfold adamWWarmCoeff
      rw [Finset.sum_range_succ', Nat.add_zero, pow_one, add_comm]
    have hwarm : (adamWWarmCoeff (s + 1) β w.length) * β + 1 / (1 - β ^ (s + 1)) * β =
        adamWWarmCoeff s β (w.length + 1) := by
      rw [hwarm_rhs]
      unfold adamWWarmCoeff
      rw [Finset.sum_mul]
      have hterm : ∀ q ∈ Finset.range w.length,
          β ^ (q + 1) / (1 - β ^ (s + 1 + q + 1)) * β =
          β ^ (q + 1 + 1) / (1 - β ^ (s + (q + 1) + 1)) := by
        intro q _
        have hs : s + 1 + q + 1 = s + (q + 1) + 1 := by omega
        rw [hs]; ring
      rw [Finset.sum_congr rfl hterm]; ring
    have hker0 : 1 / (1 - β ^ (s + 1)) * (1 - β) +
        (adamWWarmCoeff (s + 1) β w.length) * (1 - β) =
        adamWKernel s β 0 (w.length + 1) := by
      unfold adamWWarmCoeff adamWKernel
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ w.length), Nat.sub_self, pow_zero,
        Nat.add_zero, mul_add]
      congr 1
      · ring
      · rw [mul_comm (1 - β)]
        congr 1
        refine Finset.sum_bij (fun (q : ℕ) _ => q + 1) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_range] at hq
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro q₁ _ q₂ _ h; omega
        · intro t ht; simp only [Finset.mem_Ico] at ht
          exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro q _
          have hs : s + 1 + q + 1 = s + (q + 1) + 1 := by omega
          simp [hs]
    have hker_succ : ∀ i : Fin w.length,
        adamWKernel (s + 1) β i.1 w.length = adamWKernel s β (i.1 + 1) (w.length + 1) := by
      intro i
      unfold adamWKernel
      congr 1
      refine Finset.sum_bij (fun (t : ℕ) _ => t + 1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
      · intro t₁ _ t₂ _ h; omega
      · intro t ht; simp only [Finset.mem_Ico] at ht
        exact ⟨t - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _
        have hs : s + 1 + t + 1 = s + (t + 1) + 1 := by omega
        simp [hs]
    have hsum_rhs : ∑ r : Fin (D :: w).length,
          (adamWKernel s β r.1 (D :: w).length) • P₀ (g (D :: w)[r]) =
        (adamWKernel s β 0 (w.length + 1)) • P₀ (g D) +
          ∑ i : Fin w.length, (adamWKernel (s + 1) β i.1 w.length) • P₀ (g w[i.1]) := by
      change (∑ r : Fin (w.length + 1),
        (adamWKernel s β r.1 (w.length + 1)) • P₀ (g (D :: w)[r.1])) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, hker_succ]
    have hwarm_len : adamWWarmCoeff s β (D :: w).length = adamWWarmCoeff s β (w.length + 1) := rfl
    rw [hwarm_len, hsum_rhs, hPm, ← hwarm, ← hker0]
    simp only [smul_add, neg_add_rev, add_smul, smul_smul, neg_smul, neg_mul]
    abel

/-- Balanced-block kernel sum
`S_{2h, s, \beta} = \sum_{r < h} W_{r, 2h}^{(s,\beta)} - \sum_{h \le r < 2h} W_{r, 2h}^{(s,\beta)}`
(`eq:balanced-c1`). -/
noncomputable def balancedKernelSum (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  (∑ r ∈ Finset.range h, adamWKernel s β r (2 * h)) -
    (∑ r ∈ Finset.Ico h (2 * h), adamWKernel s β r (2 * h))

theorem balancedKernelSum_def (s : ℕ) (β : ℝ) (h : ℕ) :
    balancedKernelSum s β h =
      (∑ r ∈ Finset.range h, adamWKernel s β r (2 * h)) -
        (∑ r ∈ Finset.Ico h (2 * h), adamWKernel s β r (2 * h)) := by
  rfl

/-- Dimensionless normalized contrast coefficient
`c_{K,s,\beta} = \frac{(1 - \beta^{s+1}) S_{K,s,\beta}}{K(1 - \beta)}` for `K = 2h`
(`eq:c-normalized`). -/
noncomputable def normalizedContrastCoeff (s : ℕ) (β : ℝ) (h : ℕ) : ℝ :=
  ((1 - β ^ (s + 1)) * balancedKernelSum s β h) / ((2 * h : ℕ) * (1 - β))

theorem normalizedContrastCoeff_def (s : ℕ) (β : ℝ) (h : ℕ) :
    normalizedContrastCoeff s β h =
      ((1 - β ^ (s + 1)) * balancedKernelSum s β h) / ((2 * h : ℕ) * (1 - β)) := by
  rfl

private lemma frozenPFirstCoeff_range_sum {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) (m₀ : Θ) (d0 : Domain)
    (w : List Domain) :
    frozenPFirstCoeff P₀ g s β m₀ w =
      -(adamWWarmCoeff s β w.length) • (P₀ m₀) -
        ∑ r ∈ Finset.range w.length,
          (adamWKernel s β r w.length) • P₀ (g (w.getD r d0)) := by
  unfold frozenPFirstCoeff
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hget : w.getD r.1 d0 = w[r] := by simp [List.getD_eq_getElem?_getD]
  rw [hget]

/-- **Proposition 2 (part 2)** (`prop:first-order-kernel`, `eq:balanced-c1`):
For balanced blocks `A^h B^h` versus `B^h A^h` (`K = 2h`), the warmed-buffer term cancels and
`\langle g_E, C_1(A^h B^h) - C_1(B^h A^h) \rangle` equals
`S_{2h,s,\beta} \langle g_E, P_0(g_B - g_A) \rangle`. -/
theorem frozenP_balanced_contrast {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (g : Domain → Θ) (s : ℕ) (β : ℝ) (m₀ gE : Θ) (A B : Domain) (h : ℕ) :
    @inner ℝ Θ _ gE
      (frozenPFirstCoeff P₀ g s β m₀ (List.replicate h A ++ List.replicate h B) -
       frozenPFirstCoeff P₀ g s β m₀ (List.replicate h B ++ List.replicate h A)) =
      balancedKernelSum s β h * @inner ℝ Θ _ gE (P₀ (g B - g A)) := by
  let wAB := List.replicate h A ++ List.replicate h B
  let wBA := List.replicate h B ++ List.replicate h A
  have hlenAB : wAB.length = 2 * h := by simp [wAB]; omega
  have hlenBA : wBA.length = 2 * h := by simp [wBA]; omega
  have hdiff : frozenPFirstCoeff P₀ g s β m₀ wAB - frozenPFirstCoeff P₀ g s β m₀ wBA =
      (balancedKernelSum s β h) • (P₀ (g B - g A)) := by
    rw [frozenPFirstCoeff_range_sum P₀ g s β m₀ A wAB,
      frozenPFirstCoeff_range_sum P₀ g s β m₀ A wBA, hlenAB, hlenBA]
    have hIco : Finset.range (2 * h) = Finset.range h ∪ Finset.Ico h (2 * h) := by
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range h) (Finset.Ico h (2 * h)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_range] at hr1
      simp only [Finset.mem_Ico] at hr2
      omega
    have hfinAB : ∑ r ∈ Finset.range (2 * h),
          (adamWKernel s β r (2 * h)) • P₀ (g (wAB.getD r A)) =
        (∑ r ∈ Finset.range h, adamWKernel s β r (2 * h)) • P₀ (g A) +
          (∑ r ∈ Finset.Ico h (2 * h), adamWKernel s β r (2 * h)) • P₀ (g B) := by
      rw [hIco, Finset.sum_union hdisj]
      congr 1
      · have hA : ∀ r ∈ Finset.range h,
            (adamWKernel s β r (2 * h)) • P₀ (g (wAB.getD r A)) =
              (adamWKernel s β r (2 * h)) • P₀ (g A) := by
          intro r hr
          have hlt : r < h := Finset.mem_range.mp hr
          have hget : wAB.getD r A = A := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            have hltL : r < (List.replicate h A).length := by simpa using hlt
            simp [wAB, List.getElem_append_left hltL]
          rw [hget]
        rw [Finset.sum_congr rfl hA, ← Finset.sum_smul]
      · have hB : ∀ r ∈ Finset.Ico h (2 * h),
            (adamWKernel s β r (2 * h)) • P₀ (g (wAB.getD r A)) =
              (adamWKernel s β r (2 * h)) • P₀ (g B) := by
          intro r hr
          rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
          have hget : wAB.getD r A = B := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            have hgeL : (List.replicate h A).length ≤ r := by simpa using h1
            simp [wAB, List.getElem_append_right hgeL]
          rw [hget]
        rw [Finset.sum_congr rfl hB, ← Finset.sum_smul]
    have hfinBA : ∑ r ∈ Finset.range (2 * h),
          (adamWKernel s β r (2 * h)) • P₀ (g (wBA.getD r A)) =
        (∑ r ∈ Finset.range h, adamWKernel s β r (2 * h)) • P₀ (g B) +
          (∑ r ∈ Finset.Ico h (2 * h), adamWKernel s β r (2 * h)) • P₀ (g A) := by
      rw [hIco, Finset.sum_union hdisj]
      congr 1
      · have hB : ∀ r ∈ Finset.range h,
            (adamWKernel s β r (2 * h)) • P₀ (g (wBA.getD r A)) =
              (adamWKernel s β r (2 * h)) • P₀ (g B) := by
          intro r hr
          have hlt : r < h := Finset.mem_range.mp hr
          have hget : wBA.getD r A = B := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            have hltL : r < (List.replicate h B).length := by simpa using hlt
            simp [wBA, List.getElem_append_left hltL]
          rw [hget]
        rw [Finset.sum_congr rfl hB, ← Finset.sum_smul]
      · have hA : ∀ r ∈ Finset.Ico h (2 * h),
            (adamWKernel s β r (2 * h)) • P₀ (g (wBA.getD r A)) =
              (adamWKernel s β r (2 * h)) • P₀ (g A) := by
          intro r hr
          rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
          have hget : wBA.getD r A = A := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            have hgeL : (List.replicate h B).length ≤ r := by simpa using h1
            simp [wBA, List.getElem_append_right hgeL]
          rw [hget]
        rw [Finset.sum_congr rfl hA, ← Finset.sum_smul]
    rw [hfinAB, hfinBA]
    unfold balancedKernelSum
    rw [map_sub, sub_smul, smul_sub, smul_sub]
    abel
  rw [hdiff, inner_smul_right]

/-- Positivity of `S_{2h, s, \beta}` for `0 < \beta < 1` and `h \ge 1`: earlier positions carry
strictly larger impulse weights than later positions. -/
theorem balancedKernelSum_pos {s h : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hh : 1 ≤ h) :
    0 < balancedKernelSum s β h := by
  unfold balancedKernelSum
  rw [sub_pos]
  have hshift : ∑ r ∈ Finset.Ico h (2 * h), adamWKernel s β r (2 * h) =
      ∑ r ∈ Finset.range h, adamWKernel s β (r + h) (2 * h) := by
    refine Finset.sum_bij (fun r _ => r - h) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico] at hr; exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ h12; simp only [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro r hr; have hlt := Finset.mem_range.mp hr
      exact ⟨r + h, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      have hge := (Finset.mem_Ico.mp hr).1
      have hsub : r - h + h = r := by omega
      rw [hsub]
  rw [hshift]
  refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun r hr => ?_
  have hlt := Finset.mem_range.mp hr
  exact adamWKernel_strictAnti hβ0 hβ1 (Set.mem_ofPred.mpr (by omega))
    (Set.mem_ofPred.mpr (by omega)) (by omega)

/-- Positivity of the dimensionless contrast coefficient `c_{2h, s, \beta}` (`eq:c-normalized`)
when `0 < \beta < 1` and `1 \le h`. -/
theorem normalizedContrastCoeff_pos {s h : ℕ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hh : 1 ≤ h) :
    0 < normalizedContrastCoeff s β h := by
  unfold normalizedContrastCoeff
  have h1 : 0 < 1 - β ^ (s + 1) := sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero s))
  have h2 : 0 < balancedKernelSum s β h := balancedKernelSum_pos hβ0 hβ1 hh
  have h3 : (0 : ℝ) < (2 * h : ℕ) := by exact_mod_cast (by omega : 0 < 2 * h)
  have h4 : 0 < 1 - β := sub_pos.mpr hβ1
  positivity

/-- Coordinatewise AdamW preconditioner ratio
`u(m, v) = \frac{m / b}{\sqrt{v / c} + \epsilon}` (`sections/02_setup.tex:73`). -/
noncomputable def adamWCoordUpdate (b c ε m v : ℝ) : ℝ :=
  (m / b) / (Real.sqrt (v / c) + ε)

theorem adamWCoordUpdate_def (b c ε m v : ℝ) :
    adamWCoordUpdate b c ε m v = (m / b) / (Real.sqrt (v / c) + ε) := by
  rfl

/-- **AdamW smooth-region Lipschitz bound** (`sections/02_setup.tex:75`,
`appendix/A_proofs.tex:34`): Whenever `b > 0`, `c > 0`, `\epsilon \ge 0`, and
`v_1 / c, v_2 / c \ge \delta > 0`, `adamWCoordUpdate b c ε` satisfies the sharp
coordinatewise Lipschitz bound on that region. -/
theorem adamWCoordUpdate_lip {b c ε δ : ℝ} (hb : 0 < b) (hc : 0 < c) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (m₁ m₂ : ℝ) {v₁ v₂ : ℝ} (hv₁ : δ ≤ v₁ / c) (hv₂ : δ ≤ v₂ / c) :
    |adamWCoordUpdate b c ε m₁ v₁ - adamWCoordUpdate b c ε m₂ v₂| ≤
      (1 / (b * Real.sqrt δ)) * |m₁ - m₂| +
        (|m₁| / (2 * b * c * δ * Real.sqrt δ)) * |v₁ - v₂| := by
  let s₁ := Real.sqrt (v₁ / c) + ε
  let s₂ := Real.sqrt (v₂ / c) + ε
  have hsδ : Real.sqrt δ ≤ Real.sqrt (v₁ / c) := Real.sqrt_le_sqrt hv₁
  have hsδ₂ : Real.sqrt δ ≤ Real.sqrt (v₂ / c) := Real.sqrt_le_sqrt hv₂
  have hs₁_pos : Real.sqrt δ ≤ s₁ := by dsimp [s₁]; linarith
  have hs₂_pos : Real.sqrt δ ≤ s₂ := by dsimp [s₂]; linarith
  have hsrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hs1_gt : 0 < s₁ := lt_of_lt_of_le hsrt_pos hs₁_pos
  have hs2_gt : 0 < s₂ := lt_of_lt_of_le hsrt_pos hs₂_pos
  have hid : adamWCoordUpdate b c ε m₁ v₁ - adamWCoordUpdate b c ε m₂ v₂ =
      (m₁ - m₂) / (b * s₂) + (m₁ / b) * (s₂ - s₁) / (s₁ * s₂) := by
    rw [adamWCoordUpdate_def, adamWCoordUpdate_def]
    dsimp [s₁, s₂]
    have hb0 : b ≠ 0 := hb.ne'
    have h10 : Real.sqrt (v₁ / c) + ε ≠ 0 := by linarith
    have h20 : Real.sqrt (v₂ / c) + ε ≠ 0 := by linarith
    field_simp
    ring
  have hsqrt_diff : |s₂ - s₁| ≤ |v₁ - v₂| / (2 * c * Real.sqrt δ) := by
    have hs_eq : s₂ - s₁ = Real.sqrt (v₂ / c) - Real.sqrt (v₁ / c) := by dsimp [s₁, s₂]; ring
    have hconj : (Real.sqrt (v₂ / c) - Real.sqrt (v₁ / c)) *
        (Real.sqrt (v₂ / c) + Real.sqrt (v₁ / c)) = (v₂ - v₁) / c := by
      have hv1_nonneg : 0 ≤ v₁ / c := le_trans hδ.le hv₁
      have hv2_nonneg : 0 ≤ v₂ / c := le_trans hδ.le hv₂
      calc (Real.sqrt (v₂ / c) - Real.sqrt (v₁ / c)) *
            (Real.sqrt (v₂ / c) + Real.sqrt (v₁ / c))
          = Real.sqrt (v₂ / c) ^ 2 - Real.sqrt (v₁ / c) ^ 2 := by ring
        _ = v₂ / c - v₁ / c := by
            rw [Real.sq_sqrt hv2_nonneg, Real.sq_sqrt hv1_nonneg]
        _ = (v₂ - v₁) / c := by ring
    have hsum_ge : 2 * Real.sqrt δ ≤ Real.sqrt (v₂ / c) + Real.sqrt (v₁ / c) := by linarith
    have hsum_pos : 0 < Real.sqrt (v₂ / c) + Real.sqrt (v₁ / c) := by linarith
    rw [hs_eq]
    have habs_prod : |Real.sqrt (v₂ / c) - Real.sqrt (v₁ / c)| *
        (Real.sqrt (v₂ / c) + Real.sqrt (v₁ / c)) = |v₁ - v₂| / c := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, hconj, abs_div, abs_of_pos hc, abs_sub_comm]
    rw [le_div_iff₀ (mul_pos (mul_pos two_pos hc) hsrt_pos)]
    calc |Real.sqrt (v₂ / c) - Real.sqrt (v₁ / c)| * (2 * c * Real.sqrt δ)
        = c * (|Real.sqrt (v₂ / c) - Real.sqrt (v₁ / c)| * (2 * Real.sqrt δ)) := by ring
      _ ≤ c * (|Real.sqrt (v₂ / c) - Real.sqrt (v₁ / c)| *
            (Real.sqrt (v₂ / c) + Real.sqrt (v₁ / c))) := by
          gcongr
      _ = c * (|v₁ - v₂| / c) := by rw [habs_prod]
      _ = |v₁ - v₂| := mul_div_cancel₀ _ hc.ne'
  have ht1 : |(m₁ - m₂) / (b * s₂)| ≤ (1 / (b * Real.sqrt δ)) * |m₁ - m₂| := by
    rw [abs_div, abs_of_pos (mul_pos hb hs2_gt)]
    have hle : b * Real.sqrt δ ≤ b * s₂ := mul_le_mul_of_nonneg_left hs₂_pos hb.le
    calc |m₁ - m₂| / (b * s₂)
        ≤ |m₁ - m₂| / (b * Real.sqrt δ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hb hsrt_pos) hle
      _ = (1 / (b * Real.sqrt δ)) * |m₁ - m₂| := by ring
  have ht2 : |(m₁ / b) * (s₂ - s₁) / (s₁ * s₂)| ≤
      (|m₁| / (2 * b * c * δ * Real.sqrt δ)) * |v₁ - v₂| := by
    rw [abs_div, abs_mul, abs_div, abs_of_pos hb, abs_of_pos (mul_pos hs1_gt hs2_gt)]
    have hprod_ge : δ ≤ s₁ * s₂ := by
      have : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
      nlinarith
    have hnum_le : |m₁| / b * |s₂ - s₁| ≤ (|m₁| / b) * (|v₁ - v₂| / (2 * c * Real.sqrt δ)) :=
      mul_le_mul_of_nonneg_left hsqrt_diff (div_nonneg (abs_nonneg m₁) hb.le)
    have hnum2_nonneg : 0 ≤ (|m₁| / b) * (|v₁ - v₂| / (2 * c * Real.sqrt δ)) :=
      mul_nonneg (div_nonneg (abs_nonneg m₁) hb.le)
        (div_nonneg (abs_nonneg _) (mul_pos (mul_pos two_pos hc) hsrt_pos).le)
    calc (|m₁| / b) * |s₂ - s₁| / (s₁ * s₂)
        ≤ ((|m₁| / b) * (|v₁ - v₂| / (2 * c * Real.sqrt δ))) / δ :=
          div_le_div₀ hnum2_nonneg hnum_le hδ hprod_ge
      _ = (|m₁| / (2 * b * c * δ * Real.sqrt δ)) * |v₁ - v₂| := by
          have : b ≠ 0 := hb.ne'
          have : c ≠ 0 := hc.ne'
          have : δ ≠ 0 := hδ.ne'
          have : Real.sqrt δ ≠ 0 := hsrt_pos.ne'
          field_simp
  rw [hid]
  exact le_trans (abs_add_le _ _) (add_le_add ht1 ht2)

/-- Matched-clock impulse weight (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:99`): `W_{r,K}^{\mathrm{matched}}(\eta)` equals
`(1 - \exp(-a \eta (K - r))) / (1 - \exp(-a (T_c + \eta (r + 1))))`,
flattening to `O(\eta)` as `\eta \to 0^+` and restoring regular `O(\eta^2)` scaling. -/
noncomputable def matchedClockWeight (a Tc : ℝ) (r K : ℕ) (η : ℝ) : ℝ :=
  (1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ))) /
    (1 - Real.exp (-a * (Tc + η * ((r + 1 : ℕ) : ℝ))))

theorem matchedClockWeight_def (a Tc : ℝ) (r K : ℕ) (η : ℝ) :
    matchedClockWeight a Tc r K η =
      (1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ))) /
        (1 - Real.exp (-a * (Tc + η * ((r + 1 : ℕ) : ℝ)))) := by
  rfl

/-- **Matched-clock flattening** (`sections/03_first_order.tex:58-60`,
`appendix/A_proofs.tex:99-105`):
For `a > 0` and `T_c > 0`, each matched-clock impulse weight satisfies
`W_{r,K}^{\mathrm{matched}}(\eta) = O(\eta)` as `\eta \to 0^+`. -/
theorem matchedClockWeight_isBigO {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc) (r K : ℕ) :
    matchedClockWeight a Tc r K =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η := by
  let D₀ := 1 - Real.exp (-a * Tc)
  have hD₀ : 0 < D₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [Asymptotics.isBigO_iff]
  refine ⟨(a * ((K - r : ℕ) : ℝ)) / D₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  unfold matchedClockWeight
  have hprod_nonneg : 0 ≤ a * η * ((K - r : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg ha.le hη.le) (Nat.cast_nonneg _)
  have hnum_nonneg : 0 ≤ 1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ)) := by
    have hle0 : -a * η * ((K - r : ℕ) : ℝ) ≤ 0 := by linarith
    linarith [Real.exp_le_one_iff.mpr hle0]
  have hnum_le : 1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ)) ≤
      a * η * ((K - r : ℕ) : ℝ) := by
    have h := Real.add_one_le_exp (-a * η * ((K - r : ℕ) : ℝ))
    linarith
  have hden_ge : D₀ ≤ 1 - Real.exp (-a * (Tc + η * ((r + 1 : ℕ) : ℝ))) := by
    dsimp [D₀]
    have hpos : 0 ≤ η * ((r + 1 : ℕ) : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    have hle : -a * (Tc + η * ((r + 1 : ℕ) : ℝ)) ≤ -a * Tc := by nlinarith
    linarith [Real.exp_le_exp.mpr hle]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hη, abs_div,
    abs_of_nonneg hnum_nonneg, abs_of_pos (lt_of_lt_of_le hD₀ hden_ge)]
  calc (1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ))) /
        (1 - Real.exp (-a * (Tc + η * ((r + 1 : ℕ) : ℝ))))
      ≤ (a * η * ((K - r : ℕ) : ℝ)) / D₀ :=
        div_le_div₀ hprod_nonneg hnum_le hD₀ hden_ge
    _ = a * ((K - r : ℕ) : ℝ) / D₀ * η := by ring

/-- Exact finite-step matched-clock impulse weight (`sections/03_first_order.tex`,
`appendix/A_proofs.tex`): with `\beta = \exp(-a \eta)` and initial clock offset `T_c / \eta`,
`W_{r,K}^{\mathrm{matched,exact}}(\eta)` sums `(1 - e^{-a \eta}) e^{-a \eta (t - r)}` divided by
`1 - e^{-a (T_c + \eta (t + 1))}` over `r \le t < K`. -/
noncomputable def matchedClockExactKernel (a Tc : ℝ) (r K : ℕ) (η : ℝ) : ℝ :=
  (1 - Real.exp (-a * η)) * ∑ t ∈ Finset.Ico r K,
    Real.exp (-a * η * ((t - r : ℕ) : ℝ)) /
      (1 - Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ))))

theorem matchedClockExactKernel_def (a Tc : ℝ) (r K : ℕ) (η : ℝ) :
    matchedClockExactKernel a Tc r K η =
      (1 - Real.exp (-a * η)) * ∑ t ∈ Finset.Ico r K,
        Real.exp (-a * η * ((t - r : ℕ) : ℝ)) /
          (1 - Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ)))) := by
  rfl

/-- When `(s : ℝ) * \eta = T_c`, `matchedClockExactKernel a Tc r K \eta` equals the frozen-`P`
AdamW impulse-weight kernel `adamWKernel s (Real.exp (-a * \eta)) r K`. -/
theorem matchedClockExactKernel_eq_adamWKernel_of_mul (a Tc : ℝ) (s r K : ℕ) (η : ℝ)
    (hs : (s : ℝ) * η = Tc) :
    matchedClockExactKernel a Tc r K η = adamWKernel s (Real.exp (-a * η)) r K := by
  rw [matchedClockExactKernel_def, adamWKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hnum : Real.exp (-a * η * ((t - r : ℕ) : ℝ)) = Real.exp (-a * η) ^ (t - r) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hden : Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ))) =
      Real.exp (-a * η) ^ (s + t + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [← hs]
    ring
  rw [hnum, hden]

private lemma matchedClock_geom_sum (a η : ℝ) (r K : ℕ) :
    (1 - Real.exp (-a * η)) *
        ∑ t ∈ Finset.Ico r K, Real.exp (-a * η * ((t - r : ℕ) : ℝ)) =
      1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ)) := by
  have hsum : ∑ t ∈ Finset.Ico r K, Real.exp (-a * η * ((t - r : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range (K - r), (Real.exp (-a * η)) ^ j := by
    refine Finset.sum_bij (fun t _ => t - r) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Ico] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_Ico] at ht₁ ht₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨r + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
  rw [hsum, mul_comm, geom_sum_mul_neg, ← Real.exp_nat_mul]
  congr 2
  ring

private lemma matchedClock_sandwich {a Tc η : ℝ} (ha : 0 < a) (hTc : 0 < Tc) (hη : 0 < η)
    (r K : ℕ) :
    let D₀ := 1 - Real.exp (-a * Tc)
    let D_K := 1 - Real.exp (-a * (Tc + η * (K : ℝ)))
    let N := 1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ))
    N / D_K ≤ matchedClockExactKernel a Tc r K η ∧
      matchedClockExactKernel a Tc r K η ≤ N / D₀ ∧
      N / D_K ≤ matchedClockWeight a Tc r K η ∧
      matchedClockWeight a Tc r K η ≤ N / D₀ := by
  intro D₀ D_K N
  have hD₀_pos : 0 < D₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hD₀_le_DK : D₀ ≤ D_K := by
    dsimp [D₀, D_K]
    have hK : 0 ≤ η * (K : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    have hle : -a * (Tc + η * (K : ℝ)) ≤ -a * Tc := by nlinarith
    linarith [Real.exp_le_exp.mpr hle]
  have hN_nonneg : 0 ≤ N := by
    dsimp [N]
    have hpos : 0 ≤ a * η * ((K - r : ℕ) : ℝ) := by positivity
    linarith [Real.exp_le_one_iff.mpr (by linarith : -a * η * ((K - r : ℕ) : ℝ) ≤ 0)]
  have hden_bounds : ∀ t : ℕ, t + 1 ≤ K →
      D₀ ≤ 1 - Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ))) ∧
        1 - Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ))) ≤ D_K := by
    intro t ht
    have ht_nonneg : 0 ≤ η * ((t + 1 : ℕ) : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg _)
    have ht_le : ((t + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast ht
    have haη : 0 ≤ a * η := by positivity
    have h1 : -a * (Tc + η * ((t + 1 : ℕ) : ℝ)) ≤ -a * Tc := by nlinarith
    have h2 : -a * (Tc + η * (K : ℝ)) ≤ -a * (Tc + η * ((t + 1 : ℕ) : ℝ)) := by nlinarith
    exact ⟨by dsimp [D₀]; linarith [Real.exp_le_exp.mpr h1],
      by dsimp [D_K]; linarith [Real.exp_le_exp.mpr h2]⟩
  have hexp_sub_nonneg : 0 ≤ 1 - Real.exp (-a * η) := by
    have hle0 : -a * η ≤ 0 := by nlinarith
    linarith [Real.exp_le_one_iff.mpr hle0]
  have h_exact_lo : N / D_K ≤ matchedClockExactKernel a Tc r K η := by
    rw [matchedClockExactKernel_def]
    have hsum_ge : ∑ t ∈ Finset.Ico r K,
          Real.exp (-a * η * ((t - r : ℕ) : ℝ)) / D_K ≤
        ∑ t ∈ Finset.Ico r K,
          Real.exp (-a * η * ((t - r : ℕ) : ℝ)) /
            (1 - Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ)))) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hlt : t < K := (Finset.mem_Ico.mp ht).2
      have hb := hden_bounds t (by omega)
      have hDt_pos : 0 < 1 - Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ))) :=
        lt_of_lt_of_le hD₀_pos hb.1
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hDt_pos hb.2
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hexp_sub_nonneg
    rw [← Finset.sum_div, mul_div_assoc', matchedClock_geom_sum] at hmul
    exact hmul
  have h_exact_hi : matchedClockExactKernel a Tc r K η ≤ N / D₀ := by
    rw [matchedClockExactKernel_def]
    have hsum_le : ∑ t ∈ Finset.Ico r K,
          Real.exp (-a * η * ((t - r : ℕ) : ℝ)) /
            (1 - Real.exp (-a * (Tc + η * ((t + 1 : ℕ) : ℝ)))) ≤
        ∑ t ∈ Finset.Ico r K,
          Real.exp (-a * η * ((t - r : ℕ) : ℝ)) / D₀ := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hlt : t < K := (Finset.mem_Ico.mp ht).2
      have hb := hden_bounds t (by omega)
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hD₀_pos hb.1
    have hmul := mul_le_mul_of_nonneg_left hsum_le hexp_sub_nonneg
    rw [← Finset.sum_div, mul_div_assoc', matchedClock_geom_sum] at hmul
    exact hmul
  have h_weight : N / D_K ≤ matchedClockWeight a Tc r K η ∧
      matchedClockWeight a Tc r K η ≤ N / D₀ := by
    rw [matchedClockWeight_def]
    by_cases hrK : r < K
    · have hb := hden_bounds r (by omega)
      have hDr_pos : 0 < 1 - Real.exp (-a * (Tc + η * ((r + 1 : ℕ) : ℝ))) :=
        lt_of_lt_of_le hD₀_pos hb.1
      exact ⟨div_le_div_of_nonneg_left hN_nonneg hDr_pos hb.2,
        div_le_div_of_nonneg_left hN_nonneg hD₀_pos hb.1⟩
    · have hKr : K - r = 0 := by omega
      have hN0 : N = 0 := by dsimp [N]; rw [hKr]; simp
      change N / D_K ≤ N / (1 - Real.exp (-a * (Tc + η * ((r + 1 : ℕ) : ℝ)))) ∧
        N / (1 - Real.exp (-a * (Tc + η * ((r + 1 : ℕ) : ℝ)))) ≤ N / D₀
      rw [hN0]
      simp
  exact ⟨h_exact_lo, h_exact_hi, h_weight.1, h_weight.2⟩

/-- **Exact matched-clock flattening** (`sections/03_first_order.tex`,
`appendix/A_proofs.tex`): For `a > 0` and `T_c > 0`, the exact geometric-series
matched-clock impulse weight satisfies
`W_{r,K}^{\mathrm{matched,exact}}(\eta) = O(\eta)` as `\eta \to 0^+`. -/
theorem matchedClockExactKernel_isBigO {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc) (r K : ℕ) :
    matchedClockExactKernel a Tc r K =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η := by
  let D₀ := 1 - Real.exp (-a * Tc)
  have hD₀ : 0 < D₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [Asymptotics.isBigO_iff]
  refine ⟨(a * ((K - r : ℕ) : ℝ)) / D₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rcases matchedClock_sandwich ha hTc hη r K with ⟨hlo, hhi, _, _⟩
  have hDK_pos : 0 < 1 - Real.exp (-a * (Tc + η * (K : ℝ))) := by
    have hpos : 0 < a * (Tc + η * (K : ℝ)) := by positivity
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hN_nonneg : 0 ≤ 1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ)) := by
    have hpos : 0 ≤ a * η * ((K - r : ℕ) : ℝ) := by positivity
    linarith [Real.exp_le_one_iff.mpr (by linarith : -a * η * ((K - r : ℕ) : ℝ) ≤ 0)]
  have h_nonneg : 0 ≤ matchedClockExactKernel a Tc r K η :=
    le_trans (div_nonneg hN_nonneg hDK_pos.le) hlo
  have hN_le : 1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ)) ≤
      a * η * ((K - r : ℕ) : ℝ) := by
    have h := Real.add_one_le_exp (-a * η * ((K - r : ℕ) : ℝ))
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h_nonneg, abs_of_pos hη]
  calc matchedClockExactKernel a Tc r K η
      ≤ (1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ))) / D₀ := hhi
    _ ≤ (a * η * ((K - r : ℕ) : ℝ)) / D₀ :=
        div_le_div_of_nonneg_right hN_le hD₀.le
    _ = a * ((K - r : ℕ) : ℝ) / D₀ * η := by ring

/-- **Exact-to-constant-denominator matched-clock approximation**
(`sections/03_first_order.tex`, `appendix/A_proofs.tex`): For `a > 0` and `T_c > 0`,
replacing the time-varying de-biasing denominators in `matchedClockExactKernel` by the
entry denominator in `matchedClockWeight` incurs an `O(\eta^2)` discrepancy as
`\eta \to 0^+`. -/
theorem matchedClockExactKernel_sub_matchedClockWeight {a Tc : ℝ} (ha : 0 < a) (hTc : 0 < Tc)
    (r K : ℕ) :
    (fun η : ℝ => matchedClockExactKernel a Tc r K η - matchedClockWeight a Tc r K η)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun η : ℝ => η ^ 2 := by
  let D₀ := 1 - Real.exp (-a * Tc)
  have hD₀ : 0 < D₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [Asymptotics.isBigO_iff]
  refine ⟨a ^ 2 * ((K - r : ℕ) : ℝ) * (K : ℝ) / D₀ ^ 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rcases matchedClock_sandwich ha hTc hη r K with ⟨hlo1, hhi1, hlo2, hhi2⟩
  let D_K := 1 - Real.exp (-a * (Tc + η * (K : ℝ)))
  let N := 1 - Real.exp (-a * η * ((K - r : ℕ) : ℝ))
  have hD₀_le_DK : D₀ ≤ D_K := by
    dsimp [D₀, D_K]
    have hK : 0 ≤ η * (K : ℝ) := mul_nonneg hη.le (Nat.cast_nonneg K)
    have hle : -a * (Tc + η * (K : ℝ)) ≤ -a * Tc := by nlinarith
    linarith [Real.exp_le_exp.mpr hle]
  have hDK_pos : 0 < D_K := lt_of_lt_of_le hD₀ hD₀_le_DK
  have hN_le : N ≤ a * η * ((K - r : ℕ) : ℝ) := by
    dsimp [N]
    have h := Real.add_one_le_exp (-a * η * ((K - r : ℕ) : ℝ))
    linarith
  have hD_diff_le : D_K - D₀ ≤ a * η * (K : ℝ) := by
    have hmul_exp : Real.exp (-a * (Tc + η * (K : ℝ))) =
        Real.exp (-a * Tc) * Real.exp (-a * η * (K : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_Tc_le : Real.exp (-a * Tc) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1m_nonneg : 0 ≤ 1 - Real.exp (-a * η * (K : ℝ)) := by
      have hpos : 0 ≤ a * η * (K : ℝ) := by positivity
      linarith [Real.exp_le_one_iff.mpr (by linarith : -a * η * (K : ℝ) ≤ 0)]
    have h1m_le : 1 - Real.exp (-a * η * (K : ℝ)) ≤ a * η * (K : ℝ) := by
      have h := Real.add_one_le_exp (-a * η * (K : ℝ))
      linarith
    have hD_eq : D_K - D₀ = Real.exp (-a * Tc) * (1 - Real.exp (-a * η * (K : ℝ))) := by
      dsimp [D₀, D_K]
      rw [hmul_exp]
      ring
    rw [hD_eq]
    calc Real.exp (-a * Tc) * (1 - Real.exp (-a * η * (K : ℝ)))
        ≤ 1 * (1 - Real.exp (-a * η * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp_Tc_le h1m_nonneg
      _ = 1 - Real.exp (-a * η * (K : ℝ)) := one_mul _
      _ ≤ a * η * (K : ℝ) := h1m_le
  have habs : |matchedClockExactKernel a Tc r K η - matchedClockWeight a Tc r K η| ≤
      N / D₀ - N / D_K := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hfrac : N / D₀ - N / D_K = N * (D_K - D₀) / (D₀ * D_K) := by
    have h1 : D₀ ≠ 0 := hD₀.ne'
    have h2 : D_K ≠ 0 := hDK_pos.ne'
    field_simp
  have hprod_num : N * (D_K - D₀) ≤ (a * η * ((K - r : ℕ) : ℝ)) * (a * η * (K : ℝ)) := by
    refine mul_le_mul hN_le hD_diff_le (sub_nonneg.mpr hD₀_le_DK) ?_
    exact mul_nonneg (mul_nonneg ha.le hη.le) (Nat.cast_nonneg _)
  have hprod_den : D₀ ^ 2 ≤ D₀ * D_K := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hD₀_le_DK hD₀.le
  have hnum_nonneg : 0 ≤ (a * η * ((K - r : ℕ) : ℝ)) * (a * η * (K : ℝ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η)]
  calc |matchedClockExactKernel a Tc r K η - matchedClockWeight a Tc r K η|
      ≤ N / D₀ - N / D_K := habs
    _ = N * (D_K - D₀) / (D₀ * D_K) := hfrac
    _ ≤ ((a * η * ((K - r : ℕ) : ℝ)) * (a * η * (K : ℝ))) / (D₀ ^ 2) :=
        div_le_div₀ hnum_nonneg hprod_num (sq_pos_of_pos hD₀) hprod_den
    _ = (a ^ 2 * ((K - r : ℕ) : ℝ) * (K : ℝ) / D₀ ^ 2) * η ^ 2 := by ring

end FrozenPAdamW

end Papers.arxiv_2606_29554
