module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_02318.SamplingGame

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Dynamic Threshold Analysis and Improved Sampling Game Bound (Section 3)

Formalization of Section 3 of Poojan Shah, *"Noisy $k$-means++ is Not too Noisy"*
(`arXiv:2608.02318`).

## Main definitions

- `BetaSamplingGame.highClass`, `midClass`, `lowClass`, `highCount`, `midCount`, `lowCount`,
  `highLowStat`: dynamic threshold decomposition and high–low statistic $Z_j(t)$
  (Definition `def:decomposition`, `main.tex:437-460`).
- `BetaSamplingGame.condHighProb`: conditional deletion probability $\theta_j(t)$
  (Lemma `lem:high-low-prob`, `main.tex:472-485`).
- `BetaSamplingGame.tailFrac`: normalized tail function $N_j(t)$ (`main.tex:615-621`).

## Main results

- `BetaSamplingGame.high_low_prob_le` and `BetaSamplingGame.condHighProb_ge`:
  Lemma `lem:high-low-prob` (`main.tex:467-486`).
- `BetaSamplingGame.highLowStat_supermartingale`, `highLowStat_condExp_succ_le`, and
  `highLowStat_condExp_le`: Lemma `lem:high-low-super-martingale` (`main.tex:521-531`).
- `BetaSamplingGame.avgWeight_eq_integral_tailFrac`: layer-cake identity Lemma `lem:tail`
  (`main.tex:625-629`).
- `BetaSamplingGame.improved_sampling_bound`: Theorem `thm:improved-sampling`
  (`main.tex:421-428`), proving $\mathbf{E}[\rho_k \mid \mathcal{E}_s] \le \beta^2 \rho_s$ for
  every $0 \le s < k$.
-/

public section

namespace Papers.arxiv_2608_02318

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace BetaSamplingGame

/-- Pure deterministic high–low statistic helper on an arbitrary finite set `S` and weight `w`. -/
private noncomputable def hlStat {α : Type*} (β t : ℝ) (S : Finset α) (w : α → ℝ) : ℝ :=
  (((S.filter fun A ↦ β ^ 2 * t ≤ w A).card : ℝ)) /
    (((S.filter fun A ↦ β ^ 2 * t ≤ w A).card : ℝ) +
      ((S.filter fun A ↦ w A < t).card : ℝ))

private theorem hlStat_nonneg {α : Type*} (β t : ℝ) (S : Finset α) (w : α → ℝ) :
    0 ≤ hlStat β t S w :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

private theorem hlStat_le_one {α : Type*} (β t : ℝ) (S : Finset α) (w : α → ℝ) :
    hlStat β t S w ≤ 1 := by
  unfold hlStat
  by_cases h : ((S.filter fun A ↦ β ^ 2 * t ≤ w A).card : ℝ) +
      ((S.filter fun A ↦ w A < t).card : ℝ) = 0
  · rw [h, div_zero]; exact zero_le_one
  · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    linarith [Nat.cast_nonneg (α := ℝ) (S.filter fun A ↦ w A < t).card]

/-- Monotonicity of the high–low statistic under pointwise weight decrease
(`main.tex:534-565`). -/
private theorem hlStat_mono_of_weight_le {α : Type*} {β t : ℝ} (S : Finset α)
    {w w' : α → ℝ} (hle : ∀ A ∈ S, w' A ≤ w A) :
    hlStat β t S w' ≤ hlStat β t S w := by
  set H := S.filter fun A ↦ β ^ 2 * t ≤ w A
  set L := S.filter fun A ↦ w A < t
  set H' := S.filter fun A ↦ β ^ 2 * t ≤ w' A
  set L' := S.filter fun A ↦ w' A < t
  have hH_sub : H' ⊆ H := by
    intro A hA
    simp only [H', H, Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, le_trans hA.2 (hle A hA.1)⟩
  have hL_sub : L ⊆ L' := by
    intro A hA
    simp only [L, L', Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, lt_of_le_of_lt (hle A hA.1) hA.2⟩
  have hH_card : (H'.card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast Finset.card_le_card hH_sub
  have hL_card : (L.card : ℝ) ≤ (L'.card : ℝ) := by exact_mod_cast Finset.card_le_card hL_sub
  unfold hlStat
  change (H'.card : ℝ) / ((H'.card : ℝ) + (L'.card : ℝ)) ≤
    (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))
  by_cases hd' : (H'.card : ℝ) + (L'.card : ℝ) = 0
  · rw [hd', div_zero]; exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · by_cases hd : (H.card : ℝ) + (L.card : ℝ) = 0
    · have hH0 : H.card = 0 := by
        have : (H.card : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) L.card]
        exact_mod_cast this
      have hH'0 : H'.card = 0 := Nat.eq_zero_of_le_zero (hH0 ▸ Finset.card_le_card hH_sub)
      simp [hH'0, hd]
    · have hd'_pos : 0 < (H'.card : ℝ) + (L'.card : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hd')
      have hd_pos : 0 < (H.card : ℝ) + (L.card : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hd)
      rw [div_le_div_iff₀ hd'_pos hd_pos]
      nlinarith

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {α : Type*} [Fintype α] [DecidableEq α] {β : ℝ}

/-- High threshold class
$\mathcal{A}^{\mathrm{high}}_j(t) = \{A \in \mathcal{S}_j : w_j(A) \ge \beta^2 t\}$
(Definition `def:decomposition`, `main.tex:441`). -/
noncomputable def highClass (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : Finset α :=
  (G.S j ω).filter fun A ↦ β ^ 2 * t ≤ G.w j ω A

/-- Middle threshold class
$\mathcal{A}^{\mathrm{mid}}_j(t) = \{A \in \mathcal{S}_j : t \le w_j(A) < \beta^2 t\}$
(Definition `def:decomposition`, `main.tex:442`). -/
noncomputable def midClass (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : Finset α :=
  (G.S j ω).filter fun A ↦ t ≤ G.w j ω A ∧ G.w j ω A < β ^ 2 * t

/-- Low threshold class
$\mathcal{A}^{\mathrm{low}}_j(t) = \{A \in \mathcal{S}_j : 0 \le w_j(A) < t\}$
(Definition `def:decomposition`, `main.tex:443`). -/
noncomputable def lowClass (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : Finset α :=
  (G.S j ω).filter fun A ↦ G.w j ω A < t

/-- Count $h_j(t) = |\mathcal{A}^{\mathrm{high}}_j(t)|$. -/
noncomputable def highCount (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  (G.highClass j t ω).card

/-- Count $m_j(t) = |\mathcal{A}^{\mathrm{mid}}_j(t)|$. -/
noncomputable def midCount (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  (G.midClass j t ω).card

/-- Count $\ell_j(t) = |\mathcal{A}^{\mathrm{low}}_j(t)|$. -/
noncomputable def lowCount (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  (G.lowClass j t ω).card

/-- High–low statistic $Z_j(t) = \frac{h_j(t)}{h_j(t) + \ell_j(t)}$ (equal to `0` when
$h_j(t) + \ell_j(t) = 0$; Definition `def:decomposition`, `main.tex:453-458`). -/
noncomputable def highLowStat (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (G.highCount j t ω : ℝ) / ((G.highCount j t ω : ℝ) + (G.lowCount j t ω : ℝ))

/-- Conditional probability
$\theta_j(t) = \Pr(A^* \in \mathcal{A}^{\mathrm{high}}_j(t) \mid \mathcal{E}_j,
D_{j+1} = 1, A^* \notin \mathcal{A}^{\mathrm{mid}}_j(t))$
(equal to `0` when the conditioning event has probability `0`;
Lemma `lem:high-low-prob`, `main.tex:472-485`). -/
noncomputable def condHighProb (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (∑ A ∈ G.highClass j t ω, G.π j ω A) /
    ((∑ A ∈ G.highClass j t ω, G.π j ω A) + ∑ A ∈ G.lowClass j t ω, G.π j ω A)

/-- Normalized tail function $N_j(t) = |\{A \in \mathcal{S}_j : w_j(A) \ge t\}| / |\mathcal{S}_j|$
(`main.tex:615-621`). -/
noncomputable def tailFrac (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  (((G.S j ω).filter fun A ↦ t ≤ G.w j ω A).card : ℝ) / ((G.S j ω).card : ℝ)

/-- **Lemma 3.3, part 1 (`lem:high-low-prob`, `main.tex:467-471`)**:
Every high-weight element is at least as likely to be sampled as every low-weight element:
$\pi_j(A_1) \le \pi_j(A_2)$ for $A_1 \in \mathcal{A}^{\mathrm{low}}_j(t)$ and
$A_2 \in \mathcal{A}^{\mathrm{high}}_j(t)$. -/
theorem high_low_prob_le (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) {t : ℝ}
    (hpos : 0 < totalWeight (G.S j ω) (G.w j ω))
    {A₁ A₂ : α} (hA₁ : A₁ ∈ G.lowClass j t ω) (hA₂ : A₂ ∈ G.highClass j t ω) :
    G.π j ω A₁ ≤ G.π j ω A₂ := by
  simp only [lowClass, highClass, Finset.mem_filter] at hA₁ hA₂
  have hne : (G.S j ω).Nonempty := ⟨A₁, hA₁.1⟩
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one G.hβ
  have h1 := (G.hπ_bounds j ω hne hpos A₁ hA₁.1).2
  have h2 := (G.hπ_bounds j ω hne hpos A₂ hA₂.1).1
  have hmid : β * (G.w j ω A₁ / totalWeight (G.S j ω) (G.w j ω)) ≤
      β⁻¹ * (G.w j ω A₂ / totalWeight (G.S j ω) (G.w j ω)) := by
    have hw : β * G.w j ω A₁ ≤ β⁻¹ * G.w j ω A₂ := by
      rw [inv_mul_eq_div, le_div_iff₀ hβpos]
      have hsq : β * G.w j ω A₁ * β = β ^ 2 * G.w j ω A₁ := by ring
      rw [hsq]
      exact le_trans (mul_le_mul_of_nonneg_left (le_of_lt hA₁.2) (sq_nonneg β)) hA₂.2
    calc
      β * (G.w j ω A₁ / totalWeight (G.S j ω) (G.w j ω))
          = (β * G.w j ω A₁) / totalWeight (G.S j ω) (G.w j ω) := by ring
      _ ≤ (β⁻¹ * G.w j ω A₂) / totalWeight (G.S j ω) (G.w j ω) :=
          div_le_div_of_nonneg_right hw (le_of_lt hpos)
      _ = β⁻¹ * (G.w j ω A₂ / totalWeight (G.S j ω) (G.w j ω)) := by ring
  linarith

/-- Cross-multiplied form of Lemma 3.3:
$(\sum_{A \in \mathcal{A}^{\mathrm{low}}} \pi_j(A)) \cdot h_j(t) \le
(\sum_{A \in \mathcal{A}^{\mathrm{high}}} \pi_j(A)) \cdot \ell_j(t)$. -/
private theorem sum_low_mul_highCount_le (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) (t : ℝ)
    (hpos : 0 < totalWeight (G.S j ω) (G.w j ω)) :
    (∑ A ∈ G.lowClass j t ω, G.π j ω A) * (G.highCount j t ω : ℝ) ≤
      (∑ A ∈ G.highClass j t ω, G.π j ω A) * (G.lowCount j t ω : ℝ) := by
  calc
    (∑ A ∈ G.lowClass j t ω, G.π j ω A) * (G.highCount j t ω : ℝ)
        = ∑ A₁ ∈ G.lowClass j t ω, ∑ _A₂ ∈ G.highClass j t ω, G.π j ω A₁ := by
          simp only [Finset.sum_const, nsmul_eq_mul, highCount, mul_comm]
          rw [Finset.mul_sum]
    _ ≤ ∑ A₁ ∈ G.lowClass j t ω, ∑ A₂ ∈ G.highClass j t ω, G.π j ω A₂ :=
          Finset.sum_le_sum fun A₁ hA₁ ↦ Finset.sum_le_sum fun A₂ hA₂ ↦
            G.high_low_prob_le j ω hpos hA₁ hA₂
    _ = (∑ A ∈ G.highClass j t ω, G.π j ω A) * (G.lowCount j t ω : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, lowCount, mul_comm]

/-- **Lemma 3.3, part 2 (`lem:high-low-prob`, `main.tex:472-486`)**:
$\theta_j(t) \ge \frac{h_j(t)}{h_j(t) + \ell_j(t)}$ for every $t \ge 0$ whenever the game is
active. -/
theorem condHighProb_ge (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t)
    (hne : (G.S j ω).Nonempty) (hpos : 0 < totalWeight (G.S j ω) (G.w j ω)) :
    G.highLowStat j t ω ≤ G.condHighProb j t ω := by
  unfold highLowStat condHighProb
  set pH : ℝ := ∑ A ∈ G.highClass j t ω, G.π j ω A
  set pL : ℝ := ∑ A ∈ G.lowClass j t ω, G.π j ω A
  have hpH_nn : 0 ≤ pH := Finset.sum_nonneg fun A _ ↦ G.hπ_nonneg j ω A
  have hpL_nn : 0 ≤ pL := Finset.sum_nonneg fun A _ ↦ G.hπ_nonneg j ω A
  by_cases hh : G.highCount j t ω = 0
  · simp only [hh, Nat.cast_zero, zero_div]
    exact div_nonneg hpH_nn (add_nonneg hpH_nn hpL_nn)
  · have hh_pos : (0 : ℝ) < (G.highCount j t ω : ℝ) := by positivity
    have hden1_pos : (0 : ℝ) < (G.highCount j t ω : ℝ) + (G.lowCount j t ω : ℝ) := by positivity
    have hpH_pos : 0 < pH := by
      by_cases ht0 : t = 0
      · have hall : G.highClass j t ω = G.S j ω := by
          ext A
          simp only [highClass, Finset.mem_filter, ht0, mul_zero, and_iff_left_iff_imp]
          intro _; exact G.hw_nonneg j ω A
        have : pH = 1 := by simp only [pH, hall]; exact G.hπ_sum j ω hne hpos
        linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        obtain ⟨A, hA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hh)
        have hA' := Finset.mem_filter.mp hA
        have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one G.hβ
        have hw_pos : 0 < G.w j ω A := lt_of_lt_of_le (by positivity) hA'.2
        have hπ_pos : 0 < G.π j ω A :=
          lt_of_lt_of_le (by positivity) (G.hπ_bounds j ω hne hpos A hA'.1).1
        exact lt_of_lt_of_le hπ_pos (Finset.single_le_sum (fun B _ ↦ G.hπ_nonneg j ω B) hA)
    have hden2_pos : 0 < pH + pL := by linarith
    rw [div_le_div_iff₀ hden1_pos hden2_pos]
    have hcross := G.sum_low_mul_highCount_le j ω t hpos
    nlinarith

/-- Expected high–low statistic immediately after one $\beta$-noisy deletion
(`main.tex:571-607`). -/
private theorem sum_pi_hlStat_erase_le (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω)
    {t : ℝ} (ht : 0 ≤ t) (hne : (G.S j ω).Nonempty)
    (hpos : 0 < totalWeight (G.S j ω) (G.w j ω)) :
    ∑ A ∈ G.S j ω, G.π j ω A * hlStat β t ((G.S j ω).erase A) (G.w j ω) ≤
      G.highLowStat j t ω := by
  have hβsq : 1 ≤ β ^ 2 := by nlinarith [G.hβ]
  have hβ2 : t ≤ β ^ 2 * t := by nlinarith
  set S := G.S j ω
  set H := G.highClass j t ω
  set M := G.midClass j t ω
  set L := G.lowClass j t ω
  have hHL_disj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro A hH hL
    simp only [H, L, highClass, lowClass, Finset.mem_filter] at hH hL
    linarith
  have hHM_disj : Disjoint H M := by
    rw [Finset.disjoint_left]
    intro A hH hM
    simp only [H, M, highClass, midClass, Finset.mem_filter] at hH hM
    linarith
  have hML_disj : Disjoint M L := by
    rw [Finset.disjoint_left]
    intro A hM hL
    simp only [M, L, midClass, lowClass, Finset.mem_filter] at hM hL
    linarith
  have hpart : S = H ∪ (M ∪ L) := by
    ext A
    simp only [Finset.mem_union, H, M, L, highClass, midClass, lowClass, Finset.mem_filter]
    constructor
    · intro hA
      by_cases h1 : β ^ 2 * t ≤ G.w j ω A
      · exact Or.inl ⟨hA, h1⟩
      · by_cases h2 : t ≤ G.w j ω A
        · exact Or.inr (Or.inl ⟨hA, h2, not_le.mp h1⟩)
        · exact Or.inr (Or.inr ⟨hA, not_le.mp h2⟩)
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
  have hS_sum : ∀ f : α → ℝ,
      ∑ A ∈ S, f A = (∑ A ∈ H, f A) + (∑ A ∈ M, f A) + (∑ A ∈ L, f A) := by
    intro f
    rw [hpart, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hHM_disj, hHL_disj⟩),
      Finset.sum_union hML_disj, add_assoc]
  by_cases hh : H.card = 0
  · have hH_empty : H = ∅ := Finset.card_eq_zero.mp hh
    have hzero : ∀ A ∈ S, hlStat β t (S.erase A) (G.w j ω) = 0 := fun A _ ↦ by
      unfold hlStat
      have hfilt : (S.erase A).filter (fun B ↦ β ^ 2 * t ≤ G.w j ω B) = ∅ := by
        ext B; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false,
          not_and]
        intro hB hge
        have : B ∈ H := Finset.mem_filter.mpr ⟨hB.2, hge⟩
        rw [hH_empty] at this
        exact Finset.notMem_empty B this
      simp [hfilt]
    have hlhs : ∑ A ∈ S, G.π j ω A * hlStat β t (S.erase A) (G.w j ω) = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by rw [hzero A hA, mul_zero]
    rw [hlhs]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  · by_cases hl : L.card = 0
    · have hZ1 : G.highLowStat j t ω = 1 := by
        unfold highLowStat highCount lowCount
        have hh_ne : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh
        change (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ)) = 1
        rw [hl, Nat.cast_zero, add_zero, div_self hh_ne]
      rw [hZ1]
      calc
        ∑ A ∈ S, G.π j ω A * hlStat β t (S.erase A) (G.w j ω)
            ≤ ∑ A ∈ S, G.π j ω A * 1 :=
              Finset.sum_le_sum fun A _ ↦
                mul_le_mul_of_nonneg_left (hlStat_le_one β t _ _) (G.hπ_nonneg j ω A)
        _ = 1 := by simpa using G.hπ_sum j ω hne hpos
    · have hh_pos : 1 ≤ H.card := Nat.pos_of_ne_zero hh
      have hl_pos : 1 ≤ L.card := Nat.pos_of_ne_zero hl
      have herase_H : ∀ A ∈ H, hlStat β t (S.erase A) (G.w j ω) =
          ((H.card : ℝ) - 1) / ((H.card : ℝ) + (L.card : ℝ) - 1) := by
        intro A hA
        have hH' : (S.erase A).filter (fun B ↦ β ^ 2 * t ≤ G.w j ω B) = H.erase A := by
          ext B; simp [H, highClass, Finset.mem_filter, Finset.mem_erase]; tauto
        have hL' : (S.erase A).filter (fun B ↦ G.w j ω B < t) = L := by
          ext B
          simp only [L, lowClass, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hBS⟩, hlt⟩; exact ⟨hBS, hlt⟩
          · rintro ⟨hBS, hlt⟩
            refine ⟨⟨?_, hBS⟩, hlt⟩
            rintro rfl
            exact Finset.disjoint_left.mp hHL_disj hA (Finset.mem_filter.mpr ⟨hBS, hlt⟩)
        unfold hlStat
        rw [hH', hL', Finset.card_erase_of_mem hA, Nat.cast_sub hh_pos, Nat.cast_one]
        ring
      have herase_M : ∀ A ∈ M, hlStat β t (S.erase A) (G.w j ω) =
          (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ)) := by
        intro A hA
        have hH' : (S.erase A).filter (fun B ↦ β ^ 2 * t ≤ G.w j ω B) = H := by
          ext B
          simp only [H, highClass, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hBS⟩, hge⟩; exact ⟨hBS, hge⟩
          · rintro ⟨hBS, hge⟩
            refine ⟨⟨?_, hBS⟩, hge⟩
            rintro rfl
            exact Finset.disjoint_right.mp hHM_disj hA (Finset.mem_filter.mpr ⟨hBS, hge⟩)
        have hL' : (S.erase A).filter (fun B ↦ G.w j ω B < t) = L := by
          ext B
          simp only [L, lowClass, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hBS⟩, hlt⟩; exact ⟨hBS, hlt⟩
          · rintro ⟨hBS, hlt⟩
            refine ⟨⟨?_, hBS⟩, hlt⟩
            rintro rfl
            exact Finset.disjoint_left.mp hML_disj hA (Finset.mem_filter.mpr ⟨hBS, hlt⟩)
        unfold hlStat
        rw [hH', hL']
      have herase_L : ∀ A ∈ L, hlStat β t (S.erase A) (G.w j ω) =
          (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ) - 1) := by
        intro A hA
        have hH' : (S.erase A).filter (fun B ↦ β ^ 2 * t ≤ G.w j ω B) = H := by
          ext B
          simp only [H, highClass, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hBS⟩, hge⟩; exact ⟨hBS, hge⟩
          · rintro ⟨hBS, hge⟩
            refine ⟨⟨?_, hBS⟩, hge⟩
            rintro rfl
            exact Finset.disjoint_right.mp hHL_disj hA (Finset.mem_filter.mpr ⟨hBS, hge⟩)
        have hL' : (S.erase A).filter (fun B ↦ G.w j ω B < t) = L.erase A := by
          ext B; simp [L, lowClass, Finset.mem_filter, Finset.mem_erase]; tauto
        unfold hlStat
        rw [hH', hL', Finset.card_erase_of_mem hA, Nat.cast_sub hl_pos, Nat.cast_one]
        ring
      have hsumH : ∑ A ∈ H, G.π j ω A * hlStat β t (S.erase A) (G.w j ω) =
          (∑ A ∈ H, G.π j ω A) * (((H.card : ℝ) - 1) / ((H.card : ℝ) + (L.card : ℝ) - 1)) := by
        rw [Finset.sum_congr rfl fun A hA ↦ by rw [herase_H A hA], ← Finset.sum_mul]
      have hsumM : ∑ A ∈ M, G.π j ω A * hlStat β t (S.erase A) (G.w j ω) =
          (∑ A ∈ M, G.π j ω A) * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) := by
        rw [Finset.sum_congr rfl fun A hA ↦ by rw [herase_M A hA], ← Finset.sum_mul]
      have hsumL : ∑ A ∈ L, G.π j ω A * hlStat β t (S.erase A) (G.w j ω) =
          (∑ A ∈ L, G.π j ω A) * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ) - 1)) := by
        rw [Finset.sum_congr rfl fun A hA ↦ by rw [herase_L A hA], ← Finset.sum_mul]
      rw [hS_sum, hsumH, hsumM, hsumL]
      set pH : ℝ := ∑ A ∈ H, G.π j ω A
      set pM : ℝ := ∑ A ∈ M, G.π j ω A
      set pL : ℝ := ∑ A ∈ L, G.π j ω A
      have hpsum : pH + pM + pL = 1 := by
        have := G.hπ_sum j ω hne hpos
        rwa [hS_sum] at this
      have hcross : pL * (H.card : ℝ) ≤ pH * (L.card : ℝ) :=
        G.sum_low_mul_highCount_le j ω t hpos
      have hH_ge1 : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hh_pos
      have hL_ge1 : (1 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hl_pos
      have hden1 : 0 < (H.card : ℝ) + (L.card : ℝ) := by linarith
      have hden2 : 0 < (H.card : ℝ) + (L.card : ℝ) - 1 := by linarith
      unfold highLowStat highCount lowCount
      change pH * (((H.card : ℝ) - 1) / ((H.card : ℝ) + (L.card : ℝ) - 1)) +
          pM * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) +
          pL * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ) - 1)) ≤
        (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))
      have hdiff :
          pH * (((H.card : ℝ) - 1) / ((H.card : ℝ) + (L.card : ℝ) - 1)) +
            pL * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ) - 1)) -
            (pH + pL) * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) =
          (pL * (H.card : ℝ) - pH * (L.card : ℝ)) /
            (((H.card : ℝ) + (L.card : ℝ) - 1) * ((H.card : ℝ) + (L.card : ℝ))) := by
        field_simp [ne_of_gt hden1, ne_of_gt hden2]
        ring
      have hle0 : (pL * (H.card : ℝ) - pH * (L.card : ℝ)) /
          (((H.card : ℝ) + (L.card : ℝ) - 1) * ((H.card : ℝ) + (L.card : ℝ))) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (le_of_lt hden2) (le_of_lt hden1))
      have h1 : pH * (((H.card : ℝ) - 1) / ((H.card : ℝ) + (L.card : ℝ) - 1)) +
          pL * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ) - 1)) ≤
          (pH + pL) * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) := by linarith
      have hcomb : (pH + pL) * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) +
          pM * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) =
          (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ)) := by
        have : pH + pL + pM = 1 := by linarith
        calc
          (pH + pL) * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) +
              pM * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ)))
              = (pH + pL + pM) * ((H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))) := by ring
          _ = (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ)) := by rw [this, one_mul]
      linarith

private theorem filter_card_measurable (G : BetaSamplingGame μ α β) (j : ℕ) (p : ℝ → Prop)
    [DecidablePred p] (hp : MeasurableSet {x : ℝ | p x}) :
    Measurable[G.ℰ j] (fun ω ↦ (((G.S j ω).filter fun A ↦ p (G.w j ω A)).card : ℝ)) := by
  have heq : (fun ω ↦ (((G.S j ω).filter fun A ↦ p (G.w j ω A)).card : ℝ)) =
      fun ω ↦ ∑ A : α,
        Set.indicator ({ω' | A ∈ G.S j ω'} ∩ {ω' | p (G.w j ω' A)}) (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    have hcard : (((G.S j ω).filter fun A ↦ p (G.w j ω A)).card : ℝ) =
        ∑ _A ∈ (G.S j ω).filter (fun A ↦ p (G.w j ω A)), (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hA' := Finset.mem_filter.mp hA
      exact (Set.indicator_of_mem
        (show ω ∈ {ω' | A ∈ G.S j ω'} ∩ {ω' | p (G.w j ω' A)} from ⟨hA'.1, hA'.2⟩)
        (fun _ ↦ (1 : ℝ))).symm
    · intro A _ hnot
      have hnot' : ω ∉ {ω' | A ∈ G.S j ω'} ∩ {ω' | p (G.w j ω' A)} := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨h.1, h.2⟩)
      exact Set.indicator_of_notMem hnot' (fun _ ↦ (1 : ℝ))
  rw [heq]
  refine Finset.measurable_sum _ fun A _ ↦ measurable_const.indicator ?_
  exact (G.hS_meas j A).inter ((G.hw_meas j A) hp)

theorem highLowStat_measurable (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) :
    Measurable[G.ℰ j] (G.highLowStat j t) := by
  classical
  unfold highLowStat highCount lowCount highClass lowClass
  have h1 := G.filter_card_measurable j (fun x ↦ β ^ 2 * t ≤ x) measurableSet_Ici
  have h2 := G.filter_card_measurable j (fun x ↦ x < t) measurableSet_Iio
  exact h1.div (h1.add h2)

theorem highLowStat_nonneg (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ G.highLowStat j t ω :=
  hlStat_nonneg β t (G.S j ω) (G.w j ω)

theorem highLowStat_le_one (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) :
    G.highLowStat j t ω ≤ 1 :=
  hlStat_le_one β t (G.S j ω) (G.w j ω)

theorem highLowStat_integrable [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) :
    Integrable (G.highLowStat j t) μ :=
  Integrable.of_bound ((G.highLowStat_measurable j t).mono (G.ℰ.le j) le_rfl).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (G.highLowStat_nonneg j t ω)]
      exact G.highLowStat_le_one j t ω)

/-- **Lemma 3.4 (`lem:high-low-super-martingale`, `main.tex:521-609`)**:
For every threshold $t \ge 0$, $(Z_j(t))_{j \ge 0}$ is a bounded supermartingale with respect to
$(\mathcal{E}_j)_{j \ge 0}$. -/
theorem highLowStat_supermartingale [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β)
    {t : ℝ} (ht : 0 ≤ t) :
    IsBoundedSupermartingale (fun j ω ↦ G.highLowStat j t ω) G.ℰ μ := by
  classical
  refine ⟨supermartingale_of_setIntegral_succ_le
    (fun j ↦ (G.highLowStat_measurable j t).stronglyMeasurable)
    (fun j ↦ G.highLowStat_integrable j t) (fun j E hE ↦ ?_),
    ⟨1, fun j ↦ ae_of_all _ fun ω ↦ by
      rw [abs_of_nonneg (G.highLowStat_nonneg j t ω)]
      exact G.highLowStat_le_one j t ω⟩⟩
  let f_del : α → Ω → ℝ := fun A ω ↦ hlStat β t ((G.S j ω).erase A) (G.w j ω)
  have hf_del_meas : ∀ A, Measurable[G.ℰ j] (f_del A) := fun A ↦ by
    have hfilt_meas : ∀ (p : ℝ → Prop) [DecidablePred p], MeasurableSet {x : ℝ | p x} →
        Measurable[G.ℰ j]
          (fun ω ↦ ((((G.S j ω).erase A).filter fun B ↦ p (G.w j ω B)).card : ℝ)) := by
      intro p _ hp
      have heq : (fun ω ↦ ((((G.S j ω).erase A).filter fun B ↦ p (G.w j ω B)).card : ℝ)) =
          fun ω ↦ ∑ B ∈ Finset.univ.erase A,
            Set.indicator ({ω' | B ∈ G.S j ω'} ∩ {ω' | p (G.w j ω' B)})
              (fun _ ↦ (1 : ℝ)) ω := by
        ext ω
        have hsub : ((G.S j ω).erase A).filter (fun B ↦ p (G.w j ω B)) ⊆ Finset.univ.erase A := by
          intro B hB
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).1,
            Finset.mem_univ B⟩
        have hcard : ((((G.S j ω).erase A).filter fun B ↦ p (G.w j ω B)).card : ℝ) =
            ∑ _B ∈ ((G.S j ω).erase A).filter (fun B ↦ p (G.w j ω B)), (1 : ℝ) := by simp
        rw [hcard, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun B hB ↦ ?_
          have hB' := Finset.mem_filter.mp hB
          exact (Set.indicator_of_mem
            (show ω ∈ {ω' | B ∈ G.S j ω'} ∩ {ω' | p (G.w j ω' B)}
              from ⟨Finset.mem_of_mem_erase hB'.1, hB'.2⟩)
            (fun _ ↦ (1 : ℝ))).symm
        · intro B hBu hnot
          have hne : B ≠ A := (Finset.mem_erase.mp hBu).1
          have hnot' : ω ∉ {ω' | B ∈ G.S j ω'} ∩ {ω' | p (G.w j ω' B)} := fun h ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, h.1⟩, h.2⟩)
          exact Set.indicator_of_notMem hnot' (fun _ ↦ (1 : ℝ))
      rw [heq]
      refine Finset.measurable_sum _ fun B _ ↦ measurable_const.indicator ?_
      exact (G.hS_meas j B).inter ((G.hw_meas j B) hp)
    unfold f_del hlStat
    have h1 := hfilt_meas (fun x ↦ β ^ 2 * t ≤ x) measurableSet_Ici
    have h2 := hfilt_meas (fun x ↦ x < t) measurableSet_Iio
    exact h1.div (h1.add h2)
  have hf_del_bdd : ∀ A, ∃ C, ∀ ω, |f_del A ω| ≤ C := fun A ↦
    ⟨1, fun ω ↦ by
      rw [abs_of_nonneg (hlStat_nonneg β t _ _)]
      exact hlStat_le_one β t _ _⟩
  have hstep := G.setIntegral_step_le j (G.highLowStat_integrable (j + 1) t)
    (G.highLowStat_measurable j t)
    ⟨1, fun ω ↦ by
      rw [abs_of_nonneg (G.highLowStat_nonneg j t ω)]
      exact G.highLowStat_le_one j t ω⟩
    hf_del_meas hf_del_bdd
    (fun ω hfalse ↦ by
      obtain ⟨hS, hw⟩ := G.hstep_no_del j ω hfalse
      change hlStat β t (G.S (j + 1) ω) (G.w (j + 1) ω) ≤ hlStat β t (G.S j ω) (G.w j ω)
      rw [hS]
      exact hlStat_mono_of_weight_le (G.S j ω) hw)
    (fun ω A htrue hAeq ↦ by
      obtain ⟨-, -, Astar, _, hAstar_eq, hS, hw⟩ := G.hstep_del j ω htrue
      have hEq : A = Astar := Option.some.inj (hAeq.symm.trans hAstar_eq)
      subst hEq
      change hlStat β t (G.S (j + 1) ω) (G.w (j + 1) ω) ≤ hlStat β t ((G.S j ω).erase A) (G.w j ω)
      rw [hS]
      exact hlStat_mono_of_weight_le ((G.S j ω).erase A) hw) hE
  refine le_trans hstep ?_
  have hrhs_int : Integrable (fun ω ↦ (1 - G.delProb j ω) * G.highLowStat j t ω +
      G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) μ := by
    have h1 : Integrable (fun ω ↦ (1 - G.delProb j ω) * G.highLowStat j t ω) μ :=
      Integrable.of_bound
        (((measurable_const.sub (G.hdelProb_meas j)).mul (G.highLowStat_measurable j t)).mono
          (G.ℰ.le j) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have ⟨h0, h1⟩ := G.hdelProb_mem j ω
          have ha : |1 - G.delProb j ω| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
          have hb : |G.highLowStat j t ω| ≤ 1 := by
            rw [abs_of_nonneg (G.highLowStat_nonneg j t ω)]; exact G.highLowStat_le_one j t ω
          nlinarith [abs_nonneg (1 - G.delProb j ω), abs_nonneg (G.highLowStat j t ω)])
    have h2 : Integrable (fun ω ↦ G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) μ := by
      have heq : (fun ω ↦ G.delProb j ω * ∑ A ∈ G.S j ω, G.π j ω A * f_del A ω) =
          fun ω ↦ ∑ A : α, (G.delProb j ω * G.π j ω A) * f_del A ω := by
        ext ω
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (G.S j ω))]
        · refine Finset.sum_congr rfl fun A _ ↦ by ring
        · intro A _ hnot; rw [G.hπ_zero_of_not_mem j ω A hnot, mul_zero, zero_mul]
      rw [heq]
      refine MeasureTheory.integrable_finsetSum _ fun A _ ↦ ?_
      exact Integrable.of_bound
        ((((G.hdelProb_meas j).mul (G.hπ_meas j A)).mul (hf_del_meas A)).mono (G.ℰ.le j)
          le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hnn := mul_nonneg (G.hdelProb_mem j ω).1 (G.hπ_nonneg j ω A)
          have ha : |G.delProb j ω * G.π j ω A| ≤ 1 := by
            rw [abs_of_nonneg hnn]; exact G.delProb_mul_pi_le_one j ω A
          have hb : |f_del A ω| ≤ 1 := by
            rw [abs_of_nonneg (hlStat_nonneg β t _ _)]; exact hlStat_le_one β t _ _
          nlinarith [abs_nonneg (G.delProb j ω * G.π j ω A), abs_nonneg (f_del A ω)])
    exact h1.add h2
  refine setIntegral_mono_on hrhs_int.integrableOn (G.highLowStat_integrable j t).integrableOn
    (G.ℰ.le j _ hE) fun ω _ ↦ ?_
  have ⟨hd0, _⟩ := G.hdelProb_mem j ω
  by_cases hne : (G.S j ω).Nonempty
  · by_cases hpos : 0 < totalWeight (G.S j ω) (G.w j ω)
    · have hsum_le := G.sum_pi_hlStat_erase_le j ω ht hne hpos
      nlinarith
    · have hzero : totalWeight (G.S j ω) (G.w j ω) = 0 :=
        le_antisymm (not_lt.mp hpos) (G.totalWeight_nonneg j ω)
      rw [G.hdelProb_zero_of_stopped j ω (Or.inr hzero), sub_zero, one_mul, zero_mul, add_zero]
  · have hemp : G.S j ω = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [G.hdelProb_zero_of_stopped j ω (Or.inl hemp), sub_zero, one_mul, zero_mul, add_zero]

/-- **Lemma 3.4, one-step form (`lem:high-low-super-martingale`, `main.tex:523-526`)**:
$\mathbf{E}[Z_{j+1}(t) \mid \mathcal{E}_j] \le Z_j(t)$ almost surely for every $j \ge 0$ and
$t \ge 0$. -/
theorem highLowStat_condExp_succ_le [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    μ[G.highLowStat (j + 1) t | G.ℰ j] ≤ᵐ[μ] G.highLowStat j t :=
  (G.highLowStat_supermartingale ht).supermartingale.condExp_ae_le (Nat.le_succ j)

/-- **Lemma 3.4, multi-step form (`lem:high-low-super-martingale`, `main.tex:527-530`)**:
$\mathbf{E}[Z_k(t) \mid \mathcal{E}_s] \le Z_s(t)$ almost surely for every $0 \le s < k$ and
$t \ge 0$. -/
theorem highLowStat_condExp_le [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β)
    {s k : ℕ} (hsk : s < k) {t : ℝ} (ht : 0 ≤ t) :
    μ[G.highLowStat k t | G.ℰ s] ≤ᵐ[μ] G.highLowStat s t :=
  bounded_supermartingale_tower (G.highLowStat_supermartingale ht) hsk

/-- **Lemma 3.5 (`lem:tail`, `main.tex:625-657`)**: Layer-cake identity
$\rho_j = \int_0^\infty N_j(t)\, dt$. -/
theorem avgWeight_eq_integral_tailFrac (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) :
    G.avgWeight j ω = ∫ t in Set.Ioi (0 : ℝ), G.tailFrac j t ω := by
  by_cases hcard : (G.S j ω).card = 0
  · simp [avgWeight_eq, tailFrac, hcard]
  · have hterm_int : ∀ A ∈ G.S j ω,
        IntegrableOn (fun t : ℝ ↦ (Set.Ioc 0 (G.w j ω A)).indicator (fun _ ↦ (1 : ℝ)) t)
          (Set.Ioi 0) volume := fun A _ ↦ by
      have hsub : Integrable (fun t : ℝ ↦ (Set.Ioc 0 (G.w j ω A)).indicator (fun _ ↦ (1 : ℝ)) t)
          volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      exact hsub.integrableOn
    have hcongr : Set.EqOn (fun t ↦ G.tailFrac j t ω)
        (fun t ↦ ((G.S j ω).card : ℝ)⁻¹ *
          ∑ A ∈ G.S j ω, (Set.Ioc 0 (G.w j ω A)).indicator (fun _ ↦ (1 : ℝ)) t)
        (Set.Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := ht
      dsimp only [tailFrac]
      rw [div_eq_inv_mul]
      congr 1
      have hcard_eq : (((G.S j ω).filter fun A ↦ t ≤ G.w j ω A).card : ℝ) =
          ∑ A ∈ G.S j ω, if t ≤ G.w j ω A then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hcard_eq]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hle : t ≤ G.w j ω A
      · have hmem : t ∈ Set.Ioc 0 (G.w j ω A) := ⟨ht0, hle⟩
        simp [hle, Set.indicator_of_mem hmem]
      · simp [hle]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      MeasureTheory.integral_finsetSum _ hterm_int]
    have heach : ∀ A ∈ G.S j ω,
        ∫ t in Set.Ioi (0 : ℝ),
          (Set.Ioc 0 (G.w j ω A)).indicator (fun _ ↦ (1 : ℝ)) t = G.w j ω A := fun A _ ↦ by
      rw [setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
        setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le (G.hw_nonneg j ω A), sub_zero]
    rw [Finset.sum_congr rfl heach, avgWeight_eq, totalWeight_eq_sum]
    ring

theorem tailFrac_nonneg (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) :
    0 ≤ G.tailFrac j t ω :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem tailFrac_le_one (G : BetaSamplingGame μ α β) (j : ℕ) (t : ℝ) (ω : Ω) :
    G.tailFrac j t ω ≤ 1 := by
  unfold tailFrac
  by_cases hcard : (G.S j ω).card = 0
  · simp [hcard]
  · rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_filter_le (G.S j ω) _

/-- Comparison $Z_s(t) \le N_s(t)$ (`main.tex:661-668`). -/
theorem highLowStat_le_tailFrac (G : BetaSamplingGame μ α β) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    G.highLowStat s t ω ≤ G.tailFrac s t ω := by
  have hβsq : 1 ≤ β ^ 2 := by nlinarith [G.hβ]
  have hβ2 : t ≤ β ^ 2 * t := by nlinarith
  set S := G.S s ω
  set H := G.highClass s t ω
  set M := G.midClass s t ω
  set L := G.lowClass s t ω
  have hge_eq : S.filter (fun A ↦ t ≤ G.w s ω A) = H ∪ M := by
    ext A
    simp only [H, M, highClass, midClass, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hA, hle⟩
      by_cases h1 : β ^ 2 * t ≤ G.w s ω A
      · exact Or.inl ⟨hA, h1⟩
      · exact Or.inr ⟨hA, hle, not_le.mp h1⟩
    · rintro (⟨hA, h1⟩ | ⟨hA, h2, _⟩)
      · exact ⟨hA, le_trans hβ2 h1⟩
      · exact ⟨hA, h2⟩
  have hHM_disj : Disjoint H M := by
    rw [Finset.disjoint_left]
    intro A hH hM
    simp only [H, M, highClass, midClass, Finset.mem_filter] at hH hM
    linarith
  have hS_eq : S = (S.filter fun A ↦ t ≤ G.w s ω A) ∪ L := by
    ext A
    simp only [L, lowClass, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hA
      by_cases h : t ≤ G.w s ω A
      · exact Or.inl ⟨hA, h⟩
      · exact Or.inr ⟨hA, not_le.mp h⟩
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
  have hgeL_disj : Disjoint (S.filter fun A ↦ t ≤ G.w s ω A) L := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [L, lowClass, Finset.mem_filter] at h1 h2
    linarith
  have hcard_ge : (S.filter fun A ↦ t ≤ G.w s ω A).card = H.card + M.card := by
    rw [hge_eq, Finset.card_union_of_disjoint hHM_disj]
  have hcard_S : S.card = H.card + M.card + L.card := by
    conv_lhs => rw [hS_eq]
    rw [Finset.card_union_of_disjoint hgeL_disj, hcard_ge]
  unfold highLowStat tailFrac highCount lowCount
  change (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ)) ≤
    (((S.filter fun A ↦ t ≤ G.w s ω A).card : ℝ)) / (S.card : ℝ)
  rw [hcard_ge, hcard_S]
  push_cast
  by_cases hHL : (H.card : ℝ) + (L.card : ℝ) = 0
  · rw [hHL, div_zero]
    exact div_nonneg (by positivity) (by positivity)
  · have hHL_pos : 0 < (H.card : ℝ) + (L.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hHL)
    have hS_pos : 0 < (H.card : ℝ) + (M.card : ℝ) + (L.card : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) M.card]
    rw [div_le_div_iff₀ hHL_pos hS_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) M.card, Nat.cast_nonneg (α := ℝ) L.card]

/-- Comparison $N_k(\beta^2 t) \le Z_k(t)$ (`main.tex:672-679`). -/
theorem tailFrac_le_highLowStat (G : BetaSamplingGame μ α β) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    G.tailFrac k (β ^ 2 * t) ω ≤ G.highLowStat k t ω := by
  have hβsq : 1 ≤ β ^ 2 := by nlinarith [G.hβ]
  have hβ2 : t ≤ β ^ 2 * t := by nlinarith
  set S := G.S k ω
  set H := G.highClass k t ω
  set L := G.lowClass k t ω
  have hHL_disj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro A hH hL
    simp only [H, L, highClass, lowClass, Finset.mem_filter] at hH hL
    linarith
  have hHL_sub : H ∪ L ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hHL_le : H.card + L.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hHL_disj]
    exact Finset.card_le_card hHL_sub
  unfold tailFrac highLowStat highCount lowCount
  change (H.card : ℝ) / (S.card : ℝ) ≤ (H.card : ℝ) / ((H.card : ℝ) + (L.card : ℝ))
  by_cases hHL : (H.card : ℝ) + (L.card : ℝ) = 0
  · have hH0 : H.card = 0 := by
      have : (H.card : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) L.card]
      exact_mod_cast this
    simp [hH0]
  · have hHL_pos : 0 < (H.card : ℝ) + (L.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hHL)
    have hleR : (H.card : ℝ) + (L.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hHL_le
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hHL_pos hleR

private theorem tailFrac_measurable_uncurry (G : BetaSamplingGame μ α β) (j : ℕ) (c : ℝ) :
    Measurable (fun p : Ω × ℝ ↦ G.tailFrac j (c * p.2) p.1) := by
  have hnum : Measurable (fun p : Ω × ℝ ↦
      (((G.S j p.1).filter fun A ↦ c * p.2 ≤ G.w j p.1 A).card : ℝ)) := by
    have heq : (fun p : Ω × ℝ ↦
        (((G.S j p.1).filter fun A ↦ c * p.2 ≤ G.w j p.1 A).card : ℝ)) =
        fun p ↦ ∑ A : α,
          Set.indicator ({q : Ω × ℝ | A ∈ G.S j q.1} ∩ {q : Ω × ℝ | c * q.2 ≤ G.w j q.1 A})
            (fun _ ↦ (1 : ℝ)) p := by
      ext ⟨ω, t⟩
      have hcard : (((G.S j ω).filter fun A ↦ c * t ≤ G.w j ω A).card : ℝ) =
          ∑ _A ∈ (G.S j ω).filter (fun A ↦ c * t ≤ G.w j ω A), (1 : ℝ) := by simp
      rw [hcard, ← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hA' := Finset.mem_filter.mp hA
        exact (Set.indicator_of_mem
          (show (ω, t) ∈ {q : Ω × ℝ | A ∈ G.S j q.1} ∩ {q : Ω × ℝ | c * q.2 ≤ G.w j q.1 A}
            from ⟨hA'.1, hA'.2⟩)
          (fun _ ↦ (1 : ℝ))).symm
      · intro A _ hnot
        have hnot' : (ω, t) ∉ {q : Ω × ℝ | A ∈ G.S j q.1} ∩ {q : Ω × ℝ | c * q.2 ≤ G.w j q.1 A} :=
          fun h ↦ hnot (Finset.mem_filter.mpr ⟨h.1, h.2⟩)
        exact Set.indicator_of_notMem hnot' (fun _ ↦ (1 : ℝ))
    rw [heq]
    refine Finset.measurable_sum _ fun A _ ↦ measurable_const.indicator ?_
    have hS' : MeasurableSet {q : Ω × ℝ | A ∈ G.S j q.1} :=
      measurable_fst (G.ℰ.le j _ (G.hS_meas j A))
    have hle' : MeasurableSet {q : Ω × ℝ | c * q.2 ≤ G.w j q.1 A} :=
      measurableSet_le (measurable_const.mul measurable_snd)
        (((G.hw_meas j A).mono (G.ℰ.le j) le_rfl).comp measurable_fst)
    exact hS'.inter hle'
  have hden : Measurable (fun p : Ω × ℝ ↦ ((G.S j p.1).card : ℝ)) :=
    ((G.card_measurable j).mono (G.ℰ.le j) le_rfl).comp measurable_fst
  exact hnum.div hden

private theorem tailFrac_integrableOn_Ioi (G : BetaSamplingGame μ α β) (j : ℕ) (ω : Ω) :
    IntegrableOn (fun t : ℝ ↦ G.tailFrac j t ω) (Set.Ioi 0) volume := by
  have hmeas_t : Measurable (fun t : ℝ ↦ G.tailFrac j t ω) := by
    have heq : (fun t : ℝ ↦ G.tailFrac j t ω) =
        (fun p : Ω × ℝ ↦ G.tailFrac j (1 * p.2) p.1) ∘ (fun t ↦ (ω, t)) := by
      ext t; simp
    rw [heq]
    exact (G.tailFrac_measurable_uncurry j 1).comp (measurable_const.prodMk measurable_id)
  have hdom : IntegrableOn (fun t : ℝ ↦ (Set.Ioc 0 G.bound).indicator (fun _ ↦ (1 : ℝ)) t)
      (Set.Ioi 0) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  refine hdom.mono' hmeas_t.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (G.tailFrac_nonneg j t ω)]
  by_cases hle : t ≤ G.bound
  · have hmem : t ∈ Set.Ioc 0 G.bound := ⟨ht, hle⟩
    rw [Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))]
    exact G.tailFrac_le_one j t ω
  · have hnot : t ∉ Set.Ioc 0 G.bound := fun h ↦ hle h.2
    rw [Set.indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))]
    unfold tailFrac
    have hemp : (G.S j ω).filter (fun A ↦ t ≤ G.w j ω A) = ∅ := by
      ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hA hleA
      exact hle (le_trans hleA (G.hw_le_bound j ω A hA))
    simp [hemp]

private theorem tailFrac_integrable_omega [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β)
    (j : ℕ) (t : ℝ) :
    Integrable (G.tailFrac j t) μ := by
  classical
  have hmeas : Measurable (G.tailFrac j t) :=
    ((G.filter_card_measurable j (fun x ↦ t ≤ x) measurableSet_Ici).div
      (G.card_measurable j)).mono (G.ℰ.le j) le_rfl
  exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (G.tailFrac_nonneg j t ω)]
    exact G.tailFrac_le_one j t ω)

/-- **Theorem 3.1 (`thm:improved-sampling`, `main.tex:421-428, 659-712`)**:
In the $\beta$-sampling game, for every adversary and every $0 \le s < k$,
$\mathbf{E}[\rho_k \mid \mathcal{E}_s] \le \beta^2 \rho_s$ almost surely. -/
theorem improved_sampling_bound [IsFiniteMeasure μ] (G : BetaSamplingGame μ α β)
    {s k : ℕ} (hsk : s < k) :
    μ[G.avgWeight k | G.ℰ s] ≤ᵐ[μ] fun ω ↦ β ^ 2 * G.avgWeight s ω := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one G.hβ
  have hβ2pos : 0 < β ^ 2 := sq_pos_of_pos hβpos
  refine condExp_ae_le_of_forall_setIntegral_le (G.ℰ.le s) (G.avgWeight_integrable k)
    ((measurable_const.mul (G.avgWeight_measurable s)).stronglyMeasurable)
    ((G.avgWeight_integrable s).const_mul (β ^ 2)) fun E hE ↦ ?_
  have hE0 : MeasurableSet E := G.ℰ.le s _ hE
  suffices hdiv : (β ^ 2)⁻¹ * ∫ ω in E, G.avgWeight k ω ∂μ ≤ ∫ ω in E, G.avgWeight s ω ∂μ by
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hβ2pos)
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ2pos), one_mul] at hmul
    simpa only [integral_const_mul] using hmul
  have hRHS_nn : 0 ≤ ∫ ω in E, G.avgWeight s ω ∂μ :=
    setIntegral_nonneg hE0 fun ω _ ↦ G.avgWeight_nonneg s ω
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn]
  have hscale_k : ∀ ω, (β ^ 2)⁻¹ * G.avgWeight k ω =
      ∫ t in Set.Ioi (0 : ℝ), G.tailFrac k (β ^ 2 * t) ω := fun ω ↦ by
    rw [G.avgWeight_eq_integral_tailFrac k ω,
      MeasureTheory.integral_comp_mul_left_Ioi (fun x ↦ G.tailFrac k x ω) 0 hβ2pos,
      mul_zero, smul_eq_mul]
  have htail_int_k : ∀ ω, IntegrableOn (fun t ↦ G.tailFrac k (β ^ 2 * t) ω) (Set.Ioi 0) volume :=
    fun ω ↦ by
      rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (fun x ↦ G.tailFrac k x ω) 0 hβ2pos,
        mul_zero]
      exact G.tailFrac_integrableOn_Ioi k ω
  have hL_eq : ENNReal.ofReal ((β ^ 2)⁻¹ * ∫ ω in E, G.avgWeight k ω ∂μ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω in E, ENNReal.ofReal (G.tailFrac k (β ^ 2 * t) ω) ∂μ := by
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal ((G.avgWeight_integrable k).const_mul _).integrableOn
        (ae_of_all _ fun ω ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt hβ2pos))
          (G.avgWeight_nonneg k ω))]
    have hinner : ∀ ω, ENNReal.ofReal ((β ^ 2)⁻¹ * G.avgWeight k ω) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (G.tailFrac k (β ^ 2 * t) ω) := fun ω ↦ by
      rw [hscale_k ω, ofReal_integral_eq_lintegral_ofReal (htail_int_k ω)
        (ae_of_all _ fun t ↦ G.tailFrac_nonneg k (β ^ 2 * t) ω)]
    simp_rw [hinner]
    exact lintegral_lintegral_swap
      (ENNReal.measurable_ofReal.comp (G.tailFrac_measurable_uncurry k (β ^ 2))).aemeasurable
  have hR_eq : ENNReal.ofReal (∫ ω in E, G.avgWeight s ω ∂μ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω in E, ENNReal.ofReal (G.tailFrac s t ω) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (G.avgWeight_integrable s).integrableOn
      (ae_of_all _ fun ω ↦ G.avgWeight_nonneg s ω)]
    have hinner : ∀ ω, ENNReal.ofReal (G.avgWeight s ω) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (G.tailFrac s t ω) := fun ω ↦ by
      rw [G.avgWeight_eq_integral_tailFrac s ω,
        ofReal_integral_eq_lintegral_ofReal (G.tailFrac_integrableOn_Ioi s ω)
          (ae_of_all _ fun t ↦ G.tailFrac_nonneg s t ω)]
    simp_rw [hinner]
    have hm1 : Measurable (fun p : Ω × ℝ ↦ G.tailFrac s p.2 p.1) := by
      have heq : (fun p : Ω × ℝ ↦ G.tailFrac s p.2 p.1) =
          fun p : Ω × ℝ ↦ G.tailFrac s (1 * p.2) p.1 := by ext ⟨ω, t⟩; simp
      rw [heq]
      exact G.tailFrac_measurable_uncurry s 1
    exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hm1).aemeasurable
  rw [hL_eq, hR_eq]
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [← ofReal_integral_eq_lintegral_ofReal (G.tailFrac_integrable_omega k (β ^ 2 * t)).integrableOn
        (ae_of_all _ fun ω ↦ G.tailFrac_nonneg k (β ^ 2 * t) ω),
      ← ofReal_integral_eq_lintegral_ofReal (G.tailFrac_integrable_omega s t).integrableOn
        (ae_of_all _ fun ω ↦ G.tailFrac_nonneg s t ω)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ∫ ω in E, G.tailFrac k (β ^ 2 * t) ω ∂μ ≤ ∫ ω in E, G.highLowStat k t ω ∂μ :=
    setIntegral_mono_on (G.tailFrac_integrable_omega k (β ^ 2 * t)).integrableOn
      (G.highLowStat_integrable k t).integrableOn hE0
      fun ω _ ↦ G.tailFrac_le_highLowStat k ht0 ω
  have h2 : ∫ ω in E, G.highLowStat k t ω ∂μ ≤ ∫ ω in E, G.highLowStat s t ω ∂μ :=
    (G.highLowStat_supermartingale ht0).supermartingale.setIntegral_le (Nat.le_of_lt hsk) hE
  have h3 : ∫ ω in E, G.highLowStat s t ω ∂μ ≤ ∫ ω in E, G.tailFrac s t ω ∂μ :=
    setIntegral_mono_on (G.highLowStat_integrable s t).integrableOn
      (G.tailFrac_integrable_omega s t).integrableOn hE0
      fun ω _ ↦ G.highLowStat_le_tailFrac s ht0 ω
  linarith

end BetaSamplingGame

end Papers.arxiv_2608_02318

end
