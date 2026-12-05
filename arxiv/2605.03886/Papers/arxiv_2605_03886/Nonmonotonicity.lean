module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Cha, Seongchan Lee, Antonin Schrab,
   Ilmun Kim, "More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo
   Permutation Tests", arXiv:2605.03886 (v1), https://arxiv.org/abs/2605.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03886.Setup

/-!
# Power Non-Monotonicity, Infinitely Many Strict Local Maxima, and Budget Design Criteria

Formalizes Section 3 (`\label{sec: nonmonotonicity}`) and Appendix A.1 (proof of
`\label{thm:nonmonotonicity}`) from:
Suman Cha, Seongchan Lee, Antonin Schrab, and Ilmun Kim,
*More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo Permutation Tests*
(`arXiv:2605.03886v1`).

## Main declarations

- `criticalCountDiff`, `criticalCount_sub_pred_eq_ite`, `criticalCountDiff_mem_pair`,
  `monotone_criticalCount`: backward difference $d_B = k_B - k_{B-1} \in \{0, 1\}$, jump/plateau
  classification, and monotonicity of $k_B$.
- `condPower_jump_eq`, `condPower_pred_lt_of_jump`, `condPower_plateau_eq`,
  `condPower_succ_lt_of_plateau`: exact one-step jump and plateau identities and strict
  conditional power inequalities on $\{q(\mathcal{X}) < 1\}$.
- `uncondPower_pred_lt_of_jump`, `uncondPower_succ_lt_of_plateau`,
  `uncondPower_strict_local_max_of_jump_plateau`: **Theorem 1(i)**
  (`\label{thm:nonmonotonicity}`(i)), proving $\mathrm{Pow}(B - 1) < \mathrm{Pow}(B)$ and
  $\mathrm{Pow}(B + 1) < \mathrm{Pow}(B)$ at every jump--plateau index $B \ge 2$.
- `tendsto_criticalCount_div`, `frequently_criticalCountDiff_eq_zero`,
  `frequently_criticalCountDiff_eq_one`, `frequently_jump_plateau`,
  `infinite_strict_local_max_uncondPower`: **Theorem 1(ii)** (`\label{thm:nonmonotonicity}`(ii)),
  establishing $k_B / B \to \alpha$, infinitely many jump and plateau steps, infinitely many
  jump--plateau indices, and infinitely many strict local maxima of $B \mapsto \mathrm{Pow}(B)$.
- `criticalCount_plateau_of_jump_of_le_half`, `uncondPower_strict_local_max_of_jump_of_le_half`,
  `jump_plateau_of_mul_eq_natCast`, `uncondPower_strict_local_max_of_mul_eq_natCast`: **Remark 1**
  (`\label{rem:half-alpha}`) for $\alpha \in (0, 1/2]$ and the practical integer-alignment
  criterion $(B + 1)\alpha \in \mathbb{N}$.
- `jumpPlateauSet`, `designSet`, `jumpPlateauSet_eq_designSet`, `designSet_eq_of_le_half`,
  `designSet_eq_ceil_sub_one_of_le_half`, `designSet_one_div_natCast`,
  `designSet_standard_levels`: refined design criterion (`\label{eq:Balpha_frac}`,
  `\label{eq:Balpha_half}`) and **Corollary 1** (`\label{cor:rational_levels}`,
  `\label{eq:Balpha_rational}`).
-/

@[expose] public section

namespace Papers.arxiv_2605_03886

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

/-! ### Section 3 & Appendix A.1: Plateaus and jumps of the critical count $k_B$ -/

section CriticalCountPlateausAndJumps

/-- Backward difference $d_B \coloneqq k_B - k_{B-1}$ of the integer critical count
$k_B = \lfloor (B + 1)\alpha \rfloor - 1$. -/
noncomputable def criticalCountDiff (α : ℝ) (B : ℕ) : ℤ :=
  criticalCount α B - criticalCount α (B - 1)

/-- Definitional equation for `criticalCountDiff`. -/
theorem criticalCountDiff_def (α : ℝ) (B : ℕ) :
    criticalCountDiff α B = criticalCount α B - criticalCount α (B - 1) := rfl

/-- For $B \ge 1$, $k_{B-1} = \lfloor B\alpha \rfloor - 1$. -/
theorem criticalCount_sub_one (α : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    criticalCount α (B - 1) = ⌊(B : ℝ) * α⌋ - 1 := by
  rw [criticalCount_def, Nat.sub_add_cancel hB]

/-- For $B \ge 1$, the backward difference $d_B = k_B - k_{B-1}$ equals
$\lfloor (B + 1)\alpha \rfloor - \lfloor B\alpha \rfloor$. -/
theorem criticalCount_sub_pred_eq_floor_sub (α : ℝ) {B : ℕ} (hB : 1 ≤ B) :
    criticalCount α B - criticalCount α (B - 1) =
      ⌊((B + 1 : ℕ) : ℝ) * α⌋ - ⌊(B : ℝ) * α⌋ := by
  rw [criticalCount_sub_one α hB, criticalCount_def]; ring

/-- For $\alpha \in [0, 1]$ and any $x \in \mathbb{R}$,
$\lfloor x + \alpha \rfloor - \lfloor x \rfloor$ is either $0$ or $1$. -/
theorem floor_add_sub_floor_eq_zero_or_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x : ℝ) :
    ⌊x + α⌋ - ⌊x⌋ = 0 ∨ ⌊x + α⌋ - ⌊x⌋ = 1 := by
  have h1 : ⌊x⌋ ≤ ⌊x + α⌋ := Int.floor_mono (by linarith)
  have h2 : ⌊x + α⌋ ≤ ⌊x⌋ + 1 := by rw [← Int.floor_add_one]; exact Int.floor_mono (by linarith)
  omega

/-- Piecewise-constant increment formula for $k_B - k_{B-1}$ (Section 3 & Appendix A.1):
for $\alpha \in [0, 1]$ and $B \ge 1$, $k_B - k_{B-1} = 1$ if
$\lfloor (B + 1)\alpha \rfloor = \lfloor B\alpha \rfloor + 1$, and $0$ otherwise. -/
theorem criticalCount_sub_pred_eq_ite {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {B : ℕ} (hB : 1 ≤ B) :
    criticalCount α B - criticalCount α (B - 1) =
      if ⌊((B + 1 : ℕ) : ℝ) * α⌋ = ⌊(B : ℝ) * α⌋ + 1 then 1 else 0 := by
  rw [criticalCount_sub_pred_eq_floor_sub α hB]
  have hcast : ((B + 1 : ℕ) : ℝ) * α = (B : ℝ) * α + α := by push_cast; ring
  rcases floor_add_sub_floor_eq_zero_or_one hα₀ hα₁ ((B : ℝ) * α) with h0 | h1 <;>
    rw [← hcast] at * <;> split_ifs <;> omega

/-- For $\alpha \in [0, 1]$, the backward difference $d_B = k_B - k_{B-1}$ takes values in
$\{0, 1\}$. -/
theorem criticalCountDiff_mem_pair {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (B : ℕ) :
    criticalCountDiff α B = 0 ∨ criticalCountDiff α B = 1 := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · left; simp [criticalCountDiff_def]
  · rw [criticalCountDiff_def, criticalCount_sub_pred_eq_ite hα₀ hα₁ hB]; split_ifs <;> omega

/-- For $\alpha \in [0, 1]$, $0 \le d_B$. -/
theorem criticalCountDiff_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (B : ℕ) :
    0 ≤ criticalCountDiff α B := by
  rcases criticalCountDiff_mem_pair hα₀ hα₁ B with h | h <;> omega

/-- For $\alpha \in [0, 1]$, $d_B \le 1$. -/
theorem criticalCountDiff_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (B : ℕ) :
    criticalCountDiff α B ≤ 1 := by
  rcases criticalCountDiff_mem_pair hα₀ hα₁ B with h | h <;> omega

/-- For $\alpha \ge 0$, the critical count $B \mapsto k_B$ is monotone nondecreasing. -/
theorem monotone_criticalCount {α : ℝ} (hα : 0 ≤ α) : Monotone (criticalCount α) := by
  intro B₁ B₂ hB
  rw [criticalCount_def, criticalCount_def]
  have hle : ((B₁ + 1 : ℕ) : ℝ) * α ≤ ((B₂ + 1 : ℕ) : ℝ) * α := by gcongr
  exact sub_le_sub_right (Int.floor_mono hle) 1

/-- Lower bound $-1 \le k_B$ for $\alpha \ge 0$. -/
theorem neg_one_le_criticalCount {α : ℝ} (hα : 0 ≤ α) (B : ℕ) : -1 ≤ criticalCount α B := by
  rw [criticalCount_def]
  have h0 : (0 : ℤ) ≤ ⌊((B + 1 : ℕ) : ℝ) * α⌋ := Int.floor_nonneg.2 (by positivity)
  omega

/-- Upper bound $k_B \le B - 1$ for $\alpha < 1$. -/
theorem criticalCount_le_sub_one {α : ℝ} (hα : α < 1) (B : ℕ) :
    criticalCount α B ≤ (B : ℤ) - 1 := by
  rw [criticalCount_def]
  have hlt : ⌊((B + 1 : ℕ) : ℝ) * α⌋ < (B : ℤ) + 1 := by
    rw [Int.floor_lt]
    have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    calc
      ((B + 1 : ℕ) : ℝ) * α < ((B + 1 : ℕ) : ℝ) * 1 := mul_lt_mul_of_pos_left hα hpos
      _ = (((B : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
  omega

/-- At a jump index $B$ ($k_B - k_{B-1} = 1$) with $\alpha \ge 0$, the critical count $k_B$ is
nonnegative. -/
theorem criticalCount_nonneg_of_jump {α : ℝ} (hα : 0 ≤ α) {B : ℕ}
    (hjump : criticalCount α B - criticalCount α (B - 1) = 1) : 0 ≤ criticalCount α B := by
  have hprev := neg_one_le_criticalCount hα (B - 1); omega

/-- At a jump index $B \ge 1$ with $\alpha \in [0, 1)$, $(k_{B-1} + 1).\mathrm{toNat} \le B - 1$. -/
theorem toNat_criticalCount_pred_add_one_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {B : ℕ}
    (hB : 1 ≤ B) (hjump : criticalCount α B - criticalCount α (B - 1) = 1) :
    (criticalCount α (B - 1) + 1).toNat ≤ B - 1 := by
  have hle := criticalCount_le_sub_one hα₁ B
  have hprev := neg_one_le_criticalCount hα₀ (B - 1)
  omega

end CriticalCountPlateausAndJumps

/-! ### Appendix A.1: Jump and plateau decompositions of conditional power -/

section ConditionalPowerSteps

/-- Strict positivity of every interior binomial point mass: for $r \le n$ and $q \in (0, 1)$,
$\mathbb{P}(\mathrm{Binomial}(n, q) = r) > 0$. -/
theorem binomial_real_singleton_pos {n r : ℕ} (hr : r ≤ n) {q : unitInterval}
    (hq₀ : 0 < (q : ℝ)) (hq₁ : (q : ℝ) < 1) : 0 < Bin(n, q).real {r} := by
  rw [binomial_real_singleton]
  have hchoose : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hr)
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.2 hq₁
  positivity

variable (G : Type*) [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {𝒳 : Type*} [MulAction G 𝒳]

/-- **Conditional power jump identity** (Appendix A.1): if $B \ge 1$, $\alpha \ge 0$, and
$k_B - k_{B-1} = 1$, then
$\phi_B(\mathcal{X}) = \phi_{B-1}(\mathcal{X}) +
(1 - q(\mathcal{X}))\,\mathbb{P}(\mathrm{Binomial}(B - 1, q(\mathcal{X})) = k_{B-1} + 1)$. -/
theorem condPower_jump_eq [Fintype G] (T : 𝒳 → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) {B : ℕ} (hB : 1 ≤ B)
    (hjump : criticalCount α B - criticalCount α (B - 1) = 1) (x : 𝒳) :
    condPower G T α B x =
      condPower G T α (B - 1) x +
        (1 - (exceedanceProb G T x : ℝ)) *
          Bin(B - 1, exceedanceProb G T x).real {(criticalCount α (B - 1) + 1).toNat} := by
  have hkB : 0 ≤ criticalCount α B := criticalCount_nonneg_of_jump hα₀ hjump
  have hprev : -1 ≤ criticalCount α (B - 1) := neg_one_le_criticalCount hα₀ (B - 1)
  have hB_eq : B - 1 + 1 = B := Nat.sub_add_cancel hB
  rcases eq_or_lt_of_le hprev with hneg | hnonneg
  · have hk1 : criticalCount α (B - 1) = -1 := hneg.symm
    have hk0 : criticalCount α B = 0 := by omega
    have hprev_neg : criticalCount α (B - 1) < 0 := by omega
    rw [condPower_eq_zero_of_criticalCount_neg G T hprev_neg x,
      condPower_eq_binomial_Iic G T hkB x, hk0, hk1]
    simp only [Int.toNat_zero, neg_add_cancel, zero_add]
    have hIic0 : Set.Iic (0 : ℕ) = {0} := by ext r; simp
    rw [hIic0, binomial_real_zero, binomial_real_zero, ← hB_eq, Nat.add_sub_cancel, pow_succ']
  · have hk_prev : 0 ≤ criticalCount α (B - 1) := by omega
    rw [condPower_eq_binomial_Iic G T hkB x, condPower_eq_binomial_Iic G T hk_prev x]
    have htoNat : (criticalCount α B).toNat = (criticalCount α (B - 1)).toNat + 1 := by omega
    have htoNat' : (criticalCount α (B - 1) + 1).toNat =
        (criticalCount α (B - 1)).toNat + 1 := by omega
    rw [htoNat, htoNat', ← binomial_real_succ_Iic_succ, hB_eq]

/-- At a jump index $B \ge 1$ ($k_B - k_{B-1} = 1$) with $\alpha \ge 0$, the conditional power is
nondecreasing for every dataset: $\phi_{B-1}(\mathcal{X}) \le \phi_B(\mathcal{X})$. -/
theorem condPower_pred_le_of_jump [Finite G] (T : 𝒳 → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) {B : ℕ}
    (hB : 1 ≤ B) (hjump : criticalCount α B - criticalCount α (B - 1) = 1) (x : 𝒳) :
    condPower G T α (B - 1) x ≤ condPower G T α B x := by
  cases nonempty_fintype G
  rw [condPower_jump_eq G T hα₀ hB hjump x]
  have h1q : 0 ≤ 1 - (exceedanceProb G T x : ℝ) :=
    sub_nonneg.2 (unitInterval.le_one (exceedanceProb G T x))
  have hmass : 0 ≤ Bin(B - 1, exceedanceProb G T x).real {(criticalCount α (B - 1) + 1).toNat} :=
    measureReal_nonneg
  linarith [mul_nonneg h1q hmass]

/-- At a jump index $B \ge 1$ ($k_B - k_{B-1} = 1$) with $\alpha \in [0, 1)$, the conditional power
strictly increases on $\{q(\mathcal{X}) < 1\}$:
$\phi_{B-1}(\mathcal{X}) < \phi_B(\mathcal{X})$. -/
theorem condPower_pred_lt_of_jump [Fintype G] (T : 𝒳 → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {B : ℕ} (hB : 1 ≤ B) (hjump : criticalCount α B - criticalCount α (B - 1) = 1) {x : 𝒳}
    (hq : (exceedanceProb G T x : ℝ) < 1) :
    condPower G T α (B - 1) x < condPower G T α B x := by
  rw [condPower_jump_eq G T hα₀ hB hjump x]
  have h1q : 0 < 1 - (exceedanceProb G T x : ℝ) := sub_pos.2 hq
  have hr : (criticalCount α (B - 1) + 1).toNat ≤ B - 1 :=
    toNat_criticalCount_pred_add_one_le hα₀ hα₁ hB hjump
  have hmass : 0 < Bin(B - 1, exceedanceProb G T x).real {(criticalCount α (B - 1) + 1).toNat} :=
    binomial_real_singleton_pos hr (exceedanceProb_pos G T x) hq
  linarith [mul_pos h1q hmass]

/-- On the complement $\{q(\mathcal{X}) = 1\}$, the conditional power is unchanged at a jump step:
$\phi_B(\mathcal{X}) = \phi_{B-1}(\mathcal{X})$. -/
theorem condPower_pred_eq_of_jump_of_eq_one [Fintype G] (T : 𝒳 → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    {B : ℕ} (hB : 1 ≤ B) (hjump : criticalCount α B - criticalCount α (B - 1) = 1) {x : 𝒳}
    (hq : (exceedanceProb G T x : ℝ) = 1) :
    condPower G T α B x = condPower G T α (B - 1) x := by
  rw [condPower_jump_eq G T hα₀ hB hjump x, hq, sub_self, zero_mul, add_zero]

/-- **Conditional power plateau identity** (Appendix A.1) when $k_{B+1} = k_B \ge 0$:
$\phi_{B+1}(\mathcal{X}) = \phi_B(\mathcal{X}) -
q(\mathcal{X})\,\mathbb{P}(\mathrm{Binomial}(B, q(\mathcal{X})) = k_B)$. -/
theorem condPower_plateau_eq [Fintype G] (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ}
    (hplat : criticalCount α (B + 1) - criticalCount α B = 0)
    (hk : 0 ≤ criticalCount α B) (x : 𝒳) :
    condPower G T α (B + 1) x =
      condPower G T α B x -
        (exceedanceProb G T x : ℝ) *
          Bin(B, exceedanceProb G T x).real {(criticalCount α B).toNat} := by
  have hk_eq : criticalCount α (B + 1) = criticalCount α B := sub_eq_zero.1 hplat
  have hk1 : 0 ≤ criticalCount α (B + 1) := hk_eq ▸ hk
  rw [condPower_eq_binomial_Iic G T hk1 x, condPower_eq_binomial_Iic G T hk x, hk_eq,
    binomial_real_succ_Iic]

/-- General plateau identity holding for arbitrary $k_{B+1} = k_B \in \mathbb{Z}$ (including
$k_B = -1$). -/
theorem condPower_plateau_eq_setOf [Fintype G] (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ}
    (hplat : criticalCount α (B + 1) - criticalCount α B = 0) (x : 𝒳) :
    condPower G T α (B + 1) x =
      condPower G T α B x -
        (exceedanceProb G T x : ℝ) *
          Bin(B, exceedanceProb G T x).real {r : ℕ | (r : ℤ) = criticalCount α B} := by
  have hk_eq : criticalCount α (B + 1) = criticalCount α B := sub_eq_zero.1 hplat
  rcases lt_or_ge (criticalCount α B) 0 with hneg | hnonneg
  · have hneg1 : criticalCount α (B + 1) < 0 := hk_eq ▸ hneg
    have hempty : {r : ℕ | (r : ℤ) = criticalCount α B} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [condPower_eq_zero_of_criticalCount_neg G T hneg1 x,
      condPower_eq_zero_of_criticalCount_neg G T hneg x, hempty, measureReal_empty, mul_zero,
      sub_zero]
  · rw [condPower_plateau_eq G T hplat hnonneg x]
    congr 3; ext r; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]; omega

/-- On a plateau ($k_{B+1} - k_B = 0$), the conditional power is nonincreasing for every dataset:
$\phi_{B+1}(\mathcal{X}) \le \phi_B(\mathcal{X})$. -/
theorem condPower_succ_le_of_plateau [Finite G] (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ}
    (hplat : criticalCount α (B + 1) - criticalCount α B = 0) (x : 𝒳) :
    condPower G T α (B + 1) x ≤ condPower G T α B x := by
  cases nonempty_fintype G
  rw [condPower_plateau_eq_setOf G T hplat x]
  have hq : 0 ≤ (exceedanceProb G T x : ℝ) := (exceedanceProb G T x).2.1
  have hmass : 0 ≤ Bin(B, exceedanceProb G T x).real {r : ℕ | (r : ℤ) = criticalCount α B} :=
    measureReal_nonneg
  linarith [mul_nonneg hq hmass]

/-- On a plateau ($k_{B+1} - k_B = 0$) with $k_B \ge 0$ and $\alpha < 1$, the conditional power
strictly decreases on $\{q(\mathcal{X}) < 1\}$:
$\phi_{B+1}(\mathcal{X}) < \phi_B(\mathcal{X})$. -/
theorem condPower_succ_lt_of_plateau [Fintype G] (T : 𝒳 → ℝ) {α : ℝ} (hα₁ : α < 1) {B : ℕ}
    (hplat : criticalCount α (B + 1) - criticalCount α B = 0)
    (hk : 0 ≤ criticalCount α B) {x : 𝒳} (hq : (exceedanceProb G T x : ℝ) < 1) :
    condPower G T α (B + 1) x < condPower G T α B x := by
  rw [condPower_plateau_eq G T hplat hk x]
  have hle : criticalCount α B ≤ (B : ℤ) - 1 := criticalCount_le_sub_one hα₁ B
  have hr : (criticalCount α B).toNat ≤ B := by omega
  have hq_pos : 0 < (exceedanceProb G T x : ℝ) := exceedanceProb_pos G T x
  have hmass : 0 < Bin(B, exceedanceProb G T x).real {(criticalCount α B).toNat} :=
    binomial_real_singleton_pos hr hq_pos hq
  linarith [mul_pos hq_pos hmass]

end ConditionalPowerSteps

/-! ### Theorem 1(i): Strict local maxima of unconditional power at jump--plateau indices -/

section TheoremOnePartOne

private theorem integral_lt_integral_of_le_of_lt_on {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} {f g : 𝒳 → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hle : ∀ x, f x ≤ g x) {A : Set 𝒳} (hA : 0 < P.real A)
    (hlt : ∀ x ∈ A, f x < g x) :
    ∫ x, f x ∂P < ∫ x, g x ∂P := by
  rw [← sub_pos, ← integral_sub hg hf,
    integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.2 (hle x)) (hg.sub hf)]
  have hPA : 0 < P A := by
    by_contra h
    have h0 : P A = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
    simp [measureReal_def, h0] at hA
  refine hPA.trans_le (measure_mono fun x hx ↦ ?_)
  simp only [Function.mem_support, ne_eq, sub_eq_zero]
  exact (hlt x hx).ne'

variable (G : Type*) [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableConstSMul G 𝒳]

/-- Under Assumption 1 (`NonDegenerateExceedance G P T`), a jump $k_B - k_{B-1} = 1$ at $B \ge 1$
strictly increases the unconditional power: $\mathrm{Pow}(B - 1) < \mathrm{Pow}(B)$. -/
theorem uncondPower_pred_lt_of_jump (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (hnd : NonDegenerateExceedance G P T)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {B : ℕ} (hB : 1 ≤ B)
    (hjump : criticalCount α B - criticalCount α (B - 1) = 1) :
    uncondPower G P T α (B - 1) < uncondPower G P T α B := by
  rw [uncondPower_def, uncondPower_def]
  exact integral_lt_integral_of_le_of_lt_on
    (integrable_condPower G P hT α (B - 1))
    (integrable_condPower G P hT α B)
    (condPower_pred_le_of_jump G T hα₀ hB hjump)
    hnd
    (fun _ hx ↦ condPower_pred_lt_of_jump G T hα₀ hα₁ hB hjump hx)

/-- Under Assumption 1 (`NonDegenerateExceedance G P T`), a plateau $k_{B+1} - k_B = 0$ with
$k_B \ge 0$ strictly decreases the unconditional power:
$\mathrm{Pow}(B + 1) < \mathrm{Pow}(B)$. -/
theorem uncondPower_succ_lt_of_plateau (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (hnd : NonDegenerateExceedance G P T)
    {α : ℝ} (hα₁ : α < 1) {B : ℕ}
    (hplat : criticalCount α (B + 1) - criticalCount α B = 0)
    (hk : 0 ≤ criticalCount α B) :
    uncondPower G P T α (B + 1) < uncondPower G P T α B := by
  rw [uncondPower_def, uncondPower_def]
  exact integral_lt_integral_of_le_of_lt_on
    (integrable_condPower G P hT α (B + 1))
    (integrable_condPower G P hT α B)
    (condPower_succ_le_of_plateau G T hplat)
    hnd
    (fun _ hx ↦ condPower_succ_lt_of_plateau G T hα₁ hplat hk hx)

/-- **Theorem 1(i)** (`\label{thm:nonmonotonicity}`(i)): Under Assumption 1
($\mathbb{P}(q(\mathcal{X}) < 1) > 0$), for $\alpha \in (0, 1)$ and any budget $B \ge 1$ satisfying
the jump--plateau condition $k_B - k_{B-1} = 1$ and $k_{B+1} - k_B = 0$, $\mathrm{Pow}(B)$ is a
strict local maximum:
$\mathrm{Pow}(B - 1) < \mathrm{Pow}(B)$ and $\mathrm{Pow}(B + 1) < \mathrm{Pow}(B)$. -/
theorem uncondPower_strict_local_max_of_jump_plateau (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (hnd : NonDegenerateExceedance G P T)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {B : ℕ} (hB : 1 ≤ B)
    (hjump : criticalCount α B - criticalCount α (B - 1) = 1)
    (hplat : criticalCount α (B + 1) - criticalCount α B = 0) :
    uncondPower G P T α (B - 1) < uncondPower G P T α B ∧
      uncondPower G P T α (B + 1) < uncondPower G P T α B :=
  ⟨uncondPower_pred_lt_of_jump G P hT hnd hα₀.le hα₁ hB hjump,
    uncondPower_succ_lt_of_plateau G P hT hnd hα₁ hplat
      (criticalCount_nonneg_of_jump hα₀.le hjump)⟩

end TheoremOnePartOne

/-! ### Theorem 1(ii): Infinitely many jump--plateau indices and strict local maxima -/

section TheoremOnePartTwo

/-- Real-valued sandwich $(B + 1)\alpha - 2 < k_B \le (B + 1)\alpha - 1$ (Appendix A.1). -/
theorem lt_criticalCount_and_le (α : ℝ) (B : ℕ) :
    ((B + 1 : ℕ) : ℝ) * α - 2 < (criticalCount α B : ℝ) ∧
      (criticalCount α B : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * α - 1 := by
  rw [criticalCount_def, Int.cast_sub, Int.cast_one]
  exact ⟨by linarith [Int.sub_one_lt_floor (((B + 1 : ℕ) : ℝ) * α)],
    by linarith [Int.floor_le (((B + 1 : ℕ) : ℝ) * α)]⟩

/-- Asymptotic critical-count ratio $k_B / B \to \alpha$ as $B \to \infty$ (Appendix A.1). -/
theorem tendsto_criticalCount_div (α : ℝ) :
    Tendsto (fun B : ℕ ↦ (criticalCount α B : ℝ) / (B : ℝ)) atTop (𝓝 α) := by
  have h_inv : Tendsto (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_low : Tendsto (fun B : ℕ ↦ α + (α - 2) * (B : ℝ)⁻¹) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv)
  have h_high : Tendsto (fun B : ℕ ↦ α + (α - 1) * (B : ℝ)⁻¹) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_high ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
    have hlt := (lt_criticalCount_and_le α B).1.le
    rw [le_div_iff₀ hBpos]
    calc
      (α + (α - 2) * (B : ℝ)⁻¹) * (B : ℝ) = ((B + 1 : ℕ) : ℝ) * α - 2 := by
        push_cast; field_simp [hBpos.ne']; ring
      _ ≤ (criticalCount α B : ℝ) := hlt
  · filter_upwards [eventually_ge_atTop 1] with B hB
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
    have hle := (lt_criticalCount_and_le α B).2
    rw [div_le_iff₀ hBpos]
    calc
      (criticalCount α B : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * α - 1 := hle
      _ = (α + (α - 1) * (B : ℝ)⁻¹) * (B : ℝ) := by
        push_cast; field_simp [hBpos.ne']; ring

/-- For $\alpha \in (0, 1)$, plateaus $d_B = 0$ occur infinitely often (Appendix A.1). -/
theorem frequently_criticalCountDiff_eq_zero {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ᶠ B in atTop, criticalCountDiff α B = 0 := by
  rw [Filter.frequently_atTop]
  intro B₀
  by_contra! hne
  have hall1 : ∀ B ≥ B₀, criticalCountDiff α B = 1 := by
    intro B hB
    rcases criticalCountDiff_mem_pair hα₀ hα₁.le B with h0 | h1
    · exact False.elim (hne B hB h0)
    · exact h1
  have hlin : ∀ n : ℕ, criticalCount α (B₀ + n) = criticalCount α B₀ + (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := hall1 (B₀ + (n + 1)) (by omega)
      rw [criticalCountDiff_def, show B₀ + (n + 1) - 1 = B₀ + n by omega] at hd
      omega
  obtain ⟨n, hn⟩ := exists_nat_gt ((((B₀ + 1 : ℕ) : ℝ) * α - 1 - (criticalCount α B₀ : ℝ)) /
    (1 - α))
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have hn' : ((B₀ + 1 : ℕ) : ℝ) * α - 1 - (criticalCount α B₀ : ℝ) < (n : ℝ) * (1 - α) :=
    (div_lt_iff₀ h1α).1 hn
  have hub := (lt_criticalCount_and_le α (B₀ + n)).2
  have hlin_real : (criticalCount α (B₀ + n) : ℝ) = (criticalCount α B₀ : ℝ) + (n : ℝ) := by
    exact_mod_cast hlin n
  push_cast at hub hn'
  have hexp1 : ((B₀ : ℝ) + (n : ℝ) + 1) * α = ((B₀ : ℝ) + 1) * α + (n : ℝ) * α := by ring
  have hexp2 : (n : ℝ) * (1 - α) = (n : ℝ) - (n : ℝ) * α := by ring
  linarith

/-- For $\alpha \in (0, 1)$, jumps $d_B = 1$ occur infinitely often (Appendix A.1). -/
theorem frequently_criticalCountDiff_eq_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ᶠ B in atTop, criticalCountDiff α B = 1 := by
  rw [Filter.frequently_atTop]
  intro B₀
  by_contra! hne
  have hall0 : ∀ B ≥ B₀, criticalCountDiff α B = 0 := by
    intro B hB
    rcases criticalCountDiff_mem_pair hα₀.le hα₁ B with h0 | h1
    · exact h0
    · exact False.elim (hne B hB h1)
  have hconst : ∀ n : ℕ, criticalCount α (B₀ + n) = criticalCount α B₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := hall0 (B₀ + (n + 1)) (by omega)
      rw [criticalCountDiff_def, show B₀ + (n + 1) - 1 = B₀ + n by omega] at hd
      omega
  obtain ⟨n, hn⟩ := exists_nat_gt (((criticalCount α B₀ : ℝ) + 2) / α)
  have hn' : (criticalCount α B₀ : ℝ) + 2 < (n : ℝ) * α := (div_lt_iff₀ hα₀).1 hn
  have hlb := (lt_criticalCount_and_le α (B₀ + n)).1
  have hconst_real : (criticalCount α (B₀ + n) : ℝ) = (criticalCount α B₀ : ℝ) := by
    exact_mod_cast hconst n
  have hB₀_nonneg : 0 ≤ ((B₀ + 1 : ℕ) : ℝ) * α := by positivity
  push_cast at hlb hB₀_nonneg
  have hexp : ((B₀ : ℝ) + (n : ℝ) + 1) * α = ((B₀ : ℝ) + 1) * α + (n : ℝ) * α := by ring
  linarith

/-- For $\alpha \in (0, 1)$, the jump--plateau pattern $(d_B, d_{B+1}) = (1, 0)$ occurs infinitely
often (Appendix A.1). -/
theorem frequently_jump_plateau {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ᶠ B in atTop,
      criticalCount α B - criticalCount α (B - 1) = 1 ∧
        criticalCount α (B + 1) - criticalCount α B = 0 := by
  rw [Filter.frequently_atTop]
  intro B₁
  by_contra! hno
  have himp : ∀ B ≥ B₁, criticalCountDiff α B = 1 → criticalCountDiff α (B + 1) = 1 := by
    intro B hB h1
    rcases criticalCountDiff_mem_pair hα₀.le hα₁.le (B + 1) with h0 | h1'
    · exact False.elim (hno B hB h1 h0)
    · exact h1'
  obtain ⟨Bstar, hBstar_ge, hBstar1⟩ :=
    (Filter.frequently_atTop.1 (frequently_criticalCountDiff_eq_one hα₀ hα₁.le)) B₁
  have hall1 : ∀ n : ℕ, criticalCountDiff α (Bstar + n) = 1 := by
    intro n
    induction n with
    | zero => simpa using hBstar1
    | succ n ih => exact himp (Bstar + n) (by omega) ih
  obtain ⟨B, hB_ge, hB0⟩ :=
    (Filter.frequently_atTop.1 (frequently_criticalCountDiff_eq_zero hα₀.le hα₁)) Bstar
  have h1 := hall1 (B - Bstar)
  rw [Nat.add_sub_of_le hB_ge] at h1
  omega

/-- For $\alpha \in (0, 1)$, the set of jump--plateau budgets $B \ge 2$ is infinite. -/
theorem infinite_setOf_jump_plateau {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    {B : ℕ | 2 ≤ B ∧ criticalCount α B - criticalCount α (B - 1) = 1 ∧
      criticalCount α (B + 1) - criticalCount α B = 0}.Infinite := by
  rw [← Nat.frequently_atTop_iff_infinite]
  exact ((frequently_jump_plateau hα₀ hα₁).and_eventually (eventually_ge_atTop 2)).mono
    fun B hB ↦ ⟨hB.2, hB.1⟩

/-- **Theorem 1(ii)** (`\label{thm:nonmonotonicity}`(ii)): Under Assumption 1
($\mathbb{P}(q(\mathcal{X}) < 1) > 0$) and $\alpha \in (0, 1)$, the unconditional power curve
$B \mapsto \mathrm{Pow}(B)$ has infinitely many strict local maxima $B \ge 2$. -/
theorem infinite_strict_local_max_uncondPower (G : Type*) [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳] [MulAction G 𝒳]
    [MeasurableConstSMul G 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (hnd : NonDegenerateExceedance G P T)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    {B : ℕ | 2 ≤ B ∧ uncondPower G P T α (B - 1) < uncondPower G P T α B ∧
      uncondPower G P T α (B + 1) < uncondPower G P T α B}.Infinite := by
  refine Set.Infinite.mono (fun B hB ↦ ?_) (infinite_setOf_jump_plateau hα₀ hα₁)
  exact ⟨hB.1, uncondPower_strict_local_max_of_jump_plateau G P hT hnd hα₀ hα₁
    (le_trans (by decide : 1 ≤ 2) hB.1) hB.2.1 hB.2.2⟩

end TheoremOnePartTwo

/-! ### Remark 1, practical alignment criterion, and refined design criterion -/

section DesignCriteria

private theorem cast_floor_add_sub_floor (x α : ℝ) :
    ((⌊x + α⌋ - ⌊x⌋ : ℤ) : ℝ) = Int.fract x + α - Int.fract (x + α) := by
  rw [Int.fract, Int.fract, Int.cast_sub]; ring

/-- For $\alpha \in [0, 1]$, $\lfloor x + \alpha \rfloor - \lfloor x \rfloor = 1$ if and only if
$\mathrm{Int.fract}(x + \alpha) < \alpha$. -/
theorem floor_add_sub_floor_eq_one_iff_fract_add_lt {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x : ℝ) :
    ⌊x + α⌋ - ⌊x⌋ = 1 ↔ Int.fract (x + α) < α := by
  have hcast := cast_floor_add_sub_floor x α
  have hfx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfx1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases floor_add_sub_floor_eq_zero_or_one hα₀ hα₁ x with h0 | h1
  · rw [h0] at hcast ⊢; simp only [Int.cast_zero] at hcast
    exact ⟨fun h ↦ by omega, fun hlt ↦ by linarith⟩
  · rw [h1] at hcast ⊢; simp only [Int.cast_one, true_iff] at hcast ⊢; linarith

/-- For $\alpha \in [0, 1)$, $\lfloor x + \alpha \rfloor - \lfloor x \rfloor = 1$ if and only if
$1 - \alpha \le \mathrm{Int.fract}(x)$. -/
theorem floor_add_sub_floor_eq_one_iff_le_fract {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : ℝ) :
    ⌊x + α⌋ - ⌊x⌋ = 1 ↔ 1 - α ≤ Int.fract x := by
  have hcast := cast_floor_add_sub_floor x α
  have hfx0 : 0 ≤ Int.fract (x + α) := Int.fract_nonneg (x + α)
  have hfx1 : Int.fract (x + α) < 1 := Int.fract_lt_one (x + α)
  rcases floor_add_sub_floor_eq_zero_or_one hα₀ hα₁.le x with h0 | h1
  · rw [h0] at hcast ⊢; simp only [Int.cast_zero] at hcast
    exact ⟨fun h ↦ by omega, fun hle ↦ by linarith⟩
  · rw [h1] at hcast ⊢; simp only [Int.cast_one, true_iff] at hcast ⊢; linarith

/-- For $\alpha \in [0, 1)$, $\lfloor x + \alpha \rfloor - \lfloor x \rfloor = 0$ if and only if
$\mathrm{Int.fract}(x) < 1 - \alpha$. -/
theorem floor_add_sub_floor_eq_zero_iff_fract_lt {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (x : ℝ) :
    ⌊x + α⌋ - ⌊x⌋ = 0 ↔ Int.fract x < 1 - α := by
  rcases floor_add_sub_floor_eq_zero_or_one hα₀ hα₁.le x with h0 | h1
  · simp only [h0, true_iff]
    by_contra! hle
    have h1 := (floor_add_sub_floor_eq_one_iff_le_fract hα₀ hα₁ x).2 hle
    omega
  · have hle := (floor_add_sub_floor_eq_one_iff_le_fract hα₀ hα₁ x).1 h1
    exact ⟨fun h ↦ by omega, fun hlt ↦ by linarith⟩

/-- Fractional-part characterization of a jump at $B$: for $\alpha \in (0, 1)$ and any
$B \in \mathbb{N}$, $k_B - k_{B-1} = 1 \iff \mathrm{Int.fract}((B + 1)\alpha) < \alpha$. -/
theorem criticalCount_jump_iff_fract_lt {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (B : ℕ) :
    criticalCount α B - criticalCount α (B - 1) = 1 ↔
      Int.fract (((B + 1 : ℕ) : ℝ) * α) < α := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · have hfl : ⌊α⌋ = 0 := Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [Int.fract]; simp [hfl]
  · rw [criticalCount_sub_pred_eq_floor_sub α hB,
      show ((B + 1 : ℕ) : ℝ) * α = (B : ℝ) * α + α by push_cast; ring]
    exact floor_add_sub_floor_eq_one_iff_fract_add_lt hα₀.le hα₁.le ((B : ℝ) * α)

/-- Fractional-part characterization of a plateau at $B + 1$: for $\alpha \in [0, 1)$ and any
$B \in \mathbb{N}$, $k_{B+1} - k_B = 0 \iff \mathrm{Int.fract}((B + 1)\alpha) < 1 - \alpha$. -/
theorem criticalCount_plateau_iff_fract_lt {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (B : ℕ) :
    criticalCount α (B + 1) - criticalCount α B = 0 ↔
      Int.fract (((B + 1 : ℕ) : ℝ) * α) < 1 - α := by
  rw [criticalCount_def, criticalCount_def, sub_sub_sub_cancel_right,
    show ((B + 1 + 1 : ℕ) : ℝ) * α = ((B + 1 : ℕ) : ℝ) * α + α by push_cast; ring]
  exact floor_add_sub_floor_eq_zero_iff_fract_lt hα₀ hα₁ (((B + 1 : ℕ) : ℝ) * α)

/-- **Remark 1** (`\label{rem:half-alpha}`): when $\alpha \in (0, 1/2]$, a jump at $B$
($k_B - k_{B-1} = 1$) automatically forces a plateau at $B + 1$ ($k_{B+1} - k_B = 0$). -/
theorem criticalCount_plateau_of_jump_of_le_half {α : ℝ} (hα₀ : 0 < α) (hα_half : α ≤ 1 / 2)
    {B : ℕ} (hjump : criticalCount α B - criticalCount α (B - 1) = 1) :
    criticalCount α (B + 1) - criticalCount α B = 0 := by
  have hα₁ : α < 1 := by linarith
  rw [criticalCount_plateau_iff_fract_lt hα₀.le hα₁]
  have hlt := (criticalCount_jump_iff_fract_lt hα₀ hα₁ B).1 hjump
  linarith

/-- **Remark 1** (`\label{rem:half-alpha}`): under Assumption 1 and $\alpha \in (0, 1/2]$, every
jump index $B \ge 1$ ($k_B - k_{B-1} = 1$) is automatically a strict local maximizer of
$\mathrm{Pow}$. -/
theorem uncondPower_strict_local_max_of_jump_of_le_half (G : Type*) [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MulAction G 𝒳] [MeasurableConstSMul G 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (hnd : NonDegenerateExceedance G P T)
    {α : ℝ} (hα₀ : 0 < α) (hα_half : α ≤ 1 / 2) {B : ℕ} (hB : 1 ≤ B)
    (hjump : criticalCount α B - criticalCount α (B - 1) = 1) :
    uncondPower G P T α (B - 1) < uncondPower G P T α B ∧
      uncondPower G P T α (B + 1) < uncondPower G P T α B :=
  uncondPower_strict_local_max_of_jump_plateau G P hT hnd hα₀ (by linarith) hB hjump
    (criticalCount_plateau_of_jump_of_le_half hα₀ hα_half hjump)

/-- **Simple practical criterion** (Section 3): if $\alpha \in (0, 1)$ and $(B + 1)\alpha = j$ for
some $j \in \mathbb{N}$, then $B$ satisfies both the jump condition $k_B - k_{B-1} = 1$ and the
subsequent plateau condition $k_{B+1} - k_B = 0$. -/
theorem jump_plateau_of_mul_eq_natCast {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {B j : ℕ}
    (hBj : ((B + 1 : ℕ) : ℝ) * α = (j : ℝ)) :
    criticalCount α B - criticalCount α (B - 1) = 1 ∧
      criticalCount α (B + 1) - criticalCount α B = 0 := by
  have hfract : Int.fract (((B + 1 : ℕ) : ℝ) * α) = 0 := by
    rw [hBj, show (j : ℝ) = ((j : ℤ) : ℝ) by push_cast; rfl, Int.fract_intCast]
  rw [criticalCount_jump_iff_fract_lt hα₀ hα₁ B,
    criticalCount_plateau_iff_fract_lt hα₀.le hα₁ B, hfract]
  exact ⟨hα₀, sub_pos.2 hα₁⟩

/-- **Simple practical criterion** (Section 3): under Assumption 1 and $\alpha \in (0, 1)$, any
budget $B \in \mathbb{N}$ such that $(B + 1)\alpha \in \mathbb{N}$ is a strict local maximizer of
$\mathrm{Pow}$. -/
theorem uncondPower_strict_local_max_of_mul_eq_natCast (G : Type*) [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MulAction G 𝒳] [MeasurableConstSMul G 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {T : 𝒳 → ℝ} (hT : Measurable T) (hnd : NonDegenerateExceedance G P T)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {B j : ℕ}
    (hBj : ((B + 1 : ℕ) : ℝ) * α = (j : ℝ)) :
    uncondPower G P T α (B - 1) < uncondPower G P T α B ∧
      uncondPower G P T α (B + 1) < uncondPower G P T α B := by
  have hjp := jump_plateau_of_mul_eq_natCast hα₀ hα₁ hBj
  have hB : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | hpos
    · have h0 := hjp.1; norm_num at h0
    · exact hpos
  exact uncondPower_strict_local_max_of_jump_plateau G P hT hnd hα₀ hα₁ hB hjp.1 hjp.2

/-- Set of jump--plateau indices $B \in \mathbb{N}$ satisfying $k_B - k_{B-1} = 1$ and
$k_{B+1} - k_B = 0$. -/
def jumpPlateauSet (α : ℝ) : Set ℕ :=
  {B : ℕ | criticalCount α B - criticalCount α (B - 1) = 1 ∧
    criticalCount α (B + 1) - criticalCount α B = 0}

/-- Refined design set $\mathcal{B}_\alpha = \{B \in \mathbb{N} : \mathrm{frac}\{(B + 1)\alpha\} <
\min(\alpha, 1 - \alpha)\}$ (`\label{eq:Balpha_frac}`). -/
def designSet (α : ℝ) : Set ℕ :=
  {B : ℕ | Int.fract (((B + 1 : ℕ) : ℝ) * α) < min α (1 - α)}

/-- Pointwise equivalence between the jump--plateau condition and the fractional-part criterion
$\mathrm{frac}\{(B + 1)\alpha\} < \min(\alpha, 1 - \alpha)$ (`\label{eq:Balpha_frac}`). -/
theorem jump_and_plateau_iff_fract_lt_min {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (B : ℕ) :
    (criticalCount α B - criticalCount α (B - 1) = 1 ∧
      criticalCount α (B + 1) - criticalCount α B = 0) ↔
      Int.fract (((B + 1 : ℕ) : ℝ) * α) < min α (1 - α) := by
  rw [criticalCount_jump_iff_fract_lt hα₀ hα₁ B,
    criticalCount_plateau_iff_fract_lt hα₀.le hα₁ B, lt_min_iff]

/-- Set equality $\mathrm{jumpPlateauSet}\,\alpha = \mathcal{B}_\alpha$ (`\label{eq:Balpha_frac}`).
-/
theorem jumpPlateauSet_eq_designSet {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    jumpPlateauSet α = designSet α := by
  ext B; exact jump_and_plateau_iff_fract_lt_min hα₀ hα₁ B

/-- First equality of `\label{eq:Balpha_half}`: for $\alpha \in (0, 1/2]$,
$\mathcal{B}_\alpha = \{B \in \mathbb{N} : \mathrm{frac}\{(B + 1)\alpha\} < \alpha\}$. -/
theorem designSet_eq_of_le_half {α : ℝ} (hα_half : α ≤ 1 / 2) :
    designSet α = {B : ℕ | Int.fract (((B + 1 : ℕ) : ℝ) * α) < α} := by
  ext B; simp only [designSet, Set.mem_ofPred_eq, min_eq_left (by linarith : α ≤ 1 - α)]

/-- Key ceiling equivalence underlying `\label{eq:Balpha_half}`: for $\alpha \in (0, 1)$,
$\mathrm{frac}\{(B + 1)\alpha\} < \alpha$ if and only if $B = \lceil j / \alpha \rceil_+ - 1$ for
some integer $j \ge 1$. -/
theorem fract_mul_lt_iff_exists_ceil_sub_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (B : ℕ) :
    Int.fract (((B + 1 : ℕ) : ℝ) * α) < α ↔
      ∃ j : ℕ, 1 ≤ j ∧ B = ⌈(j : ℝ) / α⌉₊ - 1 := by
  constructor
  · intro hlt
    let jz : ℤ := ⌊((B + 1 : ℕ) : ℝ) * α⌋
    have hjz_pos : 1 ≤ jz := by
      by_contra! hle0
      have hjz_nonneg : 0 ≤ jz := Int.floor_nonneg.2 (by positivity)
      have hjz0 : jz = 0 := by omega
      have hge : α ≤ ((B + 1 : ℕ) : ℝ) * α := by
        have hB1 : (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos B
        nlinarith
      have hfr : Int.fract (((B + 1 : ℕ) : ℝ) * α) = ((B + 1 : ℕ) : ℝ) * α := by
        rw [Int.fract, show ⌊((B + 1 : ℕ) : ℝ) * α⌋ = 0 from hjz0]; simp
      linarith
    refine ⟨jz.toNat, by omega, ?_⟩
    have hj_cast : ((jz.toNat : ℕ) : ℝ) = (jz : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ jz)
    have hle : ((jz.toNat : ℕ) : ℝ) / α ≤ ((B + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hα₀, hj_cast]; exact Int.floor_le (((B + 1 : ℕ) : ℝ) * α)
    have hgt : (B : ℝ) < ((jz.toNat : ℕ) : ℝ) / α := by
      rw [lt_div_iff₀ hα₀, hj_cast]
      have hfr : ((B + 1 : ℕ) : ℝ) * α - (jz : ℝ) < α := by simpa only [Int.fract] using hlt
      push_cast at hfr; linarith
    have hceil_le : ⌈((jz.toNat : ℕ) : ℝ) / α⌉₊ ≤ B + 1 := Nat.ceil_le.2 hle
    have hlt_ceil : B < ⌈((jz.toNat : ℕ) : ℝ) / α⌉₊ := Nat.lt_ceil.2 hgt
    omega
  · rintro ⟨j, hj1, rfl⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) / α := by
      have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj1; positivity
    have hceil_pos : 1 ≤ ⌈(j : ℝ) / α⌉₊ := Nat.ceil_pos.2 hj_pos
    rw [Nat.sub_add_cancel hceil_pos]
    have hle : (j : ℝ) ≤ (⌈(j : ℝ) / α⌉₊ : ℝ) * α :=
      (div_le_iff₀ hα₀).1 (Nat.le_ceil ((j : ℝ) / α))
    have hlt : (⌈(j : ℝ) / α⌉₊ : ℝ) * α < (j : ℝ) + α := by
      have h1 : (⌈(j : ℝ) / α⌉₊ : ℝ) - 1 < (j : ℝ) / α := by
        simpa [Nat.cast_sub hceil_pos] using Nat.lt_ceil.1 (Nat.sub_lt hceil_pos zero_lt_one)
      have h2 : ((⌈(j : ℝ) / α⌉₊ : ℝ) - 1) * α < (j : ℝ) := (lt_div_iff₀ hα₀).1 h1
      rw [sub_one_mul] at h2; linarith
    have hfloor : ⌊(⌈(j : ℝ) / α⌉₊ : ℝ) * α⌋ = (j : ℤ) := by
      rw [Int.floor_eq_iff]; exact ⟨by exact_mod_cast hle, by push_cast; linarith⟩
    rw [Int.fract, hfloor]; push_cast; linarith

/-- Second equality of `\label{eq:Balpha_half}`: for $\alpha \in (0, 1/2]$,
$\mathcal{B}_\alpha = \{\lceil j / \alpha \rceil_+ - 1 : j \in \mathbb{N},\, j \ge 1\}$. -/
theorem designSet_eq_ceil_sub_one_of_le_half {α : ℝ} (hα₀ : 0 < α) (hα_half : α ≤ 1 / 2) :
    designSet α = {B : ℕ | ∃ j : ℕ, 1 ≤ j ∧ B = ⌈(j : ℝ) / α⌉₊ - 1} := by
  rw [designSet_eq_of_le_half hα_half]; ext B
  exact fract_mul_lt_iff_exists_ceil_sub_one hα₀ (by linarith) B

/-- **Corollary 1** (`\label{cor:rational_levels}`, `\label{eq:Balpha_rational}`): when
$\alpha = 1 / m$ for an integer $m \ge 2$, the jump--plateau design set $\mathcal{B}_{1/m}$ is
exactly $\{B \in \mathbb{N} : (B + 1)\alpha \in \mathbb{N}\} =
\{j m - 1 : j \in \mathbb{N},\, j \ge 1\}$. -/
theorem designSet_one_div_natCast {m : ℕ} (hm : 2 ≤ m) :
    designSet (1 / (m : ℝ)) =
      {B : ℕ | ∃ j : ℕ, ((B + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = (j : ℝ)} ∧
    designSet (1 / (m : ℝ)) =
      {B : ℕ | ∃ j : ℕ, 1 ≤ j ∧ B = j * m - 1} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hα₀ : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hα_half : 1 / (m : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hm_pos zero_lt_two]; exact_mod_cast hm
  have h2 : designSet (1 / (m : ℝ)) = {B : ℕ | ∃ j : ℕ, 1 ≤ j ∧ B = j * m - 1} := by
    rw [designSet_eq_ceil_sub_one_of_le_half hα₀ hα_half]; ext B
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    have hdiv : (j : ℝ) / (1 / (m : ℝ)) = ((j * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hm_pos.ne']
    rw [hdiv, Nat.ceil_natCast]
  refine ⟨?_, h2⟩
  rw [h2]; ext B; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj1, rfl⟩
    refine ⟨j, ?_⟩
    have hjm : 1 ≤ j * m := Nat.mul_pos hj1 (by omega)
    rw [Nat.sub_add_cancel hjm, Nat.cast_mul, mul_assoc, mul_one_div_cancel hm_pos.ne', mul_one]
  · rintro ⟨j, hBj⟩
    have hj_pos : 0 < (j : ℝ) := by rw [← hBj]; positivity
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hj_pos
    have hBm : ((B + 1 : ℕ) : ℝ) = ((j * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul, ← hBj, mul_assoc, one_div_mul_cancel hm_pos.ne', mul_one]
    have hBm_nat : B + 1 = j * m := Nat.cast_injective hBm
    exact ⟨j, hj1, by omega⟩

/-- Explicit characterization of the jump--plateau design sets at the standard significance levels
$\alpha = 1/10$, $\alpha = 1/20$, and $\alpha = 1/100$ (Section 3, following Corollary 1). -/
theorem designSet_standard_levels :
    designSet (1 / 10 : ℝ) = {B : ℕ | ∃ j : ℕ, 1 ≤ j ∧ B = j * 10 - 1} ∧
    designSet (1 / 20 : ℝ) = {B : ℕ | ∃ j : ℕ, 1 ≤ j ∧ B = j * 20 - 1} ∧
    designSet (1 / 100 : ℝ) = {B : ℕ | ∃ j : ℕ, 1 ≤ j ∧ B = j * 100 - 1} :=
  ⟨by simpa using (designSet_one_div_natCast (m := 10) (by decide)).2,
   by simpa using (designSet_one_div_natCast (m := 20) (by decide)).2,
   by simpa using (designSet_one_div_natCast (m := 100) (by decide)).2⟩

end DesignCriteria

end Papers.arxiv_2605_03886
