module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Zhou, Guangyu Hu, Hongce Zhang,
   Wei Zhang, "A-IC3: Learning-Guided Adaptive Inductive Generalization for Hardware Model
   Checking", arXiv:2604.21688, https://arxiv.org/abs/2604.21688. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Push-Aware Reward Function and Strategic Arm Configurations

Formalizes Section 3.4 ("Reward Function Design", Equation (8) `eq:Rb`, Table 1 `tab:bonus`,
Equation (9) `eq:reward`) and Sections 4.1–4.2 ("Experimental Setup" and "MAB Configuration",
Table 2 `tab:arms-both`, Equations (10)–(12) `eq:dyn-balanced`, `eq:dyn-aggr`, `eq:dyn-cons`)
of Zhou, Hu, Zhang, and Zhang (`arXiv:2604.21688`, `main.tex`,
lines 482–533 and 561–686).

## Main definitions

- `ImportanceLevel`, `BonusEvent`, `BonusWeights`, `paperBonusWeights`, `bonusReward`: the
  5-event bonus/penalty system of Equation `eq:Rb` and Table 1 (`main.tex:491-525, 563`).
- `Table1Event`: exact semantic trigger predicates for `E_front`, `E_size1`, `E_high`,
  `E_ideal`, and `E_over` (`main.tex:512-522`).
- `sizeReductionQuality`, `pushQuality`, `totalReward`: reward components `R_s`, `R_p`, and
  overall reward `rₜ = w_s R_s + w_p R_p + R_b` (`main.tex:489-490, 529-532`).
- `CTGParams`, `AIC3Arm`, `dynBalanced`, `dynAggressive`, `dynConservative`, `AIC3Arm.params`:
  the 7 strategic arms of Table 2 and the three piecewise dynamic mappings of Equations
  `eq:dyn-balanced`, `eq:dyn-aggr`, and `eq:dyn-cons` (`main.tex:583-686`).

## Main results

- `table1Event_ideal_over_disjoint` and `table1Event_front_implies_high`: structural
  interactions between the Table 1 events.
- `bonusReward_bounds`, `bonusReward_bounds_sharp`, `paperBonusWeights_bounds`, and
  `bonusReward_ideal_vs_over_gap`: sharp bounds `-γ_M ≤ R_b ≤ γ_H + 2γ_M + γ_L` (`[-0.2, 0.9]`
  for the paper's hyperparameters) and exact `2γ_M` bonus gap between ideal and
  over-generalization.
- `sizeReductionQuality_le_one`, `sizeReductionQuality_anti`, and `pushQuality_mem_Ioc`:
  monotonicity and range bounds for `R_s` and `R_p`.
- `dynConservative_mono`, `dynBalanced_mono`, `dynAggressive_mono`,
  `dynConservative_le_dynBalanced`, and `dynBalanced_le_dynAggressive`: monotonicity in
  activity score `a` and strict componentwise aggressiveness hierarchy
  `f_cons(a) ≤ f_bala(a) ≤ f_aggr(a)` across all `a : ℝ`.
-/

public section

namespace Papers.arxiv_2604_21688

/-- Qualitative importance level `ℓ(i) ∈ {H, M, L}` for bonus events (`main.tex:491`). -/
inductive ImportanceLevel where
  | high
  | medium
  | low
  deriving DecidableEq, Repr

/-- The five bonus/penalty events in Table 1 (`tab:bonus`, `main.tex:504-525`). -/
inductive BonusEvent where
  | front
  | size1
  | high
  | ideal
  | over
  deriving DecidableEq, Repr

namespace BonusEvent

/-- Enumeration of all five bonus events. -/
instance : Fintype BonusEvent where
  elems := {.front, .size1, .high, .ideal, .over}
  complete := by intro e; cases e <;> simp

/-- Polarity `sᵢ ∈ {+1, -1}` of each event in Table 1 (`main.tex:510-522`). -/
def polarity : BonusEvent → ℝ
  | .front => 1
  | .size1 => 1
  | .high => 1
  | .ideal => 1
  | .over => -1

/-- Qualitative importance level `ℓ(i)` of each event in Table 1 (`main.tex:510-522`). -/
def importance : BonusEvent → ImportanceLevel
  | .front => .high
  | .size1 => .medium
  | .high => .low
  | .ideal => .medium
  | .over => .medium

end BonusEvent

/-- Qualitative bonus magnitudes satisfying `γ_H > γ_M > γ_L > 0` (`main.tex:491`). -/
@[ext]
structure BonusWeights where
  /-- High importance magnitude `γ_H`. -/
  gammaH : ℝ
  /-- Medium importance magnitude `γ_M`. -/
  gammaM : ℝ
  /-- Low importance magnitude `γ_L`. -/
  gammaL : ℝ
  /-- Positivity `0 < γ_L`. -/
  gammaL_pos : 0 < gammaL
  /-- Ordering `γ_L < γ_M`. -/
  gammaL_lt_gammaM : gammaL < gammaM
  /-- Ordering `γ_M < γ_H`. -/
  gammaM_lt_gammaH : gammaM < gammaH

namespace BonusWeights

/-- Lookup `γ_{ℓ(i)}` for an importance level `ℓ`. -/
def ofLevel (w : BonusWeights) : ImportanceLevel → ℝ
  | .high => w.gammaH
  | .medium => w.gammaM
  | .low => w.gammaL

/-- Positivity of `γ_M`. -/
theorem gammaM_pos (w : BonusWeights) : 0 < w.gammaM :=
  lt_trans w.gammaL_pos w.gammaL_lt_gammaM

/-- Positivity of `γ_H`. -/
theorem gammaH_pos (w : BonusWeights) : 0 < w.gammaH :=
  lt_trans w.gammaM_pos w.gammaM_lt_gammaH

end BonusWeights

/-- Paper hyperparameters (`main.tex:563`): `γ_H = 0.4`, `γ_M = 0.2`, `γ_L = 0.1`. -/
noncomputable def paperBonusWeights : BonusWeights where
  gammaH := 4 / 10
  gammaM := 2 / 10
  gammaL := 1 / 10
  gammaL_pos := by norm_num
  gammaL_lt_gammaM := by norm_num
  gammaM_lt_gammaH := by norm_num

/-- Paper reward weights (`main.tex:563`): `w_s = 0.65`, `w_p = 0.35`, `α = 1.0`, `β = 1.5`,
`p_p = 0.1`. -/
noncomputable def paperWeightS : ℝ := 65 / 100

/-- Paper push-quality weight `w_p = 0.35` (`main.tex:563`). -/
noncomputable def paperWeightP : ℝ := 35 / 100

/-- Paper size-increase penalty factor `β = 1.5` (`main.tex:563`). -/
noncomputable def paperBeta : ℝ := 3 / 2

/-- Paper unpushed clause constant `p_p = 0.1` (`main.tex:563`). -/
noncomputable def paperPushPenalty : ℝ := 1 / 10

/-- The paper's size and push weights form a convex combination: `w_s + w_p = 1`. -/
theorem paperWeights_sum_one : paperWeightS + paperWeightP = 1 := by
  simp only [paperWeightS, paperWeightP]
  norm_num

/-- Equation (8) (`eq:Rb`, `main.tex:493`): bonus reward
`R_b = ∑ᵢ sᵢ γ_{ℓ(i)} 𝕀[Eᵢ]`. -/
def bonusReward (w : BonusWeights) (triggered : BonusEvent → Bool) : ℝ :=
  ∑ e : BonusEvent, e.polarity * w.ofLevel e.importance * (if triggered e then 1 else 0)

/-- Closed-form expansion of `bonusReward` over the five events in Table 1
(`main.tex:493, 512-522`). -/
theorem bonusReward_expand (w : BonusWeights) (triggered : BonusEvent → Bool) :
    bonusReward w triggered =
      (if triggered .front then w.gammaH else 0) +
      (if triggered .size1 then w.gammaM else 0) +
      (if triggered .high then w.gammaL else 0) +
      (if triggered .ideal then w.gammaM else 0) -
      (if triggered .over then w.gammaM else 0) := by
  have huniv :
      (Finset.univ : Finset BonusEvent) = {.front, .size1, .high, .ideal, .over} := rfl
  cases w
  simp only [bonusReward, huniv, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton, BonusEvent.polarity,
    BonusEvent.importance, BonusWeights.ofLevel]
  split_ifs <;> ring

/-- Exact Table 1 (`tab:bonus`, `main.tex:512-522`) event trigger predicates given size reduction
quality `rs`, push quality `rp`, generalized clause size `genSize`, pushed frame `pushedFrame`,
and frontier frame `frontier`. -/
def Table1Event (rs rp : ℝ) (genSize pushedFrame frontier : ℕ) : BonusEvent → Prop
  | .front => 0 < frontier ∧ pushedFrame = frontier
  | .size1 => genSize = 1
  | .high => (7 : ℝ) / 10 * (frontier : ℝ) < (pushedFrame : ℝ)
  | .ideal => (1 : ℝ) / 2 < rs ∧ (3 : ℝ) / 10 < rp
  | .over => (7 : ℝ) / 10 < rs ∧ rp < (1 : ℝ) / 10

/-- Mutual exclusivity of ideal generalization (`R_p > 0.3`) and over-generalization
(`R_p < 0.1`) in Table 1 (`main.tex:519-522`). -/
theorem table1Event_ideal_over_disjoint (rs rp : ℝ) (genSize pushedFrame frontier : ℕ) :
    ¬(Table1Event rs rp genSize pushedFrame frontier .ideal ∧
      Table1Event rs rp genSize pushedFrame frontier .over) := by
  rintro ⟨⟨_, hrp1⟩, ⟨_, hrp2⟩⟩
  linarith

/-- Whenever `0 < frontier`, reaching the frontier (`E_front`) automatically triggers a
high-level push (`E_high`, `k' > 0.7 k`, `main.tex:512-518`). -/
theorem table1Event_front_implies_high (rs rp : ℝ) (genSize pushedFrame frontier : ℕ)
    (hfront : Table1Event rs rp genSize pushedFrame frontier .front) :
    Table1Event rs rp genSize pushedFrame frontier .high := by
  rcases hfront with ⟨hfpos, hpeq⟩
  simp only [Table1Event, hpeq]
  have hf : (0 : ℝ) < frontier := Nat.cast_pos.mpr hfpos
  linarith

/-- Sharp bounds on `R_b` for any valid weights `γ_H > γ_M > γ_L > 0` (`main.tex:491-495`):
`-γ_M ≤ R_b ≤ γ_H + 2γ_M + γ_L`. -/
theorem bonusReward_bounds (w : BonusWeights) (triggered : BonusEvent → Bool) :
    -w.gammaM ≤ bonusReward w triggered ∧
      bonusReward w triggered ≤ w.gammaH + 2 * w.gammaM + w.gammaL := by
  rw [bonusReward_expand]
  have hL := w.gammaL_pos
  have hM := w.gammaM_pos
  have hH := w.gammaH_pos
  split_ifs <;> constructor <;> linarith

/-- Tightness of `bonusReward_bounds`: both endpoints `-γ_M` and `γ_H + 2γ_M + γ_L` are attained
by realizable Table 1 outcomes (`main.tex:491-525`). -/
theorem bonusReward_bounds_sharp (w : BonusWeights) :
    (∃ (rs rp : ℝ) (genSize pushedFrame frontier : ℕ) (tr : BonusEvent → Bool),
      (∀ e, tr e = true ↔ Table1Event rs rp genSize pushedFrame frontier e) ∧
      bonusReward w tr = -w.gammaM) ∧
    (∃ (rs rp : ℝ) (genSize pushedFrame frontier : ℕ) (tr : BonusEvent → Bool),
      (∀ e, tr e = true ↔ Table1Event rs rp genSize pushedFrame frontier e) ∧
      bonusReward w tr = w.gammaH + 2 * w.gammaM + w.gammaL) := by
  constructor
  · let trMin : BonusEvent → Bool := fun e ↦ e == .over
    refine ⟨4 / 5, 0, 2, 1, 4, trMin, ?_, ?_⟩
    · intro e
      cases e <;> simp [trMin, Table1Event] <;> norm_num
    · rw [bonusReward_expand]
      simp [trMin]
  · let trMax : BonusEvent → Bool := fun e ↦ e != .over
    refine ⟨4 / 5, 1, 1, 4, 4, trMax, ?_, ?_⟩
    · intro e
      cases e <;> simp [trMax, Table1Event] <;> norm_num
    · rw [bonusReward_expand]
      simp [trMax]
      ring

/-- Exact bonus range `[-0.2, 0.9]` under the paper's hyperparameters (`main.tex:563`). -/
theorem paperBonusWeights_bounds (triggered : BonusEvent → Bool) :
    -(2 / 10 : ℝ) ≤ bonusReward paperBonusWeights triggered ∧
      bonusReward paperBonusWeights triggered ≤ 9 / 10 := by
  have ⟨hlo, hhi⟩ := bonusReward_bounds paperBonusWeights triggered
  have hH : paperBonusWeights.gammaH = 4 / 10 := rfl
  have hM : paperBonusWeights.gammaM = 2 / 10 := rfl
  have hL : paperBonusWeights.gammaL = 1 / 10 := rfl
  rw [hM] at hlo
  rw [hH, hM, hL] at hhi
  exact ⟨hlo, by linarith⟩

/-- Switching an outcome from over-generalization (`E_over` only) to ideal generalization
(`E_ideal` only), holding all other events fixed, increases `R_b` by exactly `2γ_M > 0`. -/
theorem bonusReward_ideal_vs_over_gap (w : BonusWeights) (tr₁ tr₂ : BonusEvent → Bool)
    (hfront : tr₁ .front = tr₂ .front) (hsize1 : tr₁ .size1 = tr₂ .size1)
    (hhigh : tr₁ .high = tr₂ .high)
    (h₁ : tr₁ .ideal = false ∧ tr₁ .over = true)
    (h₂ : tr₂ .ideal = true ∧ tr₂ .over = false) :
    bonusReward w tr₂ - bonusReward w tr₁ = 2 * w.gammaM := by
  rw [bonusReward_expand w tr₂, bonusReward_expand w tr₁,
    hfront, hsize1, hhigh, h₁.1, h₁.2, h₂.1, h₂.2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- Size reduction quality `R_s` (`main.tex:489`): proportion of size reduction `(n₀ - n₁)/n₀`
when `n₁ ≤ n₀`, scaled by penalty factor `β > 1` when `n₁ > n₀`. -/
noncomputable def sizeReductionQuality (beta : ℝ) (origSize genSize : ℕ) : ℝ :=
  if genSize ≤ origSize then
    ((origSize : ℝ) - (genSize : ℝ)) / (origSize : ℝ)
  else
    beta * (((origSize : ℝ) - (genSize : ℝ)) / (origSize : ℝ))

/-- For positive original cube size `n₀ > 0` and penalty `β > 0`, `R_s ≤ 1`. -/
theorem sizeReductionQuality_le_one {beta : ℝ} (hbeta : 0 < beta) {origSize : ℕ}
    (h0 : 0 < origSize) (genSize : ℕ) :
    sizeReductionQuality beta origSize genSize ≤ 1 := by
  have h0' : (0 : ℝ) < origSize := Nat.cast_pos.mpr h0
  simp only [sizeReductionQuality]
  split_ifs with hle
  · rw [div_le_one h0']
    linarith [Nat.cast_nonneg (α := ℝ) genSize]
  · have hlt : (origSize : ℝ) < genSize := Nat.cast_lt.mpr (Nat.lt_of_not_ge hle)
    have hneg : ((origSize : ℝ) - genSize) / origSize < 0 :=
      div_neg_of_neg_of_pos (by linarith) h0'
    have hmul : beta * (((origSize : ℝ) - genSize) / origSize) < 0 :=
      mul_neg_of_pos_of_neg hbeta hneg
    linarith

/-- Size reduction quality is strictly decreasing in generalized clause size `n₁`:
smaller clauses always receive strictly higher `R_s` (`main.tex:489`). -/
theorem sizeReductionQuality_strictAnti {beta : ℝ} (hbeta : 1 < beta) {origSize : ℕ}
    (h0 : 0 < origSize) {g₁ g₂ : ℕ} (hgt : g₁ < g₂) :
    sizeReductionQuality beta origSize g₂ < sizeReductionQuality beta origSize g₁ := by
  have h0' : (0 : ℝ) < origSize := Nat.cast_pos.mpr h0
  have hg' : (g₁ : ℝ) < g₂ := Nat.cast_lt.mpr hgt
  simp only [sizeReductionQuality]
  split_ifs with h₂ h₁ h₁
  · exact div_lt_div_of_pos_right (by linarith) h0'
  · omega
  · have h2gt : (origSize : ℝ) < g₂ := Nat.cast_lt.mpr (Nat.lt_of_not_ge h₂)
    have h1le : (g₁ : ℝ) ≤ origSize := Nat.cast_le.mpr h₁
    have hneg : ((origSize : ℝ) - g₂) / origSize < 0 :=
      div_neg_of_neg_of_pos (by linarith) h0'
    have hnn : 0 ≤ ((origSize : ℝ) - g₁) / origSize :=
      div_nonneg (by linarith) h0'.le
    have hmul : beta * (((origSize : ℝ) - g₂) / origSize) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) h0') (by linarith)

/-- Push quality `R_p` (`main.tex:490`): ratio `(k' - i) / (k - i)` when pushed to a higher
frame `k' > i`, or the unpushed constant `pFail` otherwise. -/
noncomputable def pushQuality (pFail : ℝ) (startFrame pushedFrame frontier : ℕ) : ℝ :=
  if startFrame < pushedFrame then
    ((pushedFrame : ℝ) - (startFrame : ℝ)) / ((frontier : ℝ) - (startFrame : ℝ))
  else
    pFail

/-- When a clause is pushed from frame `i` to frame `k'` with `i < k' ≤ k`, push quality
satisfies `0 < R_p ≤ 1`, attaining `1` iff `k' = k` (`main.tex:490`). -/
theorem pushQuality_mem_Ioc (pFail : ℝ) {startFrame pushedFrame frontier : ℕ}
    (hpush : startFrame < pushedFrame) (hle : pushedFrame ≤ frontier) :
    0 < pushQuality pFail startFrame pushedFrame frontier ∧
      pushQuality pFail startFrame pushedFrame frontier ≤ 1 ∧
      (pushQuality pFail startFrame pushedFrame frontier = 1 ↔ pushedFrame = frontier) := by
  have hnum : (0 : ℝ) < (pushedFrame : ℝ) - startFrame := by
    have : (startFrame : ℝ) < pushedFrame := Nat.cast_lt.mpr hpush
    linarith
  have hden : (0 : ℝ) < (frontier : ℝ) - startFrame := by
    have : (startFrame : ℝ) < frontier := Nat.cast_lt.mpr (lt_of_lt_of_le hpush hle)
    linarith
  have hle' : (pushedFrame : ℝ) ≤ frontier := Nat.cast_le.mpr hle
  simp only [pushQuality, hpush, ↓reduceIte]
  refine ⟨div_pos hnum hden, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq (ne_of_gt hden)]
  constructor
  · intro heq
    have hcast : (pushedFrame : ℝ) = frontier := by linarith
    exact Nat.cast_injective hcast
  · intro heq
    rw [heq]

/-- Equation (9) (`eq:reward`, `main.tex:530`): overall reward `rₜ = w_s R_s + w_p R_p + R_b`. -/
def totalReward (w_s w_p rs rp rb : ℝ) : ℝ :=
  w_s * rs + w_p * rp + rb

/-- Concrete CTG/EXCTG generalization parameter tuple `(ctgMax, ctgDepth, exctgBudget)`
(`main.tex:584-586`). -/
@[ext]
structure CTGParams where
  /-- Maximum CTG attempts (`ctgMax`). -/
  ctgMax : ℕ
  /-- CTG recursion depth (`ctgDepth`). -/
  ctgDepth : ℕ
  /-- EXCTG block operation budget (`exctgBudget`). -/
  exctgBudget : ℕ
  deriving DecidableEq, Repr

namespace CTGParams

/-- Componentwise aggressiveness order on `CTGParams`. -/
instance : PartialOrder CTGParams where
  le p q := p.ctgMax ≤ q.ctgMax ∧ p.ctgDepth ≤ q.ctgDepth ∧ p.exctgBudget ≤ q.exctgBudget
  le_refl p := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨le_trans h₁.1 h₂.1, le_trans h₁.2.1 h₂.2.1, le_trans h₁.2.2 h₂.2.2⟩
  le_antisymm p q h₁ h₂ := by
    ext
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₁.2.1 h₂.2.1
    · exact le_antisymm h₁.2.2 h₂.2.2

/-- Componentwise characterization of `p ≤ q` on `CTGParams`. -/
theorem le_iff (p q : CTGParams) :
    p ≤ q ↔ p.ctgMax ≤ q.ctgMax ∧ p.ctgDepth ≤ q.ctgDepth ∧ p.exctgBudget ≤ q.exctgBudget :=
  Iff.rfl

end CTGParams

/-- Nonnegative integer rounding helper `round(x).toNat` for dynamic EXCTG budgets
(`main.tex:670, 677, 684`). -/
noncomputable def roundNat (x : ℝ) : ℕ :=
  (round x).toNat

private theorem round_mono {x y : ℝ} (hxy : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

private theorem roundNat_mono {x y : ℝ} (hxy : x ≤ y) : roundNat x ≤ roundNat y :=
  Int.toNat_le_toNat (round_mono hxy)

private theorem le_roundNat_of_nat_le {n : ℕ} {x : ℝ} (hx : (n : ℝ) ≤ x) : n ≤ roundNat x := by
  have h1 : (n : ℤ) ≤ round x := by
    have hr := round_mono (x := (n : ℝ)) (y := x) hx
    simpa only [round_natCast] using hr
  exact (Int.le_toNat (le_trans (Int.natCast_nonneg n) h1)).mpr h1

private theorem nat_floor_div_mono {x y d : ℝ} (hd : 0 < d) (hxy : x ≤ y) :
    Nat.floor (x / d) ≤ Nat.floor (y / d) :=
  Nat.floor_mono (div_le_div_of_nonneg_right hxy hd.le)

private theorem nat_floor_div_le_of_lt {x d : ℝ} {k : ℕ} (hd : 0 < d)
    (hx : x < (k : ℝ) * d) (hk : 0 < k) : Nat.floor (x / d) ≤ k - 1 := by
  have hdiv : x / d < k := (div_lt_iff₀ hd).mpr hx
  have hlt : Nat.floor (x / d) < k := (Nat.floor_lt' (by omega)).mpr hdiv
  omega

private theorem rpow_pointThree_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ ((3 : ℝ) / 10) ≤ y ^ ((3 : ℝ) / 10) :=
  Real.rpow_le_rpow hx hxy (by norm_num)

/-- Equation (10) (`eq:dyn-balanced`, `main.tex:666-671`): balanced dynamic arm `f_bala(a)`. -/
noncomputable def dynBalanced (a : ℝ) : CTGParams :=
  if a < 10 then
    ⟨0, 0, 0⟩
  else if a < 40 then
    ⟨Nat.floor ((a - 10) / 10) + 2, 1, 1⟩
  else
    ⟨5, 1, roundNat ((a - 40) ^ ((3 : ℝ) / 10) * 2 + 5)⟩

/-- Equation (11) (`eq:dyn-aggr`, `main.tex:673-678`): aggressive dynamic arm `f_aggr(a)`. -/
noncomputable def dynAggressive (a : ℝ) : CTGParams :=
  if a < 5 then
    ⟨1, 1, 1⟩
  else if a < 25 then
    ⟨Nat.floor ((a - 5) / 8) + 3, 1, 2⟩
  else
    ⟨6, 1, roundNat ((a - 25) ^ ((3 : ℝ) / 10) * (5 / 2) + 6)⟩

/-- Equation (12) (`eq:dyn-cons`, `main.tex:680-685`): conservative dynamic arm `f_cons(a)`. -/
noncomputable def dynConservative (a : ℝ) : CTGParams :=
  if a < 15 then
    ⟨0, 0, 0⟩
  else if a < 50 then
    ⟨min (Nat.floor ((a - 15) / 12) + 1) 3, 0, 1⟩
  else
    ⟨3, 1, min (roundNat ((a - 50) ^ ((3 : ℝ) / 10) * (3 / 2) + 4)) 6⟩

/-- The seven strategic arms of A-IC3 in Table 2 (`tab:arms-both`, `main.tex:605-612`):
four static arms and three activity-aware dynamic arms. -/
inductive AIC3Arm where
  | basicStatic
  | conservativeStatic
  | balancedStatic
  | aggressiveStatic
  | conservativeDynamic
  | balancedDynamic
  | aggressiveDynamic
  deriving DecidableEq, Repr

namespace AIC3Arm

/-- Enumeration of all seven arms of Table 2 (`main.tex:605-612`). -/
instance : Fintype AIC3Arm where
  elems :=
    {.basicStatic, .conservativeStatic, .balancedStatic, .aggressiveStatic,
      .conservativeDynamic, .balancedDynamic, .aggressiveDynamic}
  complete := by intro a; cases a <;> simp

/-- `AIC3Arm` is nonempty. -/
instance : Nonempty AIC3Arm := ⟨.basicStatic⟩

/-- A-IC3 uses exactly 7 strategic arms (`main.tex:605-612`). -/
theorem card_eq_seven : Fintype.card AIC3Arm = 7 := rfl

/-- Evaluate arm `arm` at activity score `a` to obtain `(ctgMax, ctgDepth, exctgBudget)`
(`main.tex:605-612`). -/
noncomputable def params (arm : AIC3Arm) (a : ℝ) : CTGParams :=
  match arm with
  | .basicStatic => ⟨0, 0, 0⟩
  | .conservativeStatic => ⟨1, 3, 1⟩
  | .balancedStatic => ⟨2, 5, 1⟩
  | .aggressiveStatic => ⟨8, 4, 1⟩
  | .conservativeDynamic => dynConservative a
  | .balancedDynamic => dynBalanced a
  | .aggressiveDynamic => dynAggressive a

end AIC3Arm

/-- Monotonicity of `f_cons(a)` (`eq:dyn-cons`, `main.tex:680-685`): higher activity score never
decreases any generalization parameter. -/
theorem dynConservative_mono {a b : ℝ} (hab : a ≤ b) :
    dynConservative a ≤ dynConservative b := by
  simp only [dynConservative, CTGParams.le_iff]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;> dsimp only
  · exact ⟨le_rfl, le_rfl, le_rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · linarith
  · refine ⟨min_le_min_right 3 ?_, le_rfl, le_rfl⟩
    exact Nat.add_le_add_right (nat_floor_div_mono (by norm_num) (by linarith)) 1
  · refine ⟨min_le_right _ _, Nat.zero_le _, le_min ?_ (by omega)⟩
    have hnn : 0 ≤ (b - 50) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have h4 : 4 ≤ roundNat ((b - 50) ^ ((3 : ℝ) / 10) * (3 / 2) + 4) :=
      le_roundNat_of_nat_le (by push_cast; linarith)
    omega
  · linarith
  · linarith
  · refine ⟨le_rfl, le_rfl, min_le_min_right 6 (roundNat_mono ?_)⟩
    have hr := rpow_pointThree_mono (x := a - 50) (y := b - 50) (by linarith) (by linarith)
    linarith

/-- Monotonicity of `f_bala(a)` (`eq:dyn-balanced`, `main.tex:666-671`): higher activity score
never decreases any generalization parameter. -/
theorem dynBalanced_mono {a b : ℝ} (hab : a ≤ b) :
    dynBalanced a ≤ dynBalanced b := by
  simp only [dynBalanced, CTGParams.le_iff]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;> dsimp only
  · exact ⟨le_rfl, le_rfl, le_rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · linarith
  · refine ⟨Nat.add_le_add_right (nat_floor_div_mono (by norm_num) (by linarith)) 2,
      le_rfl, le_rfl⟩
  · have hfl : Nat.floor ((a - 10) / 10) ≤ 2 :=
      nat_floor_div_le_of_lt (k := 3) (by norm_num) (by push_cast; linarith) (by omega)
    have hnn : 0 ≤ (b - 40) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have h5 : 5 ≤ roundNat ((b - 40) ^ ((3 : ℝ) / 10) * 2 + 5) :=
      le_roundNat_of_nat_le (by push_cast; linarith)
    exact ⟨by omega, le_rfl, by omega⟩
  · linarith
  · linarith
  · refine ⟨le_rfl, le_rfl, roundNat_mono ?_⟩
    have hr := rpow_pointThree_mono (x := a - 40) (y := b - 40) (by linarith) (by linarith)
    linarith

/-- Monotonicity of `f_aggr(a)` (`eq:dyn-aggr`, `main.tex:673-678`): higher activity score never
decreases any generalization parameter. -/
theorem dynAggressive_mono {a b : ℝ} (hab : a ≤ b) :
    dynAggressive a ≤ dynAggressive b := by
  simp only [dynAggressive, CTGParams.le_iff]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;> dsimp only
  · exact ⟨le_rfl, le_rfl, le_rfl⟩
  · exact ⟨by omega, le_rfl, by omega⟩
  · have hnn : 0 ≤ (b - 25) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have h6 : 6 ≤ roundNat ((b - 25) ^ ((3 : ℝ) / 10) * (5 / 2) + 6) :=
      le_roundNat_of_nat_le (by push_cast; linarith)
    exact ⟨by omega, le_rfl, by omega⟩
  · linarith
  · refine ⟨Nat.add_le_add_right (nat_floor_div_mono (by norm_num) (by linarith)) 3,
      le_rfl, le_rfl⟩
  · have hfl : Nat.floor ((a - 5) / 8) ≤ 2 :=
      nat_floor_div_le_of_lt (k := 3) (by norm_num) (by push_cast; linarith) (by omega)
    have hnn : 0 ≤ (b - 25) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have h6 : 6 ≤ roundNat ((b - 25) ^ ((3 : ℝ) / 10) * (5 / 2) + 6) :=
      le_roundNat_of_nat_le (by push_cast; linarith)
    exact ⟨by omega, le_rfl, by omega⟩
  · linarith
  · linarith
  · refine ⟨le_rfl, le_rfl, roundNat_mono ?_⟩
    have hr := rpow_pointThree_mono (x := a - 25) (y := b - 25) (by linarith) (by linarith)
    linarith

/-- Aggressiveness hierarchy (`main.tex:588-590, 661-686`): for every activity score `a : ℝ`,
the conservative dynamic arm is componentwise dominated by the balanced dynamic arm:
`f_cons(a) ≤ f_bala(a)`. -/
theorem dynConservative_le_dynBalanced (a : ℝ) :
    dynConservative a ≤ dynBalanced a := by
  simp only [dynConservative, dynBalanced, CTGParams.le_iff]
  split_ifs with h15 h10 h40 h50 h10' h40' h10'' h40'' <;> dsimp only
  · exact ⟨le_rfl, le_rfl, le_rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · linarith
  · refine ⟨le_trans (min_le_left _ _) ?_, Nat.zero_le _, le_rfl⟩
    have hdiv : (a - 15) / 12 ≤ (a - 10) / 10 := by linarith
    have hfl : Nat.floor ((a - 15) / 12) ≤ Nat.floor ((a - 10) / 10) := Nat.floor_mono hdiv
    omega
  · have hnn : 0 ≤ (a - 40) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have h5 : 5 ≤ roundNat ((a - 40) ^ ((3 : ℝ) / 10) * 2 + 5) :=
      le_roundNat_of_nat_le (by push_cast; linarith)
    exact ⟨le_trans (min_le_right _ _) (by omega), Nat.zero_le _, by omega⟩
  · linarith
  · linarith
  · refine ⟨by omega, le_rfl, le_trans (min_le_left _ _) (roundNat_mono ?_)⟩
    have hnn : 0 ≤ (a - 50) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have hr := rpow_pointThree_mono (x := a - 50) (y := a - 40) (by linarith) (by linarith)
    linarith

/-- Aggressiveness hierarchy (`main.tex:588-590, 661-686`): for every activity score `a : ℝ`,
the balanced dynamic arm is componentwise dominated by the aggressive dynamic arm:
`f_bala(a) ≤ f_aggr(a)`. -/
theorem dynBalanced_le_dynAggressive (a : ℝ) :
    dynBalanced a ≤ dynAggressive a := by
  simp only [dynBalanced, dynAggressive, CTGParams.le_iff]
  split_ifs with h10 h5 h25 h40 h5' h25' h5'' h25'' <;> dsimp only
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · linarith
  · refine ⟨?_, le_rfl, by omega⟩
    have hdiv : (a - 10) / 10 ≤ (a - 5) / 8 := by linarith
    have hfl : Nat.floor ((a - 10) / 10) ≤ Nat.floor ((a - 5) / 8) := Nat.floor_mono hdiv
    omega
  · have hfl : Nat.floor ((a - 10) / 10) ≤ 2 :=
      nat_floor_div_le_of_lt (k := 3) (by norm_num) (by push_cast; linarith) (by omega)
    have hnn : 0 ≤ (a - 25) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have h6 : 6 ≤ roundNat ((a - 25) ^ ((3 : ℝ) / 10) * (5 / 2) + 6) :=
      le_roundNat_of_nat_le (by push_cast; linarith)
    exact ⟨by omega, le_rfl, by omega⟩
  · linarith
  · linarith
  · refine ⟨by omega, le_rfl, roundNat_mono ?_⟩
    have hnn : 0 ≤ (a - 40) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
    have hr := rpow_pointThree_mono (x := a - 40) (y := a - 25) (by linarith) (by linarith)
    linarith

end Papers.arxiv_2604_21688
