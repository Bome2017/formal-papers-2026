module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.PrivacyBackground
import CslibFrontier.MachineLearning.OnlineLearning.Hedge
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Implicit Private Multiplicative Weights Update (`IPMWU`, arXiv:2606.11283)

Formalization of Algorithm 1 (`alg:IPMWU`, Section 4, `main.tex:443-541`), its differential privacy
Proposition (`main.tex:491-493`), and the core transcript/MWU accuracy analysis for Theorem 1
(`thm:implicit_pmwu_accuracy`, `main.tex:502-540`, completed in `IPMWUAccuracy.lean`).

## Main definitions

* `gibbsPMF`: the Gibbs distribution `Pr[Y = x] ∝ exp(-η ∑_{f ∈ F} z_f f(x))` (`main.tex:501`).
* `ipmwuRounds`, `ipmwuEpsStep`, `ipmwuScore`, `ipmwuHalfStep`, `extractIPMWUOutput`, `ipmwu`,
  `ipmwuDataset`: faithful formalization of Algorithm 1 (`alg:IPMWU`, `main.tex:449-487`).
* `optionQueryError`, `expectedOptionQueryError`: `ℓ∞` synthetic data error assigning worst-case
  error `1` to `FAIL` (`none`).

## Main results

* `ipmwu_pure_dp`, `ipmwu_approx_dp`: **Proposition (`main.tex:491-493`)** proving `(ε, 0)`-DP
  and `(ε, δ)`-DP of Algorithm 1 (`alg:IPMWU`).
* `ipmwu_expected_error_le`: core expected `ℓ∞`-error bound `5 τ / 3 + ζ` via adaptive-composition
  union bounds and `CslibFrontier`'s Hedge regret bound (`hedge_regret_le_of_nonneg`).
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_2606_11283

/-! ### Gibbs Distribution -/

/-- Sign mapping `true ↦ +1`, `false ↦ -1` for signed query updates `s ∈ {-1, +1}`. -/
@[expose] def signReal (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem signReal_true : signReal true = 1 := rfl
@[simp] theorem signReal_false : signReal false = -1 := rfl

theorem abs_signReal (s : Bool) : |signReal s| = 1 := by
  cases s <;> norm_num [signReal]

/-- Unnormalized Gibbs weight `exp(-η ∑_{q} z_q f_q(x))` (`main.tex:501`). -/
noncomputable def gibbsWeight {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) (x : Domain d) : ℝ :=
  Real.exp (-η * ∑ q : ι, z q * boolToReal (F q x))

/-- Gibbs partition function `Z(z, η) = ∑_{x ∈ {0, 1}^d} exp(-η ∑_{q} z_q f_q(x))`. -/
noncomputable def gibbsZ {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) : ℝ :=
  ∑ x : Domain d, gibbsWeight F z η x

theorem gibbsWeight_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) (x : Domain d) :
    gibbsWeight F z η x = Real.exp (-η * ∑ q : ι, z q * boolToReal (F q x)) := by rfl

theorem gibbsZ_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) :
    gibbsZ F z η = ∑ x : Domain d, gibbsWeight F z η x := by rfl

theorem gibbsWeight_pos {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) (x : Domain d) :
    0 < gibbsWeight F z η x :=
  Real.exp_pos _

theorem gibbsZ_pos {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) :
    0 < gibbsZ F z η :=
  Finset.sum_pos (fun x _ ↦ gibbsWeight_pos F z η x) ⟨fun _ ↦ false, Finset.mem_univ _⟩

/-- Gibbs distribution `Pr[Y = x] = exp(-η ∑_q z_q f_q(x)) / Z(z, η)` (`main.tex:501`). -/
noncomputable def gibbsPMF {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) : PMF (Domain d) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (gibbsWeight F z η x / gibbsZ F z η)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
        div_nonneg (gibbsWeight_pos F z η x).le (gibbsZ_pos F z η).le),
      ← Finset.sum_div, show ∑ x : Domain d, gibbsWeight F z η x = gibbsZ F z η from rfl,
      div_self (gibbsZ_pos F z η).ne', ENNReal.ofReal_one])

theorem gibbsPMF_toReal {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (η : ℝ) (x : Domain d) :
    (gibbsPMF F z η x).toReal = gibbsWeight F z η x / gibbsZ F z η := by
  unfold gibbsPMF
  rw [PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (gibbsWeight_pos F z η x).le (gibbsZ_pos F z η).le)]

/-! ### Algorithm 1 (`alg:IPMWU`, `main.tex:449-487`) -/

/-- Number of rounds `T = ⌈20 d / τ²⌉ + 1` in Algorithm 1 (`main.tex:473`). -/
noncomputable def ipmwuRounds (d : ℕ) (τ : ℝ) : ℕ :=
  Nat.ceil (20 * (d : ℝ) / τ ^ 2) + 1

theorem ipmwuRounds_pos (d : ℕ) (τ : ℝ) : 0 < ipmwuRounds d τ :=
  Nat.succ_pos _

theorem ipmwuRounds_eq (d : ℕ) (τ : ℝ) :
    ipmwuRounds d τ = Nat.ceil (20 * (d : ℝ) / τ ^ 2) + 1 := by rfl

/-- Per-step privacy parameter `ε_step` in Algorithm 1 (`main.tex:471`). -/
noncomputable def ipmwuEpsStep (T : ℕ) (ε δ : ℝ) : ℝ :=
  if δ = 0 then ε / (2 * (T : ℝ)) else ε / Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ))

theorem ipmwuEpsStep_pure_eq (T : ℕ) (ε : ℝ) :
    ipmwuEpsStep T ε 0 = ε / (2 * (T : ℝ)) := by
  simp [ipmwuEpsStep]

theorem ipmwuEpsStep_approx_eq (T : ℕ) (ε : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    ipmwuEpsStep T ε δ = ε / Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ)) := by
  simp [ipmwuEpsStep, hδ]

theorem ipmwuEpsStep_pos_pure {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    0 < ipmwuEpsStep T ε 0 := by
  rw [ipmwuEpsStep_pure_eq]
  positivity

theorem ipmwuEpsStep_pos_approx {T : ℕ} (hT : 0 < T) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < ipmwuEpsStep T ε δ := by
  rw [ipmwuEpsStep_approx_eq T ε hδ0.ne']
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  positivity

/-- Score function `score((f, s), X) = s · (f(X_t) - f(X))` (`main.tex:479`). -/
noncomputable def ipmwuScore {ι : Type*} {n m d : ℕ}
    (F : ι → BoolQuery d) (Xt : Dataset m d) (X : Dataset n d) (qs : ι × Bool) : ℝ :=
  signReal qs.2 * (queryAvg (F qs.1) Xt - queryAvg (F qs.1) X)

theorem pointwiseSensitivity_ipmwuScore {ι : Type*} {n m d : ℕ}
    (F : ι → BoolQuery d) (Xt : Dataset m d) :
    Cslib.Privacy.PointwiseSensitivity (HammingAdjacent (ι := Fin n) (X := Domain d))
      (ipmwuScore F Xt) (1 / (n : ℝ)) := by
  intro X Y hXY qs
  unfold ipmwuScore
  have hsub : signReal qs.2 * (queryAvg (F qs.1) Xt - queryAvg (F qs.1) X) -
      signReal qs.2 * (queryAvg (F qs.1) Xt - queryAvg (F qs.1) Y) =
      signReal qs.2 * (queryAvg (F qs.1) Y - queryAvg (F qs.1) X) := by ring
  rw [hsub, abs_mul, abs_signReal, one_mul, abs_sub_comm]
  exact sensitivity_queryAvg (F qs.1) hXY

theorem sensitivity_ipmwuScore {ι : Type*} {n m d : ℕ}
    (F : ι → BoolQuery d) (Xt : Dataset m d) (qs : ι × Bool) :
    Cslib.Privacy.Sensitivity (HammingAdjacent (ι := Fin n) (X := Domain d))
      (fun X ↦ ipmwuScore F Xt X qs) (1 / (n : ℝ)) :=
  fun _ _ hXY ↦ pointwiseSensitivity_ipmwuScore F Xt hXY qs

/-- Transcript symbol for the two-phase `2T`-step representation of Algorithm 1:
even steps record `(X_t, (q_t, s_t))` and odd steps record the Laplace threshold bit `halt_t`. -/
abbrev IPMWUStep (ι : Type*) (m d : ℕ) : Type _ :=
  (Dataset m d × (ι × Bool)) ⊕ Bool

/-- Accumulated dual weights `z_t : ι → ℝ` reconstructed from the history of previous rounds. -/
noncomputable def weightsFromHistory {ι : Type*} [DecidableEq ι] {m d : ℕ} :
    List (IPMWUStep ι m d) → ι → ℝ
  | [] => fun _ ↦ 0
  | Sum.inl (_, (q, s)) :: rest =>
      fun r ↦ weightsFromHistory rest r + if r = q then signReal s else 0
  | Sum.inr _ :: rest => weightsFromHistory rest

/-- Single half-step of Algorithm 1 (`alg:IPMWU`). -/
noncomputable def ipmwuHalfStep {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n m d : ℕ} (F : ι → BoolQuery d) (τ η εstep : ℝ)
    (hstep : 0 < 1 / ((n : ℝ) * εstep))
    (history : List (IPMWUStep ι m d)) (X : Dataset n d) : PMF (IPMWUStep ι m d) :=
  if history.length % 2 = 0 then
    let z := weightsFromHistory history
    (Cslib.Probability.PMF.pi fun _ : Fin m ↦ gibbsPMF F z η).bind fun Xt ↦
      (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X).map
        fun qs ↦ Sum.inl (Xt, qs)
  else
    match history with
    | Sum.inl (Xt, qs) :: _ =>
        (laplaceThresholdPMF (1 / ((n : ℝ) * εstep)) hstep τ (ipmwuScore F Xt X qs)).map Sum.inr
    | _ => PMF.pure (Sum.inr false)

/-- Extract the first accepted dataset `X_t` from a chronological list of alternating half-steps,
returning `none` (`FAIL`) if no round satisfies the noisy threshold. -/
def extractFromChron {ι : Type*} {m d : ℕ} : List (IPMWUStep ι m d) → Option (Dataset m d)
  | Sum.inl (Xt, _) :: Sum.inr true :: _ => some Xt
  | _ :: _ :: rest => extractFromChron rest
  | _ => none

/-- Extract the output of Algorithm 1 (`some X_t` or `none` for `FAIL`) from an
`adaptiveComposition` transcript (stored newest-first). -/
def extractIPMWUOutput {ι : Type*} {m d : ℕ} (l : List (IPMWUStep ι m d)) :
    Option (Dataset m d) :=
  extractFromChron l.reverse

/-- **Algorithm 1 (`alg:IPMWU`, `main.tex:449-487`)**: Implicit Private Multiplicative Weights
Update with explicit parameters `(m, τ, η)` and per-step privacy `εstep`. Outputs `some X̂` on
early stopping or `none` on `FAIL`. -/
noncomputable def ipmwu {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (F : ι → BoolQuery d) (m : ℕ) (τ η εstep : ℝ)
    (hstep : 0 < 1 / ((n : ℝ) * εstep)) (X : Dataset n d) : PMF (Option (Dataset m d)) :=
  (Cslib.Privacy.adaptiveComposition (ipmwuHalfStep F τ η εstep hstep)
    (2 * ipmwuRounds d τ) X).map extractIPMWUOutput

/-- Dataset-valued version of `ipmwu` mapping `FAIL` (`none`) to the all-false dataset. -/
noncomputable def ipmwuDataset {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (F : ι → BoolQuery d) (m : ℕ) (τ η εstep : ℝ)
    (hstep : 0 < 1 / ((n : ℝ) * εstep)) (X : Dataset n d) : PMF (Dataset m d) :=
  (ipmwu F m τ η εstep hstep X).map (fun o ↦ o.getD (fun _ _ ↦ false))

/-- `ℓ∞` query error on `Option (Dataset m d)`, charging worst-case error `1` on `FAIL` (`none`). -/
noncomputable def optionQueryError {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) : Option (Dataset m d) → ℝ
  | some Y => queryError F X Y
  | none => 1

theorem optionQueryError_nonneg {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (o : Option (Dataset m d)) :
    0 ≤ optionQueryError F X o := by
  cases o with
  | none => exact zero_le_one
  | some Y => exact queryError_nonneg F X Y

theorem optionQueryError_le_one {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (o : Option (Dataset m d)) :
    optionQueryError F X o ≤ 1 := by
  cases o with
  | none => exact le_rfl
  | some Y => exact queryError_le_one F X Y

/-- Expected `ℓ∞` query error of an `Option (Dataset m d)`-valued mechanism (charging `1` on
`FAIL`). -/
noncomputable def expectedOptionQueryError {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (Option (Dataset m d))) : ℝ :=
  ∑ o : Option (Dataset m d), (p o).toReal * optionQueryError F X o

theorem expectedOptionQueryError_le_one {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (Option (Dataset m d))) :
    expectedOptionQueryError F X p ≤ 1 := by
  unfold expectedOptionQueryError
  calc ∑ o, (p o).toReal * optionQueryError F X o
      ≤ ∑ o, (p o).toReal * 1 :=
        Finset.sum_le_sum fun o _ ↦
          mul_le_mul_of_nonneg_left (optionQueryError_le_one F X o) ENNReal.toReal_nonneg
    _ = 1 := by
        simp only [mul_one]
        have h1 : ∑ o, p o = 1 := by simpa [tsum_fintype] using p.tsum_coe
        rw [← ENNReal.toReal_sum (fun o _ ↦ p.apply_ne_top o), h1, ENNReal.toReal_one]

theorem expectedQueryError_ipmwuDataset_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (F : ι → BoolQuery d) (m : ℕ) (τ η εstep : ℝ)
    (hstep : 0 < 1 / ((n : ℝ) * εstep)) (X : Dataset n d) :
    expectedQueryError F X (ipmwuDataset F m τ η εstep hstep X) ≤
      expectedOptionQueryError F X (ipmwu F m τ η εstep hstep X) := by
  classical
  set p := ipmwu F m τ η εstep hstep X
  rw [expectedQueryError_eq_sum]
  unfold ipmwuDataset expectedOptionQueryError
  let g : Option (Dataset m d) → Dataset m d := fun o ↦ o.getD (fun _ _ ↦ false)
  change ∑ Y : Dataset m d, (p.map g Y).toReal * queryError F X Y ≤
    ∑ o : Option (Dataset m d), (p o).toReal * optionQueryError F X o
  have hmap : ∀ Y : Dataset m d,
      (p.map g Y).toReal = ∑ o : Option (Dataset m d), if g o = Y then (p o).toReal else 0 := by
    intro Y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun o _ ↦ ?_
      by_cases h : g o = Y
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro o _
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  simp_rw [hmap, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  have hsingle : (∑ Y : Dataset m d, if g o = Y then (p o).toReal * queryError F X Y else 0) =
      (p o).toReal * queryError F X (g o) := by
    rw [Finset.sum_eq_single (g o)]
    · simp
    · intro Y _ hY; simp [Ne.symm hY]
    · intro h; exact absurd (Finset.mem_univ (g o)) h
  rw [hsingle]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  cases o with
  | none => exact queryError_le_one F X _
  | some Y => exact le_rfl

/-! ### Privacy of Algorithm 1 (Proposition, `main.tex:491-493`) -/

/-- Every half-step of Algorithm 1 is `(εstep, 0)`-DP regardless of history. -/
theorem dp_ipmwuHalfStep {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n m d : ℕ} (hn : 0 < n) (F : ι → BoolQuery d) (τ η : ℝ) {εstep : ℝ} (hεstep : 0 < εstep)
    (hstep : 0 < 1 / ((n : ℝ) * εstep)) (history : List (IPMWUStep ι m d)) :
    DifferentiallyPrivate HammingAdjacent
      (ipmwuHalfStep (n := n) F τ η εstep hstep history) εstep 0 := by
  have hΔ : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  unfold ipmwuHalfStep
  split_ifs with heven
  · intro X X' hXX' S
    set pX : PMF (Dataset m d) :=
      Cslib.Probability.PMF.pi fun _ : Fin m ↦ gibbsPMF F (weightsFromHistory history) η
    let K : Dataset m d → Dataset n d → PMF (IPMWUStep ι m d) := fun Xt Z ↦
      (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep Z).map
        (fun qs ↦ Sum.inl (Xt, qs))
    have hinner : ∀ Xt : Dataset m d,
        DifferentiallyPrivate (HammingAdjacent (ι := Fin n) (X := Domain d))
          (K Xt) εstep 0 := fun Xt ↦
      (expMech_dp hΔ hεstep.le (pointwiseSensitivity_ipmwuScore F Xt)).map _
    have hbind_meas : ∀ Z : Dataset n d,
        (pX.bind fun Xt ↦ K Xt Z).toOuterMeasure S =
          ∑' Xt : Dataset m d, pX Xt * (K Xt Z).toOuterMeasure S := by
      intro Z
      rw [PMF.toOuterMeasure_apply]
      have hind : ∀ r : IPMWUStep ι m d,
          S.indicator (fun r ↦ (pX.bind fun Xt ↦ K Xt Z) r) r =
            ∑' Xt : Dataset m d, pX Xt * S.indicator (fun r ↦ K Xt Z r) r := by
        intro r
        by_cases hr : r ∈ S
        · simp only [Set.indicator_of_mem hr, PMF.bind_apply]
        · simp [Set.indicator_of_notMem hr]
      simp_rw [hind]
      rw [tsum_comm]
      refine tsum_congr fun Xt ↦ ?_
      rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    change (pX.bind fun Xt ↦ K Xt X).toOuterMeasure S ≤
      ENNReal.ofReal (Real.exp εstep) * (pX.bind fun Xt ↦ K Xt X').toOuterMeasure S + 0
    rw [add_zero, hbind_meas X, hbind_meas X', ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun Xt ↦ ?_
    have hstepXt := hinner Xt hXX' S
    rw [add_zero] at hstepXt
    calc pX Xt * (K Xt X).toOuterMeasure S
        ≤ pX Xt * (ENNReal.ofReal (Real.exp εstep) * (K Xt X').toOuterMeasure S) :=
          mul_le_mul_right hstepXt _
      _ = ENNReal.ofReal (Real.exp εstep) * (pX Xt * (K Xt X').toOuterMeasure S) := by ring
  · cases history with
    | nil =>
      exact (Cslib.Privacy.DifferentiallyPrivate.of_apply_le fun _ _ _ _ ↦ by
        simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, le_rfl]).mono hεstep.le le_rfl
    | cons hd tl =>
      cases hd with
      | inr b =>
        exact (Cslib.Privacy.DifferentiallyPrivate.of_apply_le fun _ _ _ _ ↦ by
          simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul, le_rfl]).mono hεstep.le le_rfl
      | inl pair =>
        rcases pair with ⟨Xt, qs⟩
        have hlap := differentiallyPrivate_laplaceThresholdPMF hΔ hεstep
          (sensitivity_ipmwuScore F Xt qs) τ
        have hdiv : (1 / (n : ℝ)) / εstep = 1 / ((n : ℝ) * εstep) := by field_simp
        have hlap' : DifferentiallyPrivate (HammingAdjacent (ι := Fin n) (X := Domain d))
            (fun X : Dataset n d ↦ laplaceThresholdPMF (1 / ((n : ℝ) * εstep)) hstep τ
              (ipmwuScore F Xt X qs)) εstep 0 := by
          have hfun : (fun X : Dataset n d ↦ laplaceThresholdPMF (1 / ((n : ℝ) * εstep)) hstep τ
              (ipmwuScore F Xt X qs)) =
              (fun X : Dataset n d ↦ laplaceThresholdPMF ((1 / (n : ℝ)) / εstep) (div_pos hΔ hεstep)
                τ (ipmwuScore F Xt X qs)) := by
            funext X
            have hcongr : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b), a = b →
                laplaceThresholdPMF a ha τ (ipmwuScore F Xt X qs) =
                  laplaceThresholdPMF b hb τ (ipmwuScore F Xt X qs) := by
              rintro a _ ha hb rfl; rfl
            exact hcongr hstep (div_pos hΔ hεstep) hdiv.symm
          rw [hfun]
          exact hlap
        exact hlap'.map Sum.inr

/-- **Proposition (Pure-DP, `main.tex:491-493`)**: Algorithm 1 (`alg:IPMWU`) with `δ = 0` and
`ε_step = ε / (2 T)` satisfies `(ε, 0)`-DP. -/
theorem ipmwu_pure_dp {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (hn : 0 < n) (F : ι → BoolQuery d) (m : ℕ) (τ η : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hstep : 0 < 1 / ((n : ℝ) * ipmwuEpsStep (ipmwuRounds d τ) ε 0)) :
    DifferentiallyPrivate HammingAdjacent
      (ipmwu F m τ η (ipmwuEpsStep (ipmwuRounds d τ) ε 0) hstep) ε 0 := by
  set T := ipmwuRounds d τ
  set εstep := ipmwuEpsStep T ε 0
  have hT : 0 < T := ipmwuRounds_pos d τ
  have hεstep : 0 < εstep := ipmwuEpsStep_pos_pure hT hε
  have hcomp := dp_adaptiveComposition_basic
    (fun h ↦ dp_ipmwuHalfStep (m := m) hn F τ η hεstep hstep h) (2 * T)
  have hε_eq : ((2 * T : ℕ) : ℝ) * εstep = ε := by
    dsimp [εstep]
    rw [ipmwuEpsStep_pure_eq]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    field_simp
  have hδ_eq : ((2 * T : ℕ) : ℝ≥0∞) * 0 = 0 := mul_zero _
  rw [hε_eq, hδ_eq] at hcomp
  exact hcomp.map extractIPMWUOutput

/-- **Proposition (Approximate-DP, `main.tex:491-493`)**: Algorithm 1 (`alg:IPMWU`) with
`0 < δ < 1`, `ε ≤ 8 ln(1 / δ)`, and `ε_step = ε / √(32 T ln(1 / δ))` satisfies `(ε, δ)`-DP. -/
theorem ipmwu_approx_dp {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (hn : 0 < n) (F : ι → BoolQuery d) (m : ℕ) (τ η : ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hεδ : ε ≤ 8 * Real.log (1 / δ))
    (hstep : 0 < 1 / ((n : ℝ) * ipmwuEpsStep (ipmwuRounds d τ) ε δ)) :
    DifferentiallyPrivate HammingAdjacent
      (ipmwu F m τ η (ipmwuEpsStep (ipmwuRounds d τ) ε δ) hstep) ε (ENNReal.ofReal δ) := by
  set T := ipmwuRounds d τ
  set εstep := ipmwuEpsStep T ε δ
  have hT : 0 < T := ipmwuRounds_pos d τ
  have hεstep : 0 < εstep := ipmwuEpsStep_pos_approx hT hε hδ0 hδ1
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  have hle : εstep ≤ ε / (2 * Real.sqrt (2 * ((2 * T : ℕ) : ℝ) * Real.log (1 / δ))) := by
    dsimp [εstep]
    rw [ipmwuEpsStep_approx_eq T ε hδ0.ne']
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    have hden1 : 0 < 2 * Real.sqrt (2 * (2 * (T : ℝ)) * Real.log (1 / δ)) := by positivity
    have hden2 : 0 < Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ)) := by positivity
    refine div_le_div_of_nonneg_left hε.le hden1 ?_
    have hsq1 : (2 * Real.sqrt (2 * (2 * (T : ℝ)) * Real.log (1 / δ))) ^ 2 =
        16 * (T : ℝ) * Real.log (1 / δ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq2 : (Real.sqrt (32 * (T : ℝ) * Real.log (1 / δ))) ^ 2 =
        32 * (T : ℝ) * Real.log (1 / δ) := Real.sq_sqrt (by positivity)
    nlinarith [hden1, hden2, hsq1, hsq2]
  have hcomp := Cslib.Privacy.DifferentiallyPrivate.advancedComposition_of_target
    (Adj := HammingAdjacent (ι := Fin n) (X := Domain d))
    (fun _ _ h ↦ h.symm) (2 * T) hε.le hδ0 hεδ
    (fun history ↦ (dp_ipmwuHalfStep (m := m) hn F τ η hεstep hstep history).mono hle le_rfl)
  simp only [mul_zero, zero_add] at hcomp
  exact hcomp.map extractIPMWUOutput

/-! ### Adaptive-Composition Union Bound & MWU Potential Contradiction -/

/-- Predicate asserting that some step in a newest-first transcript fell into `BadStep`. -/
private def BadTranscript {R : Type*} (BadStep : List R → Set R) : List R → Prop
  | [] => False
  | r :: h => BadTranscript BadStep h ∨ r ∈ BadStep h

/-- General sequential union bound for `Cslib.Privacy.adaptiveComposition`: if each step after a
length-`i` history hits `BadStep h` with probability at most `b i`, then the probability that any
step in `k` rounds is bad is at most `∑ i < k, b i`. -/
private theorem adaptiveComposition_badTranscript_le {D R : Type*}
    (M : List R → D → PMF R) (BadStep : List R → Set R) (X : D) (b : ℕ → ℝ≥0∞)
    (hb : ∀ h : List R, (M h X).toOuterMeasure (BadStep h) ≤ b h.length) :
    ∀ k : ℕ,
      (Cslib.Privacy.adaptiveComposition M k X).toOuterMeasure {l | BadTranscript BadStep l} ≤
        ∑ i ∈ Finset.range k, b i
  | 0 => by
    rw [Cslib.Privacy.adaptiveComposition_zero, Finset.range_zero, Finset.sum_empty,
      PMF.toOuterMeasure_pure_apply]
    simp [BadTranscript]
  | k + 1 => by
    classical
    rw [Cslib.Privacy.adaptiveComposition_succ, Finset.sum_range_succ]
    set μ := Cslib.Privacy.adaptiveComposition M k X
    set E : Set (List R) := {l | BadTranscript BadStep l}
    have ih := adaptiveComposition_badTranscript_le M BadStep X b hb k
    have hbind :
        (μ.bind fun h ↦ (M h X).bind fun r ↦ PMF.pure (r :: h)).toOuterMeasure E =
          ∑' h : List R, μ h * (M h X).toOuterMeasure {r | r :: h ∈ E} := by
      rw [PMF.toOuterMeasure_apply]
      have h1 : ∀ l : List R,
          ((μ.bind fun h ↦ (M h X).bind fun r ↦ PMF.pure (r :: h)) l) =
            ∑' h : List R, μ h * ∑' r : R, M h X r * PMF.pure (r :: h) l := by
        intro l
        simp only [PMF.bind_apply]
      have hind : ∀ l : List R,
          E.indicator (fun l ↦ (μ.bind fun h ↦ (M h X).bind fun r ↦ PMF.pure (r :: h)) l) l =
            ∑' h : List R, μ h * ∑' r : R, M h X r *
              E.indicator (fun l ↦ PMF.pure (r :: h) l) l := by
        intro l
        by_cases hl : l ∈ E
        · simp only [Set.indicator_of_mem hl, h1]
        · simp [Set.indicator_of_notMem hl]
      simp_rw [hind]
      rw [tsum_comm]
      refine tsum_congr fun h ↦ ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [tsum_comm, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun r ↦ ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      rw [tsum_eq_single (r :: h) (fun l hl ↦ by
        by_cases hE : l ∈ E <;> simp [hE, PMF.pure_apply, hl])]
      by_cases hr : r :: h ∈ E <;> simp [hr, PMF.pure_apply]
    rw [hbind]
    have hpt : ∀ h : List R,
        μ h * (M h X).toOuterMeasure {r | r :: h ∈ E} ≤
          μ h * E.indicator 1 h + μ h * (if h.length = k then b k else 0) := by
      intro h
      by_cases hsupp : h ∈ μ.support
      · have hlen : h.length = k :=
          Cslib.Privacy.length_of_mem_support_adaptiveComposition M k X hsupp
        simp only [hlen, ↓reduceIte]
        by_cases hbad : h ∈ E
        · have hset : {r : R | r :: h ∈ E} = Set.univ := by
            ext r; exact iff_of_true (Or.inl hbad) trivial
          rw [hset, Set.indicator_of_mem hbad, Pi.one_apply, mul_one]
          exact le_add_right
            ((mul_le_mul_right (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) _).trans
              (by rw [mul_one]))
        · have hset : {r : R | r :: h ∈ E} = BadStep h := by
            ext r
            change (BadTranscript BadStep h ∨ r ∈ BadStep h) ↔ r ∈ BadStep h
            exact or_iff_right hbad
          rw [hset, Set.indicator_of_notMem hbad, mul_zero, zero_add]
          have hbh := hb h
          rw [hlen] at hbh
          exact mul_le_mul_right hbh _
      · have hzero : μ h = 0 := by simpa [PMF.mem_support_iff] using hsupp
        simp [hzero]
    calc ∑' h : List R, μ h * (M h X).toOuterMeasure {r | r :: h ∈ E}
        ≤ ∑' h : List R, (μ h * E.indicator 1 h + μ h * (if h.length = k then b k else 0)) :=
          tsum_le_tsum hpt
      _ = (∑' h : List R, μ h * E.indicator 1 h) +
            ∑' h : List R, μ h * (if h.length = k then b k else 0) :=
          tsum_add
      _ ≤ μ.toOuterMeasure E + (∑' h : List R, μ h * b k) := by
          rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine add_le_add le_rfl (tsum_le_tsum fun h ↦ ?_)
          split_ifs
          · exact le_rfl
          · simp
      _ = μ.toOuterMeasure E + b k := by
          rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
      _ ≤ (∑ i ∈ Finset.range k, b i) + b k := add_le_add ih le_rfl

/-- Well-formedness of an alternating transcript. -/
private def WellFormed {ι : Type*} {m d : ℕ} : List (IPMWUStep ι m d) → Prop
  | [] => True
  | Sum.inl _ :: rest => rest.length % 2 = 0 ∧ WellFormed rest
  | Sum.inr _ :: rest =>
      rest.length % 2 = 1 ∧ (∃ pair rest', rest = Sum.inl pair :: rest') ∧ WellFormed rest

private theorem wellFormed_of_mem_support {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n m d : ℕ} (F : ι → BoolQuery d) (τ η εstep : ℝ) (hstep : 0 < 1 / ((n : ℝ) * εstep))
    (X : Dataset n d) :
    ∀ (k : ℕ) {l : List (IPMWUStep ι m d)},
      l ∈ (Cslib.Privacy.adaptiveComposition (ipmwuHalfStep F τ η εstep hstep) k X).support →
        WellFormed l
  | 0, l, hl => by
    rw [Cslib.Privacy.adaptiveComposition_zero] at hl
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl; trivial
  | k + 1, l, hl => by
    rw [Cslib.Privacy.adaptiveComposition_succ] at hl
    simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hl
    rcases hl with ⟨h, hh, r, hr, rfl⟩
    have hwf := wellFormed_of_mem_support F τ η εstep hstep X k hh
    unfold ipmwuHalfStep at hr
    by_cases heven : h.length % 2 = 0
    · simp only [heven, ↓reduceIte, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image, exists_prop] at hr
      rcases hr with ⟨Xt, _, qs, _, rfl⟩
      exact ⟨heven, hwf⟩
    · simp only [heven, ↓reduceIte] at hr
      have hodd : h.length % 2 = 1 := by omega
      cases h with
      | nil => simp at hodd
      | cons hd tl =>
        cases hd with
        | inr b =>
          exfalso
          have htl : tl.length % 2 = 1 := hwf.1
          simp only [List.length_cons] at hodd
          omega
        | inl pair =>
          simp only [PMF.support_map, Set.mem_image] at hr
          rcases hr with ⟨b, _, rfl⟩
          exact ⟨hodd, ⟨pair, tl, rfl⟩, hwf⟩

/-- Shifted `[0, 1]`-valued Hedge loss for round `r` matching the Gibbs update `z_q ← z_q + s`. -/
private def shiftedLoss {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (qs : ℕ → ι × Bool) (r : ℕ) (x : Domain d) : ℝ :=
  if (qs r).2 then boolToReal (F (qs r).1 x) else 1 - boolToReal (F (qs r).1 x)

private theorem shiftedLoss_nonneg {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (qs : ℕ → ι × Bool) (r : ℕ) (x : Domain d) :
    0 ≤ shiftedLoss F qs r x := by
  unfold shiftedLoss
  split_ifs
  · exact boolToReal_nonneg _
  · linarith [boolToReal_le_one (F (qs r).1 x)]

private theorem shiftedLoss_le_one {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (qs : ℕ → ι × Bool) (r : ℕ) (x : Domain d) :
    shiftedLoss F qs r x ≤ 1 := by
  unfold shiftedLoss
  split_ifs
  · exact boolToReal_le_one _
  · linarith [boolToReal_nonneg (F (qs r).1 x)]

private theorem shiftedLoss_eq_shift_add {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (qs : ℕ → ι × Bool) (r : ℕ) (x : Domain d) :
    shiftedLoss F qs r x =
      (if (qs r).2 then (0 : ℝ) else 1) + signReal (qs r).2 * boolToReal (F (qs r).1 x) := by
  unfold shiftedLoss signReal
  cases (qs r).2
  · simp; ring
  · simp

/-- Accumulated weight vector `z_t q = ∑_{r < t, (qs r).1 = q} signReal (qs r).2`. -/
private def seqWeights {ι : Type*} [DecidableEq ι] (qs : ℕ → ι × Bool) (t : ℕ) (q : ι) : ℝ :=
  ∑ r ∈ Finset.range t, if q = (qs r).1 then signReal (qs r).2 else 0

private theorem hedge_prob_eq_gibbsPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (F : ι → BoolQuery d) (qs : ℕ → ι × Bool) (η : ℝ) (t : ℕ) (x : Domain d) :
    Cslib.MachineLearning.OnlineLearning.Experts.prob
        (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) t x =
      (gibbsPMF F (seqWeights qs t) η x).toReal := by
  set c : ℝ := Real.exp (-η * ∑ r ∈ Finset.range t, if (qs r).2 then (0 : ℝ) else 1)
  have hc_pos : 0 < c := Real.exp_pos _
  have hw : ∀ y : Domain d,
      Cslib.MachineLearning.OnlineLearning.Experts.weight
        (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) t y =
      c * gibbsWeight F (seqWeights qs t) η y := by
    intro y
    unfold Cslib.MachineLearning.OnlineLearning.Experts.weight
    simp only [Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor_apply]
    rw [← Real.exp_sum]
    unfold gibbsWeight
    dsimp only [c]
    rw [← Real.exp_add]
    congr 1
    have hsum_q : ∑ q : ι, seqWeights qs t q * boolToReal (F q y) =
        ∑ r ∈ Finset.range t, signReal (qs r).2 * boolToReal (F (qs r).1 y) := by
      unfold seqWeights
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single (qs r).1]
      · simp
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_q, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [shiftedLoss_eq_shift_add]
    ring
  rw [gibbsPMF_toReal]
  unfold Cslib.MachineLearning.OnlineLearning.Experts.prob
    Cslib.MachineLearning.OnlineLearning.Experts.potential gibbsZ
  simp_rw [hw, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc_pos.ne'

/-- **MWU potential bound (via `CslibFrontier` Hedge)**: if every round `r < T` has Gibbs margin
at least `τ / 3` against dataset `X` (`n > 0`) under stepsize `η = τ / 3`, then
`T ≤ 18 d ln 2 / τ²`, contradicting `T = ipmwuRounds d τ = ⌈20 d / τ²⌉ + 1`. -/
private theorem ipmwu_mwu_contradiction {ι : Type*} [Fintype ι] [DecidableEq ι] {n d : ℕ}
    (hn : 0 < n) (F : ι → BoolQuery d) (X : Dataset n d) {τ : ℝ} (hτ : 0 < τ)
    (qs : ℕ → ι × Bool)
    (hmargin : ∀ r < ipmwuRounds d τ,
      τ / 3 < signReal (qs r).2 *
        (pmfQueryEval (F (qs r).1) (gibbsPMF F (seqWeights qs r) (τ / 3)) -
          queryAvg (F (qs r).1) X)) :
    False := by
  set T := ipmwuRounds d τ
  set η : ℝ := τ / 3
  have hη : 0 < η := by positivity
  have hEmp := isFracHist_empiricalHist hn X
  have hhedge_pos : ∀ (s : ℕ) (y : Domain d),
      0 < Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η (shiftedLoss F qs s y) :=
    fun _ _ ↦ by
      rw [Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor_apply]
      exact Real.exp_pos _
  have hreg : ∀ x : Domain d,
      ∑ r ∈ Finset.range T,
        ∑ y : Domain d,
          Cslib.MachineLearning.OnlineLearning.Experts.prob
            (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
            shiftedLoss F qs r y ≤
      ∑ r ∈ Finset.range T, shiftedLoss F qs r x +
        (η / 2) * ∑ r ∈ Finset.range T,
          ∑ y : Domain d,
            Cslib.MachineLearning.OnlineLearning.Experts.prob
              (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
              shiftedLoss F qs r y ^ 2 +
        Real.log (Fintype.card (Domain d)) / η :=
    fun x ↦ Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le_of_nonneg hη
      (fun r _ y ↦ shiftedLoss_nonneg F qs r y) x
  have hsq_le : ∀ r < T,
      ∑ y : Domain d,
        Cslib.MachineLearning.OnlineLearning.Experts.prob
          (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
          shiftedLoss F qs r y ^ 2 ≤ 1 := by
    intro r _
    calc ∑ y : Domain d, _ * shiftedLoss F qs r y ^ 2
        ≤ ∑ y : Domain d,
            Cslib.MachineLearning.OnlineLearning.Experts.prob
              (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η)
              (shiftedLoss F qs) r y * 1 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hp := Cslib.MachineLearning.OnlineLearning.Experts.prob_nonneg
            (φ := Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η)
            (ℓ := shiftedLoss F qs) (t := r) (fun s _ z ↦ hhedge_pos s z) y
          have h0 := shiftedLoss_nonneg F qs r y
          have h1 := shiftedLoss_le_one F qs r y
          exact mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = 1 := by
          simp only [mul_one]
          exact Cslib.MachineLearning.OnlineLearning.Experts.sum_prob (fun s _ z ↦ hhedge_pos s z)
  have hvar : ∑ r ∈ Finset.range T,
      ∑ y : Domain d,
        Cslib.MachineLearning.OnlineLearning.Experts.prob
          (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
          shiftedLoss F qs r y ^ 2 ≤ T := by
    calc ∑ r ∈ Finset.range T, _
        ≤ ∑ _r ∈ Finset.range T, (1 : ℝ) :=
          Finset.sum_le_sum fun r hr ↦ hsq_le r (Finset.mem_range.mp hr)
      _ = T := by simp
  have hcard_log : Real.log (Fintype.card (Domain d)) = (d : ℝ) * Real.log 2 := by
    have hc : (Fintype.card (Domain d) : ℝ) = (2 : ℝ) ^ d := by simp
    rw [hc, Real.log_pow]
  have havg :
      ∑ r ∈ Finset.range T,
        ∑ y : Domain d,
          Cslib.MachineLearning.OnlineLearning.Experts.prob
            (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
            shiftedLoss F qs r y ≤
      (∑ x : Domain d, empiricalHist X x * ∑ r ∈ Finset.range T, shiftedLoss F qs r x) +
        (η / 2) * T + (d : ℝ) * Real.log 2 / η := by
    have h1 : ∀ x : Domain d,
        empiricalHist X x * (∑ r ∈ Finset.range T,
          ∑ y : Domain d,
            Cslib.MachineLearning.OnlineLearning.Experts.prob
              (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
              shiftedLoss F qs r y) ≤
        empiricalHist X x * ((∑ r ∈ Finset.range T, shiftedLoss F qs r x) +
          ((η / 2) * T + (d : ℝ) * Real.log 2 / η)) := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (hEmp.1 x)
      have hx := hreg x
      rw [hcard_log] at hx
      linarith [mul_le_mul_of_nonneg_left hvar (show 0 ≤ η / 2 by positivity)]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ h1 x
    rw [← Finset.sum_mul, hEmp.2, one_mul] at hsum
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hEmp.2, one_mul] at hsum
    linarith
  have hdiff_eq :
      (∑ r ∈ Finset.range T,
        ∑ y : Domain d,
          Cslib.MachineLearning.OnlineLearning.Experts.prob
            (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
            shiftedLoss F qs r y) -
      (∑ x : Domain d, empiricalHist X x * ∑ r ∈ Finset.range T, shiftedLoss F qs r x) =
      ∑ r ∈ Finset.range T,
        signReal (qs r).2 *
          (pmfQueryEval (F (qs r).1) (gibbsPMF F (seqWeights qs r) η) -
            queryAvg (F (qs r).1) X) := by
    have hswap : (∑ x : Domain d, empiricalHist X x * ∑ r ∈ Finset.range T, shiftedLoss F qs r x) =
        ∑ r ∈ Finset.range T, ∑ x : Domain d, empiricalHist X x * shiftedLoss F qs r x := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp1 : ∑ y : Domain d, (gibbsPMF F (seqWeights qs r) η y).toReal = 1 :=
      (isFracHist_of_pmf _).2
    have hL : ∑ y : Domain d,
        Cslib.MachineLearning.OnlineLearning.Experts.prob
          (Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor η) (shiftedLoss F qs) r y *
          shiftedLoss F qs r y =
        (if (qs r).2 then (0 : ℝ) else 1) +
          signReal (qs r).2 * pmfQueryEval (F (qs r).1) (gibbsPMF F (seqWeights qs r) η) := by
      simp_rw [hedge_prob_eq_gibbsPMF, shiftedLoss_eq_shift_add, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, hp1, one_mul, pmfQueryEval_eq_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hR : ∑ x : Domain d, empiricalHist X x * shiftedLoss F qs r x =
        (if (qs r).2 then (0 : ℝ) else 1) + signReal (qs r).2 * queryAvg (F (qs r).1) X := by
      simp_rw [shiftedLoss_eq_shift_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        hEmp.2, one_mul, ← histEval_empiricalHist, histEval_eq_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hL, hR]
    ring
  have hlow : (T : ℝ) * (τ / 3) <
      ∑ r ∈ Finset.range T,
        signReal (qs r).2 *
          (pmfQueryEval (F (qs r).1) (gibbsPMF F (seqWeights qs r) η) -
            queryAvg (F (qs r).1) X) := by
    have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (ipmwuRounds_pos d τ).ne'
    calc (T : ℝ) * (τ / 3) = ∑ _r ∈ Finset.range T, (τ / 3) := by simp
      _ < ∑ r ∈ Finset.range T, _ :=
          Finset.sum_lt_sum_of_nonempty hne fun r hr ↦ hmargin r (Finset.mem_range.mp hr)
  have hlog2 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hT_gt : 20 * (d : ℝ) / τ ^ 2 < T := by
    dsimp [T, ipmwuRounds]
    have hle := Nat.le_ceil (20 * (d : ℝ) / τ ^ 2)
    push_cast
    linarith
  have hcomb : (T : ℝ) * (τ / 3) < (η / 2) * T + (d : ℝ) * Real.log 2 / η := by linarith
  have hstep1 : (T : ℝ) * (τ / 6) < 3 * (d : ℝ) * Real.log 2 / τ := by
    dsimp [η] at hcomb
    have h1 : (d : ℝ) * Real.log 2 / (τ / 3) = 3 * (d : ℝ) * Real.log 2 / τ := by field_simp
    linarith
  have hT_lt : (T : ℝ) < 18 * (d : ℝ) * Real.log 2 / τ ^ 2 := by
    have hmul : (T : ℝ) * (τ / 6) * (6 / τ) < 3 * (d : ℝ) * Real.log 2 / τ * (6 / τ) :=
      mul_lt_mul_of_pos_right hstep1 (by positivity)
    have hL : (T : ℝ) * (τ / 6) * (6 / τ) = (T : ℝ) := by field_simp
    have hR : 3 * (d : ℝ) * Real.log 2 / τ * (6 / τ) = 18 * (d : ℝ) * Real.log 2 / τ ^ 2 := by
      field_simp; ring
    linarith
  have h18_le_20 : 18 * (d : ℝ) * Real.log 2 / τ ^ 2 ≤ 20 * (d : ℝ) / τ ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg τ)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  linarith

/-! ### Core Transcript Accuracy Theorem for Algorithm 1 -/

/-- Bad-step predicate for the `2T`-step transcript of Algorithm 1. -/
private noncomputable def ipmwuBadStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m d : ℕ} (F : ι → BoolQuery d) (X : Dataset n d) (τ : ℝ)
    (h : List (IPMWUStep ι m d)) : Set (IPMWUStep ι m d) :=
  if h.length % 2 = 0 then
    {r | match r with
      | Sum.inl (Xt, qs) =>
          (∃ q : ι, τ / 3 < |queryAvg (F q) Xt -
            pmfQueryEval (F q) (gibbsPMF F (weightsFromHistory h) (τ / 3))|) ∨
          ipmwuScore F Xt X qs ≤ Cslib.Privacy.optUtility (ipmwuScore F Xt) X - τ / 3
      | Sum.inr _ => False}
  else
    match h with
    | Sum.inl (Xt, qs) :: _ =>
        if 4 * τ / 3 ≤ ipmwuScore F Xt X qs then {Sum.inr true}
        else if ipmwuScore F Xt X qs ≤ 2 * τ / 3 then {Sum.inr false}
        else ∅
    | _ => ∅

/-- Any well-formed `2T`-step transcript avoiding `ipmwuBadStep` halts with error `≤ 5τ / 3`. -/
private theorem extract_good_transcript {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n m d : ℕ} (hn : 0 < n) (F : ι → BoolQuery d) (X : Dataset n d) {τ : ℝ} (hτ : 0 < τ)
    {l : List (IPMWUStep ι m d)}
    (hlen : l.length = 2 * ipmwuRounds d τ) (hwf : WellFormed l)
    (hGood : ¬ BadTranscript (ipmwuBadStep F X τ) l) :
    optionQueryError F X (extractIPMWUOutput l) ≤ 5 * τ / 3 := by
  set T := ipmwuRounds d τ
  have hdecomp : ∀ (k : ℕ) (u : List (IPMWUStep ι m d)),
      u.length = 2 * k → WellFormed u → ¬ BadTranscript (ipmwuBadStep F X τ) u →
      (∃ Y, extractFromChron u.reverse = some Y ∧ queryError F X Y ≤ 5 * τ / 3) ∨
      (extractFromChron u.reverse = none ∧
        ∃ qs : ℕ → ι × Bool,
          (∀ q, weightsFromHistory u q = seqWeights qs k q) ∧
          ∀ r < k,
            τ / 3 < signReal (qs r).2 *
              (pmfQueryEval (F (qs r).1) (gibbsPMF F (seqWeights qs r) (τ / 3)) -
                queryAvg (F (qs r).1) X)) := by
    intro k
    induction k with
    | zero =>
      intro u hu _ _
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
      subst hu0
      right
      refine ⟨rfl, fun _ ↦ (Classical.arbitrary ι, true), fun q ↦ by
        simp [weightsFromHistory, seqWeights], fun r hr ↦ absurd hr (Nat.not_lt_zero r)⟩
    | succ k ih =>
      intro u hu hwfU hgoodU
      cases u with
      | nil => simp at hu
      | cons s1 rest1 =>
        cases s1 with
        | inl _ =>
          have h1 := hwfU.1
          simp only [List.length_cons] at hu
          omega
        | inr b =>
          rcases hwfU with ⟨_, ⟨⟨Xt, qsk⟩, u', rfl⟩, hwf1⟩
          rcases hwf1 with ⟨heven', hwf'⟩
          have hu'len : u'.length = 2 * k := by
            simp only [List.length_cons] at hu; omega
          have hnot_odd : Sum.inr b ∉ ipmwuBadStep F X τ (Sum.inl (Xt, qsk) :: u') :=
            fun hmem ↦ hgoodU (Or.inr hmem)
          have hgood1 : ¬ BadTranscript (ipmwuBadStep F X τ) (Sum.inl (Xt, qsk) :: u') :=
            fun hbad ↦ hgoodU (Or.inl hbad)
          have hnot_even : Sum.inl (Xt, qsk) ∉ ipmwuBadStep F X τ u' :=
            fun hmem ↦ hgood1 (Or.inr hmem)
          have hgood' : ¬ BadTranscript (ipmwuBadStep F X τ) u' :=
            fun hbad ↦ hgood1 (Or.inl hbad)
          have hrev : (Sum.inr b :: Sum.inl (Xt, qsk) :: u').reverse =
              u'.reverse ++ [Sum.inl (Xt, qsk), Sum.inr b] := by
            simp [List.reverse_cons, List.append_assoc]
          have hchron_app : ∀ (xs ys : List (IPMWUStep ι m d)),
              xs.length % 2 = 0 →
              extractFromChron (xs ++ ys) =
                match extractFromChron xs with
                | some Y => some Y
                | none => extractFromChron ys := by
            intro xs ys hxs
            induction xs using List.twoStepInduction with
            | nil => simp [extractFromChron]
            | singleton a => simp at hxs
            | cons_cons a1 a2 rest ih2 =>
              have hrest : rest.length % 2 = 0 := by
                simp only [List.length_cons] at hxs; omega
              cases a1 with
              | inr _ => simp [extractFromChron, ih2 hrest]
              | inl p1 =>
                cases a2 with
                | inl _ => simp [extractFromChron, ih2 hrest]
                | inr b2 =>
                  cases b2 with
                  | true => simp [extractFromChron]
                  | false => simp [extractFromChron, ih2 hrest]
          have hrev_even : u'.reverse.length % 2 = 0 := by
            rw [List.length_reverse, hu'len]; omega
          rcases ih u' hu'len hwf' hgood' with ⟨Y, hY, hYerr⟩ | ⟨hnone, qs, hweights, hmarg⟩
          · left
            refine ⟨Y, ?_, hYerr⟩
            rw [hrev, hchron_app u'.reverse _ hrev_even, hY]
          · have hSub : ∀ q : ι, |queryAvg (F q) Xt -
                pmfQueryEval (F q) (gibbsPMF F (weightsFromHistory u') (τ / 3))| ≤ τ / 3 := by
              intro q
              by_contra hgt
              push Not at hgt
              apply hnot_even
              simp only [ipmwuBadStep, heven', ↓reduceIte, Set.mem_ofPred_eq]
              exact Or.inl ⟨q, hgt⟩
            have hExp : Cslib.Privacy.optUtility (ipmwuScore F Xt) X - τ / 3 <
                ipmwuScore F Xt X qsk := by
              by_contra hle
              push Not at hle
              apply hnot_even
              simp only [ipmwuBadStep, heven', ↓reduceIte, Set.mem_ofPred_eq]
              exact Or.inr hle
            have hodd_ne0 : (Sum.inl (Xt, qsk) :: u').length % 2 ≠ 0 := by
              simp only [List.length_cons, hu'len]; omega
            cases b with
            | true =>
              left
              have hsc_lt : ipmwuScore F Xt X qsk < 4 * τ / 3 := by
                by_contra hge
                push Not at hge
                apply hnot_odd
                simp only [ipmwuBadStep, hodd_ne0, ↓reduceIte, hge, Set.mem_singleton_iff]
              refine ⟨Xt, ?_, ?_⟩
              · rw [hrev, hchron_app u'.reverse _ hrev_even, hnone]
                rfl
              · rw [queryError_le_iff F X Xt (by positivity)]
                intro q
                have hpos : queryAvg (F q) Xt - queryAvg (F q) X ≤
                    Cslib.Privacy.optUtility (ipmwuScore F Xt) X := by
                  have h := Cslib.Privacy.le_optUtility (ipmwuScore F Xt) X (q, true)
                  simpa [ipmwuScore] using h
                have hneg : -(queryAvg (F q) Xt - queryAvg (F q) X) ≤
                    Cslib.Privacy.optUtility (ipmwuScore F Xt) X := by
                  have h := Cslib.Privacy.le_optUtility (ipmwuScore F Xt) X (q, false)
                  simpa [ipmwuScore] using h
                rw [abs_le]
                exact ⟨by linarith, by linarith⟩
            | false =>
              right
              have hsc_gt : 2 * τ / 3 < ipmwuScore F Xt X qsk := by
                by_contra hle
                push Not at hle
                have hnot4 : ¬ (4 * τ / 3 ≤ ipmwuScore F Xt X qsk) := by linarith
                apply hnot_odd
                simp only [ipmwuBadStep, hodd_ne0, ↓reduceIte, hnot4, hle, Set.mem_singleton_iff]
              let qs' : ℕ → ι × Bool := fun r ↦ if r = k then qsk else qs r
              have hseq_eq : ∀ r ≤ k, ∀ q, seqWeights qs' r q = seqWeights qs r q := by
                intro r hr q
                unfold seqWeights
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjk : j ≠ k := by
                  have := Finset.mem_range.mp hj; omega
                simp [qs', hjk]
              refine ⟨?_, qs', ?_, ?_⟩
              · rw [hrev, hchron_app u'.reverse _ hrev_even, hnone]
                rfl
              · intro q
                simp only [weightsFromHistory]
                rw [hweights q]
                symm
                rw [seqWeights, Finset.sum_range_succ, ← seqWeights, hseq_eq k le_rfl q]
                simp [qs']
              · intro r hr
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
                · have hrk : r ≠ k := ne_of_lt hlt
                  simp only [qs', hrk, ↓reduceIte]
                  have hw_eq : seqWeights qs' r = seqWeights qs r := funext (hseq_eq r hlt.le)
                  rw [hw_eq]
                  exact hmarg r hlt
                · subst heq
                  simp only [qs', ↓reduceIte]
                  have hw_eq : seqWeights qs' r = weightsFromHistory u' :=
                    funext fun q ↦ (hseq_eq r le_rfl q).trans (hweights q).symm
                  rw [hw_eq]
                  have hsubk := hSub qsk.1
                  unfold ipmwuScore at hsc_gt
                  cases hs : qsk.2
                  · simp only [hs, signReal_false, neg_one_mul] at hsc_gt ⊢
                    rw [abs_le] at hsubk
                    linarith
                  · simp only [hs, signReal_true, one_mul] at hsc_gt ⊢
                    rw [abs_le] at hsubk
                    linarith
  rcases hdecomp T l hlen hwf hGood with ⟨Y, hY, hYerr⟩ | ⟨_, qs, _, hmarg⟩
  · unfold extractIPMWUOutput
    rw [hY]
    exact hYerr
  · exact absurd (ipmwu_mwu_contradiction hn F X hτ qs hmarg) False.elim

/-- General expected-error bound for Algorithm 1 (`alg:IPMWU`): given parameters `(m, τ, εstep, ζ)`
satisfying the subsampling and exponential-mechanism tail conditions, the expected error of
`ipmwu` is at most `5 τ / 3 + ζ`. -/
theorem ipmwu_expected_error_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {n d : ℕ} (hn : 0 < n) (F : ι → BoolQuery d) {m : ℕ} (hm : 0 < m)
    {τ εstep ζ : ℝ} (hτ : 0 < τ) (hεstep : 0 < εstep) (hζ : 0 < ζ)
    (hstep : 0 < 1 / ((n : ℝ) * εstep))
    (hm_sub : Real.sqrt ((1 / (m : ℝ)) *
      Real.log (2 * (Fintype.card ι : ℝ) / (ζ / (3 * (ipmwuRounds d τ : ℝ))))) ≤ τ / 3)
    (h_exp : 2 * (1 / (n : ℝ)) / εstep *
      (Real.log (2 * (Fintype.card ι : ℝ)) +
        Real.log (3 * (ipmwuRounds d τ : ℝ) / ζ)) ≤ τ / 3)
    (X : Dataset n d) :
    expectedOptionQueryError F X (ipmwu F m τ (τ / 3) εstep hstep X) ≤
      5 * τ / 3 + ζ := by
  classical
  set T := ipmwuRounds d τ
  have hT : 0 < T := ipmwuRounds_pos d τ
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set μ := Cslib.Privacy.adaptiveComposition
    (ipmwuHalfStep (m := m) F τ (τ / 3) εstep hstep) (2 * T) X
  let b : ℕ → ℝ≥0∞ := fun j ↦
    if j % 2 = 0 then ENNReal.ofReal (2 * ζ / (3 * (T : ℝ)))
    else ENNReal.ofReal (ζ / (3 * (T : ℝ)))
  have hstep_bound : ∀ h : List (IPMWUStep ι m d),
      (ipmwuHalfStep F τ (τ / 3) εstep hstep h X).toOuterMeasure (ipmwuBadStep F X τ h) ≤
        b h.length := by
    intro h
    unfold ipmwuHalfStep
    by_cases heven : h.length % 2 = 0
    · set z := weightsFromHistory h
      set pX := Cslib.Probability.PMF.pi fun _ : Fin m ↦ gibbsPMF F z (τ / 3)
      set Esub : Set (Dataset m d) := {Xt | ∃ q : ι, τ / 3 < |queryAvg (F q) Xt -
        pmfQueryEval (F q) (gibbsPMF F z (τ / 3))|}
      set Sbad : Set (IPMWUStep ι m d) := {r | match r with
        | Sum.inl (Xt, qs) => Xt ∈ Esub ∨
            ipmwuScore F Xt X qs ≤ Cslib.Privacy.optUtility (ipmwuScore F Xt) X - τ / 3
        | Sum.inr _ => False}
      have hSbad : ipmwuBadStep F X τ h = Sbad := by
        simp only [ipmwuBadStep, heven, ↓reduceIte]
        ext r
        cases r <;> rfl
      rw [hSbad]
      simp only [heven, ↓reduceIte, b]
      have hbind_le :
          (pX.bind fun Xt ↦
            (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X).map
              fun qs ↦ Sum.inl (Xt, qs)).toOuterMeasure Sbad ≤
          pX.toOuterMeasure Esub + ENNReal.ofReal (ζ / (3 * (T : ℝ))) := by
        rw [PMF.toOuterMeasure_apply]
        have hind : ∀ r : IPMWUStep ι m d,
            Sbad.indicator (fun r ↦ (pX.bind fun Xt ↦
              (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X).map
                fun qs ↦ Sum.inl (Xt, qs)) r) r =
            ∑' Xt : Dataset m d, pX Xt *
              ∑' qs : ι × Bool,
                Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X qs *
                Sbad.indicator (fun r ↦ if r = Sum.inl (Xt, qs) then 1 else 0) r := by
          intro r
          by_cases hr : r ∈ Sbad
          · simp only [Set.indicator_of_mem hr, PMF.bind_apply, PMF.map_apply]
            refine tsum_congr fun Xt ↦ ?_
            congr 1
            refine tsum_congr fun qs ↦ ?_
            split_ifs <;> simp
          · simp [Set.indicator_of_notMem hr]
        have hsum_eq :
            ∑' r : IPMWUStep ι m d, Sbad.indicator
              (fun r ↦ (pX.bind fun Xt ↦
                (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X).map
                  fun qs ↦ Sum.inl (Xt, qs)) r) r =
            ∑' Xt : Dataset m d, pX Xt *
              (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X
                ).toOuterMeasure {qs | Sum.inl (Xt, qs) ∈ Sbad} := by
          simp_rw [hind]
          rw [tsum_comm]
          refine tsum_congr fun Xt ↦ ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          rw [tsum_comm, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          refine tsum_congr fun qs ↦ ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          rw [tsum_eq_single (Sum.inl (Xt, qs)) (fun r hr ↦ by
            by_cases hS : r ∈ Sbad <;> simp [hS, hr])]
          by_cases hS : Sum.inl (Xt, qs) ∈ Sbad <;> simp [hS]
        rw [hsum_eq]
        have hcard2 : (Fintype.card (ι × Bool) : ℝ) = 2 * (Fintype.card ι : ℝ) := by
          simp [Fintype.card_prod]; ring
        have hexp_pt : ∀ Xt : Dataset m d,
            (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X
              ).toOuterMeasure {qs | ipmwuScore F Xt X qs ≤
                Cslib.Privacy.optUtility (ipmwuScore F Xt) X - τ / 3} ≤
              ENNReal.ofReal (ζ / (3 * (T : ℝ))) := by
          intro Xt
          set tExp := Real.log (3 * (T : ℝ) / ζ)
          have hmono := MeasureTheory.measure_mono
            (μ := (Cslib.Privacy.exponentialMechanism (ipmwuScore F Xt) (1 / (n : ℝ)) εstep X
              ).toOuterMeasure)
            (show {qs | ipmwuScore F Xt X qs ≤
                Cslib.Privacy.optUtility (ipmwuScore F Xt) X - τ / 3} ⊆
              {qs | ipmwuScore F Xt X qs ≤
                Cslib.Privacy.optUtility (ipmwuScore F Xt) X -
                  2 * (1 / (n : ℝ)) / εstep * (Real.log (Fintype.card (ι × Bool)) + tExp)} by
              intro qs hqs
              simp only [Set.mem_ofPred_eq] at hqs ⊢
              rw [hcard2]
              dsimp [tExp, T]
              linarith)
          refine hmono.trans ((expMech_utility_tail (ipmwuScore F Xt) (by positivity) hεstep X
            tExp).trans ?_)
          have hexp_eq : Real.exp (-tExp) = ζ / (3 * (T : ℝ)) := by
            dsimp [tExp]
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          rw [hexp_eq]
        calc ∑' Xt : Dataset m d, pX Xt * _
            ≤ ∑' Xt : Dataset m d,
                (pX Xt * Esub.indicator 1 Xt + pX Xt * ENNReal.ofReal (ζ / (3 * (T : ℝ)))) := by
              refine tsum_le_tsum fun Xt ↦ ?_
              by_cases hXt : Xt ∈ Esub
              · rw [Set.indicator_of_mem hXt, Pi.one_apply, mul_one]
                exact le_add_right
                  ((mul_le_mul_right (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) _).trans
                    (by rw [mul_one]))
              · rw [Set.indicator_of_notMem hXt, mul_zero, zero_add]
                have hset : {qs : ι × Bool | Sum.inl (Xt, qs) ∈ Sbad} =
                    {qs | ipmwuScore F Xt X qs ≤
                      Cslib.Privacy.optUtility (ipmwuScore F Xt) X - τ / 3} := by
                  ext qs; simp [Sbad, hXt]
                rw [hset]
                exact mul_le_mul_right (hexp_pt Xt) _
          _ = (∑' Xt : Dataset m d, pX Xt * Esub.indicator 1 Xt) +
                (∑' Xt : Dataset m d, pX Xt) * ENNReal.ofReal (ζ / (3 * (T : ℝ))) := by
              rw [tsum_add, ENNReal.tsum_mul_right]
          _ = pX.toOuterMeasure Esub + ENNReal.ofReal (ζ / (3 * (T : ℝ))) := by
              rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, pX.tsum_coe, one_mul]
      have hsub_le : pX.toOuterMeasure Esub ≤ ENNReal.ofReal (ζ / (3 * (T : ℝ))) := by
        have hmono : Esub ⊆ {Xt : Dataset m d | ∃ q : ι,
            Real.sqrt ((1 / (m : ℝ)) *
              Real.log (2 * (Fintype.card ι : ℝ) / (ζ / (3 * (T : ℝ))))) <
              |queryAvg (F q) Xt - pmfQueryEval (F q) (gibbsPMF F z (τ / 3))|} := by
          intro Xt ⟨q, hq⟩
          exact ⟨q, lt_of_le_of_lt hm_sub hq⟩
        exact (MeasureTheory.measure_mono hmono).trans
          (subsampling_bad_event_le hm (gibbsPMF F z (τ / 3)) F (by positivity))
      refine hbind_le.trans ((add_le_add hsub_le le_rfl).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    · simp only [heven, ↓reduceIte, b]
      cases h with
      | nil => simp at heven
      | cons hd tl =>
        cases hd with
        | inr _ =>
          have hne0 : (Sum.inr _ :: tl).length % 2 ≠ 0 := heven
          simp only [ipmwuBadStep, hne0, ↓reduceIte]
          simp
        | inl pair =>
          rcases pair with ⟨Xt, qs⟩
          have hne0 : (Sum.inl (Xt, qs) :: tl).length % 2 ≠ 0 := heven
          simp only [ipmwuBadStep, hne0, ↓reduceIte]
          have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by
            exact_mod_cast Fintype.card_pos (α := ι)
          have hlog_card : 0 ≤ Real.log (2 * (Fintype.card ι : ℝ)) :=
            Real.log_nonneg (by linarith)
          have hlap_exp : Real.exp (-(τ / 3) / (1 / ((n : ℝ) * εstep))) / 2 ≤
              ζ / (3 * (T : ℝ)) := by
            by_cases h1 : 3 * (T : ℝ) / ζ ≤ 1
            · have hge1 : 1 ≤ ζ / (3 * (T : ℝ)) := by
                rw [one_le_div (by positivity)]
                exact (div_le_one hζ).mp h1
              have hexp1 : Real.exp (-(τ / 3) / (1 / ((n : ℝ) * εstep))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hstep.le)
              linarith
            · push Not at h1
              have hlog_pos : 0 < Real.log (3 * (T : ℝ) / ζ) := Real.log_pos h1
              have hcoef : (1 / (n : ℝ)) / εstep = 1 / ((n : ℝ) * εstep) := by field_simp
              have h2 : 2 * (1 / ((n : ℝ) * εstep)) * Real.log (3 * (T : ℝ) / ζ) ≤ τ / 3 := by
                have hnonneg : 0 ≤ 2 * (1 / (n : ℝ)) / εstep := by positivity
                have hexp' : 2 * (1 / ((n : ℝ) * εstep)) *
                    (Real.log (2 * (Fintype.card ι : ℝ)) + Real.log (3 * (T : ℝ) / ζ)) ≤ τ / 3 := by
                  have hmul : 2 * (1 / (n : ℝ)) / εstep = 2 * (1 / ((n : ℝ) * εstep)) := by
                    field_simp
                  rw [← hmul]; exact h_exp
                nlinarith
              have hlog_le : Real.log (3 * (T : ℝ) / ζ) ≤ (τ / 3) / (1 / ((n : ℝ) * εstep)) := by
                rw [le_div_iff₀ hstep]
                nlinarith
              have hexp_le : Real.exp (-(τ / 3) / (1 / ((n : ℝ) * εstep))) ≤
                  ζ / (3 * (T : ℝ)) := by
                calc Real.exp (-(τ / 3) / (1 / ((n : ℝ) * εstep)))
                    ≤ Real.exp (-Real.log (3 * (T : ℝ) / ζ)) := by
                      apply Real.exp_le_exp.mpr
                      rw [neg_div]
                      linarith
                  _ = ζ / (3 * (T : ℝ)) := by
                      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
              have hexp_pos : 0 < Real.exp (-(τ / 3) / (1 / ((n : ℝ) * εstep))) := Real.exp_pos _
              linarith
          split_ifs with hhi hlo
          · rw [PMF.toOuterMeasure_map_apply]
            have hpre : Sum.inr ⁻¹' ({Sum.inr true} : Set (IPMWUStep ι m d)) = {true} := by
              ext r; simp
            rw [hpre, PMF.toOuterMeasure_apply_singleton,
              ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)]
            exact (laplaceThresholdPMF_true_le hstep (by positivity) (by linarith)).trans hlap_exp
          · rw [PMF.toOuterMeasure_map_apply]
            have hpre : Sum.inr ⁻¹' ({Sum.inr false} : Set (IPMWUStep ι m d)) = {false} := by
              ext r; simp
            rw [hpre, PMF.toOuterMeasure_apply_singleton,
              ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)]
            exact (laplaceThresholdPMF_false_le hstep (by positivity) (by linarith)).trans hlap_exp
          · simp
  have hbad_sum : ∑ i ∈ Finset.range (2 * T), b i = ENNReal.ofReal ζ := by
    have hind : ∀ k : ℕ, ∑ i ∈ Finset.range (2 * k), b i =
        (k : ℝ≥0∞) * ENNReal.ofReal (ζ / (T : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hev : (2 * k) % 2 = 0 := by omega
        have hod : (2 * k + 1) % 2 ≠ 0 := by omega
        simp only [b, hev, hod, ↓reduceIte]
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have hadd : 2 * ζ / (3 * (T : ℝ)) + ζ / (3 * (T : ℝ)) = ζ / (T : ℝ) := by ring
        rw [hadd]
        push_cast
        ring
    rw [hind T, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
    congr 1
    field_simp
  have hbad_le : μ.toOuterMeasure {l | BadTranscript (ipmwuBadStep F X τ) l} ≤ ENNReal.ofReal ζ :=
    (adaptiveComposition_badTranscript_le _ (ipmwuBadStep F X τ) X b hstep_bound (2 * T)).trans
      (le_of_eq hbad_sum)
  have hbad_real : (μ.toOuterMeasure {l | BadTranscript (ipmwuBadStep F X τ) l}).toReal ≤ ζ :=
    (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      hζ.le).mp hbad_le
  unfold expectedOptionQueryError ipmwu
  have hmap_sum :
      ∑ o : Option (Dataset m d), ((μ.map extractIPMWUOutput) o).toReal * optionQueryError F X o =
      ∑' l : List (IPMWUStep ι m d),
        (μ l).toReal * optionQueryError F X (extractIPMWUOutput l) := by
    have hμ_sum : Summable fun l : List (IPMWUStep ι m d) ↦ (μ l).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have hpt : ∀ o : Option (Dataset m d),
        ((μ.map extractIPMWUOutput) o).toReal =
          ∑' l : List (IPMWUStep ι m d),
            if extractIPMWUOutput l = o then (μ l).toReal else 0 := by
      intro o
      rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun l ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      refine tsum_congr fun l ↦ ?_
      by_cases h : o = extractIPMWUOutput l
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hpt, ← tsum_mul_right]
    have hsumm_o : ∀ o : Option (Dataset m d),
        Summable fun l : List (IPMWUStep ι m d) ↦
          (if extractIPMWUOutput l = o then (μ l).toReal else 0) * optionQueryError F X o := by
      intro o
      refine hμ_sum.of_nonneg_of_le (fun l ↦ ?_) (fun l ↦ ?_)
      · split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (optionQueryError_nonneg F X o)
        · simp
      · split_ifs
        · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (optionQueryError_le_one F X o)
        · simp [ENNReal.toReal_nonneg]
    rw [← Summable.tsum_finsetSum (fun o _ ↦ hsumm_o o)]
    refine tsum_congr fun l ↦ ?_
    rw [Finset.sum_eq_single (extractIPMWUOutput l)]
    · simp
    · intro o _ ho; simp [Ne.symm ho]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmap_sum]
  set Bad : Set (List (IPMWUStep ι m d)) := {l | BadTranscript (ipmwuBadStep F X τ) l}
  have hμ_sum : Summable fun l : List (IPMWUStep ι m d) ↦ (μ l).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hμ_one : ∑' l : List (IPMWUStep ι m d), (μ l).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun l ↦ PMF.apply_ne_top _ _), μ.tsum_coe, ENNReal.toReal_one]
  have hL_summ : Summable fun l : List (IPMWUStep ι m d) ↦
      (μ l).toReal * optionQueryError F X (extractIPMWUOutput l) :=
    hμ_sum.of_nonneg_of_le
      (fun l ↦ mul_nonneg ENNReal.toReal_nonneg (optionQueryError_nonneg F X _))
      (fun l ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (optionQueryError_le_one F X _))
  have hBad_summ : Summable fun l : List (IPMWUStep ι m d) ↦
      if l ∈ Bad then (μ l).toReal else 0 :=
    hμ_sum.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
      (fun l ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hR_summ : Summable fun l : List (IPMWUStep ι m d) ↦
      (μ l).toReal * (5 * τ / 3) + if l ∈ Bad then (μ l).toReal else 0 :=
    (hμ_sum.mul_right (5 * τ / 3)).add hBad_summ
  have hBad_tsum : (∑' l : List (IPMWUStep ι m d), if l ∈ Bad then (μ l).toReal else 0) =
      (μ.toOuterMeasure Bad).toReal := by
    rw [PMF.toOuterMeasure_apply]
    have hne : ∀ l : List (IPMWUStep ι m d), Bad.indicator (⇑μ) l ≠ ⊤ := fun l ↦ by
      by_cases hl : l ∈ Bad <;> simp [hl, PMF.apply_ne_top]
    rw [ENNReal.tsum_toReal_eq hne]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : l ∈ Bad <;> simp [hl]
  calc ∑' l : List (IPMWUStep ι m d), (μ l).toReal * optionQueryError F X (extractIPMWUOutput l)
      ≤ ∑' l : List (IPMWUStep ι m d),
          ((μ l).toReal * (5 * τ / 3) + if l ∈ Bad then (μ l).toReal else 0) := by
        refine hL_summ.tsum_le_tsum (fun l ↦ ?_) hR_summ
        by_cases hsupp : l ∈ μ.support
        · by_cases hbl : l ∈ Bad
          · simp only [hbl, ↓reduceIte]
            have h1 := optionQueryError_le_one F X (extractIPMWUOutput l)
            have h0 : 0 ≤ (μ l).toReal * (5 * τ / 3) :=
              mul_nonneg ENNReal.toReal_nonneg (by positivity)
            nlinarith [ENNReal.toReal_nonneg (a := μ l)]
          · simp only [hbl, ↓reduceIte, add_zero]
            have hlen := Cslib.Privacy.length_of_mem_support_adaptiveComposition _ (2 * T) X hsupp
            have hwf := wellFormed_of_mem_support F τ (τ / 3) εstep hstep X (2 * T) hsupp
            have hnotBad : ¬ BadTranscript (ipmwuBadStep F X τ) l := hbl
            have herr := extract_good_transcript hn F X hτ hlen hwf hnotBad
            exact mul_le_mul_of_nonneg_left herr ENNReal.toReal_nonneg
        · have hz : μ l = 0 := by simpa [PMF.mem_support_iff] using hsupp
          simp [hz]
    _ = (∑' l : List (IPMWUStep ι m d), (μ l).toReal) * (5 * τ / 3) +
          ∑' l : List (IPMWUStep ι m d), if l ∈ Bad then (μ l).toReal else 0 := by
        rw [(hμ_sum.mul_right (5 * τ / 3)).tsum_add hBad_summ, tsum_mul_right]
    _ = 5 * τ / 3 + (μ.toOuterMeasure Bad).toReal := by
        rw [hμ_one, one_mul, hBad_tsum]
    _ ≤ 5 * τ / 3 + ζ := by linarith

end Papers.arxiv_2606_11283
