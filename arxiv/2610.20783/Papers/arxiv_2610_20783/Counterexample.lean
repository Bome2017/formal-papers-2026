module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rasoul Etesami, Behrouz Touri,
   "Heterogeneous Hegselmann-Krause Dynamics Need Not Converge", arXiv:2610.20783,
   https://arxiv.org/abs/2610.20783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2610_20783.Model
public import Papers.arxiv_2610_20783.ReducedOrbit

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six-Agent Period-Ten Counterexample to Heterogeneous Hegselmann–Krause Convergence

This module formalizes, under standard Lean axioms, the explicit six-agent counterexample of
Etesami and Touri showing that scalar heterogeneous Hegselmann–Krause bounded-confidence opinion
dynamics with strictly positive confidence radii need not converge.

We embed two-parameter symmetric configurations `(0, g, b, 1 - b, 1 - g, 1)` into `Fin 6 → ℝ` via
`symConfig`, define the six-agent confidence-radius profile `counterexampleRadii` and initial
opinion vector `counterexampleInit`, compute all six closed observation neighborhoods across the
working region `workingIntervalB × workingIntervalG` as well as the initial confidence intervals at
`t = 0`, prove that one synchronous `hkStep` on `symConfig b g` reduces exactly to `reducedStep`,
and lift the reduced ten-step itinerary to establish fundamental period `10` and non-convergence.

## Main declarations

* `Papers.arxiv_2610_20783.symConfig`: reflection-symmetric six-agent opinion profile
  `![0, g, b, 1 - b, 1 - g, 1]`, together with `symConfig_rev`, `symConfig_injective`,
  `symConfig_eq_iff`, and `symConfig_strictMono`.
* `Papers.arxiv_2610_20783.counterexampleRadii`,
  `Papers.arxiv_2610_20783.counterexampleInit`: the six-agent positive confidence radii
  `![1 / 1000, 1 / 4, 59 / 100, 59 / 100, 1 / 4, 1 / 1000]` and initial opinions
  `![0, zStar, 2 / 5, 3 / 5, 1 - zStar, 1]`.
* `Papers.arxiv_2610_20783.hkNbhd_symConfig_zero`,
  `Papers.arxiv_2610_20783.hkNbhd_symConfig_one`,
  `Papers.arxiv_2610_20783.hkNbhd_symConfig_two`,
  `Papers.arxiv_2610_20783.hkNbhd_symConfig_three`,
  `Papers.arxiv_2610_20783.hkNbhd_symConfig_four`,
  `Papers.arxiv_2610_20783.hkNbhd_symConfig_five`,
  `Papers.arxiv_2610_20783.hkStep_symConfig`: exact observation neighborhoods for all six agents
  on `workingIntervalB × workingIntervalG` and exact one-step reduction of `hkStep` to
  `(reducedNextB b g, reducedNextG b g)`.
* `Papers.arxiv_2610_20783.confidenceInterval`: closed confidence interval
  `[x i - ρ i, x i + ρ i]`, together with exact initial intervals and initial neighborhoods at
  `t = 0`.
* `Papers.arxiv_2610_20783.hkOrbit_symConfig_eq_itinerary`,
  `Papers.arxiv_2610_20783.hkOrbit_counterexample_eq_reducedStep_iterate`,
  `Papers.arxiv_2610_20783.hkOrbit_counterexample_eq_itinerary_mod`: exact lifting of the
  ten-step parametric itinerary and all-time modular trajectory to `Fin 6 → ℝ`.
* `Papers.arxiv_2610_20783.isPeriodicPt_counterexample_ten`,
  `Papers.arxiv_2610_20783.minimalPeriod_counterexample_eq_ten`,
  `Papers.arxiv_2610_20783.not_hkConverges_counterexample`,
  `Papers.arxiv_2610_20783.counterexample_fundamental_period_ten`,
  `Papers.arxiv_2610_20783.exists_six_agent_nonconvergent_hk`,
  `Papers.arxiv_2610_20783.not_forall_hkConverges`: period-`10` periodicity, minimality of period
  `10`, and failure of universal convergence for scalar heterogeneous Hegselmann–Krause dynamics.

## Source correspondence

* Initial opinions and confidence radii  — `symConfig`,
  `counterexampleRadii`, `counterexampleRadii_eq_decimals`, `counterexampleInit`,
  `counterexampleInit_one_eq_frac`, `counterexampleInit_four_eq_frac`.
* Working-region neighborhood analysis and reduced update , ,
   in the proof of  — `hkNbhd_symConfig_zero` through
  `hkNbhd_symConfig_five` and `hkStep_symConfig`.
* Initial confidence intervals and neighborhoods  — `confidenceInterval`,
  `confidenceInterval_counterexampleInit_zero` through
  `confidenceInterval_counterexampleInit_five`, and `hkNbhd_counterexampleInit_zero` through
  `hkNbhd_counterexampleInit_five`.
* Parametric ten-step orbit , fundamental period-`10` theorem
  , and two-period trajectory  —
  `hkOrbit_symConfig_eq_itinerary`, `hkOrbit_counterexample_eq_itinerary_mod`,
  `hkOrbit_counterexample_twenty`, `minimalPeriod_counterexample_eq_ten`,
  `counterexample_fundamental_period_ten`, `exists_six_agent_nonconvergent_hk`, and
  `not_forall_hkConverges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20783

/-! ### Finite-index helpers -/

/-- Exhaustive case split principle over `Fin 6`. -/
private lemma forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  rintro ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · omega

private lemma mem_iff_true_of_abs_le {α : Type*} {x : α} {s : Finset α} (hs : x ∈ s)
    {a b r : ℝ} (h1 : -r ≤ a - b) (h2 : a - b ≤ r) :
    x ∈ s ↔ |a - b| ≤ r :=
  iff_of_true hs (abs_le.mpr ⟨h1, h2⟩)

private lemma mem_iff_false_of_sub_gt {α : Type*} {x : α} {s : Finset α} (hs : x ∉ s)
    {a b r : ℝ} (h : r < a - b) :
    x ∈ s ↔ |a - b| ≤ r :=
  iff_of_false hs fun habs ↦ by linarith [(abs_le.mp habs).2]

/-! ### Symmetric six-agent configurations -/

/-- The six-agent opinion configuration `![0, g, b, 1 - b, 1 - g, 1]` symmetric around `1 / 2`
with fixed endpoints at `0` and `1`, green pair `(g, 1 - g)`, and blue pair `(b, 1 - b)`. -/
noncomputable def symConfig (b g : ℝ) : Fin 6 → ℝ :=
  ![0, g, b, 1 - b, 1 - g, 1]

/-- Explicit vector representation of `symConfig b g`. -/
theorem symConfig_def (b g : ℝ) : symConfig b g = ![0, g, b, 1 - b, 1 - g, 1] := by rfl

/-- Coordinate `0` of `symConfig b g` is the left endpoint `0`. -/
@[simp] theorem symConfig_zero (b g : ℝ) : symConfig b g 0 = 0 := by rfl

/-- Coordinate `1` of `symConfig b g` is the left-green opinion `g`. -/
@[simp] theorem symConfig_one (b g : ℝ) : symConfig b g 1 = g := by rfl

/-- Coordinate `2` of `symConfig b g` is the left-blue opinion `b`. -/
@[simp] theorem symConfig_two (b g : ℝ) : symConfig b g 2 = b := by rfl

/-- Coordinate `3` of `symConfig b g` is the right-blue opinion `1 - b`. -/
@[simp] theorem symConfig_three (b g : ℝ) : symConfig b g 3 = 1 - b := by rfl

/-- Coordinate `4` of `symConfig b g` is the right-green opinion `1 - g`. -/
@[simp] theorem symConfig_four (b g : ℝ) : symConfig b g 4 = 1 - g := by rfl

/-- Coordinate `5` of `symConfig b g` is the right endpoint `1`. -/
@[simp] theorem symConfig_five (b g : ℝ) : symConfig b g 5 = 1 := by rfl

/-- Reversing agent indices via `Fin.rev` reflects `symConfig b g` across `1 / 2`. -/
theorem symConfig_rev (b g : ℝ) (i : Fin 6) :
    symConfig b g (Fin.rev i) = 1 - symConfig b g i := by
  revert i
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [symConfig]

/-- The parameterization `(b, g) ↦ symConfig b g` is injective on `ℝ × ℝ`. -/
theorem symConfig_injective : Function.Injective (fun p : ℝ × ℝ ↦ symConfig p.1 p.2) := by
  intro p q hpq
  have hb : p.1 = q.1 := by simpa only [symConfig_two] using congr_fun hpq 2
  have hg : p.2 = q.2 := by simpa only [symConfig_one] using congr_fun hpq 1
  exact Prod.ext hb hg

/-- Two symmetric configurations `symConfig b₁ g₁` and `symConfig b₂ g₂` agree if and only if both
parameters `b` and `g` agree. -/
@[simp]
theorem symConfig_eq_iff {b₁ g₁ b₂ g₂ : ℝ} :
    symConfig b₁ g₁ = symConfig b₂ g₂ ↔ b₁ = b₂ ∧ g₁ = g₂ :=
  ⟨fun h ↦ Prod.mk.inj (symConfig_injective (a₁ := (b₁, g₁)) (a₂ := (b₂, g₂)) h),
    fun ⟨hb, hg⟩ ↦ by rw [hb, hg]⟩

/-- Whenever `(b, g)` lies in `workingIntervalB × workingIntervalG`, the six opinions of
`symConfig b g` are strictly increasing with agent index. -/
theorem symConfig_strictMono {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    StrictMono (symConfig b g) := by
  obtain ⟨hg0, hgb, hbb, hbg, hg1⟩ := working_chain_lt hb hg
  refine Fin.strictMono_iff_lt_succ.mpr ?_
  rintro ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ | i
  · change symConfig b g 0 < symConfig b g 1
    simpa only [symConfig_zero, symConfig_one] using hg0
  · change symConfig b g 1 < symConfig b g 2
    simpa only [symConfig_one, symConfig_two] using hgb
  · change symConfig b g 2 < symConfig b g 3
    simpa only [symConfig_two, symConfig_three] using hbb
  · change symConfig b g 3 < symConfig b g 4
    simpa only [symConfig_three, symConfig_four] using hbg
  · change symConfig b g 4 < symConfig b g 5
    simpa only [symConfig_four, symConfig_five] using hg1
  · omega

/-! ### Six-agent counterexample parameters -/

/-- The six-agent heterogeneous confidence-radius profile
`![1 / 1000, 1 / 4, 59 / 100, 59 / 100, 1 / 4, 1 / 1000]`. -/
noncomputable def counterexampleRadii : Fin 6 → ℝ :=
  ![1 / 1000, 1 / 4, 59 / 100, 59 / 100, 1 / 4, 1 / 1000]

/-- Explicit rational vector representation of `counterexampleRadii`. -/
theorem counterexampleRadii_def :
    counterexampleRadii = ![1 / 1000, 1 / 4, 59 / 100, 59 / 100, 1 / 4, 1 / 1000] := by
  rfl

/-- Confidence radius of agent `0` (`1 / 1000`). -/
@[simp] theorem counterexampleRadii_zero : counterexampleRadii 0 = 1 / 1000 := by rfl

/-- Confidence radius of agent `1` (`1 / 4`). -/
@[simp] theorem counterexampleRadii_one : counterexampleRadii 1 = 1 / 4 := by rfl

/-- Confidence radius of agent `2` (`59 / 100`). -/
@[simp] theorem counterexampleRadii_two : counterexampleRadii 2 = 59 / 100 := by rfl

/-- Confidence radius of agent `3` (`59 / 100`). -/
@[simp] theorem counterexampleRadii_three : counterexampleRadii 3 = 59 / 100 := by rfl

/-- Confidence radius of agent `4` (`1 / 4`). -/
@[simp] theorem counterexampleRadii_four : counterexampleRadii 4 = 1 / 4 := by rfl

/-- Confidence radius of agent `5` (`1 / 1000`). -/
@[simp] theorem counterexampleRadii_five : counterexampleRadii 5 = 1 / 1000 := by rfl

/-- Decimal representation `![0.001, 0.25, 0.59, 0.59, 0.25, 0.001]` of `counterexampleRadii`. -/
theorem counterexampleRadii_eq_decimals :
    counterexampleRadii = ![0.001, 0.25, 0.59, 0.59, 0.25, 0.001] := by
  ext i
  revert i
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [counterexampleRadii]

/-- Every agent in `counterexampleRadii` has strictly positive confidence radius. -/
theorem counterexampleRadii_pos (i : Fin 6) : 0 < counterexampleRadii i := by
  revert i
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [counterexampleRadii]

/-- Every agent in `counterexampleRadii` has nonnegative confidence radius. -/
theorem counterexampleRadii_nonneg (i : Fin 6) : 0 ≤ counterexampleRadii i :=
  (counterexampleRadii_pos i).le

/-- The confidence-radius profile `counterexampleRadii` is invariant under `Fin.rev`. -/
theorem counterexampleRadii_rev (i : Fin 6) :
    counterexampleRadii (Fin.rev i) = counterexampleRadii i := by
  revert i
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl

/-- The initial six-agent opinion vector `![0, zStar, 2 / 5, 3 / 5, 1 - zStar, 1]`. -/
noncomputable def counterexampleInit : Fin 6 → ℝ :=
  ![0, zStar, 2 / 5, 3 / 5, 1 - zStar, 1]

/-- Explicit vector representation of `counterexampleInit`. -/
theorem counterexampleInit_def :
    counterexampleInit = ![0, zStar, 2 / 5, 3 / 5, 1 - zStar, 1] := by
  rfl

/-- Initial opinion of agent `0` (`0`). -/
@[simp] theorem counterexampleInit_zero : counterexampleInit 0 = 0 := by rfl

/-- Initial opinion of agent `1` (`zStar`). -/
@[simp] theorem counterexampleInit_one : counterexampleInit 1 = zStar := by rfl

/-- Initial opinion of agent `2` (`2 / 5`). -/
@[simp] theorem counterexampleInit_two : counterexampleInit 2 = 2 / 5 := by rfl

/-- Initial opinion of agent `3` (`3 / 5`). -/
@[simp] theorem counterexampleInit_three : counterexampleInit 3 = 3 / 5 := by rfl

/-- Initial opinion of agent `4` (`1 - zStar`). -/
@[simp] theorem counterexampleInit_four : counterexampleInit 4 = 1 - zStar := by rfl

/-- Initial opinion of agent `5` (`1`). -/
@[simp] theorem counterexampleInit_five : counterexampleInit 5 = 1 := by rfl

/-- Exact reduced fraction `34576 / 248589` for the initial opinion of agent `1`. -/
theorem counterexampleInit_one_eq_frac : counterexampleInit 1 = 34576 / 248589 := by
  rw [counterexampleInit_one, zStar_def]

/-- Exact reduced fraction `214013 / 248589` for the initial opinion of agent `4`. -/
theorem counterexampleInit_four_eq_frac : counterexampleInit 4 = 214013 / 248589 := by
  rw [counterexampleInit_four, one_sub_zStar]

/-- Representation of `counterexampleInit` as `symConfig (2 / 5) zStar`. -/
theorem counterexampleInit_eq_symConfig : counterexampleInit = symConfig (2 / 5) zStar := by
  ext i
  revert i
  refine forall_fin6 rfl rfl rfl ?_ rfl rfl
  simp only [counterexampleInit_three, symConfig_three]
  norm_num

/-- The initial opinion vector `counterexampleInit` is reflection-symmetric across `1 / 2` under
`Fin.rev`. -/
theorem counterexampleInit_rev (i : Fin 6) :
    counterexampleInit (Fin.rev i) = 1 - counterexampleInit i := by
  rw [counterexampleInit_eq_symConfig]
  exact symConfig_rev (2 / 5) zStar i

/-! ### Working-region observation neighborhoods and one-step reduction -/

private lemma hkNbhd_symConfig_ext {b g xi ri : ℝ} {i : Fin 6} {s : Finset (Fin 6)}
    (hxi : symConfig b g i = xi) (hri : counterexampleRadii i = ri)
    (h0 : (0 : Fin 6) ∈ s ↔ |0 - xi| ≤ ri)
    (h1 : (1 : Fin 6) ∈ s ↔ |g - xi| ≤ ri)
    (h2 : (2 : Fin 6) ∈ s ↔ |b - xi| ≤ ri)
    (h3 : (3 : Fin 6) ∈ s ↔ |(1 - b) - xi| ≤ ri)
    (h4 : (4 : Fin 6) ∈ s ↔ |(1 - g) - xi| ≤ ri)
    (h5 : (5 : Fin 6) ∈ s ↔ |1 - xi| ≤ ri) :
    hkNbhd counterexampleRadii (symConfig b g) i = s := by
  refine hkNbhd_ext (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_)
  · simpa only [symConfig_zero, hxi, hri] using h0
  · simpa only [symConfig_one, hxi, hri] using h1
  · simpa only [symConfig_two, hxi, hri] using h2
  · simpa only [symConfig_three, hxi, hri] using h3
  · simpa only [symConfig_four, hxi, hri] using h4
  · simpa only [symConfig_five, hxi, hri] using h5

private lemma hkNbhd_symConfig_eq_of_rev {b g : ℝ} {i i' : Fin 6} {s s' : Finset (Fin 6)}
    (hi : Fin.rev i = i') (hs : hkNbhd counterexampleRadii (symConfig b g) i = s)
    (hmap : s.map Fin.revPerm.toEmbedding = s') :
    hkNbhd counterexampleRadii (symConfig b g) i' = s' := by
  have hrev : hkNbhd counterexampleRadii (symConfig b g) (Fin.rev i) =
      (hkNbhd counterexampleRadii (symConfig b g) i).map Fin.revPerm.toEmbedding :=
    hkNbhd_perm_const_sub Fin.revPerm 1 counterexampleRadii_rev (symConfig_rev b g) i
  rw [← hi, hrev, hs, hmap]

/-- Throughout `workingIntervalB × workingIntervalG`, the left endpoint agent `0` observes only
itself. -/
theorem hkNbhd_symConfig_zero {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    hkNbhd counterexampleRadii (symConfig b g) 0 = {0} := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, hg₂⟩ := mem_workingIntervalG.mp hg
  refine hkNbhd_symConfig_ext (symConfig_zero b g) counterexampleRadii_zero ?_ ?_ ?_ ?_ ?_ ?_
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)

/-- On `workingIntervalB × workingIntervalG`, when `b - g ≤ 1 / 4` the left-green agent `1`
observes `{0, 1, 2}`. -/
theorem hkNbhd_symConfig_one_of_le {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : b - g ≤ 1 / 4) :
    hkNbhd counterexampleRadii (symConfig b g) 1 = {0, 1, 2} := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, hg₂⟩ := mem_workingIntervalG.mp hg
  refine hkNbhd_symConfig_ext (symConfig_one b g) counterexampleRadii_one ?_ ?_ ?_ ?_ ?_ ?_
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) h
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)

/-- On `workingIntervalB × workingIntervalG`, when `1 / 4 < b - g` the left-green agent `1`
observes `{0, 1}`. -/
theorem hkNbhd_symConfig_one_of_lt {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : 1 / 4 < b - g) :
    hkNbhd counterexampleRadii (symConfig b g) 1 = {0, 1} := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, hg₂⟩ := mem_workingIntervalG.mp hg
  refine hkNbhd_symConfig_ext (symConfig_one b g) counterexampleRadii_one ?_ ?_ ?_ ?_ ?_ ?_
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) h
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)

/-- Conditional closed-form observation neighborhood of the left-green agent `1` across
`workingIntervalB × workingIntervalG`. -/
theorem hkNbhd_symConfig_one {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    hkNbhd counterexampleRadii (symConfig b g) 1 =
      if b - g ≤ 1 / 4 then {0, 1, 2} else {0, 1} := by
  split_ifs with h
  · exact hkNbhd_symConfig_one_of_le hb hg h
  · exact hkNbhd_symConfig_one_of_lt hb hg (lt_of_not_ge h)

/-- On `workingIntervalB × workingIntervalG`, when `41 / 100 ≤ b + g` the left-blue agent `2`
observes the five agents `{0, 1, 2, 3, 4}`. -/
theorem hkNbhd_symConfig_two_of_le {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : 41 / 100 ≤ b + g) :
    hkNbhd counterexampleRadii (symConfig b g) 2 = {0, 1, 2, 3, 4} := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, hg₂⟩ := mem_workingIntervalG.mp hg
  refine hkNbhd_symConfig_ext (symConfig_two b g) counterexampleRadii_two ?_ ?_ ?_ ?_ ?_ ?_
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)

/-- On `workingIntervalB × workingIntervalG`, when `b + g < 41 / 100` the left-blue agent `2`
observes the four agents `{0, 1, 2, 3}`. -/
theorem hkNbhd_symConfig_two_of_lt {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : b + g < 41 / 100) :
    hkNbhd counterexampleRadii (symConfig b g) 2 = {0, 1, 2, 3} := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, hg₂⟩ := mem_workingIntervalG.mp hg
  refine hkNbhd_symConfig_ext (symConfig_two b g) counterexampleRadii_two ?_ ?_ ?_ ?_ ?_ ?_
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_true_of_abs_le (by decide) (by linarith) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)
  · exact mem_iff_false_of_sub_gt (by decide) (by linarith)

/-- Conditional closed-form observation neighborhood of the left-blue agent `2` across
`workingIntervalB × workingIntervalG`. -/
theorem hkNbhd_symConfig_two {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    hkNbhd counterexampleRadii (symConfig b g) 2 =
      if 41 / 100 ≤ b + g then {0, 1, 2, 3, 4} else {0, 1, 2, 3} := by
  split_ifs with h
  · exact hkNbhd_symConfig_two_of_le hb hg h
  · exact hkNbhd_symConfig_two_of_lt hb hg (lt_of_not_ge h)

/-- On `workingIntervalB × workingIntervalG`, when `41 / 100 ≤ b + g` the right-blue agent `3`
observes `{1, 2, 3, 4, 5}`. -/
theorem hkNbhd_symConfig_three_of_le {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : 41 / 100 ≤ b + g) :
    hkNbhd counterexampleRadii (symConfig b g) 3 = {1, 2, 3, 4, 5} :=
  hkNbhd_symConfig_eq_of_rev rfl (hkNbhd_symConfig_two_of_le hb hg h) (by decide)

/-- On `workingIntervalB × workingIntervalG`, when `b + g < 41 / 100` the right-blue agent `3`
observes `{2, 3, 4, 5}`. -/
theorem hkNbhd_symConfig_three_of_lt {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : b + g < 41 / 100) :
    hkNbhd counterexampleRadii (symConfig b g) 3 = {2, 3, 4, 5} :=
  hkNbhd_symConfig_eq_of_rev rfl (hkNbhd_symConfig_two_of_lt hb hg h) (by decide)

/-- Conditional closed-form observation neighborhood of the right-blue agent `3` across
`workingIntervalB × workingIntervalG`. -/
theorem hkNbhd_symConfig_three {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    hkNbhd counterexampleRadii (symConfig b g) 3 =
      if 41 / 100 ≤ b + g then {1, 2, 3, 4, 5} else {2, 3, 4, 5} := by
  split_ifs with h
  · exact hkNbhd_symConfig_three_of_le hb hg h
  · exact hkNbhd_symConfig_three_of_lt hb hg (lt_of_not_ge h)

/-- On `workingIntervalB × workingIntervalG`, when `b - g ≤ 1 / 4` the right-green agent `4`
observes `{3, 4, 5}`. -/
theorem hkNbhd_symConfig_four_of_le {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : b - g ≤ 1 / 4) :
    hkNbhd counterexampleRadii (symConfig b g) 4 = {3, 4, 5} :=
  hkNbhd_symConfig_eq_of_rev rfl (hkNbhd_symConfig_one_of_le hb hg h) (by decide)

/-- On `workingIntervalB × workingIntervalG`, when `1 / 4 < b - g` the right-green agent `4`
observes `{4, 5}`. -/
theorem hkNbhd_symConfig_four_of_lt {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) (h : 1 / 4 < b - g) :
    hkNbhd counterexampleRadii (symConfig b g) 4 = {4, 5} :=
  hkNbhd_symConfig_eq_of_rev rfl (hkNbhd_symConfig_one_of_lt hb hg h) (by decide)

/-- Conditional closed-form observation neighborhood of the right-green agent `4` across
`workingIntervalB × workingIntervalG`. -/
theorem hkNbhd_symConfig_four {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    hkNbhd counterexampleRadii (symConfig b g) 4 =
      if b - g ≤ 1 / 4 then {3, 4, 5} else {4, 5} := by
  split_ifs with h
  · exact hkNbhd_symConfig_four_of_le hb hg h
  · exact hkNbhd_symConfig_four_of_lt hb hg (lt_of_not_ge h)

/-- Throughout `workingIntervalB × workingIntervalG`, the right endpoint agent `5` observes only
itself. -/
theorem hkNbhd_symConfig_five {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    hkNbhd counterexampleRadii (symConfig b g) 5 = {5} :=
  hkNbhd_symConfig_eq_of_rev rfl (hkNbhd_symConfig_zero hb hg) (by decide)

/-- One synchronous Hegselmann–Krause update on `symConfig b g` under `counterexampleRadii` for
`(b, g) ∈ workingIntervalB × workingIntervalG` produces
`symConfig (reducedNextB b g) (reducedNextG b g)`. -/
theorem hkStep_symConfig {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    hkStep counterexampleRadii (symConfig b g) =
      symConfig (reducedNextB b g) (reducedNextG b g) := by
  have h0 : hkStep counterexampleRadii (symConfig b g) 0 = 0 := by
    rw [hkStep_apply_of_hkNbhd_eq_singleton (hkNbhd_symConfig_zero hb hg), symConfig_zero]
  have h1 : hkStep counterexampleRadii (symConfig b g) 1 = reducedNextG b g := by
    rcases le_or_gt (b - g) (1 / 4) with hle | hlt
    · rw [hkStep_apply, hkNbhd_symConfig_one_of_le hb hg hle, reducedNextG_of_le hle]
      have hcard : (({0, 1, 2} : Finset (Fin 6)).card : ℝ) = 3 := by norm_num
      rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, symConfig_zero, symConfig_one, symConfig_two]
      ring
    · rw [hkStep_apply, hkNbhd_symConfig_one_of_lt hb hg hlt, reducedNextG_of_lt hlt]
      have hcard : (({0, 1} : Finset (Fin 6)).card : ℝ) = 2 := by norm_num
      rw [hcard, Finset.sum_insert (by decide), Finset.sum_singleton, symConfig_zero,
        symConfig_one]
      ring
  have h2 : hkStep counterexampleRadii (symConfig b g) 2 = reducedNextB b g := by
    rcases le_or_gt (41 / 100) (b + g) with hle | hlt
    · rw [hkStep_apply, hkNbhd_symConfig_two_of_le hb hg hle, reducedNextB_of_le hle]
      have hcard : (({0, 1, 2, 3, 4} : Finset (Fin 6)).card : ℝ) = 5 := by norm_num
      rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        symConfig_zero, symConfig_one, symConfig_two, symConfig_three, symConfig_four]
      ring
    · rw [hkStep_apply, hkNbhd_symConfig_two_of_lt hb hg hlt, reducedNextB_of_lt hlt]
      have hcard : (({0, 1, 2, 3} : Finset (Fin 6)).card : ℝ) = 4 := by norm_num
      rw [hcard, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, symConfig_zero, symConfig_one,
        symConfig_two, symConfig_three]
      ring
  have hsym :=
    hkStep_rev_eq_one_sub counterexampleRadii_nonneg counterexampleRadii_rev (symConfig_rev b g)
  ext i
  revert i
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h0, symConfig_zero]
  · rw [h1, symConfig_one]
  · rw [h2, symConfig_two]
  · have h3 := hsym 2
    change hkStep counterexampleRadii (symConfig b g) 3 = _ at h3
    rw [h3, h2, symConfig_three]
  · have h4 := hsym 1
    change hkStep counterexampleRadii (symConfig b g) 4 = _ at h4
    rw [h4, h1, symConfig_four]
  · have h5 := hsym 0
    change hkStep counterexampleRadii (symConfig b g) 5 = _ at h5
    rw [h5, h0, sub_zero, symConfig_five]

/-! ### Initial confidence intervals and initial observation neighborhoods -/

/-- Closed confidence interval `[x i - ρ i, x i + ρ i]` around the opinion of agent `i`. -/
noncomputable def confidenceInterval {n : ℕ} (ρ x : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  Set.Icc (x i - ρ i) (x i + ρ i)

/-- Explicit closed-interval representation of `confidenceInterval`. -/
theorem confidenceInterval_def {n : ℕ} (ρ x : Fin n → ℝ) (i : Fin n) :
    confidenceInterval ρ x i = Set.Icc (x i - ρ i) (x i + ρ i) := by
  rfl

/-- A scalar opinion `y` belongs to `confidenceInterval ρ x i` if and only if `|y - x i| ≤ ρ i`. -/
@[simp]
theorem mem_confidenceInterval {n : ℕ} {ρ x : Fin n → ℝ} {i : Fin n} {y : ℝ} :
    y ∈ confidenceInterval ρ x i ↔ |y - x i| ≤ ρ i := by
  rw [confidenceInterval_def, Set.mem_Icc, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Agent `j` lies in `hkNbhd ρ x i` if and only if `x j` belongs to `confidenceInterval ρ x i`. -/
theorem mem_hkNbhd_iff_mem_confidenceInterval {n : ℕ} {ρ x : Fin n → ℝ} {i j : Fin n} :
    j ∈ hkNbhd ρ x i ↔ x j ∈ confidenceInterval ρ x i := by
  rw [mem_hkNbhd, mem_confidenceInterval]

/-- Initial confidence interval `[-1 / 1000, 1 / 1000]` of agent `0`. -/
theorem confidenceInterval_counterexampleInit_zero :
    confidenceInterval counterexampleRadii counterexampleInit 0 =
      Set.Icc (-1 / 1000) (1 / 1000) := by
  rw [confidenceInterval_def, counterexampleInit_zero, counterexampleRadii_zero]
  congr 1 <;> norm_num

/-- Initial confidence interval `[zStar - 1 / 4, zStar + 1 / 4]` of agent `1`. -/
theorem confidenceInterval_counterexampleInit_one :
    confidenceInterval counterexampleRadii counterexampleInit 1 =
      Set.Icc (zStar - 1 / 4) (zStar + 1 / 4) := by
  rfl

/-- Initial confidence interval `[-19 / 100, 99 / 100]` of agent `2`. -/
theorem confidenceInterval_counterexampleInit_two :
    confidenceInterval counterexampleRadii counterexampleInit 2 =
      Set.Icc (-19 / 100) (99 / 100) := by
  rw [confidenceInterval_def, counterexampleInit_two, counterexampleRadii_two]
  congr 1 <;> norm_num

/-- Initial confidence interval `[1 / 100, 119 / 100]` of agent `3`. -/
theorem confidenceInterval_counterexampleInit_three :
    confidenceInterval counterexampleRadii counterexampleInit 3 =
      Set.Icc (1 / 100) (119 / 100) := by
  rw [confidenceInterval_def, counterexampleInit_three, counterexampleRadii_three]
  congr 1 <;> norm_num

/-- Initial confidence interval `[3 / 4 - zStar, 5 / 4 - zStar]` of agent `4`. -/
theorem confidenceInterval_counterexampleInit_four :
    confidenceInterval counterexampleRadii counterexampleInit 4 =
      Set.Icc (3 / 4 - zStar) (5 / 4 - zStar) := by
  rw [confidenceInterval_def, counterexampleInit_four, counterexampleRadii_four]
  congr 1 <;> ring

/-- Initial confidence interval `[999 / 1000, 1001 / 1000]` of agent `5`. -/
theorem confidenceInterval_counterexampleInit_five :
    confidenceInterval counterexampleRadii counterexampleInit 5 =
      Set.Icc (999 / 1000) (1001 / 1000) := by
  rw [confidenceInterval_def, counterexampleInit_five, counterexampleRadii_five]
  congr 1 <;> norm_num

private lemma two_fifths_mem_workingIntervalB : (2 / 5 : ℝ) ∈ workingIntervalB := by
  rw [mem_workingIntervalB]
  norm_num

/-- At `t = 0`, the left endpoint agent `0` observes `{0}`. -/
theorem hkNbhd_counterexampleInit_zero :
    hkNbhd counterexampleRadii counterexampleInit 0 = {0} := by
  rw [counterexampleInit_eq_symConfig]
  exact hkNbhd_symConfig_zero two_fifths_mem_workingIntervalB zStar_mem_workingIntervalG

/-- At `t = 0`, the left-green agent `1` observes `{0, 1}`. -/
theorem hkNbhd_counterexampleInit_one :
    hkNbhd counterexampleRadii counterexampleInit 1 = {0, 1} := by
  rw [counterexampleInit_eq_symConfig]
  refine hkNbhd_symConfig_one_of_lt two_fifths_mem_workingIntervalB zStar_mem_workingIntervalG ?_
  linarith [zStar_bounds.2]

/-- At `t = 0`, the left-blue agent `2` observes `{0, 1, 2, 3, 4}`. -/
theorem hkNbhd_counterexampleInit_two :
    hkNbhd counterexampleRadii counterexampleInit 2 = {0, 1, 2, 3, 4} := by
  rw [counterexampleInit_eq_symConfig]
  refine hkNbhd_symConfig_two_of_le two_fifths_mem_workingIntervalB zStar_mem_workingIntervalG ?_
  linarith [zStar_bounds.1]

/-- At `t = 0`, the right-blue agent `3` observes `{1, 2, 3, 4, 5}`. -/
theorem hkNbhd_counterexampleInit_three :
    hkNbhd counterexampleRadii counterexampleInit 3 = {1, 2, 3, 4, 5} := by
  rw [counterexampleInit_eq_symConfig]
  refine hkNbhd_symConfig_three_of_le two_fifths_mem_workingIntervalB zStar_mem_workingIntervalG ?_
  linarith [zStar_bounds.1]

/-- At `t = 0`, the right-green agent `4` observes `{4, 5}`. -/
theorem hkNbhd_counterexampleInit_four :
    hkNbhd counterexampleRadii counterexampleInit 4 = {4, 5} := by
  rw [counterexampleInit_eq_symConfig]
  refine hkNbhd_symConfig_four_of_lt two_fifths_mem_workingIntervalB zStar_mem_workingIntervalG ?_
  linarith [zStar_bounds.2]

/-- At `t = 0`, the right endpoint agent `5` observes `{5}`. -/
theorem hkNbhd_counterexampleInit_five :
    hkNbhd counterexampleRadii counterexampleInit 5 = {5} := by
  rw [counterexampleInit_eq_symConfig]
  exact hkNbhd_symConfig_five two_fifths_mem_workingIntervalB zStar_mem_workingIntervalG

/-! ### Full six-agent trajectory, fundamental period ten, and non-convergence -/

/-- For every parameter `z ∈ paramIntervalI` and every step `t ≤ 10`, the six-agent trajectory
starting at `symConfig (2 / 5) z` equals `symConfig (itineraryB z t) (itineraryG z t)`. -/
theorem hkOrbit_symConfig_eq_itinerary {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ} (ht : t ≤ 10) :
    hkOrbit counterexampleRadii (symConfig (2 / 5) z) t =
      symConfig (itineraryB z t) (itineraryG z t) := by
  induction t with
  | zero =>
    rw [hkOrbit_zero, itineraryB_zero, itineraryG_zero]
  | succ t ih =>
    have ht' : t < 10 := Nat.lt_of_succ_le ht
    obtain ⟨hb, hg⟩ := itinerary_mem_working hz ht'.le
    have hstep := reducedStep_itinerary hz ht'
    rw [reducedStep_mk] at hstep
    obtain ⟨hB, hG⟩ := Prod.mk.inj hstep
    rw [hkOrbit_succ, ih ht'.le, hkStep_symConfig hb hg, hB, hG]

/-- For all discrete times `t : ℕ`, the six-agent trajectory from `counterexampleInit` under
`counterexampleRadii` is obtained by embedding `reducedStep^[t] (2 / 5, zStar)` via `symConfig`. -/
theorem hkOrbit_counterexample_eq_reducedStep_iterate (t : ℕ) :
    hkOrbit counterexampleRadii counterexampleInit t =
      symConfig (reducedStep^[t] (2 / 5, zStar)).1 (reducedStep^[t] (2 / 5, zStar)).2 := by
  induction t with
  | zero =>
    rw [hkOrbit_zero, Function.iterate_zero_apply, counterexampleInit_eq_symConfig]
  | succ t ih =>
    obtain ⟨hb, hg⟩ := reducedStep_iterate_zStar_mem_working t
    rw [hkOrbit_succ, ih, hkStep_symConfig hb hg, Function.iterate_succ_apply',
      reducedStep_fst, reducedStep_snd]

/-- Closed-form all-time representation of the counterexample trajectory in terms of the ten-step
itinerary evaluated at `zStar` modulo `10`. -/
theorem hkOrbit_counterexample_eq_itinerary_mod (t : ℕ) :
    hkOrbit counterexampleRadii counterexampleInit t =
      symConfig (itineraryB zStar (t % 10)) (itineraryG zStar (t % 10)) := by
  rw [hkOrbit_counterexample_eq_reducedStep_iterate t, reducedStep_iterate_zStar_mod t]

/-- At every time `t : ℕ`, the endpoint agents `0` and `5` remain fixed at `0` and `1`. -/
theorem hkOrbit_counterexample_endpoints (t : ℕ) :
    hkOrbit counterexampleRadii counterexampleInit t 0 = 0 ∧
      hkOrbit counterexampleRadii counterexampleInit t 5 = 1 := by
  rw [hkOrbit_counterexample_eq_itinerary_mod t]
  exact ⟨symConfig_zero _ _, symConfig_five _ _⟩

/-- At every time `t : ℕ`, the six-agent counterexample trajectory preserves reflection symmetry
around `1 / 2` under `Fin.rev`. -/
theorem hkOrbit_counterexample_rev (t : ℕ) (i : Fin 6) :
    hkOrbit counterexampleRadii counterexampleInit t (Fin.rev i) =
      1 - hkOrbit counterexampleRadii counterexampleInit t i :=
  hkOrbit_rev_eq_one_sub counterexampleRadii_nonneg counterexampleRadii_rev
    counterexampleInit_rev t i

/-- At every time `t : ℕ`, the six agent opinions in the counterexample trajectory remain strictly
ordered from `0` to `1`. -/
theorem hkOrbit_counterexample_strictMono (t : ℕ) :
    StrictMono (hkOrbit counterexampleRadii counterexampleInit t) := by
  obtain ⟨hb, hg⟩ := reducedStep_iterate_zStar_mem_working t
  rw [hkOrbit_counterexample_eq_reducedStep_iterate t]
  exact symConfig_strictMono hb hg

/-- The initial profile `counterexampleInit` is periodic of period `t` under
`hkStep counterexampleRadii` if and only if `(2 / 5, zStar)` is periodic of period `t` under
`reducedStep`. -/
theorem isPeriodicPt_counterexample_iff (t : ℕ) :
    Function.IsPeriodicPt (hkStep counterexampleRadii) t counterexampleInit ↔
      Function.IsPeriodicPt reducedStep t (2 / 5, zStar) := by
  change (hkStep counterexampleRadii)^[t] counterexampleInit = counterexampleInit ↔
    reducedStep^[t] (2 / 5, zStar) = (2 / 5, zStar)
  rw [← hkOrbit_def, hkOrbit_counterexample_eq_reducedStep_iterate t,
    counterexampleInit_eq_symConfig, symConfig_eq_iff, Prod.ext_iff]

/-- The six-agent counterexample initial state `counterexampleInit` is a periodic point of period
`10` under `hkStep counterexampleRadii`. -/
theorem isPeriodicPt_counterexample_ten :
    Function.IsPeriodicPt (hkStep counterexampleRadii) 10 counterexampleInit :=
  (isPeriodicPt_counterexample_iff 10).mpr isPeriodicPt_reducedStep_ten_zStar

/-- The minimal (fundamental) period of `counterexampleInit` under `hkStep counterexampleRadii` is
`10`. -/
theorem minimalPeriod_counterexample_eq_ten :
    Function.minimalPeriod (hkStep counterexampleRadii) counterexampleInit = 10 := by
  let p := Function.minimalPeriod (hkStep counterexampleRadii) counterexampleInit
  have hp_pos : 0 < p := isPeriodicPt_counterexample_ten.minimalPeriod_pos (by decide)
  have hp_le : p ≤ 10 := isPeriodicPt_counterexample_ten.minimalPeriod_le (by decide)
  have hp_per : Function.IsPeriodicPt (hkStep counterexampleRadii) p counterexampleInit :=
    Function.isPeriodicPt_minimalPeriod (hkStep counterexampleRadii) counterexampleInit
  have hred_le : 10 ≤ p := by
    rw [← minimalPeriod_reducedStep_zStar]
    exact ((isPeriodicPt_counterexample_iff p).mp hp_per).minimalPeriod_le hp_pos
  omega

private lemma counterexample_orbit_ne_of_lt {s t : ℕ} (hlt : s < t) (ht : t < 10) :
    hkOrbit counterexampleRadii counterexampleInit s ≠
      hkOrbit counterexampleRadii counterexampleInit t := by
  intro heq
  let f := hkStep counterexampleRadii
  have hshift : f^[10 - s] (f^[s] counterexampleInit) = f^[10 - s] (f^[t] counterexampleInit) :=
    congrArg (f^[10 - s]) (by simpa only [hkOrbit_def] using heq)
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hshift
  have hs10 : 10 - s + s = 10 := by omega
  have ht10 : 10 - s + t = t - s + 10 := by omega
  rw [hs10, ht10, Function.iterate_add_apply, isPeriodicPt_counterexample_ten.eq] at hshift
  have hper : Function.IsPeriodicPt f (t - s) counterexampleInit := hshift.symm
  have hmin : Function.minimalPeriod f counterexampleInit ≤ t - s :=
    hper.minimalPeriod_le (Nat.sub_pos_of_lt hlt)
  rw [minimalPeriod_counterexample_eq_ten] at hmin
  omega

/-- The ten states `hkOrbit counterexampleRadii counterexampleInit t` for `0 ≤ t < 10` are pairwise
distinct. -/
theorem injOn_counterexample_orbit_Iio_ten :
    Set.InjOn (hkOrbit counterexampleRadii counterexampleInit) (Set.Iio 10) := by
  intro s hs t ht heq
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact False.elim (counterexample_orbit_ne_of_lt hlt ht heq)
  · rfl
  · exact False.elim (counterexample_orbit_ne_of_lt hgt hs heq.symm)

/-- Period-`10` shift invariance of the six-agent counterexample trajectory for all `t : ℕ`. -/
theorem hkOrbit_counterexample_add_ten (t : ℕ) :
    hkOrbit counterexampleRadii counterexampleInit (t + 10) =
      hkOrbit counterexampleRadii counterexampleInit t := by
  rw [hkOrbit_add, hkOrbit_def counterexampleRadii counterexampleInit 10,
    isPeriodicPt_counterexample_ten.eq]

/-- After two full periods (`t = 20`), the six-agent counterexample trajectory returns to
`counterexampleInit`. -/
theorem hkOrbit_counterexample_twenty :
    hkOrbit counterexampleRadii counterexampleInit 20 = counterexampleInit := by
  calc
    hkOrbit counterexampleRadii counterexampleInit (10 + 10)
        = hkOrbit counterexampleRadii counterexampleInit 10 := hkOrbit_counterexample_add_ten 10
    _ = counterexampleInit := by
      rw [hkOrbit_def]
      exact isPeriodicPt_counterexample_ten.eq

/-- The six-agent counterexample trajectory fails to converge as `t → ∞`. -/
theorem not_hkConverges_counterexample :
    ¬ hkConverges counterexampleRadii counterexampleInit := by
  refine not_hkConverges_of_one_lt_minimalPeriod ?_
  rw [minimalPeriod_counterexample_eq_ten]
  decide

/-- For `counterexampleRadii` and `counterexampleInit`, the resulting six-agent heterogeneous
Hegselmann–Krause dynamics is periodic with fundamental period `10` and therefore does not
converge. -/
theorem counterexample_fundamental_period_ten :
    Function.IsPeriodicPt (hkStep counterexampleRadii) 10 counterexampleInit ∧
      Function.minimalPeriod (hkStep counterexampleRadii) counterexampleInit = 10 ∧
      ¬ hkConverges counterexampleRadii counterexampleInit :=
  ⟨isPeriodicPt_counterexample_ten, minimalPeriod_counterexample_eq_ten,
    not_hkConverges_counterexample⟩

/-- There exists a six-agent scalar heterogeneous Hegselmann–Krause system with strictly positive
confidence radii whose trajectory has minimal period `10` and does not converge. -/
theorem exists_six_agent_nonconvergent_hk :
    ∃ (ρ x₀ : Fin 6 → ℝ),
      (∀ i, 0 < ρ i) ∧ Function.minimalPeriod (hkStep ρ) x₀ = 10 ∧ ¬ hkConverges ρ x₀ :=
  ⟨counterexampleRadii, counterexampleInit, counterexampleRadii_pos,
    minimalPeriod_counterexample_eq_ten, not_hkConverges_counterexample⟩

/-- Scalar heterogeneous Hegselmann–Krause opinion dynamics with strictly positive confidence radii
do not converge for all agent counts, radius profiles, and initial conditions. -/
theorem not_forall_hkConverges :
    ¬ ∀ (n : ℕ) (ρ x₀ : Fin n → ℝ), (∀ i, 0 < ρ i) → hkConverges ρ x₀ :=
  fun h ↦ not_hkConverges_counterexample
    (h 6 counterexampleRadii counterexampleInit counterexampleRadii_pos)

end Papers.arxiv_2610_20783
