module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soheyl Khalilpourazari, Hossein Hashemi
   Doulabi, "Stochastic Appointment Scheduling with Patient-and-Time-Dependent Probability
   Distributions", arXiv:2609.27016, https://arxiv.org/abs/2609.27016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27016.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enhanced Stochastic Appointment Scheduling Model with Unpunctuality, No-Shows, and Reminders

Formalizes the enhanced state-variable appointment scheduling model incorporating
patient-and-time-dependent arrival unpunctuality, no-shows, and reminder notifications from
Sections 3.2–3.3 of Khalilpourazari and Hashemi Doulabi (`arXiv:2609.27016`), together with its
full model validity theorem and reduction hierarchy to Model (M1).

## Main declarations

- **Enhanced dynamics**: `enhStepFinishTime`, `enhFinishTime`, `enhStepRV`,
  `measurable_enhFinishTime`, `indepFun_enhFinishTime_castSucc`,
  `enhFinishTime_eq_finishTime_of_punctual_noNoShow`.
- **Transition probabilities (Equations (8)–(10))**: `sec32TransProb`, `enhTransProb`,
  `enhOverflowProb`, `measureReal_max_gridTime_eq`,
  `measureReal_enhStepFinishTime_eq_enhTransProb`,
  `measureReal_enhStepFinishTime_gt_eq_enhOverflowProb`, `enhTransProb_piInfo_zero`,
  `enhTransProb_piInfo_one`, `sec32TransProb_noShow_zero_punctual`,
  `enhOverflowProb_noShow_zero_punctual`.
- **Enhanced MILP & validity**: `enhWaitCost`, `enhOvertimeCostCoeff`, `enhOvertimeCost`,
  `enhObjective`, `IsFeasibleEnhanced`, `IsHorizonFeasibleEnhanced`, `enhScheduleToZ`,
  `enhExpectedTotalCost`, `isFeasibleEnhanced_noShow_zero_punctual`,
  `enhObjective_noShow_zero_punctual`, `enhExpectedTotalCost_noShow_zero_punctual`,
  `isFeasibleEnhanced_scheduleToWZ`, `enhObjective_enhScheduleToZ_eq`,
  `enhanced_model_validity`, `enhObjective_image_eq_enhExpectedTotalCost_image`.

## Source correspondence

Corresponds to Sections 3.2–3.3 (`POMS_Template_V1.tex`, lines 328–375, Equations (8)–(10)) of
`arXiv:2609.27016`.
-/

public section

namespace Papers.arxiv_2609_27016

open MeasureTheory ProbabilityTheory

/-! ### Stochastic Sample-Path Dynamics with Unpunctuality, No-Shows, and Reminders -/

section EnhancedDynamics

variable {n : ℕ} {Ω : Type*}

/-- One-step finish time under arrival perturbation `arr`, service duration `dur`, no-show
indicator `ns`, and reminder-notification indicator `inf`. -/
def enhStepFinishTime (θ : ℝ) (t : ℕ) (fPrev : ℝ) (ns inf : Bool) (arr dur : ℝ) : ℝ :=
  if ns then (if inf then fPrev else max (gridTime θ t) fPrev)
  else max (gridTime θ t + arr) fPrev + dur

lemma enhStepFinishTime_def (θ : ℝ) (t : ℕ) (fPrev : ℝ) (ns inf : Bool) (arr dur : ℝ) :
    enhStepFinishTime θ t fPrev ns inf arr dur =
      if ns then (if inf then fPrev else max (gridTime θ t) fPrev)
      else max (gridTime θ t + arr) fPrev + dur := by rfl

@[simp] lemma enhStepFinishTime_false (θ : ℝ) (t : ℕ) (fPrev arr dur : ℝ) (inf : Bool) :
    enhStepFinishTime θ t fPrev false inf arr dur = max (gridTime θ t + arr) fPrev + dur := by rfl

@[simp] lemma enhStepFinishTime_true_false (θ : ℝ) (t : ℕ) (fPrev arr dur : ℝ) :
    enhStepFinishTime θ t fPrev true false arr dur = max (gridTime θ t) fPrev := by rfl

@[simp] lemma enhStepFinishTime_true_true (θ : ℝ) (t : ℕ) (fPrev arr dur : ℝ) :
    enhStepFinishTime θ t fPrev true true arr dur = fPrev := by rfl

/-- Per-patient step uncertainty tuple `(noShow, inform, a, d)` for patient `p` at slot `t`. -/
def enhStepRV (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (p : Fin n) (t : ℕ) (ω : Ω) : Bool × Bool × ℝ × ℝ :=
  (noShow p t ω, inform p t ω, a p t ω, d p ω)

lemma enhStepRV_def (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ)
    (d : Fin n → Ω → ℝ) (p : Fin n) (t : ℕ) (ω : Ω) :
    enhStepRV noShow inform a d p t ω = (noShow p t ω, inform p t ω, a p t ω, d p ω) := by rfl

private lemma measurable_enhStepRV [MeasurableSpace Ω] {noShow inform : Fin n → ℕ → Ω → Bool}
    {a : Fin n → ℕ → Ω → ℝ} {d : Fin n → Ω → ℝ} {p : Fin n} {t : ℕ}
    (hns : Measurable (noShow p t)) (hinf : Measurable (inform p t))
    (ha : Measurable (a p t)) (hd : Measurable (d p)) :
    Measurable (enhStepRV noShow inform a d p t) :=
  hns.prodMk (hinf.prodMk (ha.prodMk hd))

private lemma measurable_enhStepFinishTime_uncurry (θ : ℝ) (t : ℕ) :
    Measurable (fun p : ℝ × Bool × Bool × ℝ × ℝ ↦
      enhStepFinishTime θ t p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    (Measurable.ite
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true))
      measurable_fst (measurable_const.max measurable_fst))
    (((measurable_const.add
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).max
      measurable_fst).add
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma measurable_enhStepFinishTime_fixed (θ : ℝ) (t : ℕ) (fPrev : ℝ) :
    Measurable (fun u : Bool × Bool × ℝ × ℝ ↦
      enhStepFinishTime θ t fPrev u.1 u.2.1 u.2.2.1 u.2.2.2) :=
  (measurable_enhStepFinishTime_uncurry θ t).comp (measurable_const.prodMk measurable_id)

private def enhFinishTimeAux (θ : ℝ) (x : Fin n → ℕ) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) : (k : ℕ) → k ≤ n → Ω → ℝ
  | 0, _, _ => 0
  | k + 1, hk, ω =>
      enhStepFinishTime θ (x ⟨k, hk⟩)
        (enhFinishTimeAux θ x noShow inform a d k (Nat.le_of_succ_le hk) ω)
        (noShow ⟨k, hk⟩ (x ⟨k, hk⟩) ω) (inform ⟨k, hk⟩ (x ⟨k, hk⟩) ω)
        (a ⟨k, hk⟩ (x ⟨k, hk⟩) ω) (d ⟨k, hk⟩ ω)

/-- Recursive stochastic finish time `ỹ^{enh}_i` for `i : Fin (n + 1)` under unpunctuality,
no-shows, and reminder notifications. -/
def enhFinishTime (θ : ℝ) (x : Fin n → ℕ) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (i : Fin (n + 1)) (ω : Ω) : ℝ :=
  enhFinishTimeAux θ x noShow inform a d i.1 (Nat.lt_succ_iff.mp i.2) ω

@[simp] lemma enhFinishTime_zero (θ : ℝ) (x : Fin n → ℕ) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (ω : Ω) :
    enhFinishTime θ x noShow inform a d 0 ω = 0 := by rfl

@[simp] lemma enhFinishTime_succ (θ : ℝ) (x : Fin n → ℕ) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (ω : Ω) :
    enhFinishTime θ x noShow inform a d p.succ ω =
      enhStepFinishTime θ (x p) (enhFinishTime θ x noShow inform a d p.castSucc ω)
        (noShow p (x p) ω) (inform p (x p) ω) (a p (x p) ω) (d p ω) := by rfl

/-- Measurability of `enhFinishTime` when all per-step random variables are measurable. -/
theorem measurable_enhFinishTime [MeasurableSpace Ω] (θ : ℝ) (x : Fin n → ℕ)
    {noShow inform : Fin n → ℕ → Ω → Bool} {a : Fin n → ℕ → Ω → ℝ} {d : Fin n → Ω → ℝ}
    (hns : ∀ p, Measurable (noShow p (x p))) (hinf : ∀ p, Measurable (inform p (x p)))
    (ha : ∀ p, Measurable (a p (x p))) (hd : ∀ p, Measurable (d p)) (i : Fin (n + 1)) :
    Measurable (enhFinishTime θ x noShow inform a d i) := by
  induction i using Fin.induction with
  | zero => exact measurable_const
  | succ p ih =>
    exact (measurable_enhStepFinishTime_uncurry θ (x p)).comp
      (ih.prodMk (measurable_enhStepRV (hns p) (hinf p) (ha p) (hd p)))

private def enhFinishTimeOfPrefixAux (θ : ℝ) (x : Fin n → ℕ) :
    (k : ℕ) → k ≤ n → ({q : Fin n // q.1 < k} → Bool × Bool × ℝ × ℝ) → ℝ
  | 0, _, _ => 0
  | k + 1, hk, v =>
      let cur := v ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
      enhStepFinishTime θ (x ⟨k, hk⟩)
        (enhFinishTimeOfPrefixAux θ x k (Nat.le_of_succ_le hk)
          (fun q ↦ v ⟨q.1, Nat.lt_succ_of_lt q.2⟩))
        cur.1 cur.2.1 cur.2.2.1 cur.2.2.2

private lemma measurable_enhFinishTimeOfPrefixAux (θ : ℝ) (x : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), Measurable (enhFinishTimeOfPrefixAux θ x k hk)
  | 0, _ => measurable_const
  | k + 1, hk =>
      (measurable_enhStepFinishTime_uncurry θ (x ⟨k, hk⟩)).comp
        (((measurable_enhFinishTimeOfPrefixAux θ x k (Nat.le_of_succ_le hk)).comp
            (Measurable.of_eval fun _ ↦ measurable_pi_apply _)).prodMk (measurable_pi_apply _))

private lemma enhFinishTimeAux_eq_prefix (θ : ℝ) (x : Fin n → ℕ)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ω : Ω),
      enhFinishTimeAux θ x noShow inform a d k hk ω =
        enhFinishTimeOfPrefixAux θ x k hk (fun q ↦ enhStepRV noShow inform a d q.1 (x q.1) ω)
  | 0, _, _ => rfl
  | k + 1, hk, ω => by
    simp only [enhFinishTimeAux, enhFinishTimeOfPrefixAux, enhStepRV_def,
      enhFinishTimeAux_eq_prefix θ x noShow inform a d k (Nat.le_of_succ_le hk) ω]

/-- Under mutually independent per-patient uncertainty tuples `enhStepRV`, the enhanced finish
time `ỹ^{enh}_p` before patient `p + 1` is independent of patient `p + 1`'s step uncertainty. -/
theorem indepFun_enhFinishTime_castSucc [MeasurableSpace Ω] {μ : Measure Ω} (θ : ℝ)
    (x : Fin n → ℕ) {noShow inform : Fin n → ℕ → Ω → Bool} {a : Fin n → ℕ → Ω → ℝ}
    {d : Fin n → Ω → ℝ} (hns : ∀ p, Measurable (noShow p (x p)))
    (hinf : ∀ p, Measurable (inform p (x p))) (ha : ∀ p, Measurable (a p (x p)))
    (hd : ∀ p, Measurable (d p))
    (h_indep : iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ) (p : Fin n) :
    IndepFun (enhFinishTime θ x noShow inform a d p.castSucc)
      (enhStepRV noShow inform a d p (x p)) μ := by
  let S : Finset (Fin n) := Finset.univ.filter (fun q : Fin n ↦ q.1 < p.1)
  let T : Finset (Fin n) := {p}
  have hST : Disjoint S T := by rw [Finset.disjoint_singleton_right]; simp [S]
  have h_fin := h_indep.indepFun_finset S T hST
    (fun q ↦ measurable_enhStepRV (hns q) (hinf q) (ha q) (hd q))
  let φ : (S → Bool × Bool × ℝ × ℝ) → ℝ := fun v ↦
    enhFinishTimeOfPrefixAux θ x p.1 (Nat.le_of_lt p.2)
      (fun q ↦ v ⟨q.1, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact q.2⟩)
  have hφ : Measurable φ :=
    (measurable_enhFinishTimeOfPrefixAux θ x p.1 (Nat.le_of_lt p.2)).comp
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hcomp := h_fin.comp hφ (measurable_pi_apply (⟨p, Finset.mem_singleton_self p⟩ : T))
  have h1 : φ ∘ (fun ω (i : S) ↦ enhStepRV noShow inform a d i (x i) ω) =
      enhFinishTime θ x noShow inform a d p.castSucc := funext fun ω ↦
    (enhFinishTimeAux_eq_prefix θ x noShow inform a d p.1 (Nat.le_of_lt p.2) ω).symm
  rwa [h1] at hcomp

/-- When all patients show up (`noShow = false`) and arrive punctually (`a = 0`), the enhanced
finish time coincides identically with `finishTime` of Model (M1). -/
theorem enhFinishTime_eq_finishTime_of_punctual_noNoShow (θ : ℝ) (x : Fin n → ℕ)
    (inform : Fin n → ℕ → Ω → Bool) (d : Fin n → Ω → ℝ) (i : Fin (n + 1)) (ω : Ω) :
    enhFinishTime θ x (fun _ _ _ ↦ false) inform (fun _ _ _ ↦ 0) d i ω =
      finishTime θ x d i ω := by
  induction i using Fin.induction with
  | zero => simp
  | succ p ih => simp [enhFinishTime_succ, finishTime_succ, ih]

end EnhancedDynamics

/-! ### Transition Probabilities (Equations (8), (9), and (10)) -/

section TransitionProbabilities

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma measureReal_inter_preimage_eq_mul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {X : Ω → α} {Y : Ω → β} (hXY : IndepFun X Y μ)
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real (X ⁻¹' s ∩ Y ⁻¹' t) = μ.real (X ⁻¹' s) * μ.real (Y ⁻¹' t) := by
  have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp hXY) s t hs ht
  simp only [Measure.real, h, ENNReal.toReal_mul]

private lemma measureReal_eq_false {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → Bool} (hb : Measurable b) :
    μ.real {ω | b ω = false} = 1 - μ.real {ω | b ω = true} := by
  have hcompl : {ω | b ω = false} = (b ⁻¹' {true})ᶜ := by ext ω; cases b ω <;> simp
  rw [hcompl, measureReal_compl (hb (measurableSet_singleton true))]; simp [Measure.real]; rfl

/-- One-step finish-time transition probability with unpunctuality and no-shows in the absence of
reminder disclosures. -/
noncomputable def sec32TransProb (θ : ℝ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t f : ℕ) : ℝ :=
  (1 - π p t) *
      μ.real {ω | max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω = gridTime θ f} +
    π p t * μ.real {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f}

lemma sec32TransProb_def (θ : ℝ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ) (a : Fin n → ℕ → Ω → ℝ)
    (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t f : ℕ) :
    sec32TransProb θ μ π a d p fPrev t f =
      (1 - π p t) *
          μ.real {ω | max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω = gridTime θ f} +
        π p t * μ.real {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f} := by rfl

/-- One-step finish-time transition probability with unpunctuality, no-shows, and reminder
disclosures. -/
noncomputable def enhTransProb (θ : ℝ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ) (πInfo : ℝ)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t f : ℕ) : ℝ :=
  π p t * (πInfo * (if fPrev = f then (1 : ℝ) else 0) +
      (1 - πInfo) * μ.real {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f}) +
    (1 - π p t) *
      μ.real {ω | max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω = gridTime θ f}

lemma enhTransProb_def (θ : ℝ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ) (πInfo : ℝ)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t f : ℕ) :
    enhTransProb θ μ π πInfo a d p fPrev t f =
      π p t * (πInfo * (if fPrev = f then (1 : ℝ) else 0) + (1 - πInfo) *
          μ.real {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f}) +
        (1 - π p t) * μ.real {ω |
          max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω = gridTime θ f} := by rfl

/-- One-step overtime exceedance probability beyond `gridTime θ M` under unpunctuality and
no-shows. -/
noncomputable def enhOverflowProb (θ : ℝ) (M : ℕ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t : ℕ) : ℝ :=
  (1 - π p t) *
    μ.real {ω | gridTime θ M < max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω}

lemma enhOverflowProb_def (θ : ℝ) (M : ℕ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t : ℕ) :
    enhOverflowProb θ M μ π a d p fPrev t = (1 - π p t) * μ.real {ω |
      gridTime θ M < max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω} := by rfl

/-- Deterministic grid equality probability `Pr(max(θ*t, θ*fPrev) = θ*f)` equals the indicator
`1(max t fPrev = f)` for `0 < θ`. -/
theorem measureReal_max_gridTime_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) (t fPrev f : ℕ) :
    μ.real {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f} =
      if max t fPrev = f then 1 else 0 := by
  have hmono : Monotone (gridTime θ) := fun _ _ hab ↦ (gridTime_le_iff hθ).mpr hab
  rw [← hmono.map_max]
  by_cases h : max t fPrev = f
  · simp [h, Measure.real]
  · simp [h, show gridTime θ (max t fPrev) ≠ gridTime θ f from
      fun heq ↦ h (gridTime_injective hθ heq)]

/-- At `πInfo = 0` (no reminder responses), `enhTransProb` reduces identically to
`sec32TransProb`. -/
theorem enhTransProb_piInfo_zero (θ : ℝ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t f : ℕ) :
    enhTransProb θ μ π 0 a d p fPrev t f = sec32TransProb θ μ π a d p fPrev t f := by
  rw [enhTransProb_def, sec32TransProb_def]; ring

/-- At `πInfo = 1` (complete reminder disclosure), `enhTransProb` omits the uninformed no-show
term. -/
theorem enhTransProb_piInfo_one (θ : ℝ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (fPrev t f : ℕ) :
    enhTransProb θ μ π 1 a d p fPrev t f = π p t * (if fPrev = f then (1 : ℝ) else 0) +
      (1 - π p t) *
        μ.real {ω | max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω = gridTime θ f} := by
  rw [enhTransProb_def]; ring

/-- Under zero no-show probability (`NS0`) and punctual arrivals (`SA0`), `sec32TransProb` reduces
identically to the baseline Model (M1) transition probability. -/
theorem sec32TransProb_noShow_zero_punctual (θ : ℝ) (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (p : Fin n) (fPrev t f : ℕ) :
    sec32TransProb θ μ (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) d p fPrev t f =
      μ.real {ω | max (gridTime θ t) (gridTime θ fPrev) + d p ω = gridTime θ f} := by
  simp [sec32TransProb_def]

/-- Under zero no-show probability (`NS0`) and punctual arrivals (`SA0`), `enhOverflowProb` reduces
identically to the baseline Model (M1) overtime exceedance probability. -/
theorem enhOverflowProb_noShow_zero_punctual (θ : ℝ) (M : ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (p : Fin n) (fPrev t : ℕ) :
    enhOverflowProb θ M μ (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) d p fPrev t =
      μ.real {ω | gridTime θ M < max (gridTime θ t) (gridTime θ fPrev) + d p ω} := by
  simp [enhOverflowProb_def]

/-- Exact one-step transition probability identity: the probability that `enhStepFinishTime`
lands on `gridTime θ f` equals `enhTransProb`. -/
theorem measureReal_enhStepFinishTime_eq_enhTransProb {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℝ} (hθ : 0 < θ) {π : Fin n → ℕ → ℝ} {πInfo : ℝ}
    {noShow inform : Fin n → ℕ → Ω → Bool} {a : Fin n → ℕ → Ω → ℝ} {d : Fin n → Ω → ℝ}
    (p : Fin n) (fPrev t f : ℕ) (hns : Measurable (noShow p t)) (hinf : Measurable (inform p t))
    (ha : Measurable (a p t)) (hd : Measurable (d p))
    (hpi : μ.real {ω | noShow p t ω = true} = π p t)
    (hpiInfo : μ.real {ω | inform p t ω = true} = πInfo)
    (h_indep_inf : IndepFun (noShow p t) (inform p t) μ)
    (h_indep_ad : IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ) :
    μ.real {ω | enhStepFinishTime θ t (gridTime θ fPrev) (noShow p t ω) (inform p t ω)
        (a p t ω) (d p ω) = gridTime θ f} =
      enhTransProb θ μ π πInfo a d p fPrev t f := by
  let sTT : Set Ω :=
    {ω | noShow p t ω = true ∧ inform p t ω = true ∧ gridTime θ fPrev = gridTime θ f}
  let sTF : Set Ω :=
    {ω | noShow p t ω = true ∧ inform p t ω = false ∧
      max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f}
  let sF : Set Ω :=
    {ω | noShow p t ω = false ∧
      max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω = gridTime θ f}
  have hunion : {ω | enhStepFinishTime θ t (gridTime θ fPrev) (noShow p t ω) (inform p t ω)
      (a p t ω) (d p ω) = gridTime θ f} = (sTT ∪ sTF) ∪ sF := by
    ext ω; cases h1 : noShow p t ω <;> cases h2 : inform p t ω <;> simp [sTT, sTF, sF, h1, h2]
  have hd1 : Disjoint sTT sTF :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by cases h1.2.1.symm.trans h2.2.1
  have hd2 : Disjoint (sTT ∪ sTF) sF := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with h1 | h1 <;> cases h1.1.symm.trans h2.1
  have hm_tf : MeasurableSet sTF := (hns (measurableSet_singleton true)).inter
    ((hinf (measurableSet_singleton false)).inter (MeasurableSet.const _))
  have hm_ad : MeasurableSet
      {q : ℝ × ℝ | max (gridTime θ t + q.1) (gridTime θ fPrev) + q.2 = gridTime θ f} :=
    (((measurable_const.add measurable_fst).max measurable_const).add measurable_snd)
      (measurableSet_singleton (gridTime θ f))
  have hm_f : MeasurableSet sF :=
    (hns (measurableSet_singleton false)).inter ((ha.prodMk hd) hm_ad)
  have h_sTT : μ.real sTT = π p t * (πInfo * if fPrev = f then (1 : ℝ) else 0) := by
    by_cases heq : fPrev = f
    · have hs : sTT = noShow p t ⁻¹' {true} ∩ inform p t ⁻¹' {true} := by ext ω; simp [sTT, heq]
      rw [hs, measureReal_inter_preimage_eq_mul h_indep_inf (measurableSet_singleton true)
        (measurableSet_singleton true)]
      change μ.real {ω | noShow p t ω = true} * μ.real {ω | inform p t ω = true} = _
      rw [hpi, hpiInfo, ite_eq_left_iff.mpr (fun h ↦ absurd heq h), mul_one]
    · have hne : gridTime θ fPrev ≠ gridTime θ f := fun h ↦ heq (gridTime_injective hθ h)
      have hs : sTT = ∅ := by ext ω; simp [sTT, hne]
      simp [hs, heq]
  have h_sTF : μ.real sTF = π p t * ((1 - πInfo) *
      μ.real {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f}) := by
    by_cases heq : max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f
    · have hs : sTF = noShow p t ⁻¹' {true} ∩ inform p t ⁻¹' {false} := by ext ω; simp [sTF, heq]
      rw [hs, measureReal_inter_preimage_eq_mul h_indep_inf (measurableSet_singleton true)
        (measurableSet_singleton false)]
      change μ.real {ω | noShow p t ω = true} * μ.real {ω | inform p t ω = false} = _
      have huniv : {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f} =
          Set.univ := by ext _; simp [heq]
      rw [hpi, measureReal_eq_false hinf, hpiInfo, huniv]; simp [Measure.real]
    · have hs : sTF = ∅ := by ext ω; simp [sTF, heq]
      have hemp : {(_ : Ω) | max (gridTime θ t) (gridTime θ fPrev) = gridTime θ f} = ∅ := by
        ext _; simp [heq]
      simp [hs, hemp]
  have h_sF : μ.real sF = (1 - π p t) *
      μ.real {ω | max (gridTime θ t + a p t ω) (gridTime θ fPrev) + d p ω = gridTime θ f} := by
    change μ.real (noShow p t ⁻¹' {false} ∩ (fun ω ↦ (a p t ω, d p ω)) ⁻¹'
      {q : ℝ × ℝ | max (gridTime θ t + q.1) (gridTime θ fPrev) + q.2 = gridTime θ f}) = _
    rw [measureReal_inter_preimage_eq_mul h_indep_ad (measurableSet_singleton false) hm_ad]
    change μ.real {ω | noShow p t ω = false} * _ = _
    rw [measureReal_eq_false hns, hpi]; rfl
  rw [hunion, measureReal_union hd2 hm_f, measureReal_union hd1 hm_tf,
    h_sTT, h_sTF, h_sF, enhTransProb_def]; ring

/-- Exact one-step overtime exceedance probability identity: when `fPrev ≤ M` and `t ≤ M`, both
no-show branches remain within `gridTime θ M` deterministically, so the exceedance probability
equals `enhOverflowProb` under reminders for all `πInfo`. -/
theorem measureReal_enhStepFinishTime_gt_eq_enhOverflowProb {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : ℝ} (hθ : 0 ≤ θ) {M : ℕ} {π : Fin n → ℕ → ℝ}
    {noShow inform : Fin n → ℕ → Ω → Bool} {a : Fin n → ℕ → Ω → ℝ} {d : Fin n → Ω → ℝ}
    (p : Fin n) {fPrev t : ℕ} (hfPrev : fPrev ≤ M) (ht : t ≤ M)
    (hns : Measurable (noShow p t)) (hpi : μ.real {ω | noShow p t ω = true} = π p t)
    (h_indep_ad : IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ) :
    μ.real {ω | gridTime θ M < enhStepFinishTime θ t (gridTime θ fPrev)
        (noShow p t ω) (inform p t ω) (a p t ω) (d p ω)} =
      enhOverflowProb θ M μ π a d p fPrev t := by
  have hle_f : gridTime θ fPrev ≤ gridTime θ M := by
    rw [gridTime_def, gridTime_def]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfPrev) hθ
  have hle_t : gridTime θ t ≤ gridTime θ M := by
    rw [gridTime_def, gridTime_def]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hθ
  have hset : {ω | gridTime θ M < enhStepFinishTime θ t (gridTime θ fPrev)
        (noShow p t ω) (inform p t ω) (a p t ω) (d p ω)} =
      noShow p t ⁻¹' {false} ∩ (fun ω ↦ (a p t ω, d p ω)) ⁻¹'
        {q : ℝ × ℝ | gridTime θ M < max (gridTime θ t + q.1) (gridTime θ fPrev) + q.2} := by
    ext ω; cases h1 : noShow p t ω
    · simp [h1]
    · cases h2 : inform p t ω <;>
        simp [h1, h2, not_lt_of_ge hle_f, not_lt_of_ge (max_le hle_t hle_f)]
  have hm_ad : MeasurableSet
      {q : ℝ × ℝ | gridTime θ M < max (gridTime θ t + q.1) (gridTime θ fPrev) + q.2} :=
    (((measurable_const.add measurable_fst).max measurable_const).add measurable_snd)
      measurableSet_Ioi
  rw [hset, measureReal_inter_preimage_eq_mul h_indep_ad (measurableSet_singleton false) hm_ad,
    enhOverflowProb_def]
  change μ.real {ω | noShow p t ω = false} * _ = _
  rw [measureReal_eq_false hns, hpi]; rfl

end TransitionProbabilities

/-! ### Enhanced Cost Coefficients, Objective, Feasibility, and Model (M1) Reduction -/

section EnhancedFormulation

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Waiting cost coefficient adjusted for no-shows:
`c^p_{i f t} = (1 - π_{(i+1) t}) * α^p * [θ*f - θ*t]^+` for `i < n`, vanishing at `none`. -/
def enhWaitCost (αp θ : ℝ) (π : Fin n → ℕ → ℝ) (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) : ℝ :=
  match t with
  | some k => if h : i.1 < n then (1 - π ⟨i.1, h⟩ k) * waitCostCoeff αp θ f k else 0
  | none => 0

lemma enhWaitCost_def (αp θ : ℝ) (π : Fin n → ℕ → ℝ) (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) :
    enhWaitCost αp θ π i f t = match t with
      | some k => if h : i.1 < n then (1 - π ⟨i.1, h⟩ k) * waitCostCoeff αp θ f k else 0
      | none => 0 := by rfl

@[simp] lemma enhWaitCost_castSucc_some (αp θ : ℝ) (π : Fin n → ℕ → ℝ) (p : Fin n) (f k : ℕ) :
    enhWaitCost αp θ π p.castSucc f (some k) = (1 - π p k) * waitCostCoeff αp θ f k := by
  simp [enhWaitCost, p.2]

@[simp] lemma enhWaitCost_none (αp θ : ℝ) (π : Fin n → ℕ → ℝ) (i : Fin (n + 1)) (f : ℕ) :
    enhWaitCost αp θ π i f none = 0 := by rfl

/-- Expected incremental overtime cost coefficient under the enhanced step dynamics. -/
noncomputable def enhOvertimeCostCoeff (αo θ L : ℝ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (p : Fin n) (f t : ℕ) : ℝ :=
  αo * ∫ ω, (max L (enhStepFinishTime θ t (gridTime θ f)
      (noShow p t ω) (inform p t ω) (a p t ω) (d p ω)) - max L (gridTime θ f)) ∂μ

lemma enhOvertimeCostCoeff_def (αo θ L : ℝ) (μ : Measure Ω) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (p : Fin n) (f t : ℕ) :
    enhOvertimeCostCoeff αo θ L μ noShow inform a d p f t =
      αo * ∫ ω, (max L (enhStepFinishTime θ t (gridTime θ f)
        (noShow p t ω) (inform p t ω) (a p t ω) (d p ω)) - max L (gridTime θ f)) ∂μ := by rfl

/-- Indexed expected incremental overtime cost in the enhanced model, vanishing at `none`. -/
noncomputable def enhOvertimeCost (αo θ L : ℝ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) : ℝ :=
  match t with
  | some k =>
      if h : i.1 < n then enhOvertimeCostCoeff αo θ L μ noShow inform a d ⟨i.1, h⟩ f k else 0
  | none => 0

@[simp] lemma enhOvertimeCost_castSucc_some (αo θ L : ℝ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (p : Fin n) (f k : ℕ) :
    enhOvertimeCost αo θ L μ noShow inform a d p.castSucc f (some k) =
      enhOvertimeCostCoeff αo θ L μ noShow inform a d p f k := by simp [enhOvertimeCost, p.2]

@[simp] lemma enhOvertimeCost_none (αo θ L : ℝ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (i : Fin (n + 1)) (f : ℕ) :
    enhOvertimeCost αo θ L μ noShow inform a d i f none = 0 := by rfl

/-- Objective function of the enhanced state-variable model with unpunctuality, no-shows, and
reminders. -/
noncomputable def enhObjective (θ L αp αd αo : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω)
    (π : Fin n → ℕ → ℝ) (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ)
    (d : Fin n → Ω → ℝ) (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ f ∈ finishSlots M tMin i, ∑ t ∈ nextApptSlots M tMin i,
    (enhWaitCost αp θ π i f t + m1IdleCost αd θ i f t +
      enhOvertimeCost αo θ L μ noShow inform a d i f t) * z i f t

lemma enhObjective_def (θ L αp αd αo : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω)
    (π : Fin n → ℕ → ℝ) (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ)
    (d : Fin n → Ω → ℝ) (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) :
    enhObjective θ L αp αd αo M tMin μ π noShow inform a d z =
      ∑ i : Fin (n + 1), ∑ f ∈ finishSlots M tMin i, ∑ t ∈ nextApptSlots M tMin i,
        (enhWaitCost αp θ π i f t + m1IdleCost αd θ i f t +
          enhOvertimeCost αo θ L μ noShow inform a d i f t) * z i f t := by rfl

/-- Feasibility predicate for the enhanced state-variable model, imposing binary slot assignment,
marginal linking, `enhTransProb` state transitions, zero `enhOverflowProb` horizon exceedance,
and unit-interval bounds on state variables. -/
def IsFeasibleEnhanced (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω) (π : Fin n → ℕ → ℝ)
    (πInfo : ℝ) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (w : Fin n → ℕ → ℝ) (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) : Prop :=
  (∀ p : Fin n, ∑ t ∈ apptSlots M tMin p, w p t = 1) ∧
  (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p,
    ∑ f ∈ finishSlots M tMin p.castSucc, z p.castSucc f (some t) = w p t) ∧
  (∀ p : Fin n, ∀ f ∈ finishSlots M tMin p.succ,
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) * enhTransProb θ μ π πInfo a d p fPrev t f =
    ∑ tNext ∈ nextApptSlots M tMin p.succ, z p.succ f tNext) ∧
  (∀ p : Fin n,
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) * enhOverflowProb θ M μ π a d p fPrev t = 0) ∧
  (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p, w p t = 0 ∨ w p t = 1) ∧
  (∀ i : Fin (n + 1), ∀ f ∈ finishSlots M tMin i, ∀ t ∈ nextApptSlots M tMin i,
    0 ≤ z i f t ∧ z i f t ≤ 1)

lemma isFeasibleEnhanced_def (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω)
    (π : Fin n → ℕ → ℝ) (πInfo : ℝ) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (w : Fin n → ℕ → ℝ) (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) :
    IsFeasibleEnhanced θ M tMin μ π πInfo a d w z ↔
      (∀ p : Fin n, ∑ t ∈ apptSlots M tMin p, w p t = 1) ∧
      (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p,
        ∑ f ∈ finishSlots M tMin p.castSucc, z p.castSucc f (some t) = w p t) ∧
      (∀ p : Fin n, ∀ f ∈ finishSlots M tMin p.succ,
        ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
          z p.castSucc fPrev (some t) * enhTransProb θ μ π πInfo a d p fPrev t f =
        ∑ tNext ∈ nextApptSlots M tMin p.succ, z p.succ f tNext) ∧
      (∀ p : Fin n,
        ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
          z p.castSucc fPrev (some t) * enhOverflowProb θ M μ π a d p fPrev t = 0) ∧
      (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p, w p t = 0 ∨ w p t = 1) ∧
      (∀ i : Fin (n + 1), ∀ f ∈ finishSlots M tMin i, ∀ t ∈ nextApptSlots M tMin i,
        0 ≤ z i f t ∧ z i f t ≤ 1) := by rfl

/-- A schedule `x` is horizon-feasible under the enhanced dynamics if every patient's slot lies
in `apptSlots M tMin p` and finishes within `L + O = θ * M` almost surely. -/
def IsHorizonFeasibleEnhanced (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (x : Fin n → ℕ) : Prop :=
  (∀ p : Fin n, x p ∈ apptSlots M tMin p) ∧
  ∀ p : Fin n, μ.real {ω | gridTime θ M < enhFinishTime θ x noShow inform a d p.succ ω} = 0

lemma isHorizonFeasibleEnhanced_def (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (x : Fin n → ℕ) :
    IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x ↔
      (∀ p : Fin n, x p ∈ apptSlots M tMin p) ∧
      ∀ p : Fin n,
        μ.real {ω | gridTime θ M < enhFinishTime θ x noShow inform a d p.succ ω} = 0 := by rfl

/-- State variables `z_{i f t}` induced by schedule `x` under the enhanced dynamics. -/
noncomputable def enhScheduleToZ (θ : ℝ) (x : Fin n → ℕ) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (μ : Measure Ω)
    (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) : ℝ :=
  match t with
  | some k =>
      if h : i.1 < n then
        μ.real {ω | enhFinishTime θ x noShow inform a d i ω = gridTime θ f} *
          scheduleToW x ⟨i.1, h⟩ k
      else 0
  | none =>
      if i.1 = n then μ.real {ω | enhFinishTime θ x noShow inform a d i ω = gridTime θ f} else 0

lemma enhScheduleToZ_castSucc_some (θ : ℝ) (x : Fin n → ℕ) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (μ : Measure Ω) (p : Fin n) (f k : ℕ) :
    enhScheduleToZ θ x noShow inform a d μ p.castSucc f (some k) =
      μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f} *
        scheduleToW x p k := by simp [enhScheduleToZ, p.2]

lemma enhScheduleToZ_last_none (θ : ℝ) (x : Fin n → ℕ) (noShow inform : Fin n → ℕ → Ω → Bool)
    (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ) (μ : Measure Ω) (f : ℕ) :
    enhScheduleToZ θ x noShow inform a d μ (Fin.last n) f none =
      μ.real {ω | enhFinishTime θ x noShow inform a d (Fin.last n) ω = gridTime θ f} := by
  simp [enhScheduleToZ]

/-- True expected total cost of schedule `x` under the enhanced model: show-up-weighted patient
waiting cost, provider idle cost, and clinic overtime cost. -/
noncomputable def enhExpectedTotalCost (θ L αp αd αo : ℝ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (x : Fin n → ℕ) : ℝ :=
  ∫ ω, (∑ p : Fin n,
      ((if noShow p (x p) ω then 0
        else αp * max 0 (enhFinishTime θ x noShow inform a d p.castSucc ω - gridTime θ (x p))) +
       αd * max 0 (gridTime θ (x p) - enhFinishTime θ x noShow inform a d p.castSucc ω)) +
    αo * max 0 (enhFinishTime θ x noShow inform a d (Fin.last n) ω - L)) ∂μ

lemma enhExpectedTotalCost_def (θ L αp αd αo : ℝ) (μ : Measure Ω)
    (noShow inform : Fin n → ℕ → Ω → Bool) (a : Fin n → ℕ → Ω → ℝ) (d : Fin n → Ω → ℝ)
    (x : Fin n → ℕ) :
    enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x =
      ∫ ω, (∑ p : Fin n,
          ((if noShow p (x p) ω then 0
            else αp * max 0
              (enhFinishTime θ x noShow inform a d p.castSucc ω - gridTime θ (x p))) +
           αd * max 0 (gridTime θ (x p) - enhFinishTime θ x noShow inform a d p.castSucc ω)) +
        αo * max 0 (enhFinishTime θ x noShow inform a d (Fin.last n) ω - L)) ∂μ := by rfl

/-- Under `π = 0` and punctual arrivals `a = 0`, enhanced feasibility reduces identically to
Model (M1) feasibility for every `πInfo`. -/
theorem isFeasibleEnhanced_noShow_zero_punctual (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω)
    (πInfo : ℝ) (d : Fin n → Ω → ℝ) (w : Fin n → ℕ → ℝ) (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) :
    IsFeasibleEnhanced θ M tMin μ (fun _ _ ↦ 0) πInfo (fun _ _ _ ↦ 0) d w z ↔
      IsFeasibleM1 θ M tMin μ d w z := by
  simp [isFeasibleEnhanced_def, isFeasibleM1_def, enhTransProb_def, enhOverflowProb_def]

/-- Under `noShow = false`, `π = 0`, and `a = 0`, the enhanced objective coincides identically
with the Model (M1) objective. -/
theorem enhObjective_noShow_zero_punctual (θ L αp αd αo : ℝ) (M : ℕ) (tMin : Fin n → ℕ)
    (μ : Measure Ω) (inform : Fin n → ℕ → Ω → Bool) (d : Fin n → Ω → ℝ)
    (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) :
    enhObjective θ L αp αd αo M tMin μ (fun _ _ ↦ 0) (fun _ _ _ ↦ false) inform
        (fun _ _ _ ↦ 0) d z =
      m1Objective θ L αp αd αo M tMin μ d z := by
  rw [enhObjective_def, m1Objective_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [nextApptSlots_last, Finset.sum_singleton, enhWaitCost_none, m1WaitCost_none,
    m1IdleCost_none, enhOvertimeCost_none, m1OvertimeCost_none, add_zero, zero_mul,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  cases t with
  | none => simp
  | some k =>
    simp only [enhWaitCost_castSucc_some, sub_zero, one_mul, m1WaitCost_castSucc_some,
      enhOvertimeCost_castSucc_some, m1OvertimeCost_castSucc_some, enhOvertimeCostCoeff_def,
      overtimeCostCoeff_def, enhStepFinishTime_false, add_zero,
      max_comm (gridTime θ k) (gridTime θ f)]

/-- Under `noShow = false`, `a = 0`, `0 ≤ L`, and `x 0 = 0`, `enhExpectedTotalCost` coincides
with `expectedTotalCost` of Model (M1). -/
theorem enhExpectedTotalCost_noShow_zero_punctual [NeZero n] {θ L αp αd αo : ℝ} (hL : 0 ≤ L)
    (μ : Measure Ω) (inform : Fin n → ℕ → Ω → Bool) (d : Fin n → Ω → ℝ)
    {x : Fin n → ℕ} (hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0) :
    enhExpectedTotalCost θ L αp αd αo μ (fun _ _ _ ↦ false) inform (fun _ _ _ ↦ 0) d x =
      expectedTotalCost θ L αp αd αo μ d x := by
  rw [enhExpectedTotalCost_def, expectedTotalCost_def]; congr 1; funext ω; congr 1
  · exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [Bool.false_eq_true, ↓reduceIte, enhFinishTime_eq_finishTime_of_punctual_noNoShow,
        max_sub_eq_seqWaitTime θ hx0, max_sub_eq_seqIdleTime θ hx0]
  · congr 1
    rw [enhFinishTime_eq_finishTime_of_punctual_noNoShow,
      ← sum_overtimeIncrement_eq_seqOvertime hL hx0 d ω,
      sum_fin_sub_telescope (fun i : Fin (n + 1) ↦ max L (finishTime θ x d i ω)),
      finishTime_zero, max_eq_left hL, ← max_sub_sub_right, sub_self, max_comm]

end EnhancedFormulation

/-! ### Validity of the Enhanced State-Variable Model (Sections 3.2–3.3) -/

section EnhancedValidity

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {θ L αp αd αo : ℝ} {M : ℕ} {tMin : Fin n → ℕ} {π : Fin n → ℕ → ℝ} {πInfo : ℝ}
  {noShow inform : Fin n → ℕ → Ω → Bool} {a : Fin n → ℕ → Ω → ℝ} {d : Fin n → Ω → ℝ}

private lemma sum_Iic_eq_sum_lt_add (tMin : Fin n → ℕ) (p : Fin n) :
    ∑ q ∈ Finset.Iic p, tMin q =
      (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < p.castSucc.1), tMin q) + tMin p := by
  have hset : Finset.Iic p =
      insert p (Finset.univ.filter (fun q : Fin n ↦ q.1 < p.castSucc.1)) := by
    ext q; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.val_castSucc, Fin.le_iff_val_le_val, Fin.ext_iff]; omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma ae_not_of_measureReal_eq_zero {P : Ω → Prop} (h : μ.real {ω | P ω} = 0) :
    ∀ᵐ ω ∂μ, ¬ P ω := by
  rw [ae_iff]; simpa using (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h

private lemma ae_noShow_imp_tMin_zero (p : Fin n) {t : ℕ} (ht : t ∈ apptSlots M tMin p)
    (hpi : μ.real {ω | noShow p t ω = true} = π p t)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) :
    ∀ᵐ ω ∂μ, noShow p t ω = true → tMin p = 0 := by
  by_cases h0 : π p t = 0
  · filter_upwards [ae_not_of_measureReal_eq_zero (hpi.trans h0)] with ω hω htrue
    exact absurd htrue hω
  · exact Filter.Eventually.of_forall fun _ _ ↦ h_tMin_ns p t ht h0

private lemma enhStepFinishTime_grid_or_gt_pointwise (hθ : 0 < θ) {p : Fin n} {fPrev t : ℕ}
    (hfPrev : fPrev ∈ finishSlots M tMin p.castSucc) (ht : t ∈ apptSlots M tMin p)
    {ns inf : Bool} {arr dur : ℝ} (h_arr : ∃ z : ℤ, arr = θ * (z : ℝ))
    (h_dur : ∃ k : ℕ, tMin p ≤ k ∧ dur = gridTime θ k) (h_ns : ns = true → tMin p = 0) :
    gridTime θ M < enhStepFinishTime θ t (gridTime θ fPrev) ns inf arr dur ∨
      ∃ f ∈ finishSlots M tMin p.succ,
        enhStepFinishTime θ t (gridTime θ fPrev) ns inf arr dur = gridTime θ f := by
  have hS := sum_tMin_le_of_mem_finishSlots hfPrev
  have hfM := le_of_mem_finishSlots hfPrev
  have htM := le_of_mem_apptSlots ht
  cases ns with
  | true =>
    have ht0 : tMin p = 0 := h_ns rfl
    cases inf with
    | true =>
      right; refine ⟨fPrev, (mem_finishSlots_succ M tMin p).mpr ⟨hfM, ?_⟩, by simp⟩
      rw [sum_Iic_eq_sum_lt_add, ht0, add_zero]; exact hS
    | false =>
      right
      have hmono : Monotone (gridTime θ) := fun _ _ hab ↦ (gridTime_le_iff hθ).mpr hab
      refine ⟨max t fPrev, (mem_finishSlots_succ M tMin p).mpr ⟨max_le htM hfM, ?_⟩, by
        simp [hmono.map_max]⟩
      rw [sum_Iic_eq_sum_lt_add, ht0, add_zero]; exact le_trans hS (le_max_right t fPrev)
  | false =>
    rcases h_arr with ⟨z, rfl⟩; rcases h_dur with ⟨kd, hkd, rfl⟩
    rw [show enhStepFinishTime θ t (gridTime θ fPrev) false inf (θ * (z : ℝ)) (gridTime θ kd) =
        max (θ * ((t : ℤ) + z : ℤ)) (gridTime θ fPrev) + gridTime θ kd by
      simp [gridTime_def]; ring_nf]
    have hgrid : ∀ k0 : ℕ, fPrev ≤ k0 → gridTime θ M < gridTime θ k0 + gridTime θ kd ∨
        ∃ f ∈ finishSlots M tMin p.succ, gridTime θ k0 + gridTime θ kd = gridTime θ f := by
      intro k0 hfk0
      rw [show gridTime θ k0 + gridTime θ kd = gridTime θ (k0 + kd) by
        simp [gridTime_def, mul_add]]
      by_cases hM : k0 + kd ≤ M
      · right; refine ⟨k0 + kd, (mem_finishSlots_succ M tMin p).mpr ⟨hM, ?_⟩, rfl⟩
        rw [sum_Iic_eq_sum_lt_add]; exact Nat.add_le_add (le_trans hS hfk0) hkd
      · left; exact (gridTime_lt_iff hθ).mpr (Nat.lt_of_not_ge hM)
    by_cases hm : (t : ℤ) + z ≤ (fPrev : ℤ)
    · have hle : θ * ((t : ℤ) + z : ℤ) ≤ gridTime θ fPrev := by
        rw [gridTime_def]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hθ.le
      rw [max_eq_right hle]; exact hgrid fPrev le_rfl
    · let k0 : ℕ := ((t : ℤ) + z).toNat
      have hk0 : (k0 : ℤ) = (t : ℤ) + z :=
        Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg fPrev) (lt_of_not_ge hm).le)
      have hfk0 : fPrev ≤ k0 := by omega
      have hge : gridTime θ fPrev ≤ θ * (((t : ℤ) + z : ℤ) : ℝ) := by
        rw [← hk0, Int.cast_natCast, ← gridTime_def]; exact (gridTime_le_iff hθ).mpr hfk0
      rw [max_eq_left hge, ← hk0, Int.cast_natCast, ← gridTime_def]; exact hgrid k0 hfk0

private lemma ae_enhFinishTime_succ_grid (hθ : 0 < θ) {x : Fin n → ℕ} {p : Fin n}
    (hxp : x p ∈ apptSlots M tMin p) (hpi : μ.real {ω | noShow p (x p) ω = true} = π p (x p))
    (h_a_grid : ∀ᵐ ω ∂μ, ∃ z : ℤ, a p (x p) ω = θ * (z : ℝ))
    (h_d_grid : ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0)
    (hprev : ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.castSucc,
      enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f)
    (hov0 : μ.real {ω | gridTime θ M < enhFinishTime θ x noShow inform a d p.succ ω} = 0) :
    ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.succ,
      enhFinishTime θ x noShow inform a d p.succ ω = gridTime θ f := by
  filter_upwards [hprev, ae_not_of_measureReal_eq_zero hov0, h_a_grid, h_d_grid,
    ae_noShow_imp_tMin_zero p hxp hpi h_tMin_ns] with ω ⟨fPrev, hfPrev, hfp⟩ hng ha_ω hd_ω hns_ω
  rw [enhFinishTime_succ, hfp] at hng ⊢
  exact (enhStepFinishTime_grid_or_gt_pointwise hθ hfPrev hxp ha_ω hd_ω hns_ω).resolve_left hng

private lemma ae_enhFinishTime_grid_of_horizon (hθ : 0 < θ) {x : Fin n → ℕ}
    (hx : IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x)
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) (i : Fin (n + 1)) :
    ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin i,
      enhFinishTime θ x noShow inform a d i ω = gridTime θ f := by
  induction i using Fin.induction with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ ⟨0, by simp, by simp⟩
  | succ p ih =>
    exact ae_enhFinishTime_succ_grid hθ (hx.1 p) (hpi p (x p)) (h_a_grid p (x p)) (h_d_grid p)
      h_tMin_ns ih (hx.2 p)

private lemma measureReal_enhFinishTime_succ_pred (hθ : 0 < θ) {x : Fin n → ℕ} (p : Fin n)
    (P : ℝ → Prop) (hP : MeasurableSet {r : ℝ | P r})
    (hns : ∀ q, Measurable (noShow q (x q))) (hinf : ∀ q, Measurable (inform q (x q)))
    (ha : ∀ q, Measurable (a q (x q))) (hd : ∀ q, Measurable (d q))
    (h_indep : iIndepFun (fun q ↦ enhStepRV noShow inform a d q (x q)) μ)
    (h_ae : ∀ᵐ ω ∂μ, ∃ k ∈ finishSlots M tMin p.castSucc,
      enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ k) :
    μ.real {ω | P (enhFinishTime θ x noShow inform a d p.succ ω)} =
      ∑ k ∈ finishSlots M tMin p.castSucc,
        μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ k} *
          μ.real {ω | P (enhStepFinishTime θ (x p) (gridTime θ k)
            (noShow p (x p) ω) (inform p (x p) ω) (a p (x p) ω) (d p ω))} :=
  measureReal_law_of_total_prob_indep hθ (measurable_enhFinishTime θ x hns hinf ha hd p.castSucc)
    (measurable_enhStepRV (hns p) (hinf p) (ha p) (hd p))
    (indepFun_enhFinishTime_castSucc θ x hns hinf ha hd h_indep p) h_ae
    (E := fun y u ↦ P (enhStepFinishTime θ (x p) y u.1 u.2.1 u.2.2.1 u.2.2.2))
    (fun k _ ↦ measurable_enhStepFinishTime_fixed θ (x p) (gridTime θ k) hP)

private lemma sum_z_mul_step {x : Fin n → ℕ} {z : Fin (n + 1) → ℕ → Option ℕ → ℝ} (p : Fin n)
    (hxp : x p ∈ apptSlots M tMin p) (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (hK : ∀ fPrev ∈ finishSlots M tMin p.castSucc, K fPrev (x p) = g fPrev)
    (hz_ne : ∀ fPrev ∈ finishSlots M tMin p.castSucc, ∀ t ∈ apptSlots M tMin p,
      t ≠ x p → z p.castSucc fPrev (some t) = 0) :
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
        z p.castSucc fPrev (some t) * K fPrev t =
      ∑ fPrev ∈ finishSlots M tMin p.castSucc, z p.castSucc fPrev (some (x p)) * g fPrev := by
  refine Finset.sum_congr rfl fun fPrev hfPrev ↦ ?_
  rw [Finset.sum_eq_single (x p)]
  · rw [hK fPrev hfPrev]
  · intro t ht hne; rw [hz_ne fPrev hfPrev t ht hne, zero_mul]
  · intro hnot; exact absurd hxp hnot

private lemma existsUnique_slot_of_binary_sum_one {S : Finset ℕ} {f : ℕ → ℝ}
    (hsum : ∑ t ∈ S, f t = 1) (hbin : ∀ t ∈ S, f t = 0 ∨ f t = 1) :
    ∃! t, t ∈ S ∧ f t = 1 := by
  have hnn : ∀ t ∈ S, 0 ≤ f t := fun t ht ↦ by rcases hbin t ht with h | h <;> linarith
  have hex : ∃ t ∈ S, f t = 1 := by
    by_contra hall; push Not at hall
    have hs0 := Finset.sum_eq_zero fun t ht ↦ (hbin t ht).resolve_right (hall t ht)
    linarith
  rcases hex with ⟨t0, ht0, hft0⟩
  refine ⟨t0, ⟨ht0, hft0⟩, ?_⟩
  rintro t1 ⟨ht1, hft1⟩; by_contra hne
  have hsub : ({t1, t0} : Finset ℕ) ⊆ S := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hle : f t1 + f t0 ≤ ∑ t ∈ S, f t := by
    calc f t1 + f t0 = ∑ t ∈ ({t1, t0} : Finset ℕ), f t := (Finset.sum_pair hne).symm
      _ ≤ ∑ t ∈ S, f t := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t ht _ ↦ hnn t ht
  linarith

/-- Forward feasibility: every horizon-feasible schedule `x` induces a feasible solution
`(scheduleToW x, enhScheduleToZ ...)` of the enhanced state-variable model. -/
theorem isFeasibleEnhanced_scheduleToWZ (hθ : 0 < θ)
    {x : Fin n → ℕ} (hx : IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x)
    (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
    (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (hpiInfo : ∀ p t, μ.real {ω | inform p t ω = true} = πInfo)
    (h_indep_inf : ∀ p t, IndepFun (noShow p t) (inform p t) μ)
    (h_indep_ad : ∀ p t, IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ)
    (h_indep_seq : iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) :
    IsFeasibleEnhanced θ M tMin μ π πInfo a d (scheduleToW x)
      (enhScheduleToZ θ x noShow inform a d μ) := by
  have h_ae := ae_enhFinishTime_grid_of_horizon hθ hx hpi h_a_grid h_d_grid h_tMin_ns
  have h_meas_ft := measurable_enhFinishTime θ x (fun p ↦ hns p (x p)) (fun p ↦ hinf p (x p))
    (fun p ↦ ha p (x p)) hd
  have h_c2 : ∀ p : Fin n, ∑ t ∈ apptSlots M tMin p, scheduleToW x p t = 1 := fun p ↦ by
    rw [Finset.sum_eq_single (x p)]
    · exact scheduleToW_self x p
    · intro _ _ hne; exact scheduleToW_of_ne x hne
    · intro hnot; exact absurd (hx.1 p) hnot
  have hz_ne : ∀ p : Fin n, ∀ fPrev ∈ finishSlots M tMin p.castSucc,
      ∀ t ∈ apptSlots M tMin p, t ≠ x p →
        enhScheduleToZ θ x noShow inform a d μ p.castSucc fPrev (some t) = 0 :=
    fun p _ _ _ _ hne ↦ by rw [enhScheduleToZ_castSucc_some, scheduleToW_of_ne x hne, mul_zero]
  refine ⟨h_c2, ?_, ?_, ?_, ?_, ?_⟩
  · intro p t _
    simp_rw [enhScheduleToZ_castSucc_some, ← Finset.sum_mul]
    rw [measureReal_sum_eq_one_of_ae_grid hθ (h_meas_ft p.castSucc) (h_ae p.castSucc), one_mul]
  · intro p f _
    rw [sum_z_mul_step p (hx.1 p) (fun fPrev t ↦ enhTransProb θ μ π πInfo a d p fPrev t f) _
      (fun fPrev _ ↦ (measureReal_enhStepFinishTime_eq_enhTransProb hθ p fPrev (x p) f
        (hns p (x p)) (hinf p (x p)) (ha p (x p)) (hd p) (hpi p (x p)) (hpiInfo p (x p))
        (h_indep_inf p (x p)) (h_indep_ad p (x p))).symm) (hz_ne p)]
    simp_rw [enhScheduleToZ_castSucc_some, scheduleToW_self, mul_one]
    rw [← measureReal_enhFinishTime_succ_pred hθ p (· = gridTime θ f)
      (measurableSet_singleton _) (fun q ↦ hns q (x q)) (fun q ↦ hinf q (x q))
      (fun q ↦ ha q (x q)) hd h_indep_seq (h_ae p.castSucc)]
    by_cases hlt : p.succ.1 < n
    · let q : Fin n := ⟨p.succ.1, hlt⟩
      rw [show p.succ = q.castSucc from rfl, nextApptSlots_castSucc,
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      simp_rw [enhScheduleToZ_castSucc_some, ← Finset.mul_sum, h_c2 q, mul_one]
    · rw [show p.succ = Fin.last n from
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp p.succ.2) (not_lt.mp hlt)),
        nextApptSlots_last, Finset.sum_singleton, enhScheduleToZ_last_none]
  · intro p
    have hov := sum_z_mul_step p (hx.1 p) (enhOverflowProb θ M μ π a d p) _
      (fun fPrev hfPrev ↦ (measureReal_enhStepFinishTime_gt_eq_enhOverflowProb
        (inform := inform) hθ.le p (le_of_mem_finishSlots hfPrev)
        (le_of_mem_apptSlots (hx.1 p)) (hns p (x p)) (hpi p (x p)) (h_indep_ad p (x p))).symm)
      (hz_ne p)
    rw [hov]
    simp_rw [enhScheduleToZ_castSucc_some, scheduleToW_self, mul_one]
    rw [← measureReal_enhFinishTime_succ_pred hθ p (gridTime θ M < ·) measurableSet_Ioi
      (fun q ↦ hns q (x q)) (fun q ↦ hinf q (x q)) (fun q ↦ ha q (x q)) hd h_indep_seq
      (h_ae p.castSucc)]
    exact hx.2 p
  · intro p t _
    by_cases h : t = x p
    · right; rw [h]; exact scheduleToW_self x p
    · left; exact scheduleToW_of_ne x h
  · intro i f _ t _
    cases t with
    | none =>
      by_cases h : i.1 = n
      · rw [show i = Fin.last n from Fin.ext h, enhScheduleToZ_last_none]
        exact ⟨measureReal_nonneg, measureReal_le_one⟩
      · simp [enhScheduleToZ, h]
    | some k =>
      by_cases h : i.1 < n
      · let q : Fin n := ⟨i.1, h⟩
        rw [show i = q.castSucc from rfl, enhScheduleToZ_castSucc_some]
        by_cases hk : k = x q
        · rw [hk, scheduleToW_self, mul_one]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
        · rw [scheduleToW_of_ne x hk, mul_zero]; exact ⟨le_rfl, zero_le_one⟩
      · simp [enhScheduleToZ, h]

/-- Cost identity for the enhanced model: on the state variables induced by a horizon-feasible
schedule `x`, the enhanced objective equals `enhExpectedTotalCost`. -/
theorem enhObjective_enhScheduleToZ_eq (hθ : 0 < θ) (hL : 0 ≤ L)
    {x : Fin n → ℕ} (hx : IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x)
    (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
    (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (h_indep_seq : iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) :
    enhObjective θ L αp αd αo M tMin μ π noShow inform a d
        (enhScheduleToZ θ x noShow inform a d μ) =
      enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x := by
  have h_ae := ae_enhFinishTime_grid_of_horizon hθ hx hpi h_a_grid h_d_grid h_tMin_ns
  have h_meas_ft := measurable_enhFinishTime θ x (fun p ↦ hns p (x p)) (fun p ↦ hinf p (x p))
    (fun p ↦ ha p (x p)) hd
  have hstep_wait : ∀ p : Fin n,
      (∑ f ∈ finishSlots M tMin p.castSucc,
          μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f} *
            ((1 - π p (x p)) * waitCostCoeff αp θ f (x p))) =
        ∫ ω, (if noShow p (x p) ω then 0
          else αp * max 0 (enhFinishTime θ x noShow inform a d p.castSucc ω -
            gridTime θ (x p))) ∂μ ∧
      Integrable (fun ω ↦ if noShow p (x p) ω then 0
        else αp * max 0 (enhFinishTime θ x noShow inform a d p.castSucc ω -
          gridTime θ (x p))) μ := by
    intro p
    let g : ℝ → Bool × Bool × ℝ × ℝ → ℝ := fun fVal u ↦
      if u.1 then 0 else αp * max 0 (fVal - gridTime θ (x p))
    have hg_ind : ∀ k : ℕ, (fun ω ↦ g (gridTime θ k) (enhStepRV noShow inform a d p (x p) ω)) =
        (noShow p (x p) ⁻¹' {false}).indicator (fun _ ↦ waitCostCoeff αp θ k (x p)) :=
      fun k ↦ funext fun ω ↦ by
        cases h : noShow p (x p) ω <;> simp [g, enhStepRV_def, waitCostCoeff_def, h]
    have hg_int : ∀ k ∈ finishSlots M tMin p.castSucc,
        μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ k} ≠ 0 →
        Integrable (fun ω ↦ g (gridTime θ k) (enhStepRV noShow inform a d p (x p) ω)) μ :=
      fun k _ _ ↦ by
        rw [hg_ind k]
        exact (integrable_const _).indicator (hns p (x p) (measurableSet_singleton _))
    refine ⟨?_, integrable_indep_of_ae_grid hθ (h_meas_ft p.castSucc) (h_ae p.castSucc) hg_int⟩
    have hint := integral_indep_of_ae_grid hθ (h_meas_ft p.castSucc)
      (measurable_enhStepRV (hns p (x p)) (hinf p (x p)) (ha p (x p)) (hd p))
      (indepFun_enhFinishTime_castSucc θ x (fun q ↦ hns q (x q)) (fun q ↦ hinf q (x q))
        (fun q ↦ ha q (x q)) hd h_indep_seq p) (h_ae p.castSucc)
      (fun _ _ ↦ Measurable.ite (measurable_fst (measurableSet_singleton true))
        measurable_const measurable_const) hg_int
    change _ = ∫ ω, g (enhFinishTime θ x noShow inform a d p.castSucc ω)
      (enhStepRV noShow inform a d p (x p) ω) ∂μ
    rw [hint]; refine Finset.sum_congr rfl fun k _ ↦ congrArg (_ * ·) ?_
    rw [congrArg (fun f ↦ ∫ ω, f ω ∂μ) (hg_ind k),
      integral_indicator_const _ (hns p (x p) (measurableSet_singleton false)), smul_eq_mul]
    change _ = μ.real {ω | noShow p (x p) ω = false} * _
    rw [measureReal_eq_false (hns p (x p)), hpi p (x p)]
  have hstep_idle_eq : ∀ p : Fin n,
      (∑ f ∈ finishSlots M tMin p.castSucc,
          μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f} *
            idleCostCoeff αd θ f (x p)) =
        ∫ ω, αd * max 0 (gridTime θ (x p) -
          enhFinishTime θ x noShow inform a d p.castSucc ω) ∂μ := fun p ↦ by
    simp_rw [idleCostCoeff_def]
    exact (integral_eq_sum_of_ae_grid hθ (h_meas_ft p.castSucc) (h_ae p.castSucc)
      (fun y ↦ αd * max 0 (gridTime θ (x p) - y))).symm
  have hstep_idle_int : ∀ p : Fin n,
      Integrable (fun ω ↦ αd * max 0 (gridTime θ (x p) -
        enhFinishTime θ x noShow inform a d p.castSucc ω)) μ := fun p ↦
    integrable_comp_of_ae_grid hθ (h_meas_ft p.castSucc) (h_ae p.castSucc)
      (fun y ↦ αd * max 0 (gridTime θ (x p) - y))
  have hstep_ot_fiber_int : ∀ p : Fin n, ∀ k ∈ finishSlots M tMin p.castSucc,
      μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ k} ≠ 0 →
      Integrable (fun ω ↦ αo * (max L (enhStepFinishTime θ (x p) (gridTime θ k)
        (noShow p (x p) ω) (inform p (x p) ω) (a p (x p) ω) (d p ω)) -
        max L (gridTime θ k))) μ := by
    intro p k hk hpos
    have hsum0 := (measureReal_enhFinishTime_succ_pred hθ p (gridTime θ M < ·) measurableSet_Ioi
      (fun q ↦ hns q (x q)) (fun q ↦ hinf q (x q)) (fun q ↦ ha q (x q)) hd h_indep_seq
      (h_ae p.castSucc)).symm.trans (hx.2 p)
    have hov0 := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg).mp hsum0 k hk)).resolve_left hpos
    have hstep_ae : ∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin p.succ,
        enhStepFinishTime θ (x p) (gridTime θ k)
          (noShow p (x p) ω) (inform p (x p) ω) (a p (x p) ω) (d p ω) = gridTime θ f := by
      filter_upwards [ae_not_of_measureReal_eq_zero hov0, h_a_grid p (x p), h_d_grid p,
        ae_noShow_imp_tMin_zero p (hx.1 p) (hpi p (x p)) h_tMin_ns] with ω hng ha_ω hd_ω hns_ω
      exact (enhStepFinishTime_grid_or_gt_pointwise hθ hk (hx.1 p) ha_ω hd_ω hns_ω).resolve_left
        hng
    exact integrable_comp_of_ae_grid hθ
      ((measurable_enhStepFinishTime_fixed θ (x p) (gridTime θ k)).comp
        (measurable_enhStepRV (hns p (x p)) (hinf p (x p)) (ha p (x p)) (hd p)))
      hstep_ae (fun y ↦ αo * (max L y - max L (gridTime θ k)))
  have hstep_ot_eq : ∀ p : Fin n,
      (∑ f ∈ finishSlots M tMin p.castSucc,
          μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f} *
            enhOvertimeCostCoeff αo θ L μ noShow inform a d p f (x p)) =
        ∫ ω, αo * (max L (enhFinishTime θ x noShow inform a d p.succ ω) -
          max L (enhFinishTime θ x noShow inform a d p.castSucc ω)) ∂μ := by
    intro p
    let g : ℝ → Bool × Bool × ℝ × ℝ → ℝ := fun fVal u ↦
      αo * (max L (enhStepFinishTime θ (x p) fVal u.1 u.2.1 u.2.2.1 u.2.2.2) - max L fVal)
    have hint := integral_indep_of_ae_grid hθ (h_meas_ft p.castSucc)
      (measurable_enhStepRV (hns p (x p)) (hinf p (x p)) (ha p (x p)) (hd p))
      (indepFun_enhFinishTime_castSucc θ x (fun q ↦ hns q (x q)) (fun q ↦ hinf q (x q))
        (fun q ↦ ha q (x q)) hd h_indep_seq p) (h_ae p.castSucc) (g := g)
      (fun k _ ↦ measurable_const.mul
        ((measurable_const.max (measurable_enhStepFinishTime_fixed θ (x p) (gridTime θ k))).sub
          measurable_const)) (hstep_ot_fiber_int p)
    change _ = ∫ ω, g (enhFinishTime θ x noShow inform a d p.castSucc ω)
      (enhStepRV noShow inform a d p (x p) ω) ∂μ
    rw [hint]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [enhOvertimeCostCoeff_def, integral_const_mul]; rfl
  have hstep_ot_int : ∀ p : Fin n,
      Integrable (fun ω ↦ αo * (max L (enhFinishTime θ x noShow inform a d p.succ ω) -
        max L (enhFinishTime θ x noShow inform a d p.castSucc ω))) μ := fun p ↦
    integrable_indep_of_ae_grid hθ (h_meas_ft p.castSucc) (h_ae p.castSucc)
      (Y := enhStepRV noShow inform a d p (x p))
      (g := fun fVal u ↦
        αo * (max L (enhStepFinishTime θ (x p) fVal u.1 u.2.1 u.2.2.1 u.2.2.2) - max L fVal))
      (hstep_ot_fiber_int p)
  have hstep_wi_int : ∀ p : Fin n,
      Integrable (fun ω ↦ (if noShow p (x p) ω then 0
          else αp * max 0 (enhFinishTime θ x noShow inform a d p.castSucc ω - gridTime θ (x p))) +
        αd * max 0 (gridTime θ (x p) - enhFinishTime θ x noShow inform a d p.castSucc ω)) μ :=
    fun p ↦ (hstep_wait p).2.add (hstep_idle_int p)
  rw [enhObjective_def, Fin.sum_univ_castSucc]
  have hlast : ∑ f ∈ finishSlots M tMin (Fin.last n), ∑ t ∈ nextApptSlots M tMin (Fin.last n),
      (enhWaitCost αp θ π (Fin.last n) f t + m1IdleCost αd θ (Fin.last n) f t +
        enhOvertimeCost αo θ L μ noShow inform a d (Fin.last n) f t) *
      enhScheduleToZ θ x noShow inform a d μ (Fin.last n) f t = 0 := by simp
  rw [hlast, add_zero]
  have hterm_eq : ∀ p : Fin n,
      ∑ f ∈ finishSlots M tMin p.castSucc, ∑ t ∈ nextApptSlots M tMin p.castSucc,
        (enhWaitCost αp θ π p.castSucc f t + m1IdleCost αd θ p.castSucc f t +
          enhOvertimeCost αo θ L μ noShow inform a d p.castSucc f t) *
        enhScheduleToZ θ x noShow inform a d μ p.castSucc f t =
      (∫ ω, ((if noShow p (x p) ω then 0
          else αp * max 0 (enhFinishTime θ x noShow inform a d p.castSucc ω - gridTime θ (x p))) +
        αd * max 0 (gridTime θ (x p) - enhFinishTime θ x noShow inform a d p.castSucc ω)) ∂μ) +
      (∫ ω, αo * (max L (enhFinishTime θ x noShow inform a d p.succ ω) -
        max L (enhFinishTime θ x noShow inform a d p.castSucc ω)) ∂μ) := fun p ↦ by
    have hinner : ∀ f ∈ finishSlots M tMin p.castSucc,
        ∑ t ∈ nextApptSlots M tMin p.castSucc,
          (enhWaitCost αp θ π p.castSucc f t + m1IdleCost αd θ p.castSucc f t +
            enhOvertimeCost αo θ L μ noShow inform a d p.castSucc f t) *
          enhScheduleToZ θ x noShow inform a d μ p.castSucc f t =
        μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f} *
            ((1 - π p (x p)) * waitCostCoeff αp θ f (x p)) +
          μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f} *
            idleCostCoeff αd θ f (x p) +
          μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ f} *
            enhOvertimeCostCoeff αo θ L μ noShow inform a d p f (x p) := fun f _ ↦ by
      rw [nextApptSlots_castSucc, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
        Finset.sum_eq_single (x p)]
      · simp only [enhWaitCost_castSucc_some, m1IdleCost_castSucc_some,
          enhOvertimeCost_castSucc_some, enhScheduleToZ_castSucc_some, scheduleToW_self, mul_one]
        ring
      · intro _ _ hne
        rw [enhScheduleToZ_castSucc_some, scheduleToW_of_ne x hne, mul_zero, mul_zero]
      · intro hnot; exact absurd (hx.1 p) hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
      (hstep_wait p).1, hstep_idle_eq p, ← integral_add (hstep_wait p).2 (hstep_idle_int p),
      hstep_ot_eq p]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm_eq p, Finset.sum_add_distrib,
    ← integral_finset_sum_fun Finset.univ (fun p _ ↦ hstep_wi_int p),
    ← integral_finset_sum_fun Finset.univ (fun p _ ↦ hstep_ot_int p),
    ← integral_add (integrable_finset_sum_fun Finset.univ fun p _ ↦ hstep_wi_int p)
      (integrable_finset_sum_fun Finset.univ fun p _ ↦ hstep_ot_int p),
    enhExpectedTotalCost_def]
  congr 1; funext ω; congr 1
  rw [← Finset.mul_sum,
    sum_fin_sub_telescope (fun i : Fin (n + 1) ↦ max L (enhFinishTime θ x noShow inform a d i ω)),
    enhFinishTime_zero, max_eq_left hL, ← max_sub_sub_right, sub_self, max_comm]

/-- Full validity theorem for the enhanced state-variable model: every feasible solution `(w, z)`
corresponds to a unique horizon-feasible schedule `x` with `w = scheduleToW x`,
`z = enhScheduleToZ ...`, and objective value equal to `enhExpectedTotalCost`. -/
theorem enhanced_model_validity [NeZero n] (hθ : 0 < θ) (hL : 0 ≤ L)
    {w : Fin n → ℕ → ℝ} {z : Fin (n + 1) → ℕ → Option ℕ → ℝ}
    (hfeas : IsFeasibleEnhanced θ M tMin μ π πInfo a d w z)
    (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
    (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (hpiInfo : ∀ p t, μ.real {ω | inform p t ω = true} = πInfo)
    (h_indep_inf : ∀ p t, IndepFun (noShow p t) (inform p t) μ)
    (h_indep_ad : ∀ p t, IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ)
    (h_indep_seq : ∀ x : Fin n → ℕ, (∀ p, x p ∈ apptSlots M tMin p) →
      iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) :
    ∃! x : Fin n → ℕ,
      IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x ∧
      (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p, w p t = scheduleToW x p t) ∧
      (∀ i : Fin (n + 1), ∀ f ∈ finishSlots M tMin i, ∀ t ∈ nextApptSlots M tMin i,
        z i f t = enhScheduleToZ θ x noShow inform a d μ i f t) ∧
      enhObjective θ L αp αd αo M tMin μ π noShow inform a d z =
        enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x := by
  rcases (isFeasibleEnhanced_def ..).mp hfeas with ⟨hc2, hc3, hc4, hc5, hc6, hc7⟩
  have hex : ∀ p : Fin n, ∃! t, t ∈ apptSlots M tMin p ∧ w p t = 1 :=
    fun p ↦ existsUnique_slot_of_binary_sum_one (hc2 p) (hc6 p)
  let x : Fin n → ℕ := fun p ↦ Classical.choose (hex p)
  have hx_mem : ∀ p : Fin n, x p ∈ apptSlots M tMin p :=
    fun p ↦ (Classical.choose_spec (hex p)).1.1
  have hw_eq : ∀ p : Fin n, ∀ t ∈ apptSlots M tMin p, w p t = scheduleToW x p t := by
    intro p t ht
    by_cases htx : t = x p
    · rw [htx, (Classical.choose_spec (hex p)).1.2, scheduleToW_self]
    · rw [scheduleToW_of_ne x htx]
      exact (hc6 p t ht).resolve_right fun h1 ↦ htx ((Classical.choose_spec (hex p)).2 t ⟨ht, h1⟩)
  have hz_zero_ne : ∀ p : Fin n, ∀ f ∈ finishSlots M tMin p.castSucc,
      ∀ k ∈ apptSlots M tMin p, k ≠ x p → z p.castSucc f (some k) = 0 := by
    intro p f hf k hk hne
    have hsum0 : ∑ f' ∈ finishSlots M tMin p.castSucc, z p.castSucc f' (some k) = 0 := by
      rw [hc3 p k hk, hw_eq p k hk, scheduleToW_of_ne x hne]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun f' hf' ↦
      (hc7 p.castSucc f' hf' (some k)
        (by rw [nextApptSlots_castSucc]; exact Finset.mem_image_of_mem some hk)).1).mp hsum0 f hf
  have h_indep_x := h_indep_seq x hx_mem
  have hind : ∀ i : Fin (n + 1),
      (∀ᵐ ω ∂μ, ∃ f ∈ finishSlots M tMin i,
        enhFinishTime θ x noShow inform a d i ω = gridTime θ f) ∧
      (∀ f ∈ finishSlots M tMin i, ∀ t ∈ nextApptSlots M tMin i,
        z i f t = enhScheduleToZ θ x noShow inform a d μ i f t) ∧
      (∀ p : Fin n, p.succ = i →
        μ.real {ω | gridTime θ M < enhFinishTime θ x noShow inform a d i ω} = 0) := by
    intro i; induction i using Fin.induction with
    | zero =>
      refine ⟨Filter.Eventually.of_forall fun _ ↦ ⟨0, by simp, by simp⟩, ?_,
        fun p hp ↦ absurd hp (Fin.succ_ne_zero p)⟩
      intro f hf t ht
      have hf0 : f = 0 := by simpa using hf
      subst hf0
      have h0cast : (0 : Fin (n + 1)) = (0 : Fin n).castSucc := rfl
      rw [h0cast, nextApptSlots_castSucc, Finset.mem_image] at ht
      rcases ht with ⟨k, hk, rfl⟩
      have hsum := hc3 0 k hk
      rw [← h0cast, finishSlots_zero, Finset.sum_singleton] at hsum
      have hprob1 : μ.real {ω | enhFinishTime θ x noShow inform a d 0 ω = gridTime θ 0} = 1 := by
        rw [show {ω : Ω | enhFinishTime θ x noShow inform a d 0 ω = gridTime θ 0} = Set.univ by
          ext _; simp]; simp [Measure.real]
      rw [h0cast, enhScheduleToZ_castSucc_some, ← h0cast, hsum, hw_eq 0 k hk, hprob1, one_mul]
    | succ p ih =>
      rcases ih with ⟨ih_ae, ih_z, _⟩
      have hz_self_p : ∀ fPrev ∈ finishSlots M tMin p.castSucc,
          z p.castSucc fPrev (some (x p)) =
            μ.real {ω | enhFinishTime θ x noShow inform a d p.castSucc ω = gridTime θ fPrev} :=
        fun fPrev hfPrev ↦ by
          rw [ih_z fPrev hfPrev (some (x p))
            (by rw [nextApptSlots_castSucc]; exact Finset.mem_image_of_mem some (hx_mem p)),
            enhScheduleToZ_castSucc_some, scheduleToW_self, mul_one]
      have hov_p : μ.real {ω | gridTime θ M <
          enhFinishTime θ x noShow inform a d p.succ ω} = 0 := by
        rw [measureReal_enhFinishTime_succ_pred hθ p (gridTime θ M < ·) measurableSet_Ioi
          (fun q ↦ hns q (x q)) (fun q ↦ hinf q (x q)) (fun q ↦ ha q (x q)) hd h_indep_x ih_ae,
          ← hc5 p, sum_z_mul_step p (hx_mem p) (enhOverflowProb θ M μ π a d p) _
            (fun fPrev hfPrev ↦ (measureReal_enhStepFinishTime_gt_eq_enhOverflowProb hθ.le p
              (le_of_mem_finishSlots hfPrev) (le_of_mem_apptSlots (hx_mem p))
              (hns p (x p)) (hpi p (x p)) (h_indep_ad p (x p))).symm) (hz_zero_ne p)]
        exact Finset.sum_congr rfl fun fPrev hfPrev ↦ by rw [hz_self_p fPrev hfPrev]
      refine ⟨ae_enhFinishTime_succ_grid hθ (hx_mem p) (hpi p (x p)) (h_a_grid p (x p))
        (h_d_grid p) h_tMin_ns ih_ae hov_p, ?_, fun _ _ ↦ hov_p⟩
      intro f hf t ht
      have hsum_z : ∑ tNext ∈ nextApptSlots M tMin p.succ, z p.succ f tNext =
          μ.real {ω | enhFinishTime θ x noShow inform a d p.succ ω = gridTime θ f} := by
        rw [← hc4 p f hf, measureReal_enhFinishTime_succ_pred hθ p (· = gridTime θ f)
          (measurableSet_singleton _) (fun q ↦ hns q (x q)) (fun q ↦ hinf q (x q))
          (fun q ↦ ha q (x q)) hd h_indep_x ih_ae,
          sum_z_mul_step p (hx_mem p) (fun fPrev t ↦ enhTransProb θ μ π πInfo a d p fPrev t f) _
            (fun fPrev _ ↦ (measureReal_enhStepFinishTime_eq_enhTransProb hθ p fPrev (x p) f
              (hns p (x p)) (hinf p (x p)) (ha p (x p)) (hd p) (hpi p (x p)) (hpiInfo p (x p))
              (h_indep_inf p (x p)) (h_indep_ad p (x p))).symm) (hz_zero_ne p)]
        exact Finset.sum_congr rfl fun fPrev hfPrev ↦ by rw [hz_self_p fPrev hfPrev]
      by_cases hlt : p.succ.1 < n
      · let q : Fin n := ⟨p.succ.1, hlt⟩
        rw [show p.succ = q.castSucc from rfl] at hf ht hsum_z ⊢
        rw [nextApptSlots_castSucc, Finset.mem_image] at ht; rcases ht with ⟨k, hk, rfl⟩
        by_cases hkx : k = x q
        · subst hkx
          rw [enhScheduleToZ_castSucc_some, scheduleToW_self, mul_one, ← hsum_z,
            nextApptSlots_castSucc, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
            Finset.sum_eq_single (x q)]
          · intro j hj hne; exact hz_zero_ne q f hf j hj hne
          · intro hnot; exact absurd (hx_mem q) hnot
        · rw [hz_zero_ne q f hf k hk hkx, enhScheduleToZ_castSucc_some,
            scheduleToW_of_ne x hkx, mul_zero]
      · rw [show p.succ = Fin.last n from
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp p.succ.2) (not_lt.mp hlt))] at ht hsum_z ⊢
        rw [nextApptSlots_last, Finset.mem_singleton] at ht; subst ht
        rw [nextApptSlots_last, Finset.sum_singleton] at hsum_z
        rw [hsum_z, enhScheduleToZ_last_none]
  have hx_horiz : IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x :=
    ⟨hx_mem, fun p ↦ (hind p.succ).2.2 p rfl⟩
  have hobj_eq : enhObjective θ L αp αd αo M tMin μ π noShow inform a d z =
      enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x := by
    rw [show enhObjective θ L αp αd αo M tMin μ π noShow inform a d z =
        enhObjective θ L αp αd αo M tMin μ π noShow inform a d
          (enhScheduleToZ θ x noShow inform a d μ) by
      rw [enhObjective_def, enhObjective_def]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun f hf ↦
        Finset.sum_congr rfl fun t ht ↦ by rw [(hind i).2.1 f hf t ht]]
    exact enhObjective_enhScheduleToZ_eq hθ hL hx_horiz hns hinf ha hd hpi h_indep_x
      h_a_grid h_d_grid h_tMin_ns
  refine ⟨x, ⟨hx_horiz, hw_eq, fun i ↦ (hind i).2.1, hobj_eq⟩, ?_⟩
  rintro x' ⟨hx', hw', _, _⟩; funext p
  have h1 : scheduleToW x p (x' p) = 1 := by
    rw [← hw_eq p (x' p) (hx'.1 p), hw' p (x' p) (hx'.1 p), scheduleToW_self]
  by_contra hne; rw [scheduleToW_of_ne x hne] at h1; norm_num at h1

/-- Under the enhanced model hypotheses, the set of feasible `enhObjective` values equals the
set of `enhExpectedTotalCost` values across horizon-feasible schedules. -/
theorem enhObjective_image_eq_enhExpectedTotalCost_image [NeZero n]
    (hθ : 0 < θ) (hL : 0 ≤ L)
    (hns : ∀ p t, Measurable (noShow p t)) (hinf : ∀ p t, Measurable (inform p t))
    (ha : ∀ p t, Measurable (a p t)) (hd : ∀ p, Measurable (d p))
    (hpi : ∀ p t, μ.real {ω | noShow p t ω = true} = π p t)
    (hpiInfo : ∀ p t, μ.real {ω | inform p t ω = true} = πInfo)
    (h_indep_inf : ∀ p t, IndepFun (noShow p t) (inform p t) μ)
    (h_indep_ad : ∀ p t, IndepFun (noShow p t) (fun ω ↦ (a p t ω, d p ω)) μ)
    (h_indep_seq : ∀ x : Fin n → ℕ, (∀ p, x p ∈ apptSlots M tMin p) →
      iIndepFun (fun p ↦ enhStepRV noShow inform a d p (x p)) μ)
    (h_a_grid : ∀ p t, ∀ᵐ ω ∂μ, ∃ z : ℤ, a p t ω = θ * (z : ℝ))
    (h_d_grid : ∀ p, ∀ᵐ ω ∂μ, ∃ k : ℕ, tMin p ≤ k ∧ d p ω = gridTime θ k)
    (h_tMin_ns : ∀ p t, t ∈ apptSlots M tMin p → π p t ≠ 0 → tMin p = 0) :
    (fun q : (Fin n → ℕ → ℝ) × (Fin (n + 1) → ℕ → Option ℕ → ℝ) ↦
        enhObjective θ L αp αd αo M tMin μ π noShow inform a d q.2) ''
        {q | IsFeasibleEnhanced θ M tMin μ π πInfo a d q.1 q.2} =
      (fun x : Fin n → ℕ ↦ enhExpectedTotalCost θ L αp αd αo μ noShow inform a d x) ''
        {x | IsHorizonFeasibleEnhanced θ M tMin μ noShow inform a d x} := by
  ext v
  constructor
  · rintro ⟨⟨w, z⟩, hfeas, rfl⟩
    obtain ⟨x, ⟨hx, _, _, hobj⟩, _⟩ := enhanced_model_validity hθ hL hfeas hns hinf ha hd hpi
      hpiInfo h_indep_inf h_indep_ad h_indep_seq h_a_grid h_d_grid h_tMin_ns
    exact ⟨x, hx, hobj.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hind := h_indep_seq x hx.1
    exact ⟨(scheduleToW x, enhScheduleToZ θ x noShow inform a d μ),
      isFeasibleEnhanced_scheduleToWZ hθ hx hns hinf ha hd hpi hpiInfo h_indep_inf h_indep_ad hind
        h_a_grid h_d_grid h_tMin_ns,
      enhObjective_enhScheduleToZ_eq hθ hL hx hns hinf ha hd hpi hind h_a_grid h_d_grid
        h_tMin_ns⟩

end EnhancedValidity

end Papers.arxiv_2609_27016
