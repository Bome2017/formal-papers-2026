module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.ReverseHeatProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Prod.Lex.Basic

/-!
# Barrier Stopping Time and Sharp Stopped Score-Energy Estimate

First barrier hitting time `revStoppingTime` ($\tau := \inf\{t \in [\theta, T_{\mathrm{o}}] :
F_t(V_t) \ge \ell + 1\} \wedge T_{\mathrm{o}}$) and sharp Kullback–Leibler stopped score-energy
estimates (`arXiv:2608.15515`, Sections 3.1 and 4.3), formalized in Lean with standard Lean axioms:

1. **Stopping time measurability and filtration adaptedness**: `revStoppingTime`,
   `revStoppingTime_bounds`, `revStoppingTime_lt_iff`, `revStoppingTime_past_iff`,
   `measurable_revStoppingTime`, `min_revStoppingTime_eq`, and
   `measurable_min_revStoppingTime_revFiltration`.
2. **Barrier attainment and jump overshoot bound**: `revStoppingTime_attained`,
   `revLogDensity_revStoppingTime_le`, and `revLogDensity_revStoppingTime_sub_le`
   ($F_\tau(V_\tau) - F_\theta(V_\theta) \le R_\theta + 1 + \log \kappa_a$).
3. **Sharp stopped score-energy bounds (`lem:score-summary`)**: `stopped_score_energy_le`
   (with sharp factor $(\kappa_a - 1) / \log \kappa_a$) and `condExp_stopped_score_energy_le`.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 3.1 and 4.3, Lemma `lem:score-summary`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section StoppingTimeAndScoreEnergy

/-- First hitting time $\tau := \inf\{t \in [\theta, T_{\mathrm{o}}] : F_t(V_t) \ge \ell + 1\}
\wedge T_{\mathrm{o}}$ of the log-density threshold $\ell + 1$ along the unperturbed reverse
process $V_t$. -/
def revStoppingTime {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ : ℝ) (ω : CubePoissonSpace n) : ℝ :=
  sInf ({t ∈ Set.Icc θ To | ℓ + 1 ≤ revLogDensity T t f (reverseProcess T M f t ω)} ∪ {To})

/-- Definitional unfolding of `revStoppingTime`. -/
lemma revStoppingTime_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (θ To ℓ : ℝ) (ω : CubePoissonSpace n) :
    revStoppingTime T M f θ To ℓ ω =
      sInf ({t ∈ Set.Icc θ To | ℓ + 1 ≤ revLogDensity T t f (reverseProcess T M f t ω)} ∪ {To}) :=
  rfl

lemma revStoppingTime_bounds {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) (ω : CubePoissonSpace n) :
    θ ≤ revStoppingTime T M f θ To ℓ ω ∧ revStoppingTime T M f θ To ℓ ω ≤ To := by
  refine ⟨le_csInf ⟨To, Or.inr rfl⟩ fun t ht ↦ ?_, csInf_le ⟨θ, fun t ht ↦ ?_⟩ (Or.inr rfl)⟩ <;>
    · rcases ht with ⟨htIcc, _⟩ | rfl <;> [exact htIcc.1; exact hθTo]

lemma revStoppingTime_lt_iff {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ s To : ℝ} (hθTo : θ ≤ To) (hsTo : s ≤ To) (ℓ : ℝ) (ω : CubePoissonSpace n) :
    revStoppingTime T M f θ To ℓ ω < s ↔
      ∃ r ∈ Set.Ico θ s, ℓ + 1 ≤ revLogDensity T r f (reverseProcess T M f r ω) := by
  have hbdd : BddBelow ({t ∈ Set.Icc θ To |
      ℓ + 1 ≤ revLogDensity T t f (reverseProcess T M f t ω)} ∪ {To}) :=
    ⟨θ, fun t ht ↦ by rcases ht with ⟨htIcc, _⟩ | rfl <;> [exact htIcc.1; exact hθTo]⟩
  refine ⟨fun hlt ↦ ?_, fun ⟨r, ⟨hθr, hrs⟩, hrF⟩ ↦
    lt_of_le_of_lt (csInf_le hbdd (Or.inl ⟨⟨hθr, hrs.le.trans hsTo⟩, hrF⟩)) hrs⟩
  obtain ⟨r, hrS, hrs⟩ := exists_lt_of_csInf_lt ⟨To, Or.inr rfl⟩ hlt
  rcases hrS with ⟨hrIcc, hrF⟩ | rfl
  · exact ⟨r, ⟨hrIcc.1, hrs⟩, hrF⟩
  · exact absurd hrs hsTo.not_gt

lemma revStoppingTime_past_iff {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ s To : ℝ} (hθTo : θ ≤ To) (hs : s ∈ Set.Ioc θ To) (z : ℝ) (i : Fin n) (ℓ : ℝ)
    (ω : CubePoissonSpace n) :
    s ≤ revStoppingTime T M f θ To ℓ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) ↔
      s ≤ revStoppingTime T M f θ To ℓ ω := by
  rw [← not_lt, ← not_lt]; refine not_congr ?_
  rw [revStoppingTime_lt_iff T M f hθTo hs.2, revStoppingTime_lt_iff T M f hθTo hs.2]
  exact exists_congr fun r ↦ and_congr_right fun hr ↦ by
    rw [reverseProcess_eq_of_insertPt_gt T M f hr.2]

/-- Truncation identity $\tau(\theta, T_{\mathrm{o}}) \wedge t = \tau(\theta, t)$ for
$\theta \le t \le T_{\mathrm{o}}$. -/
lemma min_revStoppingTime_eq {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (ℓ : ℝ) (ω : CubePoissonSpace n) :
    min (revStoppingTime T M f θ To ℓ ω) t = revStoppingTime T M f θ t ℓ ω := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨t, Or.inr rfl⟩ fun s hs ↦ ?_
    rcases hs with ⟨⟨hθs, hst⟩, hsF⟩ | rfl
    · refine (min_le_left _ _).trans (csInf_le ⟨θ, fun r hr ↦ ?_⟩
        (Or.inl ⟨⟨hθs, hst.trans htTo⟩, hsF⟩))
      rcases hr with ⟨hrIcc, _⟩ | rfl <;> [exact hrIcc.1; exact hθt.trans htTo]
    · exact min_le_right _ _
  · refine le_min ?_ (revStoppingTime_bounds T M f hθt ℓ ω).2
    refine le_csInf ⟨To, Or.inr rfl⟩ fun s hs ↦ ?_
    rcases hs with ⟨⟨hθs, _⟩, hsF⟩ | rfl
    · by_cases hst : s ≤ t
      · exact csInf_le ⟨θ, fun r hr ↦ by
          rcases hr with ⟨hrIcc, _⟩ | rfl <;> [exact hrIcc.1; exact hθt]⟩
          (Or.inl ⟨⟨hθs, hst⟩, hsF⟩)
      · exact (revStoppingTime_bounds T M f hθt ℓ ω).2.trans (le_of_not_ge hst)
    · exact (revStoppingTime_bounds T M f hθt ℓ ω).2.trans htTo

private def detHitTime {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) (To ℓ : ℝ)
    (x : Fin n → Bool) (u : ℝ) : ℝ :=
  sInf ({r ∈ Set.Icc (min u To) To | ℓ + 1 ≤ revLogDensity T r f x} ∪ {To})

private lemma measurable_detHitTime {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) (To ℓ : ℝ)
    (x : Fin n → Bool) : Measurable (detHitTime T f To ℓ x) := by
  refine Monotone.measurable fun u₁ u₂ hu ↦ csInf_le_csInf ⟨min u₁ To, fun r hr ↦ ?_⟩
    ⟨To, Or.inr rfl⟩ (Set.union_subset_union_left _ fun r ⟨hrIcc, hrF⟩ ↦
      ⟨⟨(min_le_min_right To hu).trans hrIcc.1, hrIcc.2⟩, hrF⟩)
  rcases hr with ⟨hrIcc, _⟩ | rfl <;> [exact hrIcc.1; exact min_le_right u₁ r]

private def stepStopIn {n : ℕ} (T To ℓ : ℝ) (f : (Fin n → Bool) → ℝ)
    (st : Bool × ℝ × ℝ × (Fin n → Bool)) (p : TaggedJumpPt n) :
    Bool × ℝ × ℝ × (Fin n → Bool) :=
  let s := (ofLex p).1
  let x' := revStep T f default (ofLex (ofLex p).2).1 s (ofLex (ofLex p).2).2 st.2.2.2
  if s = st.2.2.1 then (st.1, st.2.1, st.2.2.1, x')
  else
    let h := detHitTime T f To ℓ st.2.2.2 st.2.2.1
    if ¬ st.1 ∧ h < s then (true, h, s, x') else (st.1, st.2.1, s, x')

private lemma foldl_stepStopIn_eq {n : ℕ} (T θ To ℓ : ℝ) (f : (Fin n → Bool) → ℝ)
    (L : List (TaggedJumpPt n)) (hpair : L.Pairwise (· ≤ ·))
    (hL_in : ∀ p ∈ L, θ < (ofLex p).1 ∧ (ofLex p).1 ≤ To)
    (frozen : Bool) (tau u : ℝ) (huTo : u ≤ To) (x : Fin n → Bool)
    (hLu : ∀ p ∈ L, u ≤ (ofLex p).1) :
    (let st := L.foldl (stepStopIn T To ℓ f) (frozen, tau, u, x)
     if st.1 then st.2.1 else detHitTime T f To ℓ st.2.2.2 st.2.2.1) =
      if frozen then tau else
        sInf ({r ∈ Set.Icc u To | ℓ + 1 ≤ revLogDensity T r f
          (((L.filter fun p ↦ (ofLex p).1 ≤ r).foldl
            (applyTaggedStep (revStep T f) default) x))} ∪ {To}) := by
  induction L generalizing frozen tau u x with
  | nil => simp [detHitTime, min_eq_left huTo]
  | cons p L ih =>
    have htail : ∀ q ∈ L, p ≤ q := (List.pairwise_cons.mp hpair).1
    obtain ⟨s, i, z, rfl⟩ : ∃ s i z, p = mkTaggedPt s i z :=
      ⟨_, _, _, (mkTaggedPt_ofLex p).symm⟩
    have htail_s : ∀ q ∈ L, s ≤ (ofLex q).1 := fun q hq ↦ by
      have h1 := htail q hq
      rw [← mkTaggedPt_ofLex q, mkTaggedPt_def, mkTaggedPt_def, Prod.Lex.toLex_le_toLex] at h1
      rcases h1 with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]
    obtain ⟨_, hsTo⟩ := hL_in _ List.mem_cons_self
    have hL'_in : ∀ q ∈ L, θ < (ofLex q).1 ∧ (ofLex q).1 ≤ To :=
      fun q hq ↦ hL_in q (List.mem_cons_of_mem _ hq)
    let x' := revStep T f default i s z x
    simp only [List.foldl_cons, stepStopIn, fst_ofLex_mkTaggedPt, coord_ofLex_mkTaggedPt,
      height_ofLex_mkTaggedPt]
    by_cases hsu : s = u
    · subst hsu
      simp only [↓reduceIte]
      rw [ih hpair.tail hL'_in frozen tau s huTo (revStep T f default i s z x)
        (fun q hq ↦ htail_s q hq)]
      by_cases hf : frozen
      · simp only [hf, ite_true]
      · simp only [hf]; congr 2; ext r; simp only [Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_singleton_iff, Set.mem_Icc]
        exact or_congr_left (and_congr_right fun hr ↦ by
          simp [fst_ofLex_mkTaggedPt, hr.1]; rfl)
    · simp only [hsu, ↓reduceIte]
      have hus_lt : u < s := lt_of_le_of_ne (hLu _ List.mem_cons_self) (Ne.symm hsu)
      let h := detHitTime T f To ℓ x u
      let S_full := {r ∈ Set.Icc u To | ℓ + 1 ≤ revLogDensity T r f
        ((((mkTaggedPt s i z :: L).filter fun p ↦ (ofLex p).1 ≤ r).foldl
          (applyTaggedStep (revStep T f) default) x))} ∪ {To}
      have hS_bdd : BddBelow S_full := ⟨u, fun r hr ↦ by
        rcases hr with ⟨hrIcc, _⟩ | rfl <;> [exact hrIcc.1; exact huTo]⟩
      have h_before : ∀ r ∈ Set.Ico u s, (((mkTaggedPt s i z :: L).filter fun p ↦
          (ofLex p).1 ≤ r).foldl (applyTaggedStep (revStep T f) default) x) = x :=
        fun r ⟨_, hrs⟩ ↦ by
          rw [List.filter_eq_nil_iff.mpr (fun q hq hqr ↦ by
            simp only [decide_eq_true_eq] at hqr
            rcases List.mem_cons.mp hq with rfl | hqL
            · rw [fst_ofLex_mkTaggedPt] at hqr; exact hrs.not_ge hqr
            · exact hrs.not_ge ((htail_s q hqL).trans hqr)), List.foldl_nil]
      have h_after : ∀ r ∈ Set.Icc s To, (((mkTaggedPt s i z :: L).filter fun p ↦
          (ofLex p).1 ≤ r).foldl (applyTaggedStep (revStep T f) default) x) =
          ((L.filter fun p ↦ (ofLex p).1 ≤ r).foldl
            (applyTaggedStep (revStep T f) default) x') :=
        fun r ⟨hsr, _⟩ ↦ by simp [hsr]; rfl
      have h_det : h = sInf ({r ∈ Set.Icc u To | ℓ + 1 ≤ revLogDensity T r f x} ∪ {To}) := by
        simp [h, detHitTime, min_eq_left huTo]
      by_cases hhit : ¬ frozen ∧ h < s
      · simp only [h, eq_true hhit, ite_true]
        rw [ih hpair.tail hL'_in true h s hsTo (revStep T f default i s z x)
          (fun q hq ↦ htail_s q hq)]
        simp only [hhit.1, ↓reduceIte, Bool.false_eq_true]
        have h_lt_full : sInf S_full < s := by
          obtain ⟨r₀, hr₀S, hr₀s⟩ := exists_lt_of_csInf_lt ⟨To, Or.inr rfl⟩ (h_det ▸ hhit.2)
          rcases hr₀S with ⟨hr₀Icc, hr₀F⟩ | rfl
          · exact lt_of_le_of_lt (csInf_le hS_bdd (Or.inl ⟨hr₀Icc, by
              rw [h_before r₀ ⟨hr₀Icc.1, hr₀s⟩]; exact hr₀F⟩)) hr₀s
          · exact absurd hr₀s hsTo.not_gt
        refine le_antisymm (le_csInf ⟨To, Or.inr rfl⟩ fun r hr ↦ ?_)
          (h_det ▸ le_csInf ⟨To, Or.inr rfl⟩ fun r hr ↦ ?_)
        · rcases hr with ⟨hrIcc, hrF⟩ | rfl
          · by_cases hrs : r < s
            · rw [h_before r ⟨hrIcc.1, hrs⟩] at hrF
              exact h_det ▸ csInf_le ⟨u, fun t ht ↦ by
                rcases ht with ⟨htIcc, _⟩ | rfl <;> [exact htIcc.1; exact huTo]⟩
                (Or.inl ⟨hrIcc, hrF⟩)
            · exact hhit.2.le.trans (le_of_not_gt hrs)
          · exact hhit.2.le.trans hsTo
        · rcases hr with ⟨hrIcc, hrF⟩ | rfl
          · by_cases hrs : r < s
            · exact csInf_le hS_bdd (Or.inl ⟨hrIcc, by rw [h_before r ⟨hrIcc.1, hrs⟩]; exact hrF⟩)
            · exact h_lt_full.le.trans (le_of_not_gt hrs)
          · exact h_lt_full.le.trans hsTo
      · simp only [h, hhit, ↓reduceIte]
        rw [ih hpair.tail hL'_in frozen tau s hsTo (revStep T f default i s z x)
          (fun q hq ↦ htail_s q hq)]
        by_cases hf : frozen
        · simp only [hf, ite_true]
        · simp only [hf]
          have hsh : s ≤ h := le_of_not_gt fun hlt ↦ hhit ⟨hf, hlt⟩
          have hset_eq : ({r ∈ Set.Icc s To | ℓ + 1 ≤ revLogDensity T r f
              (((L.filter fun p ↦ (ofLex p).1 ≤ r).foldl
                (applyTaggedStep (revStep T f) default) (revStep T f default i s z x)))} ∪
              {To}) = S_full := by
            ext r; simp only [S_full, Set.mem_union, Set.mem_ofPred_eq,
              Set.mem_singleton_iff, Set.mem_Icc]
            refine or_congr_left ⟨fun ⟨⟨hsr, hrTo⟩, hrF⟩ ↦
              ⟨⟨hus_lt.le.trans hsr, hrTo⟩, by rw [h_after r ⟨hsr, hrTo⟩]; exact hrF⟩,
              fun ⟨⟨hur, hrTo⟩, hrF⟩ ↦ ?_⟩
            by_cases hrs : r < s
            · rw [h_before r ⟨hur, hrs⟩] at hrF
              exact absurd (hsh.trans (h_det ▸ csInf_le ⟨u, fun t ht ↦ by
                rcases ht with ⟨htIcc, _⟩ | rfl <;> [exact htIcc.1; exact huTo]⟩
                (Or.inl ⟨⟨hur, hrTo⟩, hrF⟩))) hrs.not_ge
            · exact ⟨⟨le_of_not_gt hrs, hrTo⟩, by rwa [← h_after r ⟨le_of_not_gt hrs, hrTo⟩]⟩
          rw [hset_eq]

lemma measurable_revStoppingTime {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ To : ℝ} (hθTo : θ ≤ To) (ℓ : ℝ) : Measurable (revStoppingTime T M f θ To ℓ) := by
  let finish : Bool × ℝ × ℝ × (Fin n → Bool) → ℝ :=
    fun st ↦ if st.1 then st.2.1 else detHitTime T f To ℓ st.2.2.2 st.2.2.1
  have hdet_eval : ∀ (g : (Bool × ℝ × ℝ × (Fin n → Bool)) → ℝ × (Fin n → Bool)),
      Measurable g → Measurable (fun ω ↦ detHitTime T f To ℓ (g ω).2 (g ω).1) := by
    intro g hg
    rw [show (fun ω ↦ detHitTime T f To ℓ (g ω).2 (g ω).1) = fun ω ↦ ∑ x : Fin n → Bool,
        if (g ω).2 = x then detHitTime T f To ℓ x (g ω).1 else 0 from funext fun ω ↦ by simp]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
      (measurableSet_eq_fun (measurable_snd.comp hg) measurable_const)
      ((measurable_detHitTime T f To ℓ x).comp (measurable_fst.comp hg)) measurable_const
  have hfinish_meas : Measurable finish :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_fst.comp measurable_snd)
      (hdet_eval (fun st ↦ (st.2.2.1, st.2.2.2))
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  by_cases hTM : 0 < T ∧ 0 < M
  · rcases hTM with ⟨hT, hM⟩
    let stepFull : CubePoissonSpace n → Fin n → ℝ → ℝ →
        (Bool × ℝ × ℝ × (Fin n → Bool)) → Bool × ℝ × ℝ × (Fin n → Bool) :=
      fun _ i s z st ↦ if θ < s ∧ s ≤ To then stepStopIn T To ℓ f st (mkTaggedPt s i z) else st
    have hcell : ∀ i : Fin n, Measurable (fun q : CubePoissonSpace n × (ℝ × ℝ) ×
        (Bool × ℝ × ℝ × (Fin n → Bool)) ↦ stepFull q.1 i q.2.1.1 q.2.1.2 q.2.2) := fun i ↦ by
      have hs : Measurable (fun q : CubePoissonSpace n × (ℝ × ℝ) ×
          (Bool × ℝ × ℝ × (Fin n → Bool)) ↦ q.2.1.1) :=
        measurable_fst.comp (measurable_fst.comp measurable_snd)
      have hz : Measurable (fun q : CubePoissonSpace n × (ℝ × ℝ) ×
          (Bool × ℝ × ℝ × (Fin n → Bool)) ↦ q.2.1.2) :=
        measurable_snd.comp (measurable_fst.comp measurable_snd)
      have hst : Measurable (fun q : CubePoissonSpace n × (ℝ × ℝ) ×
          (Bool × ℝ × ℝ × (Fin n → Bool)) ↦ q.2.2) := measurable_snd.comp measurable_snd
      have hx' := (measurable_revStep T f).comp
        ((measurable_const (a := (default : CubePoissonSpace n))).prodMk
          ((measurable_const (a := i)).prodMk (hs.prodMk (hz.prodMk
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hst)))))))
      have hh : Measurable (fun q : CubePoissonSpace n × (ℝ × ℝ) ×
          (Bool × ℝ × ℝ × (Fin n → Bool)) ↦
          detHitTime T f To ℓ q.2.2.2.2.2 q.2.2.2.2.1) := by
        rw [show (fun q : CubePoissonSpace n × (ℝ × ℝ) ×
            (Bool × ℝ × ℝ × (Fin n → Bool)) ↦ detHitTime T f To ℓ q.2.2.2.2.2 q.2.2.2.2.1) =
            fun q ↦ ∑ x : Fin n → Bool,
              if q.2.2.2.2.2 = x then detHitTime T f To ℓ x q.2.2.2.2.1 else 0 from
          funext fun q ↦ by simp]
        exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
          (measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp
            (measurable_snd.comp hst))) measurable_const)
          ((measurable_detHitTime T f To ℓ x).comp (measurable_fst.comp
            (measurable_snd.comp (measurable_snd.comp hst)))) measurable_const
      have hst1 := measurable_fst.comp hst
      have hst21 := measurable_fst.comp (measurable_snd.comp hst)
      have hst221 := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hst))
      exact Measurable.ite
        ((measurableSet_lt measurable_const hs).inter (measurableSet_le hs measurable_const))
        (Measurable.ite (measurableSet_eq_fun hs hst221)
          (hst1.prodMk (hst21.prodMk (hst221.prodMk hx')))
          (Measurable.ite ((measurableSet_eq_fun hst1 (measurable_const (a := true))).compl.inter
              (measurableSet_lt hh hs))
            (measurable_const.prodMk (hh.prodMk (hs.prodMk hx')))
            (hst1.prodMk (hst21.prodMk (hs.prodMk hx'))))) hst
    have hVθ : Measurable (reverseProcess T M f θ) :=
      (measurable_reverseProcess T M f).comp ((measurable_const (a := θ)).prodMk measurable_id)
    refine measurable_of_tendsto_metrizable
      (fun k ↦ hfinish_meas.comp (measurable_dyadicCellFold T M id measurable_id stepFull hcell
        (fun ω ↦ (false, To, θ, reverseProcess T M f θ ω))
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk hVθ))) k))
      (tendsto_pi_nhds.mpr fun ω ↦ tendsto_const_nhds.congr' (eventually_atTop.mpr ?_))
    obtain ⟨K, hK⟩ := dyadicCells_sort_eq hT hM ω
    refine ⟨K, fun k hk ↦ ?_⟩
    dsimp only [Function.comp_apply, id_eq, stepFull]
    let fstep : (Bool × ℝ × ℝ × (Fin n → Bool)) → TaggedJumpPt n →
        Bool × ℝ × ℝ × (Fin n → Bool) :=
      fun a p ↦ if θ < (ofLex p).1 ∧ (ofLex p).1 ≤ To then stepStopIn T To ℓ f a p else a
    have hstep_match : (fun a c ↦
        if ((ω.2 c.2.1).pts ∩ cellRect T M k c.1 c.2.2).ncard = 1 then
          if θ < extractCoord (cellRect T M k c.1 c.2.2) Prod.fst (ω.2 c.2.1) ∧
              extractCoord (cellRect T M k c.1 c.2.2) Prod.fst (ω.2 c.2.1) ≤ To then
            stepStopIn T To ℓ f a
              (mkTaggedPt (extractCoord (cellRect T M k c.1 c.2.2) Prod.fst (ω.2 c.2.1))
                c.2.1 (extractCoord (cellRect T M k c.1 c.2.2) Prod.snd (ω.2 c.2.1)))
          else a
        else a) =
        fun a b ↦ match pickFullCell T M ω k b with | some p => fstep a p | none => a := by
      ext1 a; ext1 c; rw [pickFullCell_def]; dsimp only [fstep]
      by_cases hcard : ((ω.2 c.2.1).pts ∩ cellRect T M k c.1 c.2.2).ncard = 1
      · simp only [hcard, ↓reduceIte, fst_ofLex_mkTaggedPt]; rfl
      · simp only [hcard, ↓reduceIte]
    have hfm : ∀ (L : List (Fin (2 ^ k) × Fin n × Fin (2 ^ k)))
        (init : Bool × ℝ × ℝ × (Fin n → Bool)),
        L.foldl (fun a b ↦ match pickFullCell T M ω k b with | some p => fstep a p | none => a)
          init = (L.filterMap (pickFullCell T M ω k)).foldl fstep init := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons b L ih => intro init; rcases hp : pickFullCell T M ω k b with _ | p <;> simp [hp, ih]
    rw [hstep_match, hfm, ← hK k hk, ← foldl_filter_eq ((taggedJumpPoints T M ω).sort (· ≤ ·))
        (fun p ↦ θ < (ofLex p).1 ∧ (ofLex p).1 ≤ To) (stepStopIn T To ℓ f),
      ← sort_filter_eq_filter_sort (taggedJumpPoints T M ω)
        (fun p ↦ θ < (ofLex p).1 ∧ (ofLex p).1 ≤ To)]
    have hfin_eq := foldl_stepStopIn_eq T θ To ℓ f
      (((taggedJumpPoints T M ω).filter fun p ↦ θ < (ofLex p).1 ∧ (ofLex p).1 ≤ To).sort (· ≤ ·))
      ((Finset.sortedLT_sort _).pairwise.imp fun h ↦ h.le)
      (fun p hp ↦ (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2)
      false To θ hθTo (reverseProcess T M f θ ω)
      (fun p hp ↦ (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2.1.le)
    dsimp only [finish] at hfin_eq ⊢; rw [hfin_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [revStoppingTime_def]; refine congrArg sInf (Set.ext fun r ↦ ?_)
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Icc]
    refine or_congr_left (and_congr_right fun hr ↦ ?_)
    have hfilt_eq : (((taggedJumpPoints T M ω).filter fun p ↦
        θ < (ofLex p).1 ∧ (ofLex p).1 ≤ To).filter fun p ↦ (ofLex p).1 ≤ r) =
        (taggedJumpPoints T M ω).filter fun p ↦ θ < (ofLex p).1 ∧ (ofLex p).1 ≤ r := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3.trans hr.2⟩, h3⟩⟩
    have hstep_congr : ∀ (L : List (TaggedJumpPt n)) (a : Fin n → Bool),
        L.foldl (applyTaggedStep (revStep T f) default) a =
          L.foldl (applyTaggedStep (revStep T f) ω) a := fun L a ↦ by
      induction L generalizing a <;> simp [applyTaggedStep_def, revStep_def, *]
    rw [← sort_filter_eq_filter_sort, hfilt_eq, hstep_congr]
    change ℓ + 1 ≤ revLogDensity T r f (jumpFoldLe T M (fun ω ↦ ω.1) (revStep T f) r ω) ↔ _
    rw [jumpFoldLe_split T M (fun ω ↦ ω.1) (revStep T f) hr.1 ω]; rfl
  · rw [show revStoppingTime T M f θ To ℓ = fun ω ↦ detHitTime T f To ℓ ω.1 θ from by
      ext ω
      have hV : ∀ r, reverseProcess T M f r ω = ω.1 := fun r ↦
        jumpFoldLe_eq_of_not_pos T M (fun ω ↦ ω.1) (revStep T f) hTM r ω
      simp_rw [revStoppingTime_def, hV, detHitTime, min_eq_left hθTo]]
    rw [show (fun ω : CubePoissonSpace n ↦ detHitTime T f To ℓ ω.1 θ) = fun ω ↦
        ∑ x : Fin n → Bool, if ω.1 = x then detHitTime T f To ℓ x θ else 0 from
      funext fun ω ↦ by simp]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
      (measurableSet_eq_fun measurable_fst measurable_const) measurable_const measurable_const

lemma min_revStoppingTime_restrictToTime_eq {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (ℓ : ℝ) (ω : CubePoissonSpace n) :
    min (revStoppingTime T M f θ To ℓ ω) t =
      revStoppingTime T M f θ t ℓ (restrictToTime t M ω) := by
  rw [min_revStoppingTime_eq T M f hθt htTo ℓ ω]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨t, Or.inr rfl⟩ fun s hs ↦ ?_
    rcases hs with ⟨hsIcc, hsF⟩ | rfl
    · have hV := jumpFoldLe_restrictToTime_eq T M (fun ω ↦ ω.1) (revStep T f) hsIcc.2 ω
        rfl (fun _ _ _ _ _ ↦ rfl)
      change ℓ + 1 ≤ revLogDensity T s f
        (jumpFoldLe T M (fun ω ↦ ω.1) (revStep T f) s (restrictToTime t M ω)) at hsF
      rw [hV] at hsF
      exact csInf_le ⟨θ, fun r hr ↦ by
        rcases hr with ⟨hrIcc, _⟩ | rfl <;> [exact hrIcc.1; exact hθt]⟩
        (Or.inl ⟨hsIcc, hsF⟩)
    · exact (revStoppingTime_bounds T M f hθt ℓ _).2
  · refine le_csInf ⟨t, Or.inr rfl⟩ fun s hs ↦ ?_
    rcases hs with ⟨hsIcc, hsF⟩ | rfl
    · have hV := jumpFoldLe_restrictToTime_eq T M (fun ω ↦ ω.1) (revStep T f) hsIcc.2 ω
        rfl (fun _ _ _ _ _ ↦ rfl)
      exact csInf_le ⟨θ, fun r hr ↦ by
        rcases hr with ⟨hrIcc, _⟩ | rfl <;> [exact hrIcc.1; exact hθt]⟩
        (Or.inl ⟨hsIcc, by
          change ℓ + 1 ≤ revLogDensity T s f
            (jumpFoldLe T M (fun ω ↦ ω.1) (revStep T f) s (restrictToTime t M ω))
          rwa [hV]⟩)
    · exact (revStoppingTime_bounds T M f hθt ℓ _).2

/-- Filtration measurability of $\tau(\theta, T_{\mathrm{o}}) \wedge t$ at time
$t \in [\theta, T_{\mathrm{o}}]$. -/
lemma measurable_min_revStoppingTime_revFiltration {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (ℓ : ℝ) :
    Measurable[revFiltration n M t] (fun ω ↦ min (revStoppingTime T M f θ To ℓ ω) t) := by
  have heq : (fun ω ↦ min (revStoppingTime T M f θ To ℓ ω) t) =
      (revStoppingTime T M f θ t ℓ) ∘ restrictToTime t M :=
    funext fun ω ↦ min_revStoppingTime_restrictToTime_eq T M f hθt htTo ℓ ω
  rw [heq]
  exact (measurable_revStoppingTime T M f hθt ℓ).comp
    (measurable_restrictToTime_revFiltration n M t)

/-- Predictable event $\{t \le \tau\} \in \mathcal{F}_t$ for $t \in [\theta, T_{\mathrm{o}}]$. -/
lemma measurableSet_le_revStoppingTime_revFiltration {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {θ t To : ℝ} (hθt : θ ≤ t) (htTo : t ≤ To) (ℓ : ℝ) :
    MeasurableSet[revFiltration n M t] {ω | t ≤ revStoppingTime T M f θ To ℓ ω} := by
  have heq : {ω | t ≤ revStoppingTime T M f θ To ℓ ω} =
      (fun ω ↦ min (revStoppingTime T M f θ To ℓ ω) t) ⁻¹' {t} := by
    ext ω; simp
  rw [heq]
  exact measurable_min_revStoppingTime_revFiltration T M f hθt htTo ℓ (measurableSet_singleton t)

private lemma tendsto_sub_div_nat_add_two (τ d : ℝ) (hd : 0 < d) :
    Filter.Tendsto (fun k : ℕ ↦ τ - d / (k + 2)) Filter.atTop (nhds τ) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hδ hd)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_of_neg (by linarith [show 0 < d / ((k : ℝ) + 2) by positivity])]
  have h1 : d / ((k : ℝ) + 2) ≤ d / ((K : ℝ) + 1) :=
    div_le_div_of_nonneg_left hd.le (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ k + 2))
  have h2 : d / ((K : ℝ) + 1) < δ := by rwa [div_eq_mul_one_div, ← lt_div_iff₀' hd]
  linarith

private lemma revLogDensity_flip {n : ℕ} {T t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) (ht : t ≤ T) (z : Fin n → Bool) (i : Fin n) :
    revLogDensity T t f (flipCoord z i) =
      Real.log (edgeRatio T t f i z) + revLogDensity T t f z := by
  have h1 := (heatFlow_pos hf (sub_nonneg.mpr ht) z).ne'
  rw [revLogDensity_def, revLogDensity_def,
    show heatFlow (T - t) f (flipCoord z i) = edgeRatio T t f i z * heatFlow (T - t) f z by
      rw [edgeRatio_def]; field_simp [h1], Real.log_mul (edgeRatio_pos hf ht i z).ne' h1]

lemma revStoppingTime_attained {n : ℕ} {T M : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) {θ To : ℝ} (hθTo : θ ≤ To) (hToT : To ≤ T) (ℓ : ℝ)
    (ω : CubePoissonSpace n) (hlt : revStoppingTime T M f θ To ℓ ω < To) :
    ℓ + 1 ≤ revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
      (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω) := by
  set τ := revStoppingTime T M f θ To ℓ ω
  obtain ⟨ε, hε, hV⟩ := reverseProcess_eventuallyEq_right T M f τ ω
  let r : ℕ → ℝ := fun k ↦ τ + min ((To - τ) / 2) (ε / (k + 2))
  have hr_lt_To : ∀ k, r k < To := fun k ↦ by
    have : min ((To - τ) / 2) (ε / (k + 2)) ≤ (To - τ) / 2 := min_le_left _ _; linarith
  have hex : ∀ k : ℕ, ∃ s : ℝ, τ ≤ s ∧ s < r k ∧
      ℓ + 1 ≤ revLogDensity T s f (reverseProcess T M f τ ω) := fun k ↦ by
    obtain ⟨s, ⟨hθs, hsr⟩, hsF⟩ := (revStoppingTime_lt_iff T M f hθTo (hr_lt_To k).le ℓ ω).mp
      (lt_add_of_pos_right _ (lt_min (by linarith) (by positivity)))
    have hsτ : τ ≤ s := csInf_le ⟨θ, fun t ht ↦ by
      rcases ht with ⟨htIcc, _⟩ | rfl <;> [exact htIcc.1; exact hθTo]⟩
      (Or.inl ⟨⟨hθs, hsr.le.trans (hr_lt_To k).le⟩, hsF⟩)
    have hsr_eps : s < τ + ε := by
      have h1 : min ((To - τ) / 2) (ε / (k + 2)) ≤ ε / (k + 2) := min_le_right _ _
      have h2 : ε / ((k : ℝ) + 2) < ε := div_lt_self hε (by exact_mod_cast (by omega : 1 < k + 2))
      linarith
    exact ⟨s, hsτ, hsr, by rwa [← hV s ⟨hsτ, hsr_eps⟩]⟩
  choose s hsτ hsr hsF using hex
  have hs_tend : Filter.Tendsto s Filter.atTop (nhds τ) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hδ hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hsτ k))]
    have h1 : s k - τ < ε / ((k : ℝ) + 2) := by
      linarith [hsr k, min_le_right ((To - τ) / 2) (ε / ((k : ℝ) + 2))]
    have h2 : ε / ((k : ℝ) + 2) ≤ ε / ((K : ℝ) + 1) :=
      div_le_div_of_nonneg_left hε.le (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ k + 2))
    have h3 : ε / ((K : ℝ) + 1) < δ := by rwa [div_eq_mul_one_div, ← lt_div_iff₀' hε]
    linarith
  exact ge_of_tendsto ((hasDerivAt_revLogDensity hf (hlt.le.trans hToT) _).continuousAt.tendsto.comp
    hs_tend) (Filter.Eventually.of_forall hsF)

private lemma revLogDensity_revStoppingTime_le_of_lt {n : ℕ} {a To T M : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθTo : θ < To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    (ω : CubePoissonSpace n) (hd : HasDistinctJumpTimes T M ω)
    (hθ_lt : revLogDensity T θ f (reverseProcess T M f θ ω) < ℓ + 1) :
    revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
      (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω) ≤
      ℓ + 1 + Real.log (kappa a) := by
  classical
  set τ := revStoppingTime T M f θ To ℓ ω
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hτ_bds := revStoppingTime_bounds T M f hθTo.le ℓ ω
  have hτT : τ < T := hτ_bds.2.trans_lt hToT
  have hθτ_lt : θ < τ := by
    obtain ⟨ε, hε, hV⟩ := reverseProcess_eventuallyEq_right T M f θ ω
    have hgap : 0 < (ℓ + 1 - revLogDensity T θ f (reverseProcess T M f θ ω)) / 2 := by linarith
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp
      ((hasDerivAt_revLogDensity hf (hθTo.le.trans hToT.le)
        (reverseProcess T M f θ ω)).continuousAt)
      ((ℓ + 1 - revLogDensity T θ f (reverseProcess T M f θ ω)) / 2) hgap
    set δ := min ((To - θ) / 2) (min (ε / 2) (δ₁ / 2))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hδ_To : δ ≤ (To - θ) / 2 := min_le_left _ _
    have hδ_eps : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_d1 : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hle : θ + δ ≤ τ := by
      refine le_csInf ⟨To, Or.inr rfl⟩ fun t ht ↦ ?_
      rcases ht with ⟨htIcc, htF⟩ | rfl
      · by_contra hlt_t; push Not at hlt_t
        have ht_eps : t ∈ Set.Ico θ (θ + ε) := ⟨htIcc.1, by linarith⟩
        have ht_dist : dist t θ < δ₁ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htIcc.1)]; linarith
        have hF_lt : revLogDensity T t f (reverseProcess T M f t ω) < ℓ + 1 := by
          rw [hV t ht_eps]; linarith [(abs_lt.mp (hball ht_dist)).2]
        linarith
      · linarith
    linarith
  let Slt := (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < τ
  have hpre_le : revLogDensity T τ f (reverseProcessPre T M f τ ω) ≤ ℓ + 1 := by
    obtain ⟨r₀, hθr₀, hr₀τ, hno⟩ : ∃ r₀, θ ≤ r₀ ∧ r₀ < τ ∧
        ∀ p ∈ taggedJumpPoints T M ω, ¬ (r₀ < (ofLex p).1 ∧ (ofLex p).1 < τ) := by
      by_cases hne : Slt.Nonempty
      · obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image Slt (fun p ↦ (ofLex p).1) hne
        refine ⟨max θ (ofLex p₀).1, le_max_left _ _,
          max_lt hθτ_lt (Finset.mem_filter.mp hp₀).2, fun p hp ⟨h1, h2⟩ ↦
            (hmax p (Finset.mem_filter.mpr ⟨hp, h2⟩)).not_gt ((le_max_right θ _).trans_lt h1)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨θ, le_rfl, hθτ_lt, fun p hp ⟨_, h2⟩ ↦
          Finset.notMem_empty p (hne ▸ Finset.mem_filter.mpr ⟨hp, h2⟩)⟩
    have hconst := jumpFold_const_on_Ioo_of_no_jump T M (fun ω ↦ ω.1) (revStep T f) hr₀τ ω hno
    let r : ℕ → ℝ := fun k ↦ τ - (τ - r₀) / (k + 2)
    have hr_mem : ∀ k : ℕ, r k ∈ Set.Ioo r₀ τ := fun k ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact ⟨by linarith [div_lt_self (sub_pos.mpr hr₀τ) (by linarith : (1 : ℝ) < (k : ℝ) + 2)],
        by linarith [div_pos (sub_pos.mpr hr₀τ) (by linarith : (0 : ℝ) < (k : ℝ) + 2)]⟩
    have hr_le : ∀ k : ℕ,
        revLogDensity T (r k) f (reverseProcessPre T M f τ ω) < ℓ + 1 := fun k ↦ by
      have hV_eq : reverseProcess T M f (r k) ω = reverseProcessPre T M f τ ω := by
        rw [reverseProcess_def, jumpFoldLe_eq_jumpFoldLt_of_no_pt T M (fun ω ↦ ω.1) (revStep T f)
          (r k) ω (fun i z hmem ⟨hr0T, hz0M⟩ ↦ hno (mkTaggedPt (r k) i z)
            ((mem_taggedJumpPoints T M ω (r k) i z).mpr ⟨hmem, hr0T, hz0M⟩) (hr_mem k))]
        exact (hconst.1 (r k) (hr_mem k)).trans hconst.2.symm
      rw [← hV_eq]; by_contra hge; push Not at hge
      exact lt_irrefl τ ((revStoppingTime_lt_iff T M f hθTo.le hτ_bds.2 ℓ ω).mpr
        ⟨r k, ⟨(hθr₀.trans_lt (hr_mem k).1).le, (hr_mem k).2⟩, hge⟩)
    exact le_of_tendsto ((hasDerivAt_revLogDensity hf hτT.le
      (reverseProcessPre T M f τ ω)).continuousAt.tendsto.comp
      (tendsto_sub_div_nat_add_two τ (τ - r₀) (sub_pos.mpr hr₀τ)))
      (Filter.Eventually.of_forall fun k ↦ (hr_le k).le)
  have hlog_pos : 0 < Real.log (kappa a) := Real.log_pos (one_lt_kappa ha0 ha1)
  by_cases hex : ∃ i₀ z₀, (τ, z₀) ∈ (ω.2 i₀).pts ∧ τ ∈ Set.Ioo 0 T ∧ z₀ ∈ Set.Ioc 0 M
  · rcases hex with ⟨i₀, z₀, hmem₀, hτ0T, hz0M⟩
    rw [reverseProcess_def,
      jumpFoldLe_at_pt_of_distinct T M (fun ω ↦ ω.1) (revStep T f) ω hd hmem₀ hτ0T hz0M,
      ← reverseProcessPre_def, revStep_def]
    split_ifs
    · rw [revLogDensity_flip hf hτT.le _ i₀]
      have hlog_le := Real.log_le_log (edgeRatio_pos hf hτT.le i₀ (reverseProcessPre T M f τ ω))
        (edgeRatio_mem_Icc ha0 ha1 hT hτ_bds.2 hf i₀ (reverseProcessPre T M f τ ω)).2
      linarith
    · linarith
  · push Not at hex
    rw [show reverseProcess T M f τ ω = reverseProcessPre T M f τ ω from
      jumpFoldLe_eq_jumpFoldLt_of_no_pt T M (fun ω ↦ ω.1) (revStep T f) τ ω
        (fun i z hm h ↦ hex i z hm h.1 h.2)]
    linarith

lemma revLogDensity_revStoppingTime_le {n : ℕ} {a To T M : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθTo : θ ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    (ω : CubePoissonSpace n) (hd : HasDistinctJumpTimes T M ω)
    (hθ_le : revLogDensity T θ f (reverseProcess T M f θ ω) ≤ ℓ)
    (hlt : revStoppingTime T M f θ To ℓ ω < To) :
    revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
      (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω) ≤
      ℓ + 1 + Real.log (kappa a) :=
  revLogDensity_revStoppingTime_le_of_lt ha0 ha1 hT
    (lt_of_le_of_lt (revStoppingTime_bounds T M f hθTo ℓ ω).1 hlt) hf ℓ ω hd (by linarith)

/-- Unconditional pathwise log-density increment bound up to $\tau$:
$F_\tau(V_\tau) - F_\theta(V_\theta) \le \max(0, \ell - F_\theta(V_\theta)) + 1 + \log \kappa_a$
for every sample path with distinct jump times (`arXiv:2608.15515`, Section 4.3). -/
theorem revLogDensity_revStoppingTime_sub_le {n : ℕ} {a To T M : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθTo : θ ≤ To)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    (ω : CubePoissonSpace n) (hd : HasDistinctJumpTimes T M ω) :
    revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
        (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω) -
      revLogDensity T θ f (reverseProcess T M f θ ω) ≤
      max 0 (ℓ - revLogDensity T θ f (reverseProcess T M f θ ω)) + 1 + Real.log (kappa a) := by
  have hlog_pos : 0 ≤ Real.log (kappa a) := (Real.log_pos (one_lt_kappa ha0 ha1)).le
  set Fθ := revLogDensity T θ f (reverseProcess T M f θ ω)
  by_cases hge : ℓ + 1 ≤ Fθ
  · have hτ_eq : revStoppingTime T M f θ To ℓ ω = θ := le_antisymm
      (csInf_le ⟨θ, fun t ht ↦ by rcases ht with ⟨htIcc, _⟩ | rfl <;> [exact htIcc.1; exact hθTo]⟩
        (Or.inl ⟨⟨le_rfl, hθTo⟩, hge⟩))
      (revStoppingTime_bounds T M f hθTo ℓ ω).1
    rw [hτ_eq, sub_self]
    have hmax : 0 ≤ max 0 (ℓ - Fθ) := le_max_left 0 _
    linarith
  · push Not at hge
    rcases eq_or_lt_of_le hθTo with rfl | hθTo_lt
    · have hτ_eq : revStoppingTime T M f θ θ ℓ ω = θ := le_antisymm
        (revStoppingTime_bounds T M f le_rfl ℓ ω).2 (revStoppingTime_bounds T M f le_rfl ℓ ω).1
      rw [hτ_eq, sub_self]
      have hmax : 0 ≤ max 0 (ℓ - Fθ) := le_max_left 0 _
      linarith
    · have hFτ := revLogDensity_revStoppingTime_le_of_lt ha0 ha1 hT hθTo_lt hf ℓ ω hd hge
      rcases le_total Fθ ℓ with hFθ_le | hℓ_lt
      · rw [max_eq_right (sub_nonneg.mpr hFθ_le)]; linarith
      · rw [max_eq_left (sub_nonpos.mpr hℓ_lt)]; linarith

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  classical
  have := Fintype.ofFinite α
  exact Integrable.of_bound ((Measurable.of_discrete : Measurable g).comp hX).aestronglyMeasurable
    (∑ x : α, |g x|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g x)) (Finset.mem_univ (X ω)))

private lemma integral_Ioc_stopped_pre {n : ℕ} (μ : Measure (CubePoissonSpace n))
    [IsFiniteMeasure μ] {θ To : ℝ} (τ : CubePoissonSpace n → ℝ) (hτ_meas : Measurable τ)
    (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To) (Vlt : ℝ → CubePoissonSpace n → Fin n → Bool)
    (hVlt_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦ Vlt p.1 p.2))
    {A : Set (CubePoissonSpace n)} (hAm : MeasurableSet A)
    (g : ℝ → (Fin n → Bool) → ℝ) (hg_cont : ∀ x, ContinuousOn (fun t ↦ g t x) (Set.Icc θ To)) :
    Integrable (fun t ↦ ∫ ω, A.indicator (fun _ ↦ if θ < t ∧ t ≤ τ ω then g t (Vlt t ω) else 0) ω
        ∂μ) (volume.restrict (Set.Ioc θ To)) ∧
      (∫ ω in A, (∫ t in Set.Ioc θ (τ ω), g t (Vlt t ω)) ∂μ) =
        ∫ t in Set.Ioc θ To, ∫ ω, A.indicator
          (fun _ ↦ if θ < t ∧ t ≤ τ ω then g t (Vlt t ω) else 0) ω ∂μ := by
  classical
  let ν : Measure ℝ := volume.restrict (Set.Ioc θ To)
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  obtain ⟨C, hC⟩ := exists_bound_clamp_Icc θ To g hg_cont
  let G : ℝ → CubePoissonSpace n → ℝ := fun t ω ↦
    A.indicator (fun _ ↦ if θ < t ∧ t ≤ τ ω then
      (if t ∈ Set.Icc θ To then g t (Vlt t ω) else 0) else 0) ω
  have hg_m : Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ To then g p.1 (Vlt p.1 p.2) else 0) := by
    rw [show (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then g p.1 (Vlt p.1 p.2) else 0) = fun p ↦ ∑ x : Fin n → Bool,
        if Vlt p.1 p.2 = x then (if p.1 ∈ Set.Icc θ To then g p.1 x else 0) else 0 from
      funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
      (measurableSet_eq_fun hVlt_meas measurable_const)
      ((measurable_clamp_Icc θ To g hg_cont).comp (measurable_fst.prodMk measurable_const))
      measurable_const
  have hG_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦ G p.1 p.2) :=
    (Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (hτ_meas.comp measurable_snd)))
      hg_m measurable_const).indicator (measurable_snd hAm)
  have hG_int : Integrable (fun p : ℝ × CubePoissonSpace n ↦ G p.1 p.2) (ν.prod μ) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable C (ae_of_all _ fun ⟨t, ω⟩ ↦ by
      dsimp only [G, Set.indicator]; split_ifs with hω h1 h2
      · simpa [Real.norm_eq_abs, h2] using hC t (Vlt t ω)
      · simp only [norm_zero]; exact (abs_nonneg _).trans (hC θ default)
      · simp only [norm_zero]; exact (abs_nonneg _).trans (hC θ default)
      · simp only [norm_zero]; exact (abs_nonneg _).trans (hC θ default))
  have hcongr : (∫ t in Set.Ioc θ To, ∫ ω, G t ω ∂μ) =
      ∫ t in Set.Ioc θ To, ∫ ω, A.indicator
        (fun _ ↦ if θ < t ∧ t ≤ τ ω then g t (Vlt t ω) else 0) ω ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [G, Set.indicator]; split_ifs with h1 h2 h3 <;>
        [rfl; exact absurd (Set.Ioc_subset_Icc_self ht) h3; rfl; rfl])
  refine ⟨hG_int.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioc
    fun t ht ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [G, Set.indicator]; split_ifs with h1 h2 h3 <;>
        [rfl; exact absurd (Set.Ioc_subset_Icc_self ht) h3; rfl; rfl])), ?_⟩
  rw [← hcongr, ← integral_indicator hAm, integral_integral_swap (f := G) hG_int]
  congr 1; ext ω; by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, G]
    rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc θ (τ ω))),
      ← integral_indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc θ To))]
    congr 1; ext t; by_cases ht : t ∈ Set.Ioc θ To
    · by_cases htτ : t ≤ τ ω <;>
        simp [ht.1, ht.1.le, ht.2, htτ,
          show t ∈ Set.Ioc θ (τ ω) ↔ t ≤ τ ω from ⟨fun h ↦ h.2, fun h ↦ ⟨ht.1, h⟩⟩]
    · simp [ht, show t ∉ Set.Ioc θ (τ ω) from fun h ↦ ht ⟨h.1, h.2.trans (hτ_bds ω).2⟩]
  · simp [hω, G]

private lemma integrable_stopped_eval {n : ℕ} (μ : Measure (CubePoissonSpace n))
    [IsFiniteMeasure μ] {θ To : ℝ} (τ : CubePoissonSpace n → ℝ) (hτ_meas : Measurable τ)
    (hτ_bds : ∀ ω, θ ≤ τ ω ∧ τ ω ≤ To) (X : ℝ → CubePoissonSpace n → Fin n → Bool)
    (hX_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦ X p.1 p.2))
    (g : ℝ → (Fin n → Bool) → ℝ) (hg_cont : ∀ x, ContinuousOn (fun t ↦ g t x) (Set.Icc θ To)) :
    Integrable (fun ω ↦ g (τ ω) (X (τ ω) ω)) μ := by
  classical
  obtain ⟨C, hC⟩ := exists_bound_clamp_Icc θ To g hg_cont
  have hclamp_meas : Measurable (fun p : ℝ × CubePoissonSpace n ↦
      if p.1 ∈ Set.Icc θ To then g p.1 (X p.1 p.2) else 0) := by
    rw [show (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then g p.1 (X p.1 p.2) else 0) = fun p ↦ ∑ x : Fin n → Bool,
        if X p.1 p.2 = x then (if p.1 ∈ Set.Icc θ To then g p.1 x else 0) else 0 from
      funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
    exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
      (measurableSet_eq_fun hX_meas measurable_const)
      ((measurable_clamp_Icc θ To g hg_cont).comp (measurable_fst.prodMk measurable_const))
      measurable_const
  have hm : Measurable (fun ω ↦ g (τ ω) (X (τ ω) ω)) := by
    have heq : (fun ω ↦ g (τ ω) (X (τ ω) ω)) = fun ω ↦
        if τ ω ∈ Set.Icc θ To then g (τ ω) (X (τ ω) ω) else 0 :=
      funext fun ω ↦ by simp [hτ_bds ω]
    rw [heq]
    exact hclamp_meas.comp (hτ_meas.prodMk measurable_id)
  refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun ω ↦ ?_)
  simpa [Real.norm_eq_abs, hτ_bds ω] using hC (τ ω) (X (τ ω) ω)

/-- Sharp stopped score-energy bound along the unperturbed reverse process $V_t$ up to $\tau$:
$\mathbb{E}\bigl[\mathbf{1}_A \int_\theta^{\tau(\omega)} \sum_i S_i(t, V_{t-})^2\,dt\bigr] \le
\frac{\kappa_a - 1}{\log \kappa_a}\,\mathbb{E}\bigl[\mathbf{1}_A
(F_{\tau(\omega)}(V_{\tau(\omega)}) - F_\theta(V_\theta))\bigr]$
(`arXiv:2608.15515`, Lemma `lem:score-summary`). -/
theorem stopped_score_energy_le {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hT : T = To - Real.log a)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A) :
    ∫ ω in A, (∫ t in Set.Ioc θ (revStoppingTime T M f θ To ℓ ω),
          ∑ i : Fin n, scoreCoord T t f i (reverseProcessPre T M f t ω) ^ 2)
        ∂(cubePoissonMeasure μ₀ T M) ≤
      ((kappa a - 1) / Real.log (kappa a)) * ∫ ω in A,
        (revLogDensity T (revStoppingTime T M f θ To ℓ ω) f
          (reverseProcess T M f (revStoppingTime T M f θ To ℓ ω) ω) -
         revLogDensity T θ f (reverseProcess T M f θ ω))
        ∂(cubePoissonMeasure μ₀ T M) := by
  let μ := cubePoissonMeasure μ₀ T M; let τ := revStoppingTime T M f θ To ℓ
  have hAm := (revFiltration n M).le θ A hA
  have hτ_meas := measurable_revStoppingTime T M f hθTo ℓ
  have hτ_bds := revStoppingTime_bounds T M f hθTo ℓ
  have hk1 := one_lt_kappa ha0 ha1
  have hlogk : 0 < Real.log (kappa a) := Real.log_pos hk1
  have hksub : 0 < kappa a - 1 := sub_pos.mpr hk1
  have hMpos : 0 < M := (zero_lt_one.trans hk1).trans_le hM
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hV_meas := measurable_reverseProcess T M f
  have hVlt_meas := measurable_reverseProcessPre T M f
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono ((revFiltration n M).le θ) le_rfl
  let g_ent : ℝ → (Fin n → Bool) → ℝ := fun t x ↦ (1 / 2 : ℝ) * ∑ i : Fin n,
    (edgeRatio T t f i x * Real.log (edgeRatio T t f i x) - edgeRatio T t f i x + 1)
  have hsq_fub := integral_Ioc_stopped_pre μ τ hτ_meas hτ_bds (reverseProcessPre T M f)
    hVlt_meas hAm (fun t x ↦ ∑ i : Fin n, scoreCoord T t f i x ^ 2) fun x ↦
      continuousOn_iff_continuous_domRestrict.mpr (continuous_sum_univ Finset.univ _ fun i _ ↦ by
        simp only [scoreCoord_def]
        exact ((continuous_const.sub
          (continuous_edgeRatio_subtype hToT.le hf i x)).div_const 2).pow 2)
  have hent_fub := integral_Ioc_stopped_pre μ τ hτ_meas hτ_bds (reverseProcessPre T M f) hVlt_meas
    hAm g_ent fun x ↦ continuousOn_iff_continuous_domRestrict.mpr (continuous_const.mul
      (continuous_sum_univ Finset.univ _ fun i _ ↦
        (((continuous_edgeRatio_subtype hToT.le hf i x).mul
          ((continuous_edgeRatio_subtype hToT.le hf i x).log
            fun s ↦ (edgeRatio_pos hf (s.2.2.trans hToT.le) i x).ne')).sub
          (continuous_edgeRatio_subtype hToT.le hf i x)).add continuous_const))
  have hdyn := dynkin_jumpFold_between μ₀ hθ0 hToT.le hMpos (fun ω ↦ ω.1) (revStep T f)
    measurable_fst (measurable_revStep T f) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl) (fun _ ↦ θ) τ
    (fun ω ↦ ⟨le_rfl, (hτ_bds ω).1, (hτ_bds ω).2⟩) measurable_const hτ_meas
    (fun i s z ω hs _ ↦ ⟨Iff.rfl, revStoppingTime_past_iff T M f hθTo hs z i ℓ ω⟩)
    (A.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hAm)
    ⟨1, fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω]⟩
    (fun i s z ω hs _ _ _ ↦ by
      have hiff := mem_of_revFiltration_insertPt hs.1 hA i z ω
      by_cases hω : ω ∈ A
      · simp [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mpr hω)]
      · simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem fun h ↦ hω (hiff.mp h)])
    (fun s x ↦ revLogDensity T s f x) (fun s x ↦ ∑ i : Fin n, scoreCoord T s f i x)
    (fun x t ht ↦ hasDerivAt_revLogDensity hf (ht.2.trans hToT.le) x) fun x ↦
      continuousOn_iff_continuous_domRestrict.mpr (continuous_sum_univ Finset.univ _ fun i _ ↦ by
        simp only [scoreCoord_def]
        exact (continuous_const.sub (continuous_edgeRatio_subtype hToT.le hf i x)).div_const 2)
  have hintτ := integrable_stopped_eval μ τ hτ_meas hτ_bds (reverseProcess T M f) hV_meas
    (fun s x ↦ revLogDensity T s f x) (fun x ↦ continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
        ContinuousAt.comp (g := fun t ↦ revLogDensity T t f x) (f := Subtype.val)
          (hasDerivAt_revLogDensity hf (hs.2.trans hToT.le) x).continuousAt
          continuousAt_subtype_val))
  have hintθ : Integrable (fun ω ↦ revLogDensity T θ f (reverseProcess T M f θ ω)) μ :=
    integrable_comp_finite μ hVθ_meas _
  have h_dyn_eval : (∫ ω in A, (revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
      revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ) =
      ∫ t in Set.Ioc θ To, ∫ ω, A.indicator
        (fun _ ↦ if θ < t ∧ t ≤ τ ω then g_ent t (reverseProcessPre T M f t ω) else 0) ω ∂μ := by
    have hind_eq : (∫ ω in A, (revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
        revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ) =
        ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω *
          (revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
           revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ := by
      rw [← integral_indicator hAm]; congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hind_eq]; simp only [reverseProcess_def, reverseProcessPre_def]; rw [hdyn]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, one_mul, g_ent]
      by_cases h1c : θ < t ∧ t ≤ τ ω
      · simp only [h1c, and_self, ↓reduceIte, revStep_def, revJumpRate_def]
        set x := jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω
        have hMv : ∀ i, revJumpRate T t f i x ≤ M := fun i ↦
          (revJumpRate_le ha0 ha1 hT ht.2 hf i x).trans
            ((half_le_self (zero_lt_one.trans hk1).le).trans hM)
        have hj0 := integral_Ioc_jump_eq_jointGen hf (ht.2.trans hToT.le) le_rfl zero_lt_one false
          (fun u _ ↦ revLogDensity T t f u) x x hMv
          (fun i ↦ by rw [coupledJumpRate_def]; simp [← revJumpRate_def, hMv i])
        simp only [jointGen_def, syncJointGen_def, diffXY_def, Bool.false_eq_true,
          ↓reduceIte, add_zero, revJumpRate_def] at hj0
        rw [hj0, show (1 / 2 : ℝ) * ∑ i : Fin n, edgeRatio T t f i x *
            (revLogDensity T t f (flipCoord x i) - revLogDensity T t f x) =
            (1 / 2 : ℝ) * ∑ i : Fin n, edgeRatio T t f i x * Real.log (edgeRatio T t f i x) from
          congr_arg _ (Finset.sum_congr rfl fun i _ ↦ by
            rw [revLogDensity_flip hf (ht.2.trans hToT.le) x i, add_sub_cancel_right]),
          show (∑ i : Fin n, scoreCoord T t f i x) =
            (1 / 2 : ℝ) * ∑ i : Fin n, (1 - edgeRatio T t f i x) from by
          simp only [scoreCoord_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring,
          ← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      · simp [h1c]
    · simp [hω]
  rw [hsq_fub.2, h_dyn_eval, ← integral_const_mul]
  refine setIntegral_mono_on hsq_fub.1 (hent_fub.1.const_mul _) measurableSet_Ioc fun t ht ↦ ?_
  rw [← integral_const_mul]
  have hint_t : Integrable (fun ω ↦ A.indicator
      (fun _ ↦ if θ < t ∧ t ≤ τ ω then g_ent t (reverseProcessPre T M f t ω) else 0) ω) μ := by
    have hm_cond : MeasurableSet {ω | θ < t ∧ t ≤ τ ω} := by
      by_cases hθt : θ < t
      · simpa [hθt] using measurableSet_le measurable_const hτ_meas
      · simp [hθt]
    refine ((integrable_comp_finite μ (hVlt_meas.comp
      ((measurable_const (a := t)).prodMk measurable_id)) (g_ent t)).indicator hm_cond).indicator
      hAm |>.congr (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ A <;> by_cases h1c : θ < t ∧ t ≤ τ ω <;> simp [hω, h1c])
  refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by
      by_cases hω : ω ∈ A
      · by_cases h1c : θ < t ∧ t ≤ τ ω
        · simp only [Set.indicator_of_mem hω, h1c, and_self, ↓reduceIte]; positivity
        · simp [hω, h1c]
      · simp [hω])
    (hint_t.const_mul _) (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, g_ent]
    by_cases h1c : θ < t ∧ t ≤ τ ω
    · simp only [h1c, and_self, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (mul_le_mul_iff_of_pos_left (div_pos hlogk hksub)).mp ?_
      rw [scoreCoord_def, ← mul_assoc,
        show (Real.log (kappa a) / (kappa a - 1)) * ((kappa a - 1) / Real.log (kappa a)) = 1 by
          field_simp [hlogk.ne', hksub.ne'], one_mul]
      exact half_mul_log_sub_add_one_ge hk1
        (edgeRatio_mem_Icc ha0 ha1 hT ht.2 hf i (reverseProcessPre T M f t ω))
    · simp [h1c]
  · simp [hω]

/-- Conditional stopped score-energy bound (`arXiv:2608.15515`, Lemma `lem:score-summary`):
$\mathbb{E}\bigl[\int_\theta^\tau \sum_{i=1}^n S_i(t, V_{t-})^2 \, dt \mid \mathcal{F}_\theta\bigr]
\le \frac{\kappa_a - 1}{\log \kappa_a}(R_\theta + 1 + \log \kappa_a)$ a.s. -/
theorem condExp_stopped_score_energy_le {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (ℓ : ℝ) :
    (cubePoissonMeasure μ₀ T M)[
        fun ω ↦ ∫ t in Set.Ioc θ (revStoppingTime T M f θ To ℓ ω),
          ∑ i : Fin n, scoreCoord T t f i (reverseProcessPre T M f t ω) ^ 2 |
        revFiltration n M θ] ≤ᵐ[cubePoissonMeasure μ₀ T M]
      fun ω ↦ ((kappa a - 1) / Real.log (kappa a)) *
        (max 0 (ℓ - revLogDensity T θ f (reverseProcess T M f θ ω)) + 1 + Real.log (kappa a)) := by
  let μ := cubePoissonMeasure μ₀ T M
  let τ := revStoppingTime T M f θ To ℓ
  let lhs : CubePoissonSpace n → ℝ := fun ω ↦
    ∫ t in Set.Ioc θ (τ ω), ∑ i : Fin n, scoreCoord T t f i (reverseProcessPre T M f t ω) ^ 2
  let rhs : CubePoissonSpace n → ℝ := fun ω ↦ ((kappa a - 1) / Real.log (kappa a)) *
    (max 0 (ℓ - revLogDensity T θ f (reverseProcess T M f θ ω)) + 1 + Real.log (kappa a))
  have hk1 := one_lt_kappa ha0 ha1
  have hlogk : 0 < Real.log (kappa a) := Real.log_pos hk1
  have hksub : 0 < kappa a - 1 := sub_pos.mpr hk1
  have hToT : To < T := by linarith [Real.log_neg ha0 ha1]
  have hτ_meas := measurable_revStoppingTime T M f hθTo ℓ
  have hτ_bds := revStoppingTime_bounds T M f hθTo ℓ
  have hV_meas := measurable_reverseProcess T M f
  have hVlt_meas := measurable_reverseProcessPre T M f
  have hVθ_meas : Measurable (reverseProcess T M f θ) :=
    (measurable_reverseProcess_revFiltration T M f θ).mono ((revFiltration n M).le θ) le_rfl
  let g_sq : ℝ → (Fin n → Bool) → ℝ := fun t x ↦ ∑ i : Fin n, scoreCoord T t f i x ^ 2
  have hg_cont : ∀ x, ContinuousOn (fun t ↦ g_sq t x) (Set.Icc θ To) := fun x ↦
    continuousOn_iff_continuous_domRestrict.mpr (continuous_sum_univ Finset.univ _ fun i _ ↦ by
      simp only [scoreCoord_def]
      exact ((continuous_const.sub
        (continuous_edgeRatio_subtype hToT.le hf i x)).div_const 2).pow 2)
  obtain ⟨C_sq, hC_sq⟩ := exists_bound_clamp_Icc θ To g_sq hg_cont
  let G_sq : ℝ × CubePoissonSpace n → ℝ := fun p ↦
    if p.1 ≤ τ p.2 then
      (if p.1 ∈ Set.Icc θ To then g_sq p.1 (reverseProcessPre T M f p.1 p.2) else 0)
    else 0
  have hG_meas : Measurable G_sq := by
    have hm_clamp : Measurable (fun p : ℝ × CubePoissonSpace n ↦
        if p.1 ∈ Set.Icc θ To then g_sq p.1 (reverseProcessPre T M f p.1 p.2) else 0) := by
      rw [show (fun p : ℝ × CubePoissonSpace n ↦
          if p.1 ∈ Set.Icc θ To then g_sq p.1 (reverseProcessPre T M f p.1 p.2) else 0) =
          fun p ↦ ∑ x : Fin n → Bool,
            if reverseProcessPre T M f p.1 p.2 = x then
              (if p.1 ∈ Set.Icc θ To then g_sq p.1 x else 0) else 0 from
        funext fun p ↦ by by_cases hp : p.1 ∈ Set.Icc θ To <;> simp [hp]]
      exact Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
        (measurableSet_eq_fun hVlt_meas measurable_const)
        ((measurable_clamp_Icc θ To g_sq hg_cont).comp (measurable_fst.prodMk measurable_const))
        measurable_const
    exact Measurable.ite (measurableSet_le measurable_fst (hτ_meas.comp measurable_snd))
      hm_clamp measurable_const
  have hlhs_eq : lhs = fun ω ↦ ∫ t in Set.Ioc θ To, G_sq (t, ω) := by
    ext ω; dsimp only [lhs, G_sq]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext t; by_cases ht : t ∈ Set.Ioc θ To
    · have htIcc : t ∈ Set.Icc θ To := Set.Ioc_subset_Icc_self ht
      by_cases htτ : t ≤ τ ω
      · simp [ht, htτ, show t ∈ Set.Ioc θ (τ ω) from ⟨ht.1, htτ⟩, htIcc.1, htIcc.2, g_sq]
      · simp [ht, htτ, show t ∉ Set.Ioc θ (τ ω) from fun h ↦ htτ h.2]
    · simp [ht, show t ∉ Set.Ioc θ (τ ω) from fun h ↦ ht ⟨h.1, h.2.trans (hτ_bds ω).2⟩]
  have hν_fin : IsFiniteMeasure (volume.restrict (Set.Ioc θ To)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hlhs_meas : Measurable lhs := by
    rw [hlhs_eq]
    exact hG_meas.stronglyMeasurable.integral_prod_left'.measurable
  have hC_sq0 : 0 ≤ C_sq := (abs_nonneg _).trans (hC_sq θ default)
  have hlhs_int : Integrable lhs μ :=
    Integrable.of_bound hlhs_meas.aestronglyMeasurable
      (C_sq * (volume.restrict (Set.Ioc θ To)).real Set.univ) (ae_of_all _ fun ω ↦ by
        rw [hlhs_eq]
        refine norm_integral_le_of_norm_le_const (C := C_sq) (ae_of_all _ fun t ↦ ?_)
        dsimp only [G_sq]; split_ifs with h1 h2
        · simpa [Real.norm_eq_abs, h2] using hC_sq t (reverseProcessPre T M f t ω)
        · simp [hC_sq0]
        · simp [hC_sq0])
  let rhs_fn : (Fin n → Bool) → ℝ := fun x ↦ ((kappa a - 1) / Real.log (kappa a)) *
    (max 0 (ℓ - revLogDensity T θ f x) + 1 + Real.log (kappa a))
  have hrhs_eq : rhs = fun ω ↦ rhs_fn (reverseProcess T M f θ ω) := rfl
  have hrhs_meas : Measurable[revFiltration n M θ] rhs := by
    let _ : MeasurableSpace (CubePoissonSpace n) := revFiltration n M θ
    rw [hrhs_eq]
    exact (Measurable.of_discrete : Measurable rhs_fn).comp
      (measurable_reverseProcess_revFiltration T M f θ)
  have hrhs_int : Integrable rhs μ := by
    rw [hrhs_eq]; exact integrable_comp_finite μ hVθ_meas rhs_fn
  have hce_meas : Measurable[revFiltration n M θ] (μ[lhs | revFiltration n M θ]) :=
    (stronglyMeasurable_condExp (f := lhs)).measurable
  let A : Set (CubePoissonSpace n) := {ω | rhs ω < μ[lhs | revFiltration n M θ] ω}
  have hA : MeasurableSet[revFiltration n M θ] A := measurableSet_lt hrhs_meas hce_meas
  have hdiff_int : Integrable (fun ω ↦ μ[lhs | revFiltration n M θ] ω - rhs ω) μ :=
    (integrable_condExp (f := lhs)).sub hrhs_int
  have hset_le : ∫ ω in A, (μ[lhs | revFiltration n M θ] ω - rhs ω) ∂μ ≤ 0 := by
    rw [integral_sub (integrable_condExp (f := lhs)).integrableOn hrhs_int.integrableOn,
      setIntegral_condExp ((revFiltration n M).le θ) hlhs_int hA]
    have h1 := stopped_score_energy_le μ₀ ha0 ha1 hT hθ0 hθTo hM hf ℓ hA
    have hintτ := integrable_stopped_eval μ τ hτ_meas hτ_bds (reverseProcess T M f) hV_meas
      (fun s x ↦ revLogDensity T s f x) (fun x ↦ continuousOn_iff_continuous_domRestrict.mpr
        (continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
          ContinuousAt.comp (g := fun t ↦ revLogDensity T t f x) (f := Subtype.val)
            (hasDerivAt_revLogDensity hf (hs.2.trans hToT.le) x).continuousAt
            continuousAt_subtype_val))
    have hintθ : Integrable (fun ω ↦ revLogDensity T θ f (reverseProcess T M f θ ω)) μ :=
      integrable_comp_finite μ hVθ_meas _
    have h2 : (∫ ω in A, (revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
        revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ) ≤
        ∫ ω in A, (max 0 (ℓ - revLogDensity T θ f (reverseProcess T M f θ ω)) + 1 +
          Real.log (kappa a)) ∂μ := by
      refine integral_mono_ae (hintτ.sub hintθ).integrableOn
        (integrable_comp_finite μ hVθ_meas
          (fun x ↦ max 0 (ℓ - revLogDensity T θ f x) + 1 + Real.log (kappa a))).integrableOn ?_
      filter_upwards [ae_restrict_of_ae (ae_hasDistinctJumpTimes μ₀ T M)] with ω hd
      exact revLogDensity_revStoppingTime_sub_le ha0 ha1 hT hθTo hf ℓ ω hd
    have hcalc := calc ∫ ω in A, lhs ω ∂μ
        ≤ ((kappa a - 1) / Real.log (kappa a)) *
            ∫ ω in A, (revLogDensity T (τ ω) f (reverseProcess T M f (τ ω) ω) -
              revLogDensity T θ f (reverseProcess T M f θ ω)) ∂μ := h1
      _ ≤ ((kappa a - 1) / Real.log (kappa a)) *
            ∫ ω in A, (max 0 (ℓ - revLogDensity T θ f (reverseProcess T M f θ ω)) + 1 +
              Real.log (kappa a)) ∂μ :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hksub.le hlogk.le)
      _ = ∫ ω in A, rhs ω ∂μ := by rw [← integral_const_mul]
    linarith
  rw [EventuallyLE, ae_iff]
  by_contra hne
  have hpos_meas : 0 <
      μ (Function.support (fun ω ↦ μ[lhs | revFiltration n M θ] ω - rhs ω) ∩ A) := by
    have heq : Function.support (fun ω ↦ μ[lhs | revFiltration n M θ] ω - rhs ω) ∩ A = A := by
      ext ω; simp only [Set.mem_inter_iff, Function.mem_support, A, Set.mem_ofPred_eq, sub_ne_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
    rw [heq, pos_iff_ne_zero]
    convert hne using 2
    ext ω; simp only [A, Set.mem_ofPred_eq, not_le]; rfl
  exact ((setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem ((revFiltration n M).le θ A hA) fun ω hω ↦
      sub_nonneg.mpr hω.le) hdiff_int.integrableOn).mpr hpos_meas).not_ge hset_le

end StoppingTimeAndScoreEnergy

end Papers.arxiv_2608_15515
