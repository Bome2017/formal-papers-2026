module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.TiltedCalculus

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional and Joint Tilted Entropy Calculus and Variational Exponents

Single-type conditional and averaged joint tilted entropy calculus (monotonicity, strict
antitonicity, continuity on $(0, \infty)$, boundary limits as $\lambda \to 0^+$ and
$\lambda \to \infty$, and existence/uniqueness of $\lambda_{h,Q} > 0$ and $\lambda_h > 0$),
variational equivalence between type-ordered and relaxed conditional guesswork exponents, and
Remarks 2–3 from Section 3 of Girish–Motter–Telatar (`arXiv:2608.17949v1`), proved under sharp
support-containment hypotheses (`SuppLe`, `CondSuppLe`) without full-support restrictions.
All results depend only on standard Lean axioms.

## Source correspondence

In `main.tex` (`arXiv:2608.17949v1`):
- Section 3 (`\label{thm: single_cond_exponent}`, Remarks 2–3):
  conditional and joint tilted entropy calculus, variational equivalence, symmetric channel
  collapse, and two-stage marginal averaging decomposition.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open Filter InformationTheory Set

namespace Papers.arxiv_2608_17949

private lemma sInf_exp_eq_ite {ι : Type*} {supp feat : ι → Prop} {d : ι → ℝ} {x₀ x₁ : ι}
    {cond : Prop} [Decidable cond] (hd0 : d x₀ = 0) (hd_nn : ∀ x, supp x → 0 ≤ d x)
    (hx₀ : supp x₀) (hx₁ : supp x₁) (hf₀ : ¬cond → feat x₀) (hf₁ : cond → feat x₁)
    (hmin : cond → ∀ x, supp x → feat x → d x₁ ≤ d x) :
    sInf {r : ℝ | ∃ x, supp x ∧ feat x ∧ r = d x} = if cond then d x₁ else 0 := by
  split_ifs with hc
  · exact IsLeast.csInf_eq ⟨⟨x₁, hx₁, hf₁ hc, rfl⟩, fun _ ⟨x, hs, hf, hr⟩ ↦ hr ▸ hmin hc x hs hf⟩
  · exact IsLeast.csInf_eq ⟨⟨x₀, hx₀, hf₀ hc, hd0.symm⟩, fun _ ⟨x, hs, _, hr⟩ ↦ hr ▸ hd_nn x hs⟩

private lemma continuousOn_sum_univ {ι : Type*} [Fintype ι] {s : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i, f i t) s := by
  classical
  suffices ∀ t : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s from this Finset.univ
  intro t; induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma tendsto_sum_univ {ι : Type*} [Fintype ι] {l : Filter ℝ} {f : ι → ℝ → ℝ} {g : ι → ℝ}
    (hf : ∀ i, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun t ↦ ∑ i, f i t) l (nhds (∑ i, g i)) := by
  classical
  suffices ∀ t : Finset ι, Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (nhds (∑ i ∈ t, g i)) from
    this Finset.univ
  intro t; induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma tendsto_sum_univ_zero {ι : Type*} [Fintype ι] {l : Filter ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i, Tendsto (f i) l (nhds 0)) : Tendsto (fun t ↦ ∑ i, f i t) l (nhds 0) := by
  simpa using tendsto_sum_univ hf

private lemma continuousOn_logb_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    (hpos : ∀ lam ∈ Set.Ioi (0 : ℝ), f lam ≠ 0) :
    ContinuousOn (fun lam : ℝ ↦ Real.logb 2 (f lam)) (Set.Ioi 0) := by
  simp_rw [Real.logb]; exact (hf.log hpos).div_const _

private lemma tendsto_rpow_atTop_of_pos_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun lam : ℝ ↦ r ^ lam) atTop (nhds 0) := by
  have heq : (fun lam : ℝ ↦ r ^ lam) = fun lam : ℝ ↦ Real.exp (Real.log r * lam) := by
    ext lam; exact Real.rpow_def_of_pos hr0 lam
  rw [heq]; exact Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (Real.log_neg hr0 hr1) tendsto_id)

private lemma existsUnique_pos_eq_of_strictAntiOn {f : ℝ → ℝ} {L h : ℝ}
    (hanti : StrictAntiOn f (Set.Ioi 0)) (hcont : ContinuousOn f (Set.Ioi 0))
    (hzero : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (htop : Tendsto f atTop (nhds 0)) (hh0 : 0 < h) (hh1 : h < L) :
    ∃! lam : ℝ, 0 < lam ∧ f lam = h := by
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((hzero.eventually (lt_mem_nhds hh1)).and self_mem_nhdsWithin).exists
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.eventually (gt_mem_nhds hh0))
  have hsub : Set.Icc a (max M (a + 1)) ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨lam, hlam, hlam_eq⟩ := intermediate_value_Icc' (by linarith [le_max_right M (a + 1)])
    (hcont.mono hsub) ⟨(hM _ (le_max_left M (a + 1))).le, ha_gt.le⟩
  exact ⟨lam, ⟨hsub hlam, hlam_eq⟩, fun lam' ⟨h1, h2⟩ ↦
    hanti.injOn h1 (hsub hlam) (h2.trans hlam_eq.symm)⟩

private lemma lt_one_of_anti {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) {lam : ℝ}
    (h0 : 0 < lam) (hlt : f 1 < f lam) : lam < 1 := by
  by_contra! hge; exact not_le_of_gt hlt (hf (Set.mem_Ioi.mpr zero_lt_one) h0 hge)
private lemma one_lt_of_anti {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Ioi 0)) {lam : ℝ}
    (h0 : 0 < lam) (hlt : f lam < f 1) : 1 < lam := by
  by_contra! hle; exact not_le_of_gt hlt (hf h0 (Set.mem_Ioi.mpr zero_lt_one) hle)
private lemma two_le_pmfSupportCard_of_pos_logb {α : Type*} [Fintype α] {P : PMF α}
    (hpos : 0 < Real.logb 2 (pmfSupportCard P)) : 2 ≤ pmfSupportCard P := by
  have h1 := pmfSupportCard_pos P
  by_contra hlt; have heq : pmfSupportCard P = 1 := by omega
  rw [heq, Nat.cast_one, Real.logb_one] at hpos; exact lt_irrefl 0 hpos

/-! ### 4. Single-type conditional tilted calculus and variational equivalence -/

section SingleCondTiltedCalculus

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Maximum achievable conditional entropy $\sum_y Q_Y(y) \log_2 |\mathrm{supp}(W(\cdot \mid y))|$.
-/
def maxCondEntropy2 (W : β → PMF α) (Q_Y : PMF β) : ℝ :=
  ∑ y : β, (Q_Y y).toReal * Real.logb 2 (pmfSupportCard (W y))
/-- Definitional unfolding of `maxCondEntropy2`. -/
lemma maxCondEntropy2_def (W : β → PMF α) (Q_Y : PMF β) :
    maxCondEntropy2 W Q_Y = ∑ y : β, (Q_Y y).toReal * Real.logb 2 (pmfSupportCard (W y)) := by rfl

private lemma exists_fiber_card_ge_two_of_maxCondEntropy2_pos {W : β → PMF α} {Q_Y : PMF β}
    (hpos : 0 < maxCondEntropy2 W Q_Y) : ∃ y₀ : β, Q_Y y₀ ≠ 0 ∧ 2 ≤ pmfSupportCard (W y₀) := by
  by_contra! hall
  have hzero : maxCondEntropy2 W Q_Y = 0 := by
    rw [maxCondEntropy2_def]; refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : Q_Y y = 0
    · simp [hy]
    · have := hall y hy; have := pmfSupportCard_pos (W y)
      have heq : pmfSupportCard (W y) = 1 := by omega
      simp [heq]
  linarith

/-- Continuity of $\lambda \mapsto D(W^{(\lambda)} \Vert W \mid Q_Y)$ on $(0, \infty)$. -/
theorem continuousOn_condKLDiv2_condTiltedPMF (W : β → PMF α) (Q_Y : PMF β) :
    ContinuousOn (fun lam : ℝ ↦ condKLDiv2 (condTiltedPMF W lam) W Q_Y) (Set.Ioi 0) := by
  simp_rw [condKLDiv2_def, condTiltedPMF_apply]
  exact continuousOn_sum_univ fun y ↦ continuousOn_const.mul (continuousOn_pmfKLDiv2_tiltedPMF _)

/-- Strict antitonicity of $\lambda \mapsto H(W^{(\lambda)} \Vert W \mid Q_Y)$ on $(0, \infty)$. -/
theorem strictAntiOn_condCrossEntropy2_condTiltedPMF_of_unique_max {W : β → PMF α} {Q_Y : PMF β}
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (hpos : 0 < maxCondEntropy2 W Q_Y) :
    StrictAntiOn (fun lam : ℝ ↦ condCrossEntropy2 (condTiltedPMF W lam) W Q_Y) (Set.Ioi 0) := by
  obtain ⟨y₀, hy₀, hcard₀⟩ := exists_fiber_card_ge_two_of_maxCondEntropy2_pos hpos
  obtain ⟨_, hx₀⟩ := huniq y₀; intro a h1 b h2 hlt
  simp only [condCrossEntropy2_def, condTiltedPMF_apply]
  exact Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_pmfCrossEntropy2_tiltedPMF (W y) h1 h2 hlt.le) ENNReal.toReal_nonneg)
    ⟨y₀, Finset.mem_univ y₀, mul_lt_mul_of_pos_left
      (strictAntiOn_pmfCrossEntropy2_tiltedPMF_of_unique_max hx₀ hcard₀ h1 h2 hlt)
      (ENNReal.toReal_pos hy₀ (Q_Y.apply_ne_top y₀))⟩

variable [Nonempty α]

/-- Antitonicity of $\lambda \mapsto H_{Q_Y W^{(\lambda)}}(X \mid Y)$ on $(0, \infty)$. -/
theorem antitoneOn_condEntropy2_condTiltedPMF (W : β → PMF α) (Q_Y : PMF β) :
    AntitoneOn (fun lam : ℝ ↦ condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)))
      (Set.Ioi 0) := by
  intro a h1 b h2 hle; simp only [condEntropy2_jointOfCondPMF, condTiltedPMF_apply]
  exact Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (antitoneOn_pmfEntropy2_tiltedPMF (W y) h1 h2 hle)
      ENNReal.toReal_nonneg

/-- Strict antitonicity of $\lambda \mapsto H_{Q_Y W^{(\lambda)}}(X \mid Y)$ on $(0, \infty)$. -/
theorem strictAntiOn_condEntropy2_condTiltedPMF_of_unique_max {W : β → PMF α} {Q_Y : PMF β}
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) (hpos : 0 < maxCondEntropy2 W Q_Y) :
    StrictAntiOn (fun lam : ℝ ↦ condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)))
      (Set.Ioi 0) := by
  obtain ⟨y₀, hy₀, hcard₀⟩ := exists_fiber_card_ge_two_of_maxCondEntropy2_pos hpos
  obtain ⟨_, hx₀⟩ := huniq y₀; intro a h1 b h2 hlt
  simp only [condEntropy2_jointOfCondPMF, condTiltedPMF_apply]
  exact Finset.sum_lt_sum (fun y _ ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_pmfEntropy2_tiltedPMF (W y) h1 h2 hlt.le) ENNReal.toReal_nonneg)
    ⟨y₀, Finset.mem_univ y₀, mul_lt_mul_of_pos_left
      (strictAntiOn_pmfEntropy2_tiltedPMF_of_unique_max hx₀ hcard₀ h1 h2 hlt)
      (ENNReal.toReal_pos hy₀ (Q_Y.apply_ne_top y₀))⟩

/-- Continuity of $\lambda \mapsto H_{Q_Y W^{(\lambda)}}(X \mid Y)$ on $(0, \infty)$. -/
theorem continuousOn_condEntropy2_condTiltedPMF (W : β → PMF α) (Q_Y : PMF β) :
    ContinuousOn (fun lam : ℝ ↦ condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)))
      (Set.Ioi 0) := by
  simp_rw [condEntropy2_jointOfCondPMF, condTiltedPMF_apply]
  exact continuousOn_sum_univ fun y ↦ continuousOn_const.mul (continuousOn_pmfEntropy2_tiltedPMF _)

/-- As $\lambda \to 0^+$, $H_{Q_Y W^{(\lambda)}}(X \mid Y) \to \mathrm{maxCondEntropy2}(W, Q_Y)$.
-/
theorem tendsto_condEntropy2_condTiltedPMF_nhdsWithin_zero (W : β → PMF α) (Q_Y : PMF β) :
    Tendsto (fun lam : ℝ ↦ condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (maxCondEntropy2 W Q_Y)) := by
  simp_rw [condEntropy2_jointOfCondPMF, condTiltedPMF_apply, maxCondEntropy2_def]
  exact tendsto_sum_univ fun y ↦
    tendsto_const_nhds.mul (tendsto_pmfEntropy2_tiltedPMF_nhdsWithin_zero (W y))

/-- Under fiberwise unique maximizers,
$\lim_{\lambda \to \infty} H_{Q_Y W^{(\lambda)}}(X \mid Y) = 0$. -/
theorem tendsto_condEntropy2_condTiltedPMF_atTop {W : β → PMF α} (Q_Y : PMF β)
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) :
    Tendsto (fun lam : ℝ ↦ condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)))
      atTop (nhds 0) := by
  simp_rw [condEntropy2_jointOfCondPMF, condTiltedPMF_apply]
  refine tendsto_sum_univ_zero fun y ↦ ?_
  obtain ⟨_, hx₀⟩ := huniq y
  simpa using tendsto_const_nhds.mul (tendsto_pmfEntropy2_tiltedPMF_atTop hx₀)

/-- Existence and uniqueness of $\lambda_{h, Q_Y} > 0$ solving
$H_{Q_Y W^{(\lambda)}}(X \mid Y) = h$. -/
theorem existsUnique_pos_condEntropy2_condTiltedPMF_eq {W : β → PMF α} {Q_Y : PMF β}
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < maxCondEntropy2 W Q_Y) :
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) = h :=
  existsUnique_pos_eq_of_strictAntiOn
    (strictAntiOn_condEntropy2_condTiltedPMF_of_unique_max huniq (hh0.trans hh1))
    (continuousOn_condEntropy2_condTiltedPMF W Q_Y)
    (tendsto_condEntropy2_condTiltedPMF_nhdsWithin_zero W Q_Y)
    (tendsto_condEntropy2_condTiltedPMF_atTop Q_Y huniq) hh0 hh1

/-- If $\lambda > 0$ and $H_{Q_Y W}(X \mid Y) < H_{Q_Y W^{(\lambda)}}(X \mid Y)$, then
$\lambda < 1$. -/
theorem lt_one_of_condEntropy2_lt_condTiltedPMF {W : β → PMF α} {Q_Y : PMF β} {lam : ℝ}
    (hlam0 : 0 < lam) (hlt : condEntropy2 (jointOfCondPMF Q_Y W) <
      condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam))) : lam < 1 :=
  lt_one_of_anti (antitoneOn_condEntropy2_condTiltedPMF W Q_Y) hlam0
    (by simpa [condTiltedPMF_one] using hlt)

/-- If $\lambda > 0$ and $H_{Q_Y W^{(\lambda)}}(X \mid Y) < H_{Q_Y W}(X \mid Y)$, then
$1 < \lambda$. -/
theorem one_lt_of_condTiltedPMF_lt_condEntropy2 {W : β → PMF α} {Q_Y : PMF β} {lam : ℝ}
    (hlam0 : 0 < lam) (hlt : condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) <
      condEntropy2 (jointOfCondPMF Q_Y W)) : 1 < lam :=
  one_lt_of_anti (antitoneOn_condEntropy2_condTiltedPMF W Q_Y) hlam0
    (by simpa [condTiltedPMF_one] using hlt)

private lemma le_sSup_condEntropy2_condGuessTypeLe {V W : β → PMF α} {Q_Y : PMF β}
    (hVW : CondSuppLe V W Q_Y) :
    condEntropy2 (jointOfCondPMF Q_Y V) ≤
      sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
        {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' V}) :=
  le_csSup ⟨Real.logb 2 (Fintype.card α),
      by rintro _ ⟨_, _, rfl⟩; exact condEntropy2_le_logb_card _⟩
    ⟨V, ⟨hVW, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩
/-- The supremum conditional entropy over conditional types $V \succeq_{Q_Y} W$ is
$H_{Q_Y W}(X \mid Y)$. -/
theorem sSup_condEntropy2_condGuessTypeLe_self (W : β → PMF α) (Q_Y : PMF β) :
    sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
        {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' W}) =
      condEntropy2 (jointOfCondPMF Q_Y W) := by
  refine le_antisymm
    (csSup_le ⟨_, W, ⟨CondSuppLe_refl W Q_Y, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩ ?_)
    (le_sSup_condEntropy2_condGuessTypeLe (CondSuppLe_refl W Q_Y))
  rintro _ ⟨V', ⟨hV'W, hle⟩, rfl⟩
  rw [condGuessTypeLe_iff, condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hV'W,
    condCrossEntropy2_self] at hle; linarith [condKLDiv2_nonneg_of_support hV'W]
/-- The supremum conditional entropy over conditional types $V \succeq_{Q_Y} W^{(\lambda)}$ is
$H_{Q_Y W^{(\lambda)}}(X \mid Y)$. -/
theorem sSup_condEntropy2_condGuessTypeLe_condTiltedPMF (W : β → PMF α) (Q_Y : PMF β)
    {lam : ℝ} (hlam : 0 < lam) :
    sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
        {V' : β → PMF α | CondSuppLe V' W Q_Y ∧
          condGuessTypeLe W Q_Y V' (condTiltedPMF W lam)}) =
      condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) := by
  refine le_antisymm
    (csSup_le ⟨_, condTiltedPMF W lam,
      ⟨condSuppLe_condTiltedPMF_self W Q_Y hlam.ne', (condGuessTypeLe_iff ..).mpr le_rfl⟩,
      rfl⟩ ?_)
    (le_sSup_condEntropy2_condGuessTypeLe (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne'))
  rintro _ ⟨V', ⟨hV'W, hle⟩, rfl⟩
  linarith [condEntropy2_condTiltedPMF_sub hV'W hlam.ne',
    condKLDiv2_nonneg_of_support (condSuppLe_condTiltedPMF_of_condSuppLe hV'W hlam.ne'),
    mul_nonneg hlam.le (sub_nonneg.mpr ((condGuessTypeLe_iff ..).mp hle))]
private lemma condKLDiv2_condTiltedPMF_le_of_mul_nonneg {V W : β → PMF α} {Q_Y : PMF β}
    (hVW : CondSuppLe V W Q_Y) {lam : ℝ} (hlam : 0 < lam)
    (hent : 0 ≤ (1 - lam) * (condEntropy2 (jointOfCondPMF Q_Y V) -
      condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)))) :
    condKLDiv2 (condTiltedPMF W lam) W Q_Y ≤ condKLDiv2 V W Q_Y := by
  have hid := mul_condKLDiv2_sub_condTiltedPMF hVW hlam.ne'
  have hkl := condKLDiv2_nonneg_of_support (condSuppLe_condTiltedPMF_of_condSuppLe hVW hlam.ne')
  linarith [nonneg_of_mul_nonneg_right (hid.symm ▸ add_nonneg hkl hent) hlam]

/-- **Theorem 1 (Upper tail)**: evaluation of
$e_{X \mid Y}^{>}(h, Q_Y)$. -/
theorem singleCondGuessworkExpGt_eq (W : β → PMF α) (Q_Y : PMF β) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) = h) :
    singleCondGuessworkExpGt W Q_Y h =
      if condEntropy2 (jointOfCondPMF Q_Y W) < h then
        condKLDiv2 (condTiltedPMF W lam) W Q_Y else 0 := by
  rw [singleCondGuessworkExpGt_def]
  refine sInf_exp_eq_ite (condKLDiv2_self W Q_Y) (fun _ ↦ condKLDiv2_nonneg_of_support)
    (CondSuppLe_refl W Q_Y) (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne')
    (fun hle ↦ by rw [sSup_condEntropy2_condGuessTypeLe_self]; exact not_lt.mp hle)
    (fun _ ↦ by rw [sSup_condEntropy2_condGuessTypeLe_condTiltedPMF W Q_Y hlam, hh])
    fun hlt V hVW hV ↦ ?_
  have hlam1 := lt_one_of_condEntropy2_lt_condTiltedPMF hlam (hh ▸ hlt)
  have hsup : sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
        {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' V}) ≤
      h + lam * (condCrossEntropy2 V W Q_Y - condCrossEntropy2 (condTiltedPMF W lam) W Q_Y) := by
    refine csSup_le ⟨_, V, ⟨hVW, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨V', ⟨hV'W, hle⟩, rfl⟩
    linarith [condEntropy2_condTiltedPMF_sub hV'W hlam.ne',
      condKLDiv2_nonneg_of_support (condSuppLe_condTiltedPMF_of_condSuppLe hV'W hlam.ne'),
      mul_le_mul_of_nonneg_left (sub_le_sub_right ((condGuessTypeLe_iff ..).mp hle)
        (condCrossEntropy2 (condTiltedPMF W lam) W Q_Y)) hlam.le]
  have hcross_nn : 0 ≤ condCrossEntropy2 V W Q_Y -
      condCrossEntropy2 (condTiltedPMF W lam) W Q_Y :=
    nonneg_of_mul_nonneg_right (by linarith) hlam
  have hidV := condEntropy2_condTiltedPMF_sub hVW hlam.ne'
  rw [condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hVW,
    condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support
      (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne')] at hidV hcross_nn
  have hklV := condKLDiv2_nonneg_of_support (condSuppLe_condTiltedPMF_of_condSuppLe hVW hlam.ne')
  nlinarith

/-- Equivalence of the upper-tail type-ordered and relaxed single-type conditional exponents. -/
theorem singleCondGuessworkExpGt_eq_singleCondRelaxedExpGt (W : β → PMF α) (Q_Y : PMF β)
    {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) = h) :
    singleCondGuessworkExpGt W Q_Y h = singleCondRelaxedExpGt W Q_Y h := by
  rw [singleCondGuessworkExpGt_eq W Q_Y hlam hh, singleCondRelaxedExpGt_def]; symm
  exact sInf_exp_eq_ite (condKLDiv2_self W Q_Y) (fun _ ↦ condKLDiv2_nonneg_of_support)
    (CondSuppLe_refl W Q_Y) (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne') not_lt.mp
    (fun _ ↦ hh.ge) fun hlt _ hVW hV ↦ condKLDiv2_condTiltedPMF_le_of_mul_nonneg hVW hlam
      (mul_nonneg (sub_nonneg.mpr (lt_one_of_condEntropy2_lt_condTiltedPMF hlam (hh ▸ hlt)).le)
        (sub_nonneg.mpr (hh.symm ▸ hV)))

/-- **Theorem 1 (Lower tail)**: evaluation of
$e_{X \mid Y}^{<}(h, Q_Y)$. -/
theorem singleCondGuessworkExpLt_eq (W : β → PMF α) (Q_Y : PMF β) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) = h) :
    singleCondGuessworkExpLt W Q_Y h =
      if h < condEntropy2 (jointOfCondPMF Q_Y W) then
        condKLDiv2 (condTiltedPMF W lam) W Q_Y else 0 := by
  rw [singleCondGuessworkExpLt_def]
  exact sInf_exp_eq_ite (condKLDiv2_self W Q_Y) (fun _ ↦ condKLDiv2_nonneg_of_support)
    (CondSuppLe_refl W Q_Y) (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne')
    (fun hle ↦ by rw [sSup_condEntropy2_condGuessTypeLe_self]; exact not_lt.mp hle)
    (fun _ ↦ by rw [sSup_condEntropy2_condGuessTypeLe_condTiltedPMF W Q_Y hlam, hh])
    fun hlt _ hVW hV ↦ condKLDiv2_condTiltedPMF_le_of_mul_nonneg hVW hlam
      (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (one_lt_of_condTiltedPMF_lt_condEntropy2 hlam (hh.symm ▸ hlt)).le)
        (sub_nonpos.mpr (hh.symm ▸ (le_sSup_condEntropy2_condGuessTypeLe hVW).trans hV)))

/-- Equivalence of the lower-tail type-ordered and relaxed single-type conditional exponents. -/
theorem singleCondGuessworkExpLt_eq_singleCondRelaxedExpLt (W : β → PMF α) (Q_Y : PMF β)
    {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF W lam)) = h) :
    singleCondGuessworkExpLt W Q_Y h = singleCondRelaxedExpLt W Q_Y h := by
  rw [singleCondGuessworkExpLt_eq W Q_Y hlam hh, singleCondRelaxedExpLt_def]; symm
  exact sInf_exp_eq_ite (condKLDiv2_self W Q_Y) (fun _ ↦ condKLDiv2_nonneg_of_support)
    (CondSuppLe_refl W Q_Y) (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne') not_lt.mp
    (fun _ ↦ hh.le) fun hlt _ hVW hV ↦ condKLDiv2_condTiltedPMF_le_of_mul_nonneg hVW hlam
      (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (one_lt_of_condTiltedPMF_lt_condEntropy2 hlam (hh.symm ▸ hlt)).le)
        (sub_nonpos.mpr (hh.symm ▸ hV)))

end SingleCondTiltedCalculus

/-! ### 5. Joint conditional tilted calculus, Theorem 2, and Remarks 2–3 -/

section JointTiltedCalculus

variable {α β : Type*} [Fintype α] [Fintype β]

private lemma suppLe_tiltedMarginalPMF_of_suppLe {Q_Y P_Y : PMF β} (hQP : SuppLe Q_Y P_Y)
    (W : β → PMF α) (lam : ℝ) : SuppLe Q_Y (tiltedMarginalPMF P_Y W lam) :=
  fun y hy ↦ hQP y ((tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam y).mp hy)
private lemma suppLe_tiltedMarginalPMF_self (P_Y : PMF β) (W : β → PMF α) (lam : ℝ) :
    SuppLe (tiltedMarginalPMF P_Y W lam) P_Y :=
  fun y hy ↦ (tiltedMarginalPMF_apply_eq_zero_iff P_Y W lam y).mpr hy
private lemma continuousOn_tiltedMarginalPartitionPMF (P_Y : PMF β) (W : β → PMF α) :
    ContinuousOn (fun lam : ℝ ↦ tiltedMarginalPartitionPMF P_Y W lam) (Set.Ioi 0) := by
  simp_rw [tiltedMarginalPartitionPMF_def]
  exact continuousOn_sum_univ fun y ↦ continuousOn_const.mul
    ((continuousOn_tiltPartitionPMF (W y)).rpow
      (continuousOn_const.div continuousOn_id fun _ h ↦ (Set.mem_Ioi.mp h).ne')
      fun lam _ ↦ Or.inl (tiltPartitionPMF_pos (W y) lam).ne')
private lemma joint_tilt_kl_nonneg (P_Y : PMF β) (W : β → PMF α) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    0 ≤ pmfKLDiv2 (tiltedMarginalPMF P_Y W a) (tiltedMarginalPMF P_Y W b) ∧
    0 ≤ condKLDiv2 (condTiltedPMF W a) (condTiltedPMF W b) (tiltedMarginalPMF P_Y W a) :=
  ⟨pmfKLDiv2_nonneg_of_support
      (suppLe_tiltedMarginalPMF_of_suppLe (suppLe_tiltedMarginalPMF_self P_Y W a) W b),
    condKLDiv2_nonneg_of_support
      (condSuppLe_condTiltedPMF_of_condSuppLe (condSuppLe_condTiltedPMF_self W _ ha) hb)⟩

/-- Maximum fiber log-support cardinality $\max_{y} \log_2 |\mathrm{supp}(W(\cdot \mid y))|$. -/
def maxFiberLogSupportCard [Nonempty β] (W : β → PMF α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y : β ↦ Real.logb 2 (pmfSupportCard (W y)))
/-- Definitional unfolding of `maxFiberLogSupportCard`. -/
lemma maxFiberLogSupportCard_def [Nonempty β] (W : β → PMF α) : maxFiberLogSupportCard W =
    Finset.univ.sup' Finset.univ_nonempty (fun y : β ↦ Real.logb 2 (pmfSupportCard (W y))) := by
  rfl

/-- **Remark 2**: constant fiber partition function implies $Q_{Y, \lambda} = P_Y$. -/
theorem tiltedMarginalPMF_eq_self_of_const_tiltPartition {P_Y : PMF β} {W : β → PMF α} {lam : ℝ}
    (hsym : ∀ y₁ y₂ : β, tiltPartitionPMF (W y₁) lam = tiltPartitionPMF (W y₂) lam) :
    tiltedMarginalPMF P_Y W lam = P_Y := by
  ext y; rw [tiltedMarginalPMF_apply, tiltedMarginalPartitionPMF_def]
  have hsum : ∑ y' : β, (P_Y y').toReal * (tiltPartitionPMF (W y') lam) ^ (1 / lam) =
      (tiltPartitionPMF (W y) lam) ^ (1 / lam) := by
    rw [Finset.sum_congr rfl fun y' _ ↦ by rw [hsym y' y], ← Finset.sum_mul,
      P_Y.sum_toReal_eq_one, one_mul]
  rw [hsum, mul_div_cancel_right₀ _
    (Real.rpow_pos_of_pos (tiltPartitionPMF_pos (W y) lam) _).ne',
    ENNReal.ofReal_toReal (P_Y.apply_ne_top y)]

/-- **Remark 2**: KL divergence collapse under constant fiber partition function. -/
theorem pmfKLDiv2_jointTiltedPMF_eq_condKLDiv2_of_const_tiltPartition (P_Y : PMF β)
    (W : β → PMF α) {lam : ℝ} (hlam : lam ≠ 0)
    (hsym : ∀ y₁ y₂ : β, tiltPartitionPMF (W y₁) lam = tiltPartitionPMF (W y₂) lam) :
    pmfKLDiv2 (jointTiltedPMF P_Y W lam) (jointOfCondPMF P_Y W) =
      condKLDiv2 (condTiltedPMF W lam) W P_Y := by
  rw [jointTiltedPMF_def, tiltedMarginalPMF_eq_self_of_const_tiltPartition hsym,
    pmfKLDiv2_jointOfCondPMF_of_support (SuppLe_refl P_Y)
      (condSuppLe_condTiltedPMF_self W P_Y hlam), pmfKLDiv2_self, zero_add]

variable [Nonempty α]

private lemma sub_div_mul_condEntropy2_jointTiltedPMF_sub (P_Y : PMF β) (W : β → PMF α)
    {a b : ℝ} (h1 : a ≠ 0) (h2 : b ≠ 0) :
    ((b - a) / (a * b)) *
        (condEntropy2 (jointTiltedPMF P_Y W a) - condEntropy2 (jointTiltedPMF P_Y W b)) =
      pmfKLDiv2 (tiltedMarginalPMF P_Y W b) (tiltedMarginalPMF P_Y W a) +
        (1 / a) * condKLDiv2 (condTiltedPMF W b) (condTiltedPMF W a) (tiltedMarginalPMF P_Y W b) +
      pmfKLDiv2 (tiltedMarginalPMF P_Y W a) (tiltedMarginalPMF P_Y W b) +
        (1 / b) * condKLDiv2 (condTiltedPMF W a) (condTiltedPMF W b) (tiltedMarginalPMF P_Y W a)
          := by
  have h12 := pmfKLDiv2_jointOfCondPMF_sub_jointTiltedPMF
    (suppLe_tiltedMarginalPMF_self P_Y W b) (condSuppLe_condTiltedPMF_self W _ h2) h1
  have h21 := pmfKLDiv2_jointOfCondPMF_sub_jointTiltedPMF
    (suppLe_tiltedMarginalPMF_self P_Y W a) (condSuppLe_condTiltedPMF_self W _ h1) h2
  simp only [← jointTiltedPMF_def] at h12 h21
  have hcoef : (1 - a) / a - (1 - b) / b = (b - a) / (a * b) := by field_simp; ring
  rw [← hcoef]; linear_combination h12 + h21

/-- Antitonicity of $\lambda \mapsto H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y)$ on $(0, \infty)$.
-/
theorem antitoneOn_condEntropy2_jointTiltedPMF (P_Y : PMF β) (W : β → PMF α) :
    AntitoneOn (fun lam : ℝ ↦ condEntropy2 (jointTiltedPMF P_Y W lam)) (Set.Ioi 0) := by
  intro a ha b hb hle; rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 : 0 < a := ha; have h2 : 0 < b := hb
    have ⟨hM1, hC1⟩ := joint_tilt_kl_nonneg P_Y W h2.ne' h1.ne'
    have ⟨hM2, hC2⟩ := joint_tilt_kl_nonneg P_Y W h1.ne' h2.ne'
    have hprod : 0 ≤ ((b - a) / (a * b)) *
        (condEntropy2 (jointTiltedPMF P_Y W a) - condEntropy2 (jointTiltedPMF P_Y W b)) := by
      rw [sub_div_mul_condEntropy2_jointTiltedPMF_sub P_Y W h1.ne' h2.ne']
      linarith [mul_nonneg (one_div_nonneg.mpr h1.le) hC1,
        mul_nonneg (one_div_nonneg.mpr h2.le) hC2]
    linarith [nonneg_of_mul_nonneg_right hprod (div_pos (sub_pos.mpr hlt) (mul_pos h1 h2))]

/-- Continuity of $\lambda \mapsto H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y)$ on $(0, \infty)$. -/
theorem continuousOn_condEntropy2_jointTiltedPMF (P_Y : PMF β) (W : β → PMF α) :
    ContinuousOn (fun lam : ℝ ↦ condEntropy2 (jointTiltedPMF P_Y W lam)) (Set.Ioi 0) := by
  simp_rw [jointTiltedPMF_def, condEntropy2_jointOfCondPMF, toReal_tiltedMarginalPMF_apply,
    condTiltedPMF_apply]
  exact continuousOn_sum_univ fun y ↦
    ((continuousOn_const.mul ((continuousOn_tiltPartitionPMF (W y)).rpow
        (continuousOn_const.div continuousOn_id fun _ h ↦ (Set.mem_Ioi.mp h).ne')
        fun lam _ ↦ Or.inl (tiltPartitionPMF_pos (W y) lam).ne')).div
      (continuousOn_tiltedMarginalPartitionPMF P_Y W)
      fun lam _ ↦ (tiltedMarginalPartitionPMF_pos P_Y W lam).ne').mul
    (continuousOn_pmfEntropy2_tiltedPMF _)

/-- Continuity of $\lambda \mapsto D(Q_{Y, \lambda} W^{(\lambda)} \Vert P_Y W)$ on $(0, \infty)$.
-/
theorem continuousOn_pmfKLDiv2_jointTiltedPMF (P_Y : PMF β) (W : β → PMF α) :
    ContinuousOn (fun lam : ℝ ↦ pmfKLDiv2 (jointTiltedPMF P_Y W lam) (jointOfCondPMF P_Y W))
      (Set.Ioi 0) :=
  ContinuousOn.congr ((((continuousOn_const.sub continuousOn_id).div continuousOn_id
      fun _ h ↦ (Set.mem_Ioi.mp h).ne').mul (continuousOn_condEntropy2_jointTiltedPMF P_Y W)).sub
    (continuousOn_logb_pos (continuousOn_tiltedMarginalPartitionPMF P_Y W)
      fun lam _ ↦ (tiltedMarginalPartitionPMF_pos P_Y W lam).ne'))
    fun _ hlam ↦ pmfKLDiv2_jointTiltedPMF_eq P_Y W (Set.mem_Ioi.mp hlam).ne'

/-- Under fiberwise unique maximizers,
$\lim_{\lambda \to \infty} H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y) = 0$. -/
theorem tendsto_condEntropy2_jointTiltedPMF_atTop (P_Y : PMF β) {W : β → PMF α}
    (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀) :
    Tendsto (fun lam : ℝ ↦ condEntropy2 (jointTiltedPMF P_Y W lam)) atTop (nhds 0) := by
  simp_rw [jointTiltedPMF_def, condEntropy2_jointOfCondPMF, condTiltedPMF_apply]
  refine tendsto_sum_univ_zero fun y ↦ ?_
  obtain ⟨_, hx₀⟩ := huniq y
  refine squeeze_zero (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfEntropy2_nonneg _))
    (fun lam ↦ ?_) (tendsto_pmfEntropy2_tiltedPMF_atTop hx₀)
  have hle1 : (tiltedMarginalPMF P_Y W lam y).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ y)
  simpa using mul_le_mul_of_nonneg_right hle1 (pmfEntropy2_nonneg _)

/-- If $\lambda > 0$ and $H_{P_Y W}(X \mid Y) < H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y)$, then
$\lambda < 1$. -/
theorem lt_one_of_condEntropy2_lt_jointTiltedPMF {P_Y : PMF β} {W : β → PMF α} {lam : ℝ}
    (hlam0 : 0 < lam)
    (hlt : condEntropy2 (jointOfCondPMF P_Y W) < condEntropy2 (jointTiltedPMF P_Y W lam)) :
    lam < 1 :=
  lt_one_of_anti (antitoneOn_condEntropy2_jointTiltedPMF P_Y W) hlam0
    (by simpa [jointTiltedPMF_one] using hlt)

/-- If $\lambda > 0$ and $H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y) < H_{P_Y W}(X \mid Y)$, then
$1 < \lambda$. -/
theorem one_lt_of_jointTiltedPMF_lt_condEntropy2 {P_Y : PMF β} {W : β → PMF α} {lam : ℝ}
    (hlam0 : 0 < lam)
    (hlt : condEntropy2 (jointTiltedPMF P_Y W lam) < condEntropy2 (jointOfCondPMF P_Y W)) :
    1 < lam :=
  one_lt_of_anti (antitoneOn_condEntropy2_jointTiltedPMF P_Y W) hlam0
    (by simpa [jointTiltedPMF_one] using hlt)

section NonemptySecondFactor

variable [Nonempty β]

/-- Strict antitonicity of $\lambda \mapsto H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y)$ on
$(0, \infty)$. -/
theorem strictAntiOn_condEntropy2_jointTiltedPMF_of_unique_max {P_Y : PMF β} {W : β → PMF α}
    (hPY : ∀ y, P_Y y ≠ 0) (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀)
    (hpos : 0 < maxFiberLogSupportCard W) :
    StrictAntiOn (fun lam : ℝ ↦ condEntropy2 (jointTiltedPMF P_Y W lam)) (Set.Ioi 0) := by
  rw [maxFiberLogSupportCard_def] at hpos
  obtain ⟨y₀, _, hy₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun y : β ↦ Real.logb 2 (pmfSupportCard (W y)))
  have hcard₀ := two_le_pmfSupportCard_of_pos_logb (hy₀_eq ▸ hpos)
  obtain ⟨_, hx₀⟩ := huniq y₀; intro a ha b hb hlt; have h1 : 0 < a := ha; have h2 : 0 < b := hb
  have ⟨hM1, _⟩ := joint_tilt_kl_nonneg P_Y W h2.ne' h1.ne'
  have ⟨hM2, hC2⟩ := joint_tilt_kl_nonneg P_Y W h1.ne' h2.ne'
  have hsuppC1 := condSuppLe_condTiltedPMF_of_condSuppLe
    (condSuppLe_condTiltedPMF_self W (tiltedMarginalPMF P_Y W b) h2.ne') h1.ne'
  have hC1_pos : 0 < condKLDiv2 (condTiltedPMF W b) (condTiltedPMF W a)
      (tiltedMarginalPMF P_Y W b) :=
    lt_of_le_of_ne (condKLDiv2_nonneg_of_support hsuppC1) (Ne.symm fun h0 ↦
      tiltedPMF_ne_of_ne_of_unique_max hx₀ hcard₀ hlt.ne'
        ((condKLDiv2_eq_zero_iff_of_support hsuppC1).mp h0 y₀
          (tiltedMarginalPMF_apply_ne_zero hPY W b y₀)))
  have hprod : 0 < ((b - a) / (a * b)) *
      (condEntropy2 (jointTiltedPMF P_Y W a) - condEntropy2 (jointTiltedPMF P_Y W b)) := by
    rw [sub_div_mul_condEntropy2_jointTiltedPMF_sub P_Y W h1.ne' h2.ne']
    linarith [mul_pos (one_div_pos.mpr h1) hC1_pos, mul_nonneg (one_div_nonneg.mpr h2.le) hC2]
  linarith [pos_of_mul_pos_right hprod (div_pos (sub_pos.mpr hlt) (mul_pos h1 h2)).le]

/-- **Theorem 2 $\lambda \to 0^+$ limit**: when $P_Y$ has full support,
$\lim_{\lambda \to 0^+} H_{Q_{Y, \lambda} W^{(\lambda)}}(X \mid Y) =
\mathrm{maxFiberLogSupportCard}(W)$. -/
theorem tendsto_condEntropy2_jointTiltedPMF_nhdsWithin_zero {P_Y : PMF β} (hPY : ∀ y, P_Y y ≠ 0)
    (W : β → PMF α) :
    Tendsto (fun lam : ℝ ↦ condEntropy2 (jointTiltedPMF P_Y W lam))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (maxFiberLogSupportCard W)) := by
  set M : ℕ := Finset.univ.sup' Finset.univ_nonempty (fun y : β ↦ pmfSupportCard (W y))
  obtain ⟨y_max, _, hy_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun y : β ↦ pmfSupportCard (W y))
  change M = pmfSupportCard (W y_max) at hy_max
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    rw [hy_max]; exact Nat.cast_pos.mpr (pmfSupportCard_pos (W y_max))
  have hmax_eq : maxFiberLogSupportCard W = Real.logb 2 M := by
    rw [maxFiberLogSupportCard_def]
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ Real.logb_le_logb_of_le one_lt_two
      (Nat.cast_pos.mpr (pmfSupportCard_pos (W y)))
      (Nat.cast_le.mpr (Finset.le_sup' (f := fun y ↦ pmfSupportCard (W y)) (Finset.mem_univ y)))) ?_
    rw [hy_max]
    exact Finset.le_sup' (f := fun y ↦ Real.logb 2 (pmfSupportCard (W y))) (Finset.mem_univ y_max)
  have hsub_zero : ∀ y : β, pmfSupportCard (W y) < M →
      Tendsto (fun lam : ℝ ↦ (tiltedMarginalPMF P_Y W lam y).toReal)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun y hltM ↦ by
    let r : ℝ := (pmfSupportCard (W y) : ℝ) / (M : ℝ); let c : ℝ := (r + 1) / 2
    have hr0 : 0 < r := div_pos (Nat.cast_pos.mpr (pmfSupportCard_pos (W y))) hM_pos
    have hr1 : r < 1 := (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr hltM)
    have hratio : Tendsto (fun lam : ℝ ↦ tiltPartitionPMF (W y) lam /
        tiltPartitionPMF (W y_max) lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds r) := by
      have htm := tendsto_tiltPartitionPMF_nhdsWithin_zero (W y_max); rw [← hy_max] at htm
      exact (tendsto_tiltPartitionPMF_nhdsWithin_zero (W y)).div htm hM_pos.ne'
    have hpy_max := ENNReal.toReal_pos (hPY y_max) (P_Y.apply_ne_top y_max)
    have hbound_lim : Tendsto (fun lam : ℝ ↦ ((P_Y y).toReal / (P_Y y_max).toReal) * c ^ (1 / lam))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_atTop_of_pos_of_lt_one (by dsimp [c]; linarith)
          (by dsimp [c]; linarith)).comp
          (by convert tendsto_inv_nhdsGT_zero (𝕜 := ℝ) using 1; ext x; exact one_div x))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hbound_lim
    filter_upwards [hratio.eventually (gt_mem_nhds (by dsimp [c]; linarith : r < c)),
      self_mem_nhdsWithin] with lam hltc hlam
    have hZ_le : (P_Y y_max).toReal * (tiltPartitionPMF (W y_max) lam) ^ (1 / lam) ≤
        tiltedMarginalPartitionPMF P_Y W lam := by
      rw [tiltedMarginalPartitionPMF_def]
      exact Finset.single_le_sum (fun y' _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (tiltPartitionPMF_pos (W y') lam).le _)) (Finset.mem_univ y_max)
    rw [toReal_tiltedMarginalPMF_apply]
    calc _ ≤ (P_Y y).toReal * (tiltPartitionPMF (W y) lam) ^ (1 / lam) /
            ((P_Y y_max).toReal * (tiltPartitionPMF (W y_max) lam) ^ (1 / lam)) :=
          div_le_div_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg
            (Real.rpow_nonneg (tiltPartitionPMF_pos (W y) lam).le _))
            (mul_pos hpy_max (Real.rpow_pos_of_pos (tiltPartitionPMF_pos _ lam) _)) hZ_le
      _ = ((P_Y y).toReal / (P_Y y_max).toReal) *
            (tiltPartitionPMF (W y) lam / tiltPartitionPMF (W y_max) lam) ^ (1 / lam) := by
          rw [Real.div_rpow (tiltPartitionPMF_pos _ lam).le (tiltPartitionPMF_pos _ lam).le,
            mul_div_mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_pos (tiltPartitionPMF_pos _ lam)
            (tiltPartitionPMF_pos _ lam)).le hltc.le (one_div_nonneg.mpr (Set.mem_Ioi.mp hlam).le))
          (div_nonneg ENNReal.toReal_nonneg hpy_max.le)
  rw [hmax_eq]
  have hdiff : Tendsto (fun lam : ℝ ↦ condEntropy2 (jointTiltedPMF P_Y W lam) - Real.logb 2 M)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hfun : (fun lam : ℝ ↦ condEntropy2 (jointTiltedPMF P_Y W lam) - Real.logb 2 M) =
        fun lam : ℝ ↦ ∑ y : β, (tiltedMarginalPMF P_Y W lam y).toReal *
          (pmfEntropy2 (tiltedPMF (W y) lam) - Real.logb 2 M) := by
      ext lam
      simp_rw [jointTiltedPMF_def, condEntropy2_jointOfCondPMF, condTiltedPMF_apply, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, (tiltedMarginalPMF P_Y W lam).sum_toReal_eq_one,
        one_mul]
    rw [hfun]; refine tendsto_sum_univ_zero fun y ↦ ?_
    rcases eq_or_lt_of_le (Finset.le_sup' (f := fun y : β ↦ pmfSupportCard (W y))
        (Finset.mem_univ y)) with heqM | hltM
    · change pmfSupportCard (W y) = M at heqM
      have hEnt : Tendsto (fun lam : ℝ ↦ pmfEntropy2 (tiltedPMF (W y) lam) - Real.logb 2 M)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [heqM] using
          (tendsto_pmfEntropy2_tiltedPMF_nhdsWithin_zero (W y)).sub_const (Real.logb 2 M)
      refine squeeze_zero_norm (fun lam ↦ ?_) (by simpa using hEnt.norm)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle1 : (tiltedMarginalPMF P_Y W lam y).toReal ≤ 1 := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ y)
      simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
    · simpa using (hsub_zero y hltM).mul
        ((tendsto_pmfEntropy2_tiltedPMF_nhdsWithin_zero (W y)).sub_const (Real.logb 2 M))
  simpa using hdiff.add_const (Real.logb 2 M)

/-- Existence and uniqueness of $\lambda_h > 0$ solving
$H_{Q_{Y, \lambda_h} W^{(\lambda_h)}}(X \mid Y) = h$. -/
theorem existsUnique_pos_condEntropy2_jointTiltedPMF_eq {P_Y : PMF β} {W : β → PMF α}
    (hPY : ∀ y, P_Y y ≠ 0) (huniq : ∀ y, ∃ x₀, ∀ x ≠ x₀, W y x < W y x₀)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < maxFiberLogSupportCard W) :
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointTiltedPMF P_Y W lam) = h :=
  existsUnique_pos_eq_of_strictAntiOn
    (strictAntiOn_condEntropy2_jointTiltedPMF_of_unique_max hPY huniq (hh0.trans hh1))
    (continuousOn_condEntropy2_jointTiltedPMF P_Y W)
    (tendsto_condEntropy2_jointTiltedPMF_nhdsWithin_zero hPY W)
    (tendsto_condEntropy2_jointTiltedPMF_atTop P_Y huniq) hh0 hh1

end NonemptySecondFactor

private lemma condEntropy2_add_pmfKLDiv2_le_of_jointGuessTypeLe {P_XY Q' Q : PMF (α × β)}
    (hQ'P : SuppLe Q' P_XY) (hQP : SuppLe Q P_XY) (hQ' : jointGuessTypeLe P_XY Q' Q) :
    condEntropy2 Q' + pmfKLDiv2 Q' P_XY ≤ condEntropy2 Q + pmfKLDiv2 Q P_XY := by
  have hM' := suppLe_map_snd_of_suppLe hQ'P; have hC' := condSuppLe_of_suppLe hQ'P
  have hM := suppLe_map_snd_of_suppLe hQP; have hC := condSuppLe_of_suppLe hQP
  rcases (jointGuessTypeLe_iff ..).mp hQ' with ⟨hmarg, hcond⟩
  rw [condGuessTypeLe_iff, condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hC',
    jointOfCondPMF_snd_condXGivenYPMF, hmarg,
    condCrossEntropy2_eq_condEntropy2_add_condKLDiv2_of_support hC,
    jointOfCondPMF_snd_condXGivenYPMF] at hcond
  have hkl' := pmfKLDiv2_jointOfCondPMF_of_support hM' hC'
  have hkl := pmfKLDiv2_jointOfCondPMF_of_support hM hC
  simp only [jointOfCondPMF_snd_condXGivenYPMF] at hkl' hkl; rw [hmarg] at hkl'; linarith
private lemma div_mul_condEntropy2_sub_le_pmfKLDiv2_sub_jointTiltedPMF {P_XY Q : PMF (α × β)}
    (hQP : SuppLe Q P_XY) {lam : ℝ} (hlam : 0 < lam) :
    ((1 - lam) / lam) * (condEntropy2 Q -
        condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam)) ≤
      pmfKLDiv2 Q P_XY -
        pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY := by
  have hM := suppLe_map_snd_of_suppLe hQP; have hC := condSuppLe_of_suppLe hQP
  have hpyth := pmfKLDiv2_jointOfCondPMF_sub_jointTiltedPMF hM hC hlam.ne'
  simp only [jointOfCondPMF_snd_condXGivenYPMF] at hpyth
  linarith [pmfKLDiv2_nonneg_of_support
      (suppLe_tiltedMarginalPMF_of_suppLe hM (condXGivenYPMF P_XY) lam),
    mul_nonneg (one_div_nonneg.mpr hlam.le)
      (condKLDiv2_nonneg_of_support (condSuppLe_condTiltedPMF_of_condSuppLe hC hlam.ne'))]
private lemma condEntropy2_sub_le_mul_of_jointGuessTypeLe {P_XY Q' Q : PMF (α × β)}
    (hQ'P : SuppLe Q' P_XY) (hQP : SuppLe Q P_XY) {lam : ℝ} (hlam : 0 < lam)
    (hQ' : jointGuessTypeLe P_XY Q' Q) :
    condEntropy2 Q' -
        condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) ≤
      lam * (condEntropy2 Q -
        condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) +
        pmfKLDiv2 Q P_XY -
        pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY) := by
  have hmul := mul_le_mul_of_nonneg_left
    (div_mul_condEntropy2_sub_le_pmfKLDiv2_sub_jointTiltedPMF hQ'P hlam) hlam.le
  rw [← mul_assoc, mul_div_cancel₀ _ hlam.ne'] at hmul
  have hadd := condEntropy2_add_pmfKLDiv2_le_of_jointGuessTypeLe hQ'P hQP hQ'
  nlinarith
private lemma le_sSup_condEntropy2_jointGuessTypeLe {Q P_XY : PMF (α × β)} (hQP : SuppLe Q P_XY) :
    condEntropy2 Q ≤
      sSup (condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' Q}) :=
  le_csSup ⟨Real.logb 2 (Fintype.card α),
      by rintro _ ⟨R, _, rfl⟩; exact condEntropy2_le_logb_card R⟩
    ⟨Q, ⟨hQP, (jointGuessTypeLe_iff ..).mpr ⟨rfl, (condGuessTypeLe_iff ..).mpr le_rfl⟩⟩, rfl⟩
private lemma suppLe_jointTiltedPMF_PXY (P_XY : PMF (α × β)) {lam : ℝ} (hlam : lam ≠ 0) :
    SuppLe (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY := by
  simpa only [jointOfCondPMF_snd_condXGivenYPMF] using
    suppLe_jointTiltedPMF_self (P_XY.map Prod.snd) (condXGivenYPMF P_XY) hlam
/-- The supremum conditional entropy over joint types $Q \succeq P_{XY}$ is $H(X \mid Y)$. -/
theorem sSup_condEntropy2_jointGuessTypeLe_self (P_XY : PMF (α × β)) :
    sSup (condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' P_XY}) =
      condEntropy2 P_XY := by
  refine le_antisymm
    (csSup_le ⟨_, P_XY,
      ⟨SuppLe_refl P_XY, (jointGuessTypeLe_iff ..).mpr ⟨rfl, (condGuessTypeLe_iff ..).mpr le_rfl⟩⟩,
      rfl⟩ ?_)
    (le_sSup_condEntropy2_jointGuessTypeLe (SuppLe_refl P_XY))
  rintro _ ⟨Q', ⟨hQ'P, hle⟩, rfl⟩
  have hsum := condEntropy2_add_pmfKLDiv2_le_of_jointGuessTypeLe hQ'P (SuppLe_refl P_XY) hle
  rw [pmfKLDiv2_self, add_zero] at hsum; linarith [pmfKLDiv2_nonneg_of_support hQ'P]
/-- The supremum conditional entropy over joint types $Q \succeq Q_{Y,\lambda} W^{(\lambda)}$ is
$H_{Q_{Y,\lambda} W^{(\lambda)}}(X \mid Y)$. -/
theorem sSup_condEntropy2_jointGuessTypeLe_jointTiltedPMF (P_XY : PMF (α × β))
    {lam : ℝ} (hlam : 0 < lam) :
    sSup (condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧
        jointGuessTypeLe P_XY Q'
          (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam)}) =
      condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) := by
  set J := jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam
  have hJP := suppLe_jointTiltedPMF_PXY P_XY hlam.ne'
  refine le_antisymm
    (csSup_le ⟨_, J,
      ⟨hJP, (jointGuessTypeLe_iff ..).mpr ⟨rfl, (condGuessTypeLe_iff ..).mpr le_rfl⟩⟩, rfl⟩ ?_)
    (le_sSup_condEntropy2_jointGuessTypeLe hJP)
  rintro _ ⟨Q', ⟨hQ'P, hle⟩, rfl⟩
  linarith [condEntropy2_sub_le_mul_of_jointGuessTypeLe hQ'P hJP hlam hle]

/-- Support-generalized equality-constrained KL minimality of the joint tilted distribution. -/
theorem pmfKLDiv2_jointTiltedPMF_le_of_condEntropy2_eq {P_XY Q : PMF (α × β)}
    (hQP : SuppLe Q P_XY) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (hQ : condEntropy2 Q = h) :
    pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY ≤
      pmfKLDiv2 Q P_XY := by
  have hdiv := div_mul_condEntropy2_sub_le_pmfKLDiv2_sub_jointTiltedPMF hQP hlam
  rw [hQ, hh, sub_self, mul_zero] at hdiv; linarith

/-- Support-generalized upper-tail KL minimality of the joint tilted distribution. -/
theorem pmfKLDiv2_jointTiltedPMF_le_of_le_condEntropy2 {P_XY Q : PMF (α × β)}
    (hQP : SuppLe Q P_XY) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (hgt : condEntropy2 P_XY < h) (hQ : h ≤ condEntropy2 Q) :
    pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY ≤
      pmfKLDiv2 Q P_XY := by
  have hlam1 := lt_one_of_condEntropy2_lt_jointTiltedPMF (P_Y := P_XY.map Prod.snd)
    (W := condXGivenYPMF P_XY) hlam (by rwa [jointOfCondPMF_snd_condXGivenYPMF, hh])
  have hdiv := div_mul_condEntropy2_sub_le_pmfKLDiv2_sub_jointTiltedPMF hQP hlam; rw [hh] at hdiv
  linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hlam1.le) hlam.le) (sub_nonneg.mpr hQ)]

/-- Support-generalized lower-tail KL minimality of the joint tilted distribution. -/
theorem pmfKLDiv2_jointTiltedPMF_le_of_condEntropy2_le {P_XY Q : PMF (α × β)}
    (hQP : SuppLe Q P_XY) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (hlt : h < condEntropy2 P_XY) (hQ : condEntropy2 Q ≤ h) :
    pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY ≤
      pmfKLDiv2 Q P_XY := by
  have hlam1 := one_lt_of_jointTiltedPMF_lt_condEntropy2 (P_Y := P_XY.map Prod.snd)
    (W := condXGivenYPMF P_XY) hlam (by rwa [jointOfCondPMF_snd_condXGivenYPMF, hh])
  have hdiv := div_mul_condEntropy2_sub_le_pmfKLDiv2_sub_jointTiltedPMF hQP hlam; rw [hh] at hdiv
  linarith [mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam1.le) hlam.le) (sub_nonpos.mpr hQ)]

/-- **Theorem 2 (Upper tail)**: evaluation of $e_{X \mid Y}^{>}(h)$.
-/
theorem condGuessworkExpGt_eq (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpGt P_XY h = if condEntropy2 P_XY < h then
      pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0 := by
  rw [condGuessworkExpGt_def]
  set J := jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam
  refine sInf_exp_eq_ite (pmfKLDiv2_self P_XY) (fun _ ↦ pmfKLDiv2_nonneg_of_support)
    (SuppLe_refl P_XY) (suppLe_jointTiltedPMF_PXY P_XY hlam.ne')
    (fun hle ↦ by rw [sSup_condEntropy2_jointGuessTypeLe_self]; exact not_lt.mp hle)
    (fun _ ↦ by rw [sSup_condEntropy2_jointGuessTypeLe_jointTiltedPMF P_XY hlam, hh])
    fun hlt Q hQP hQ ↦ ?_
  have hlam1 := lt_one_of_condEntropy2_lt_jointTiltedPMF (P_Y := P_XY.map Prod.snd)
    (W := condXGivenYPMF P_XY) hlam (by rwa [jointOfCondPMF_snd_condXGivenYPMF, hh])
  have hsup : sSup (condEntropy2 ''
        {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' Q}) ≤
      h + lam * (condEntropy2 Q - h + pmfKLDiv2 Q P_XY - pmfKLDiv2 J P_XY) := by
    refine csSup_le
      ⟨_, Q, ⟨hQP, (jointGuessTypeLe_iff ..).mpr ⟨rfl, (condGuessTypeLe_iff ..).mpr le_rfl⟩⟩,
        rfl⟩ ?_
    rintro _ ⟨Q', ⟨hQ'P, hle⟩, rfl⟩
    have hsub := condEntropy2_sub_le_mul_of_jointGuessTypeLe hQ'P hQP hlam hle
    rw [hh] at hsub; linarith
  have hA : 0 ≤ condEntropy2 Q - h + pmfKLDiv2 Q P_XY - pmfKLDiv2 J P_XY :=
    nonneg_of_mul_nonneg_right (by linarith) hlam
  have hdiv := div_mul_condEntropy2_sub_le_pmfKLDiv2_sub_jointTiltedPMF hQP hlam
  change ((1 - lam) / lam) * (condEntropy2 Q - condEntropy2 J) ≤
    pmfKLDiv2 Q P_XY - pmfKLDiv2 J P_XY at hdiv
  rw [hh] at hdiv
  have hB := mul_le_mul_of_nonneg_left hdiv hlam.le
  rw [← mul_assoc, mul_div_cancel₀ _ hlam.ne'] at hB; nlinarith

/-- Equivalence of the upper-tail type-ordered and relaxed averaged conditional exponents. -/
theorem condGuessworkExpGt_eq_condRelaxedExpGt (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpGt P_XY h = condRelaxedExpGt P_XY h := by
  rw [condGuessworkExpGt_eq P_XY hlam hh, condRelaxedExpGt_def]; symm
  exact sInf_exp_eq_ite (pmfKLDiv2_self P_XY) (fun _ ↦ pmfKLDiv2_nonneg_of_support)
    (SuppLe_refl P_XY) (suppLe_jointTiltedPMF_PXY P_XY hlam.ne') not_lt.mp (fun _ ↦ hh.ge)
    fun hlt _ hQP hQ ↦ pmfKLDiv2_jointTiltedPMF_le_of_le_condEntropy2 hQP hlam hh hlt hQ

/-- **Theorem 2 (Lower tail)**: evaluation of $e_{X \mid Y}^{<}(h)$.
-/
theorem condGuessworkExpLt_eq (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpLt P_XY h = if h < condEntropy2 P_XY then
      pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0 := by
  rw [condGuessworkExpLt_def]
  exact sInf_exp_eq_ite (pmfKLDiv2_self P_XY) (fun _ ↦ pmfKLDiv2_nonneg_of_support)
    (SuppLe_refl P_XY) (suppLe_jointTiltedPMF_PXY P_XY hlam.ne')
    (fun hle ↦ by rw [sSup_condEntropy2_jointGuessTypeLe_self]; exact not_lt.mp hle)
    (fun _ ↦ by rw [sSup_condEntropy2_jointGuessTypeLe_jointTiltedPMF P_XY hlam, hh])
    fun hlt _ hQP hQ ↦ pmfKLDiv2_jointTiltedPMF_le_of_condEntropy2_le hQP hlam hh hlt
      ((le_sSup_condEntropy2_jointGuessTypeLe hQP).trans hQ)

/-- Equivalence of the lower-tail type-ordered and relaxed averaged conditional exponents. -/
theorem condGuessworkExpLt_eq_condRelaxedExpLt (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpLt P_XY h = condRelaxedExpLt P_XY h := by
  rw [condGuessworkExpLt_eq P_XY hlam hh, condRelaxedExpLt_def]; symm
  exact sInf_exp_eq_ite (pmfKLDiv2_self P_XY) (fun _ ↦ pmfKLDiv2_nonneg_of_support)
    (SuppLe_refl P_XY) (suppLe_jointTiltedPMF_PXY P_XY hlam.ne') not_lt.mp (fun _ ↦ hh.le)
    fun hlt _ hQP hQ ↦ pmfKLDiv2_jointTiltedPMF_le_of_condEntropy2_le hQP hlam hh hlt hQ

/-! ### 6. Remarks 2 and 3: symmetric-channel collapse and two-stage marginal averaging -/

omit [Fintype β] in
private lemma suppLe_jointOfCondPMF_PXY {P_XY : PMF (α × β)} {Q_Y : PMF β} {V : β → PMF α}
    (hQ : SuppLe Q_Y (P_XY.map Prod.snd)) (hV : CondSuppLe V (condXGivenYPMF P_XY) Q_Y) :
    SuppLe (jointOfCondPMF Q_Y V) P_XY := by
  rw [← jointOfCondPMF_snd_condXGivenYPMF P_XY]; exact suppLe_jointOfCondPMF_iff.mpr ⟨hQ, hV⟩
private lemma pmfKLDiv2_jointOfCondPMF_self_W {P_XY : PMF (α × β)} {Q_Y : PMF β}
    (hQ : SuppLe Q_Y (P_XY.map Prod.snd)) :
    pmfKLDiv2 (jointOfCondPMF Q_Y (condXGivenYPMF P_XY)) P_XY =
      pmfKLDiv2 Q_Y (P_XY.map Prod.snd) := by
  have h := pmfKLDiv2_jointOfCondPMF_of_support hQ (CondSuppLe_refl (condXGivenYPMF P_XY) Q_Y)
  rwa [jointOfCondPMF_snd_condXGivenYPMF, condKLDiv2_self, add_zero] at h
private lemma tiltedMarginalPMF_eq_of_condEntropy2_eq_self {P_XY : PMF (α × β)} {lam : ℝ}
    (hlam : 0 < lam)
    (heq : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) =
      condEntropy2 P_XY) :
    tiltedMarginalPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam = P_XY.map Prod.snd := by
  have hJ_le := pmfKLDiv2_jointTiltedPMF_le_of_condEntropy2_eq (SuppLe_refl P_XY) hlam heq rfl
  rw [pmfKLDiv2_self] at hJ_le; have hJP := suppLe_jointTiltedPMF_PXY P_XY hlam.ne'
  have hJ_eq := (pmfKLDiv2_eq_zero_iff_of_support hJP).mp
    (le_antisymm hJ_le (pmfKLDiv2_nonneg_of_support hJP))
  simpa only [jointTiltedPMF_def, map_snd_jointOfCondPMF] using congrArg (PMF.map Prod.snd) hJ_eq

/-- **Remark 2 (Upper tail)**: $e_{X \mid Y}^{>}(h) = e_{X \mid Y}^{>}(h, P_Y)$ under constant
fiber partition function. -/
theorem condGuessworkExpGt_eq_singleCondGuessworkExpGt_of_const_tiltPartition
    (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hsym : ∀ y₁ y₂ : β, tiltPartitionPMF (condXGivenYPMF P_XY y₁) lam =
      tiltPartitionPMF (condXGivenYPMF P_XY y₂) lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpGt P_XY h =
      singleCondGuessworkExpGt (condXGivenYPMF P_XY) (P_XY.map Prod.snd) h := by
  have hh' : condEntropy2
      (jointOfCondPMF (P_XY.map Prod.snd) (condTiltedPMF (condXGivenYPMF P_XY) lam)) = h := by
    rwa [← tiltedMarginalPMF_eq_self_of_const_tiltPartition hsym (P_Y := P_XY.map Prod.snd)]
  rw [condGuessworkExpGt_eq P_XY hlam hh,
    singleCondGuessworkExpGt_eq (condXGivenYPMF P_XY) (P_XY.map Prod.snd) hlam hh',
    jointOfCondPMF_snd_condXGivenYPMF]
  split_ifs
  · simpa only [jointOfCondPMF_snd_condXGivenYPMF] using
      pmfKLDiv2_jointTiltedPMF_eq_condKLDiv2_of_const_tiltPartition
        (P_XY.map Prod.snd) (condXGivenYPMF P_XY) hlam.ne' hsym
  · rfl

/-- **Remark 2 (Lower tail)**: $e_{X \mid Y}^{<}(h) = e_{X \mid Y}^{<}(h, P_Y)$ under constant
fiber partition function. -/
theorem condGuessworkExpLt_eq_singleCondGuessworkExpLt_of_const_tiltPartition
    (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hsym : ∀ y₁ y₂ : β, tiltPartitionPMF (condXGivenYPMF P_XY y₁) lam =
      tiltPartitionPMF (condXGivenYPMF P_XY y₂) lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h) :
    condGuessworkExpLt P_XY h =
      singleCondGuessworkExpLt (condXGivenYPMF P_XY) (P_XY.map Prod.snd) h := by
  have hh' : condEntropy2
      (jointOfCondPMF (P_XY.map Prod.snd) (condTiltedPMF (condXGivenYPMF P_XY) lam)) = h := by
    rwa [← tiltedMarginalPMF_eq_self_of_const_tiltPartition hsym (P_Y := P_XY.map Prod.snd)]
  rw [condGuessworkExpLt_eq P_XY hlam hh,
    singleCondGuessworkExpLt_eq (condXGivenYPMF P_XY) (P_XY.map Prod.snd) hlam hh',
    jointOfCondPMF_snd_condXGivenYPMF]
  split_ifs
  · simpa only [jointOfCondPMF_snd_condXGivenYPMF] using
      pmfKLDiv2_jointTiltedPMF_eq_condKLDiv2_of_const_tiltPartition
        (P_XY.map Prod.snd) (condXGivenYPMF P_XY) hlam.ne' hsym
  · rfl

/-- **Remark 3 (KL chain identity)**:
$D(Q_Y \Vert P_Y) + D(P_{X \mid Y}^{(\lambda_Q)} \Vert P_{X \mid Y} \mid Q_Y) =
D(Q_Y P_{X \mid Y}^{(\lambda_Q)} \Vert P_{XY})$. -/
theorem pmfKLDiv2_add_condKLDiv2_condTiltedPMF {P_XY : PMF (α × β)} {Q_Y : PMF β}
    (hQ : SuppLe Q_Y (P_XY.map Prod.snd)) {lam_Q : ℝ} (hlamQ : lam_Q ≠ 0) :
    pmfKLDiv2 Q_Y (P_XY.map Prod.snd) +
        condKLDiv2 (condTiltedPMF (condXGivenYPMF P_XY) lam_Q) (condXGivenYPMF P_XY) Q_Y =
      pmfKLDiv2 (jointOfCondPMF Q_Y (condTiltedPMF (condXGivenYPMF P_XY) lam_Q)) P_XY := by
  have h := pmfKLDiv2_jointOfCondPMF_of_support hQ
    (condSuppLe_condTiltedPMF_self (condXGivenYPMF P_XY) Q_Y hlamQ)
  rw [jointOfCondPMF_snd_condXGivenYPMF] at h; exact h.symm

/-- **Remark 3 (Two-stage upper-tail inequality)**:
$e_{X \mid Y}^{>}(h) \le D(Q_Y \Vert P_Y) + e_{X \mid Y}^{>}(h, Q_Y)$. -/
theorem condGuessworkExpGt_le_pmfKLDiv2_add_singleCondGuessworkExpGt {P_XY : PMF (α × β)}
    {Q_Y : PMF β} (hQ : SuppLe Q_Y (P_XY.map Prod.snd)) {h : ℝ}
    (hh_dom : h < maxCondEntropy2 (condXGivenYPMF P_XY) Q_Y) :
    condGuessworkExpGt P_XY h ≤
      pmfKLDiv2 Q_Y (P_XY.map Prod.snd) +
        singleCondGuessworkExpGt (condXGivenYPMF P_XY) Q_Y h := by
  set W := condXGivenYPMF P_XY; set P_Y := P_XY.map Prod.snd
  have hVu : CondSuppLe (fun y ↦ uniformOnSupportPMF (W y)) W Q_Y :=
    fun y _ x hx ↦ (uniformOnSupportPMF_apply_eq_zero_iff (W y) x).mpr hx
  have hEnt : condEntropy2 (jointOfCondPMF Q_Y (fun y ↦ uniformOnSupportPMF (W y))) =
      maxCondEntropy2 W Q_Y := by
    rw [condEntropy2_jointOfCondPMF, maxCondEntropy2_def]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [pmfEntropy2_uniformOnSupportPMF]
  rw [singleCondGuessworkExpGt_def, ← sub_le_iff_le_add']
  refine le_csInf ⟨_, _, hVu, hh_dom.le.trans (hEnt ▸ le_sSup_condEntropy2_condGuessTypeLe hVu),
    rfl⟩
    fun _ ⟨V, hVW, hV, hr⟩ ↦ ?_
  rw [hr, sub_le_iff_le_add']; let Q := jointOfCondPMF Q_Y V
  have hsub : (fun V' ↦ condEntropy2 (jointOfCondPMF Q_Y V')) ''
      {V' : β → PMF α | CondSuppLe V' W Q_Y ∧ condGuessTypeLe W Q_Y V' V} ⊆
      condEntropy2 '' {Q' : PMF (α × β) | SuppLe Q' P_XY ∧ jointGuessTypeLe P_XY Q' Q} := by
    rintro _ ⟨V', ⟨hV'W, hle⟩, rfl⟩
    refine ⟨jointOfCondPMF Q_Y V',
      ⟨suppLe_jointOfCondPMF_PXY hQ hV'W, (jointGuessTypeLe_iff ..).mpr ⟨by simp [Q], ?_⟩⟩, rfl⟩
    rw [map_snd_jointOfCondPMF, condGuessTypeLe_iff]
    have hce : ∀ U : β → PMF α, condCrossEntropy2 (condXGivenYPMF (jointOfCondPMF Q_Y U)) W Q_Y =
        condCrossEntropy2 U W Q_Y := fun U ↦ Finset.sum_congr rfl fun y _ ↦ by
      by_cases hy : Q_Y y = 0 <;> [simp [hy]; rw [condXGivenYPMF_jointOfCondPMF U hy]]
    rw [hce V', hce V]; exact (condGuessTypeLe_iff ..).mp hle
  have hkl := pmfKLDiv2_jointOfCondPMF_of_support hQ hVW
  rw [jointOfCondPMF_snd_condXGivenYPMF] at hkl; rw [← hkl, condGuessworkExpGt_def]
  exact csInf_le ⟨0, fun _ ⟨_, hRP, _, hr'⟩ ↦ hr' ▸ pmfKLDiv2_nonneg_of_support hRP⟩
    ⟨Q, suppLe_jointOfCondPMF_PXY hQ hVW, hV.trans (csSup_le_csSup ⟨Real.logb 2 (Fintype.card α),
      by rintro _ ⟨R, _, rfl⟩; exact condEntropy2_le_logb_card R⟩
      ⟨_, V, ⟨hVW, (condGuessTypeLe_iff ..).mpr le_rfl⟩, rfl⟩ hsub),
      rfl⟩

/-- **Remark 3 (Exact upper-tail attainment)**: for $H_{P_{XY}}(X \mid Y) \le h$,
$e_{X \mid Y}^{>}(h) = D(Q_{Y, \lambda} \Vert P_Y) + e_{X \mid Y}^{>}(h, Q_{Y, \lambda})$. -/
theorem condGuessworkExpGt_eq_pmfKLDiv2_add_singleCondGuessworkExpGt_tiltedMarginalPMF
    (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (hle : condEntropy2 P_XY ≤ h) :
    condGuessworkExpGt P_XY h =
      pmfKLDiv2 (tiltedMarginalPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam)
          (P_XY.map Prod.snd) +
        singleCondGuessworkExpGt (condXGivenYPMF P_XY)
          (tiltedMarginalPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) h := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  set Q_Y := tiltedMarginalPMF P_Y W lam
  have hQ : SuppLe Q_Y P_Y := suppLe_tiltedMarginalPMF_self P_Y W lam
  rw [condGuessworkExpGt_eq P_XY hlam hh, singleCondGuessworkExpGt_eq W Q_Y hlam hh]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hQY : Q_Y = P_Y := tiltedMarginalPMF_eq_of_condEntropy2_eq_self hlam hh
    rw [hQY, pmfKLDiv2_self, jointOfCondPMF_snd_condXGivenYPMF]; simp
  · have hadd : pmfKLDiv2 Q_Y P_Y + condKLDiv2 (condTiltedPMF W lam) W Q_Y =
      pmfKLDiv2 (jointTiltedPMF P_Y W lam) P_XY :=
        pmfKLDiv2_add_condKLDiv2_condTiltedPMF hQ hlam.ne'
    have hkl := condKLDiv2_nonneg_of_support (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne')
    simp only [hlt, ↓reduceIte]; split_ifs with hltQ
    · linarith
    · have hWle := pmfKLDiv2_jointTiltedPMF_le_of_le_condEntropy2
        (suppLe_jointOfCondPMF_PXY hQ (CondSuppLe_refl W Q_Y)) hlam hh hlt (not_lt.mp hltQ)
      rw [pmfKLDiv2_jointOfCondPMF_self_W hQ] at hWle; linarith

/-- **Remark 3 (Two-stage lower-tail inequality)**:
$e_{X \mid Y}^{<}(h) \le D(Q_Y \Vert P_Y) + e_{X \mid Y}^{<}(h, Q_Y)$. -/
theorem condGuessworkExpLt_le_pmfKLDiv2_add_singleCondGuessworkExpLt {P_XY : PMF (α × β)}
    {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    {Q_Y : PMF β} (hQ : SuppLe Q_Y (P_XY.map Prod.snd)) {lam_Q : ℝ} (hlamQ : 0 < lam_Q)
    (hhQ : condEntropy2 (jointOfCondPMF Q_Y (condTiltedPMF (condXGivenYPMF P_XY) lam_Q)) = h) :
    condGuessworkExpLt P_XY h ≤
      pmfKLDiv2 Q_Y (P_XY.map Prod.snd) +
        singleCondGuessworkExpLt (condXGivenYPMF P_XY) Q_Y h := by
  set W := condXGivenYPMF P_XY
  rw [condGuessworkExpLt_eq_condRelaxedExpLt P_XY hlam hh,
    singleCondGuessworkExpLt_eq W Q_Y hlamQ hhQ, condRelaxedExpLt_def]
  have hbdd : BddBelow {r : ℝ | ∃ Q : PMF (α × β), SuppLe Q P_XY ∧ condEntropy2 Q ≤ h ∧
      r = pmfKLDiv2 Q P_XY} := ⟨0, fun _ ⟨_, hRP, _, hr⟩ ↦ hr ▸ pmfKLDiv2_nonneg_of_support hRP⟩
  split_ifs with hlt
  · rw [pmfKLDiv2_add_condKLDiv2_condTiltedPMF hQ hlamQ.ne']
    exact csInf_le hbdd ⟨_, suppLe_jointOfCondPMF_PXY hQ
      (condSuppLe_condTiltedPMF_self W Q_Y hlamQ.ne'), hhQ.le, rfl⟩
  · rw [add_zero, ← pmfKLDiv2_jointOfCondPMF_self_W hQ]
    exact csInf_le hbdd ⟨_, suppLe_jointOfCondPMF_PXY hQ (CondSuppLe_refl W Q_Y), not_lt.mp hlt,
      rfl⟩

/-- **Remark 3 (Exact lower-tail attainment)**: for $h \le H_{P_{XY}}(X \mid Y)$,
$e_{X \mid Y}^{<}(h) = D(Q_{Y, \lambda} \Vert P_Y) + e_{X \mid Y}^{<}(h, Q_{Y, \lambda})$. -/
theorem condGuessworkExpLt_eq_pmfKLDiv2_add_singleCondGuessworkExpLt_tiltedMarginalPMF
    (P_XY : PMF (α × β)) {lam h : ℝ} (hlam : 0 < lam)
    (hh : condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) = h)
    (hle : h ≤ condEntropy2 P_XY) :
    condGuessworkExpLt P_XY h =
      pmfKLDiv2 (tiltedMarginalPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam)
          (P_XY.map Prod.snd) +
        singleCondGuessworkExpLt (condXGivenYPMF P_XY)
          (tiltedMarginalPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) h := by
  set P_Y := P_XY.map Prod.snd; set W := condXGivenYPMF P_XY
  set Q_Y := tiltedMarginalPMF P_Y W lam
  have hQ : SuppLe Q_Y P_Y := suppLe_tiltedMarginalPMF_self P_Y W lam
  refine le_antisymm
    (condGuessworkExpLt_le_pmfKLDiv2_add_singleCondGuessworkExpLt hlam hh hQ hlam hh) ?_
  rw [condGuessworkExpLt_eq P_XY hlam hh, singleCondGuessworkExpLt_eq W Q_Y hlam hh]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hQY : Q_Y = P_Y := tiltedMarginalPMF_eq_of_condEntropy2_eq_self hlam hh
    rw [hQY, pmfKLDiv2_self, jointOfCondPMF_snd_condXGivenYPMF]; simp
  · have hadd : pmfKLDiv2 Q_Y P_Y + condKLDiv2 (condTiltedPMF W lam) W Q_Y =
      pmfKLDiv2 (jointTiltedPMF P_Y W lam) P_XY :=
        pmfKLDiv2_add_condKLDiv2_condTiltedPMF hQ hlam.ne'
    have hkl := condKLDiv2_nonneg_of_support (condSuppLe_condTiltedPMF_self W Q_Y hlam.ne')
    simp only [hlt, ↓reduceIte]; split_ifs <;> linarith

end JointTiltedCalculus

end Papers.arxiv_2608_17949

end
