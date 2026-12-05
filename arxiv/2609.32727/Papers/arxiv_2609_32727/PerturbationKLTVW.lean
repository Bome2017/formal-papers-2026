module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyu Lu, Zijun Chen, Nian Si,
   "Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees
   under Weak Communication", arXiv:2609.32727 (v1), https://arxiv.org/abs/2609.32727v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32727.BellmanComparison
public import Papers.arxiv_2609_32727.ConcentrationAndDualKL
public import Papers.arxiv_2609_32727.DualTVW

/-!
# Perturbation Bounds for KL, Total-Variation, and Wasserstein Robust Bellman Operators

This module formalizes the fixed-policy robust Bellman operator perturbation bounds under empirical
transition estimation on the good relative-error event `goodEvent` (`Ω_{n,η}`) for SA- and
S-rectangular Kullback–Leibler, total-variation, and `ℓ`-Wasserstein uncertainty sets from
Appendix C (`appendices/PerturbationBounds.tex`, lines 60–215 and 804–1127) of `arXiv:2609.32727v1`:

- **Log-MGF relative-error perturbation (`lem_log_mgf_perturbation`)**: self-contained proof of
  Lemma C.6 of Chen, Blanchet, and Glynn (2025), showing that under `|p̂(x) - p(x)| ≤ η p(x)` with
  `η ≤ 1 / 2`, `|λ log(p̂[e^{-w/λ}]) - λ log(p[e^{-w/λ}])| ≤ 3 η Span(w)` for all `λ > 0`.
- **Corollaries 2 and 3 (`cor_sa_rec_kl_perturbation`, `cor_s_rec_kl_perturbation`)**: SA- and
  S-rectangular KL fixed-policy Bellman perturbation bounds `≤ 3 η (1 + Span(v))` on `Ω_{n,η}` for
  `η ≤ 1 / 2` and `δ ≥ 0`.
- **Corollaries 6 and 7 (`cor_sa_rec_tv_perturbation`, `cor_s_rec_tv_perturbation`)**: SA- and
  S-rectangular TV fixed-policy Bellman perturbation bounds `≤ (η / 2) (1 + Span(v))` on `Ω_{n,η}`
  for `δ ≥ 0` via span-contracting dual optimizers.
- **Corollaries 8 and 9 (`cor_sa_rec_wasserstein_perturbation`,
  `cor_s_rec_wasserstein_perturbation`)**: SA- and S-rectangular `ℓ`-Wasserstein (`ℓ ≥ 1`)
  fixed-policy Bellman perturbation bounds `≤ (η / 2) (1 + Span(v))` on `Ω_{n,η}` for `δ ≥ 0` via
  infimal-convolution span contraction.

## Main declarations

- `Papers.arxiv_2609_32727.lem_log_mgf_perturbation`
- `Papers.arxiv_2609_32727.cor_sa_rec_kl_perturbation`,
  `Papers.arxiv_2609_32727.cor_s_rec_kl_perturbation`
- `Papers.arxiv_2609_32727.cor_sa_rec_tv_perturbation`,
  `Papers.arxiv_2609_32727.cor_s_rec_tv_perturbation`
- `Papers.arxiv_2609_32727.cor_sa_rec_wasserstein_perturbation_of_pos`,
  `Papers.arxiv_2609_32727.cor_s_rec_wasserstein_perturbation_of_pos`,
  `Papers.arxiv_2609_32727.cor_sa_rec_wasserstein_perturbation`,
  `Papers.arxiv_2609_32727.cor_s_rec_wasserstein_perturbation`

## Source correspondence

- `appendices/PerturbationBounds.tex` (`arXiv:2609.32727v1`):
  - Chen et al. (2025) Lemma C.6 (invoked at lines 88–99 and 173–195):
    `lem_log_mgf_perturbation`.
  - `\label{cor:sa-rec-kl-perturbation}` (Corollary 2, lines 60–120):
    `cor_sa_rec_kl_perturbation`.
  - `\label{cor:s-rec-kl-perturbation}` (Corollary 3, lines 122–215):
    `cor_s_rec_kl_perturbation`.
  - `\label{cor:sa-rec-tv-perturbation}` (Corollary 6, lines 804–897):
    `cor_sa_rec_tv_perturbation`.
  - `\label{cor:s-rec-tv-perturbation}` (Corollary 7, lines 899–988):
    `cor_s_rec_tv_perturbation`.
  - `\label{cor:sa-rec-wasserstein-perturbation}` (Corollary 8, lines 990–1053):
    `cor_sa_rec_wasserstein_perturbation_of_pos`, `cor_sa_rec_wasserstein_perturbation`.
  - `\label{cor:s-rec-wasserstein-perturbation}` (Corollary 9, lines 1055–1126):
    `cor_s_rec_wasserstein_perturbation_of_pos`, `cor_s_rec_wasserstein_perturbation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2609_32727

/-! ### 1. Shared Supremum, Policy-Weighting, and Zero-Radius Collapse Helpers -/

section SharedHelpers

variable {S A : Type*}

private lemma abs_sSup_image_sub_le {α : Type*} {T : Set α} (hT : T.Nonempty)
    {f g : α → ℝ} (hf : BddAbove (f '' T)) (hg : BddAbove (g '' T)) {B : ℝ}
    (hfg : ∀ x ∈ T, |f x - g x| ≤ B) :
    |sSup (f '' T) - sSup (g '' T)| ≤ B := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    refine csSup_le (hT.image f) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : f x - g x ≤ B := (abs_sub_le_iff.mp (hfg x hx)).1
    have h2 : g x ≤ sSup (g '' T) := le_csSup hg ⟨x, hx, rfl⟩
    linarith
  · rw [sub_le_iff_le_add']
    refine csSup_le (hT.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : g x - f x ≤ B := (abs_sub_le_iff.mp (hfg x hx)).2
    have h2 : f x ≤ sSup (f '' T) := le_csSup hf ⟨x, hx, rfl⟩
    linarith

private lemma eta_nonneg_of_mem_goodEvent [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (s : S)
    {n : ℕ} {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η) :
    0 ≤ η := by
  obtain ⟨a, -⟩ := (isStationaryPolicy_iff.mp hπ s).exists_pos
  obtain ⟨s', hs'⟩ := (isTransitionKernel_iff.mp hP s a).exists_pos
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (mem_goodEvent_iff.mp hω s a s')) hs'

private lemma sum_policy_mul_spanNorm_stagePayoff_le [Fintype S] [Nonempty S] [Fintype A]
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    ∑ a : A, π s a * spanNorm (stagePayoff r γ v s a) ≤ 1 + spanNorm v := by
  have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
  calc
    ∑ a : A, π s a * spanNorm (stagePayoff r γ v s a)
      ≤ ∑ a : A, π s a * (1 + spanNorm v) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (spanNorm_stagePayoff_le hr hγ₀ hγ₁ v s a) (hπs.nonneg a)
    _ = 1 + spanNorm v := by rw [← Finset.sum_mul, hπs.sum_eq_one, one_mul]

private lemma sPolicyBellmanOp_of_singleton [Fintype S] [Fintype A]
    {P_set : S → Set (A → S → ℝ)} {P₀ : S → A → S → ℝ} {s : S}
    (hs : P_set s = {P₀ s}) (r : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (v : S → ℝ) :
    sPolicyBellmanOp P_set r γ π v s =
      ∑ a : A, π s a * expect (P₀ s a) (stagePayoff r γ v s a) := by
  rw [sPolicyBellmanOp_apply, hs, Set.image_singleton, csInf_singleton]

private lemma sum_policy_mul_half_eta_spanNorm_stagePayoff_le [Fintype S] [Nonempty S] [Fintype A]
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) {η : ℝ} (hη : 0 ≤ η) (v : S → ℝ) (s : S) :
    ∑ a : A, π s a * ((η / 2) * spanNorm (stagePayoff r γ v s a)) ≤
      (η / 2) * (1 + spanNorm v) := by
  calc
    ∑ a : A, π s a * ((η / 2) * spanNorm (stagePayoff r γ v s a))
      = (η / 2) * ∑ a : A, π s a * spanNorm (stagePayoff r γ v s a) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (η / 2) * (1 + spanNorm v) :=
        mul_le_mul_of_nonneg_left (sum_policy_mul_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ v s)
          (by positivity)

private lemma sPolicyBellmanOp_singleton_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {U_emp U_nom : S → Set (A → S → ℝ)} {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) {s : S} (hemp : U_emp s = {empiricalKernel ω s}) (hnom : U_nom s = {P s}) :
    |sPolicyBellmanOp U_emp r γ π v s - sPolicyBellmanOp U_nom r γ π v s| ≤
      (η / 2) * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
  rw [sPolicyBellmanOp_of_singleton hemp, sPolicyBellmanOp_of_singleton hnom,
    ← Finset.sum_sub_distrib]
  calc
    |∑ a : A, (π s a * expect (empiricalKernel ω s a) (stagePayoff r γ v s a) -
        π s a * expect (P s a) (stagePayoff r γ v s a))|
      ≤ ∑ a : A, |π s a * (expect (empiricalKernel ω s a) (stagePayoff r γ v s a) -
          expect (P s a) (stagePayoff r γ v s a))| := by
        simp_rw [← mul_sub]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, π s a * |expect (empiricalKernel ω s a) (stagePayoff r γ v s a) -
          expect (P s a) (stagePayoff r γ v s a)| := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hπs.nonneg a)]
    _ ≤ ∑ a : A, π s a * ((η / 2) * spanNorm (stagePayoff r γ v s a)) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπs.nonneg a)
        have htv := lem_tv_span (isTransitionKernel_iff.mp hP_hat s a)
          (isTransitionKernel_iff.mp hP s a) (stagePayoff r γ v s a)
        exact htv.trans (mul_le_mul_of_nonneg_right
          (finTvDist_empiricalKernel_le_of_mem_goodEvent hP hω s a) (spanNorm_nonneg _))
    _ ≤ (η / 2) * (1 + spanNorm v) :=
        sum_policy_mul_half_eta_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ
          (eta_nonneg_of_mem_goodEvent hP hπ s hω) v s

end SharedHelpers

/-! ### 2. Log-MGF Relative-Error Perturbation and Corollaries 2–3 (KL Perturbation) -/

section KLPerturbation

variable {S A : Type*}

private lemma abs_log_sub_log_le_div {a b c : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have ha : 0 < a := lt_of_lt_of_le hc hca
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have hone : ∀ {x y : ℝ}, 0 < x → c ≤ y → Real.log x - Real.log y ≤ |x - y| / c := by
    intro x y hx hcy
    have hy : 0 < y := lt_of_lt_of_le hc hcy
    calc
      Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hx.ne' hy.ne').symm
      _ ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
      _ = (x - y) / y := by field_simp [hy.ne']
      _ ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy.le
      _ ≤ |x - y| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hcy
  rw [abs_sub_le_iff]
  exact ⟨hone ha hcb, by rw [abs_sub_comm]; exact hone hb hca⟩

/-- **Log-MGF Perturbation Lemma** (Chen, Blanchet, and Glynn 2025, Lemma C.6; invoked in
Corollaries `\ref{cor:sa-rec-kl-perturbation}` and `\ref{cor:s-rec-kl-perturbation}` of
`appendices/PerturbationBounds.tex`, lines 88–99 and 173–195): if two probability distributions
`p, p_hat : S → ℝ` satisfy `|p_hat x - p x| ≤ η * p x` for every `x : S` with `η ≤ 1 / 2`, then
for every vector `w : S → ℝ` and multiplier `lam > 0`,
`|lam * log(p_hat[e^{-w / lam}]) - lam * log(p[e^{-w / lam}])| ≤ 3 * η * spanNorm w`. -/
theorem lem_log_mgf_perturbation [Fintype S] [Nonempty S]
    {p p_hat : S → ℝ} (hp : IsProbDist p) (hp_hat : IsProbDist p_hat)
    {η : ℝ} (hη : η ≤ 1 / 2) (hrel : ∀ x : S, |p_hat x - p x| ≤ η * p x)
    (w : S → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    |lam * Real.log (expect p_hat (fun x ↦ Real.exp (-w x / lam))) -
      lam * Real.log (expect p (fun x ↦ Real.exp (-w x / lam)))| ≤
      3 * η * spanNorm w := by
  obtain ⟨x₀, hx₀⟩ := hp.exists_pos
  have hη₀ : 0 ≤ η := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hrel x₀)) hx₀
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let S_w : ℝ := spanNorm w
  have hSw_nn : 0 ≤ S_w := spanNorm_nonneg w
  let S_u : ℝ := S_w / lam
  have hSu_nn : 0 ≤ S_u := div_nonneg hSw_nn hlam.le
  let u : S → ℝ := fun x ↦ (w x - m) / lam
  let g : S → ℝ := fun x ↦ Real.exp (-u x)
  have hu_nn : ∀ x : S, 0 ≤ u x := fun x ↦
    div_nonneg (sub_nonneg.mpr (Finset.inf'_le w (Finset.mem_univ x))) hlam.le
  have hu_le : ∀ x : S, u x ≤ S_u := fun x ↦ by
    dsimp only [u, S_u, S_w, m]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    rw [spanNorm_def]
    linarith [Finset.le_sup' w (Finset.mem_univ x)]
  have hg_lo : ∀ x : S, Real.exp (-S_u) ≤ g x := fun x ↦
    Real.exp_le_exp.mpr (neg_le_neg (hu_le x))
  have hg_hi : ∀ x : S, g x ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hu_nn x))
  have hexp_p_lo : Real.exp (-S_u) ≤ expect p g :=
    (expect_const hp (Real.exp (-S_u))).symm.trans_le (expect_mono hp.nonneg hg_lo)
  have hexp_phat_lo : Real.exp (-S_u) ≤ expect p_hat g :=
    (expect_const hp_hat (Real.exp (-S_u))).symm.trans_le (expect_mono hp_hat.nonneg hg_lo)
  have hexp_p_pos : 0 < expect p g := lt_of_lt_of_le (Real.exp_pos _) hexp_p_lo
  have hexp_phat_pos : 0 < expect p_hat g := lt_of_lt_of_le (Real.exp_pos _) hexp_phat_lo
  have hshift : ∀ q : S → ℝ,
      expect q (fun x ↦ Real.exp (-w x / lam)) = Real.exp (-m / lam) * expect q g := fun q ↦ by
    have hfun : (fun x : S ↦ Real.exp (-w x / lam)) = Real.exp (-m / lam) • g := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, g, u]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun, expect_smul]
  have hlog_diff :
      lam * Real.log (expect p_hat (fun x ↦ Real.exp (-w x / lam))) -
        lam * Real.log (expect p (fun x ↦ Real.exp (-w x / lam))) =
      lam * (Real.log (expect p_hat g) - Real.log (expect p g)) := by
    rw [hshift p_hat, hshift p, Real.log_mul (Real.exp_pos _).ne' hexp_phat_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hexp_p_pos.ne']
    ring
  rw [hlog_diff, abs_mul, abs_of_pos hlam]
  rcases le_or_gt (2 / 3 : ℝ) S_u with hSu_ge | hSu_lt
  · have hlam_le : lam ≤ (3 / 2) * S_w := by
      have h1 : (2 / 3 : ℝ) * lam ≤ S_w := (le_div_iff₀ hlam).mp hSu_ge
      linarith
    have hp_up : expect p_hat g ≤ (1 + η) * expect p g := by
      rw [expect_def, expect_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx : p_hat x ≤ (1 + η) * p x := by linarith [(abs_sub_le_iff.mp (hrel x)).1]
      exact (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _)
    have hp_lo : (1 - η) * expect p g ≤ expect p_hat g := by
      rw [expect_def, expect_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hx : (1 - η) * p x ≤ p_hat x := by linarith [(abs_sub_le_iff.mp (hrel x)).2]
      exact (mul_assoc (1 - η) (p x) (g x)).symm.trans_le
        (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _))
    have h1_sub_pos : 0 < 1 - η := by linarith
    have h1_add_pos : 0 < 1 + η := by linarith
    have hlog_abs : |Real.log (expect p_hat g) - Real.log (expect p g)| ≤ 2 * η := by
      rw [abs_sub_le_iff]
      constructor
      · have hlog_up := Real.log_le_log hexp_phat_pos hp_up
        rw [Real.log_mul h1_add_pos.ne' hexp_p_pos.ne'] at hlog_up
        have hlog1 := Real.log_le_sub_one_of_pos h1_add_pos
        linarith
      · have hlog_lo := Real.log_le_log (mul_pos h1_sub_pos hexp_p_pos) hp_lo
        rw [Real.log_mul h1_sub_pos.ne' hexp_p_pos.ne'] at hlog_lo
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1_sub_pos)
        rw [Real.log_inv] at hinv
        have hrat : (1 - η)⁻¹ - 1 ≤ 2 * η := by
          rw [show (1 - η)⁻¹ - 1 = η / (1 - η) by field_simp [h1_sub_pos.ne']; ring,
            div_le_iff₀ h1_sub_pos]
          nlinarith
        linarith
    calc
      lam * |Real.log (expect p_hat g) - Real.log (expect p g)|
        ≤ lam * (2 * η) := mul_le_mul_of_nonneg_left hlog_abs hlam.le
      _ ≤ ((3 / 2) * S_w) * (2 * η) := mul_le_mul_of_nonneg_right hlam_le (by positivity)
      _ = 3 * η * S_w := by ring
  · have hg_span : spanNorm g ≤ 1 - Real.exp (-S_u) := by
      rw [spanNorm_le_iff]
      intro x y
      linarith [hg_hi x, hg_lo y]
    have htv_le : finTvDist p_hat p ≤ η / 2 := by
      rw [finTvDist_apply]
      calc
        (1 / 2 : ℝ) * ∑ x : S, |p_hat x - p x|
          ≤ (1 / 2 : ℝ) * ∑ x : S, η * p x :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hrel x) (by norm_num)
        _ = (1 / 2 : ℝ) * (η * ∑ x : S, p x) := by rw [← Finset.mul_sum]
        _ = η / 2 := by rw [hp.sum_eq_one]; ring
    have hexp_diff : |expect p_hat g - expect p g| ≤ (η / 2) * (1 - Real.exp (-S_u)) :=
      (lem_tv_span hp_hat hp g).trans
        (mul_le_mul htv_le hg_span (spanNorm_nonneg g) (by positivity))
    have hlog_le : |Real.log (expect p_hat g) - Real.log (expect p g)| ≤
        ((η / 2) * (1 - Real.exp (-S_u))) / Real.exp (-S_u) :=
      (abs_log_sub_log_le_div (Real.exp_pos (-S_u)) hexp_phat_lo hexp_p_lo).trans
        (div_le_div_of_nonneg_right hexp_diff (Real.exp_nonneg _))
    have h1_exp : -S_u + 1 ≤ Real.exp (-S_u) := Real.add_one_le_exp (-S_u)
    have hexp_ge_third : (1 / 3 : ℝ) ≤ Real.exp (-S_u) := by linarith
    have hdiv_le : (1 - Real.exp (-S_u)) / Real.exp (-S_u) ≤ 3 * S_u := by
      calc
        (1 - Real.exp (-S_u)) / Real.exp (-S_u)
          ≤ S_u / Real.exp (-S_u) :=
            div_le_div_of_nonneg_right (by linarith) (Real.exp_nonneg _)
        _ ≤ S_u / (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_left hSu_nn (by norm_num) hexp_ge_third
        _ = 3 * S_u := by ring
    have hlog_le' : |Real.log (expect p_hat g) - Real.log (expect p g)| ≤
        (η / 2) * (3 * S_u) := by
      refine hlog_le.trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    calc
      lam * |Real.log (expect p_hat g) - Real.log (expect p g)|
        ≤ lam * ((η / 2) * (3 * S_u)) := mul_le_mul_of_nonneg_left hlog_le' hlam.le
      _ = (3 / 2) * η * (lam * S_u) := by ring
      _ = (3 / 2) * η * S_w := by rw [show lam * S_u = S_w from mul_div_cancel₀ S_w hlam.ne']
      _ ≤ 3 * η * S_w := by nlinarith

private lemma klDivDist_eq_sum_klFun [Fintype S] {q p : S → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : AbsCont q p) [DecidablePred (0 < p ·)] :
    klDivDist q p =
      ∑ x ∈ Finset.univ.filter (0 < p ·), p x * InformationTheory.klFun (q x / p x) := by
  have hsum_q : ∑ x ∈ Finset.univ.filter (0 < p ·), q x = 1 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (0 < p ·) q
    have hz : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x), q x = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        hac x (le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp.nonneg x))
    linarith [hq.sum_eq_one]
  have hsum_p : ∑ x ∈ Finset.univ.filter (0 < p ·), p x = 1 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (0 < p ·) p
    have hz : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ 0 < p x), p x = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hp.nonneg x)
    linarith [hp.sum_eq_one]
  have hterm : ∀ x ∈ Finset.univ.filter (0 < p ·),
      q x * Real.log (q x / p x) = p x * InformationTheory.klFun (q x / p x) - p x + q x :=
    fun x hx ↦ by
      have hpx : p x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
      rw [InformationTheory.klFun_apply]
      field_simp [hpx]
      ring
  rw [klDivDist_eq_sum_filter, Finset.sum_congr rfl hterm]
  simp [sub_add, Finset.sum_sub_distrib, hsum_p, hsum_q]

private lemma klDivDist_nonneg_of_absCont [Fintype S] {q p : S → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : AbsCont q p) : 0 ≤ klDivDist q p := by
  classical
  rw [klDivDist_eq_sum_klFun hq hp hac]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x)
    (InformationTheory.klFun_nonneg (div_nonneg (hq.nonneg x) (hp.nonneg x)))

private lemma eq_of_klDivDist_nonpos [Fintype S] {q p : S → ℝ} (hq : IsProbDist q)
    (hp : IsProbDist p) (hac : AbsCont q p) (hkl : klDivDist q p ≤ 0) : q = p := by
  classical
  have hsum0 : ∑ x ∈ Finset.univ.filter (0 < p ·),
      p x * InformationTheory.klFun (q x / p x) = 0 := by
    rw [← klDivDist_eq_sum_klFun hq hp hac]
    exact le_antisymm hkl (klDivDist_nonneg_of_absCont hq hp hac)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x)
    (InformationTheory.klFun_nonneg (div_nonneg (hq.nonneg x) (hp.nonneg x)))).mp hsum0
  ext x
  by_cases hpx : 0 < p x
  · have hx := hterm0 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩)
    have hkl0 : InformationTheory.klFun (q x / p x) = 0 :=
      (mul_eq_zero.mp hx).resolve_left hpx.ne'
    have hdiv1 : q x / p x = 1 :=
      (InformationTheory.klFun_eq_zero_iff (div_nonneg (hq.nonneg x) hpx.le)).mp hkl0
    exact (div_eq_one_iff_eq hpx.ne').mp hdiv1
  · have hp0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp.nonneg x)
    rw [hp0, hac x hp0]

private lemma klSASet_zero_eq_singleton [Fintype S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (s : S) : klSASet P 0 s = {P s} := by
  ext q_s
  simp only [mem_klSASet_iff, mem_klLocalSet_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun a ↦
    eq_of_klDivDist_nonpos (h a).1 (isTransitionKernel_iff.mp hP s a) (h a).2.1 (h a).2.2, ?_⟩
  rintro rfl a
  exact center_mem_klLocalSet (isTransitionKernel_iff.mp hP s a) le_rfl

private lemma klSSet_zero_eq_singleton [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (s : S) : klSSet P 0 s = {P s} := by
  ext q_s
  simp only [mem_klSSet_iff, mul_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · have hnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ klDivDist (q_s a) (P s a) := fun a _ ↦
      klDivDist_nonneg_of_absCont (h1 a).1 (isTransitionKernel_iff.mp hP s a) (h1 a).2
    have hsum0 : ∑ a : A, klDivDist (q_s a) (P s a) = 0 :=
      le_antisymm h2 (Finset.sum_nonneg hnn)
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    exact funext fun a ↦ eq_of_klDivDist_nonpos (h1 a).1 (isTransitionKernel_iff.mp hP s a)
      (h1 a).2 (ha0 a (Finset.mem_univ a)).le
  · rintro rfl
    exact ⟨fun a ↦ ⟨isTransitionKernel_iff.mp hP s a, absCont_refl _⟩, by simp⟩

private lemma bddAbove_klDual_pos [Fintype S] [Nonempty S] {p : S → ℝ} (hp : IsProbDist p)
    (z : S → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    BddAbove ((fun lam : ℝ ↦
      -lam * δ - lam * Real.log (expect p (fun x ↦ Real.exp (-z x / lam)))) ''
      {lam : ℝ | 0 < lam}) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty z
  refine ⟨M, ?_⟩
  rintro _ ⟨lam, hlam : 0 < lam, rfl⟩
  have hexp_ge : Real.exp (-M / lam) ≤ expect p (fun x ↦ Real.exp (-z x / lam)) := by
    have hpt : Function.const S (Real.exp (-M / lam)) ≤ fun x : S ↦ Real.exp (-z x / lam) :=
      fun x ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (neg_le_neg (Finset.le_sup' z (Finset.mem_univ x))) hlam.le)
    exact (expect_const hp (Real.exp (-M / lam))).symm.trans_le (expect_mono hp.nonneg hpt)
  have hlog_ge := Real.log_le_log (Real.exp_pos (-M / lam)) hexp_ge
  rw [Real.log_exp] at hlog_ge
  have hmul := mul_le_mul_of_nonneg_left hlog_ge hlam.le
  rw [show lam * (-M / lam) = -M by field_simp [hlam.ne']] at hmul
  nlinarith

private lemma bddAbove_s_klDual_pos [Fintype S] [Nonempty S] [Fintype A]
    {p : A → S → ℝ} (hp : ∀ a, IsProbDist (p a)) (w : A → S → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    BddAbove ((fun lam : ℝ ↦ -lam * (Fintype.card A : ℝ) * δ -
      lam * ∑ a : A, Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam)))) ''
      {lam : ℝ | 0 < lam}) := by
  refine ⟨∑ a : A, Finset.univ.sup' Finset.univ_nonempty (w a), ?_⟩
  rintro _ ⟨lam, hlam : 0 < lam, rfl⟩
  have ha_le : ∀ a : A, -lam * Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam))) ≤
      Finset.univ.sup' Finset.univ_nonempty (w a) := fun a ↦ by
    let M_a := Finset.univ.sup' Finset.univ_nonempty (w a)
    have hexp_ge : Real.exp (-M_a / lam) ≤ expect (p a) (fun x ↦ Real.exp (-w a x / lam)) := by
      have hpt : Function.const S (Real.exp (-M_a / lam)) ≤ fun x : S ↦ Real.exp (-w a x / lam) :=
        fun x ↦ Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg (Finset.le_sup' (w a) (Finset.mem_univ x))) hlam.le)
      exact (expect_const (hp a) (Real.exp (-M_a / lam))).symm.trans_le
        (expect_mono (hp a).nonneg hpt)
    have hlog_ge := Real.log_le_log (Real.exp_pos (-M_a / lam)) hexp_ge
    rw [Real.log_exp] at hlog_ge
    have hmul := mul_le_mul_of_nonneg_left hlog_ge hlam.le
    rw [show lam * (-M_a / lam) = -M_a by field_simp [hlam.ne']] at hmul
    linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ ha_le a
  have hsum_eq : (∑ a : A, -lam * Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam)))) =
      -lam * ∑ a : A, Real.log (expect (p a) (fun x ↦ Real.exp (-w a x / lam))) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hpen_nn : 0 ≤ lam * (Fintype.card A : ℝ) * δ := by positivity
  linarith

/-- **Corollary 2**: under the SA-rectangular KL uncertainty
set, on the good relative-error event `goodEvent P n η` with `η ≤ 1 / 2`, simultaneously for every
`v : S → ℝ`, stationary randomized policy `π`, state `s : S`, and discount `γ ∈ [0, 1]`,
`|T̂_γ^π(v)(s) - T_γ^π(v)(s)| ≤ 3 * η * (1 + spanNorm v)`
(`appendices/PerturbationBounds.tex`, lines 60–120). -/
theorem cor_sa_rec_kl_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : η ≤ 1 / 2) {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (klSASet (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (klSASet P δ) r γ π v s| ≤ 3 * η * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  have hη₀ : 0 ≤ η := eta_nonneg_of_mem_goodEvent hP hπ s hω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · refine (sPolicyBellmanOp_singleton_perturbation hP hr hn hω hγ₀ hγ₁ hπ v
      (klSASet_zero_eq_singleton hP_hat s) (klSASet_zero_eq_singleton hP s)).trans ?_
    nlinarith [spanNorm_nonneg v]
  · have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
    rw [lem_sa_rec_kl_dual_pos hP_hat hδ_pos r γ hπ v s,
      lem_sa_rec_kl_dual_pos hP hδ_pos r γ hπ v s, ← Finset.sum_sub_distrib]
    calc
      |∑ a : A, (π s a * sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log
            (expect (empiricalKernel ω s a)
              (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) '' {lam : ℝ | 0 < lam}) -
          π s a * sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log
            (expect (P s a)
              (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) '' {lam : ℝ | 0 < lam}))|
        ≤ ∑ a : A, π s a *
            |sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log
                (expect (empiricalKernel ω s a)
                  (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) ''
                  {lam : ℝ | 0 < lam}) -
              sSup ((fun lam : ℝ ↦ -lam * δ - lam * Real.log
                (expect (P s a)
                  (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) ''
                  {lam : ℝ | 0 < lam})| := by
          simp_rw [← mul_sub]
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hπs.nonneg a)]
      _ ≤ ∑ a : A, π s a * (3 * η * spanNorm (stagePayoff r γ v s a)) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπs.nonneg a)
          refine abs_sSup_image_sub_le ⟨1, Set.mem_ofPred.mpr zero_lt_one⟩
            (bddAbove_klDual_pos (isTransitionKernel_iff.mp hP_hat s a) _ hδ_pos.le)
            (bddAbove_klDual_pos (isTransitionKernel_iff.mp hP s a) _ hδ_pos.le) ?_
          intro lam (hlam : 0 < lam)
          have hsub : (-lam * δ - lam * Real.log (expect (empiricalKernel ω s a)
                (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) -
              (-lam * δ - lam * Real.log (expect (P s a)
                (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) =
              -(lam * Real.log (expect (empiricalKernel ω s a)
                  (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam))) -
                lam * Real.log (expect (P s a)
                  (fun x ↦ Real.exp (-stagePayoff r γ v s a x / lam)))) := by ring
          rw [hsub, abs_neg]
          exact lem_log_mgf_perturbation (isTransitionKernel_iff.mp hP s a)
            (isTransitionKernel_iff.mp hP_hat s a) hη (mem_goodEvent_iff.mp hω s a)
            (stagePayoff r γ v s a) hlam
      _ = 3 * η * ∑ a : A, π s a * spanNorm (stagePayoff r γ v s a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 3 * η * (1 + spanNorm v) :=
          mul_le_mul_of_nonneg_left (sum_policy_mul_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ v s)
            (by positivity)

/-- **Corollary 3**: under the S-rectangular KL uncertainty
set, on the good relative-error event `goodEvent P n η` with `η ≤ 1 / 2`, simultaneously for every
`v : S → ℝ`, stationary randomized policy `π`, state `s : S`, and discount `γ ∈ [0, 1]`,
`|T̂_γ^π(v)(s) - T_γ^π(v)(s)| ≤ 3 * η * (1 + spanNorm v)`
(`appendices/PerturbationBounds.tex`, lines 122–215). -/
theorem cor_s_rec_kl_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : η ≤ 1 / 2) {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (klSSet (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (klSSet P δ) r γ π v s| ≤ 3 * η * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  have hη₀ : 0 ≤ η := eta_nonneg_of_mem_goodEvent hP hπ s hω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · refine (sPolicyBellmanOp_singleton_perturbation hP hr hn hω hγ₀ hγ₁ hπ v
      (klSSet_zero_eq_singleton hP_hat s) (klSSet_zero_eq_singleton hP s)).trans ?_
    nlinarith [spanNorm_nonneg v]
  · have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
    rw [lem_s_rec_kl_dual hP_hat hδ_pos r γ hπ v s, lem_s_rec_kl_dual hP hδ_pos r γ hπ v s]
    refine abs_sSup_image_sub_le ⟨1, Set.mem_ofPred.mpr zero_lt_one⟩
      (bddAbove_s_klDual_pos (fun a ↦ isTransitionKernel_iff.mp hP_hat s a)
        (fun a x ↦ π s a * stagePayoff r γ v s a x) hδ_pos.le)
      (bddAbove_s_klDual_pos (fun a ↦ isTransitionKernel_iff.mp hP s a)
        (fun a x ↦ π s a * stagePayoff r γ v s a x) hδ_pos.le) ?_
    intro lam (hlam : 0 < lam)
    let w : A → S → ℝ := fun a x ↦ π s a * stagePayoff r γ v s a x
    have hdiff :
        (-lam * (Fintype.card A : ℝ) * δ -
            lam * ∑ a : A, Real.log (expect (empiricalKernel ω s a)
              (fun x ↦ Real.exp (-w a x / lam)))) -
          (-lam * (Fintype.card A : ℝ) * δ -
            lam * ∑ a : A, Real.log (expect (P s a) (fun x ↦ Real.exp (-w a x / lam)))) =
        -(∑ a : A, (lam * Real.log (expect (empiricalKernel ω s a)
              (fun x ↦ Real.exp (-w a x / lam))) -
            lam * Real.log (expect (P s a) (fun x ↦ Real.exp (-w a x / lam))))) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hdiff, abs_neg]
    calc
      |∑ a : A, (lam * Real.log (expect (empiricalKernel ω s a)
            (fun x ↦ Real.exp (-w a x / lam))) -
          lam * Real.log (expect (P s a) (fun x ↦ Real.exp (-w a x / lam))))|
        ≤ ∑ a : A, |lam * Real.log (expect (empiricalKernel ω s a)
              (fun x ↦ Real.exp (-w a x / lam))) -
            lam * Real.log (expect (P s a) (fun x ↦ Real.exp (-w a x / lam)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, 3 * η * spanNorm (w a) := Finset.sum_le_sum fun a _ ↦
          lem_log_mgf_perturbation (isTransitionKernel_iff.mp hP s a)
            (isTransitionKernel_iff.mp hP_hat s a) hη (mem_goodEvent_iff.mp hω s a) (w a) hlam
      _ = 3 * η * ∑ a : A, π s a * spanNorm (stagePayoff r γ v s a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hw_smul : w a = π s a • stagePayoff r γ v s a := rfl
          rw [hw_smul, spanNorm_smul_of_nonneg (hπs.nonneg a), mul_assoc]
      _ ≤ 3 * η * (1 + spanNorm v) :=
          mul_le_mul_of_nonneg_left (sum_policy_mul_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ v s)
            (by positivity)

end KLPerturbation

/-! ### 3. Corollaries 6–7: Total-Variation Perturbation Bounds -/

section TVPerturbation

variable {S A : Type*}

private lemma tvSASet_zero_eq_singleton [Fintype S] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (s : S) : tvSASet P 0 s = {P s} := by
  ext q_s
  simp only [mem_tvSASet_iff, mem_tvLocalSet_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun a ↦
    finTvDist_eq_zero_iff.mp (le_antisymm (h a).2 (finTvDist_nonneg _ _)), ?_⟩
  rintro rfl a
  exact center_mem_tvLocalSet (isTransitionKernel_iff.mp hP s a) le_rfl

private lemma tvSSet_zero_eq_singleton [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsTransitionKernel P) (s : S) : tvSSet P 0 s = {P s} := by
  ext q_s
  simp only [mem_tvSSet_iff, mul_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h2⟩ ↦ ?_, ?_⟩
  · have hnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ finTvDist (q_s a) (P s a) := fun a _ ↦
      finTvDist_nonneg _ _
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm h2 (Finset.sum_nonneg hnn))
    exact funext fun a ↦ finTvDist_eq_zero_iff.mp (ha0 a (Finset.mem_univ a))
  · rintro rfl
    exact ⟨fun a ↦ isTransitionKernel_iff.mp hP s a, by simp⟩

private lemma tvLocalSet_sInf_sub_le [Fintype S] [Nonempty S] {δ : ℝ} (hδ : 0 < δ)
    {p₁ p₂ : S → ℝ} (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) (z : S → ℝ) :
    sInf ((fun q : S → ℝ ↦ expect q z) '' tvLocalSet p₁ δ) -
      sInf ((fun q : S → ℝ ↦ expect q z) '' tvLocalSet p₂ δ) ≤
      finTvDist p₁ p₂ * spanNorm z := by
  obtain ⟨μ, hμ_nn, hμ_sp, hμ_eq⟩ := exists_tvLocalSet_dual_attained hδ hp₁ z
  have hweak₂ : expect p₂ (z - μ) - δ * spanNorm (z - μ) ≤
      sInf ((fun q : S → ℝ ↦ expect q z) '' tvLocalSet p₂ δ) := by
    refine le_csInf ⟨expect p₂ z, p₂, center_mem_tvLocalSet hp₂ hδ.le, rfl⟩ ?_
    rintro _ ⟨q, hq_mem, rfl⟩
    obtain ⟨hq_prob, hq_tv⟩ := mem_tvLocalSet_iff.mp hq_mem
    have htv := (abs_sub_le_iff.mp (lem_tv_span hp₂ hq_prob (z - μ))).1
    rw [finTvDist_comm] at htv
    have hsp := mul_le_mul_of_nonneg_right hq_tv (spanNorm_nonneg (z - μ))
    have hmo := expect_mono (f := z - μ) (g := z) hq_prob.nonneg fun x ↦ sub_le_self (z x) (hμ_nn x)
    linarith
  have hdiff : sInf ((fun q : S → ℝ ↦ expect q z) '' tvLocalSet p₁ δ) -
      sInf ((fun q : S → ℝ ↦ expect q z) '' tvLocalSet p₂ δ) ≤
      expect p₁ (z - μ) - expect p₂ (z - μ) := by linarith
  exact hdiff.trans (((le_abs_self _).trans (lem_tv_span hp₁ hp₂ (z - μ))).trans
    (mul_le_mul_of_nonneg_left hμ_sp (finTvDist_nonneg p₁ p₂)))

private lemma s_rec_tv_sub_le [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {δ : ℝ} (hδ : 0 < δ) {P₁ P₂ : S → A → S → ℝ}
    (hP₁ : IsTransitionKernel P₁) (hP₂ : IsTransitionKernel P₂)
    (r : S → A → S → ℝ) (γ : ℝ) {π : S → A → ℝ} (hπ : IsStationaryPolicy π)
    (v : S → ℝ) (s : S) :
    sPolicyBellmanOp (tvSSet P₁ δ) r γ π v s - sPolicyBellmanOp (tvSSet P₂ δ) r γ π v s ≤
      ∑ a : A, finTvDist (P₁ s a) (P₂ s a) * (π s a * spanNorm (stagePayoff r γ v s a)) := by
  obtain ⟨μ, hμ_nn, hμ_sp, hμ_eq⟩ := exists_s_rec_tv_dual_attained hP₁ hδ r γ hπ v s
  let w : A → S → ℝ := fun a x ↦ π s a * stagePayoff r γ v s a x
  let M_sp : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ spanNorm (w a - μ a))
  have hM_nn : 0 ≤ M_sp := (spanNorm_nonneg _).trans
    (Finset.le_sup' (fun a ↦ spanNorm (w a - μ a)) (Finset.mem_univ (Classical.arbitrary A)))
  have hP₂_mem : P₂ s ∈ tvSSet P₂ δ s := ⟨fun a ↦ isTransitionKernel_iff.mp hP₂ s a, by
    simp only [finTvDist_self, Finset.sum_const_zero]; positivity⟩
  have hweak₂ : (∑ a : A, expect (P₂ s a) (w a - μ a)) - (Fintype.card A : ℝ) * δ * M_sp ≤
      sPolicyBellmanOp (tvSSet P₂ δ) r γ π v s := by
    rw [sPolicyBellmanOp_apply]
    refine le_csInf ⟨_, P₂ s, hP₂_mem, rfl⟩ ?_
    rintro _ ⟨q_s, hq_mem, rfl⟩
    obtain ⟨hq_prob, hq_tv⟩ := mem_tvSSet_iff.mp hq_mem
    have ha_le : ∀ a : A, expect (P₂ s a) (w a - μ a) - finTvDist (q_s a) (P₂ s a) * M_sp ≤
        π s a * expect (q_s a) (stagePayoff r γ v s a) := fun a ↦ by
      have htv := (abs_sub_le_iff.mp
        (lem_tv_span (isTransitionKernel_iff.mp hP₂ s a) (hq_prob a) (w a - μ a))).1
      rw [finTvDist_comm] at htv
      have hsp := mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b ↦ spanNorm (w b - μ b)) (Finset.mem_univ a))
        (finTvDist_nonneg (q_s a) (P₂ s a))
      have hmo := expect_mono (f := w a - μ a) (g := w a) (hq_prob a).nonneg
        fun x ↦ sub_le_self (w a x) (hμ_nn a x)
      have hsmul : expect (q_s a) (w a) = π s a * expect (q_s a) (stagePayoff r γ v s a) :=
        expect_smul (q_s a) (π s a) (stagePayoff r γ v s a)
      linarith
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ ha_le a
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    linarith [mul_le_mul_of_nonneg_right hq_tv hM_nn]
  have hdiff : sPolicyBellmanOp (tvSSet P₁ δ) r γ π v s -
      sPolicyBellmanOp (tvSSet P₂ δ) r γ π v s ≤
      ∑ a : A, (expect (P₁ s a) (w a - μ a) - expect (P₂ s a) (w a - μ a)) := by
    rw [Finset.sum_sub_distrib]
    change _ ≤ (∑ a : A, expect (P₁ s a) fun x ↦ π s a * stagePayoff r γ v s a x - μ a x) -
      ∑ a : A, expect (P₂ s a) fun x ↦ π s a * stagePayoff r γ v s a x - μ a x
    change (∑ a : A, expect (P₂ s a) fun x ↦ π s a * stagePayoff r γ v s a x - μ a x) -
      (Fintype.card A : ℝ) * δ * Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ spanNorm fun x ↦ π s a * stagePayoff r γ v s a x - μ a x) ≤ _ at hweak₂
    linarith [hμ_eq]
  have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
  refine hdiff.trans (Finset.sum_le_sum fun a _ ↦ ?_)
  have htv := (le_abs_self _).trans
    (lem_tv_span (isTransitionKernel_iff.mp hP₁ s a) (isTransitionKernel_iff.mp hP₂ s a)
      (w a - μ a))
  have hsp : spanNorm (w a - μ a) ≤ π s a * spanNorm (stagePayoff r γ v s a) :=
    (hμ_sp a).trans_eq (spanNorm_smul_of_nonneg (hπs.nonneg a) (stagePayoff r γ v s a))
  exact htv.trans (mul_le_mul_of_nonneg_left hsp (finTvDist_nonneg _ _))

/-- **Corollary 6**: under the SA-rectangular
total-variation uncertainty set, on the good relative-error event `goodEvent P n η`, simultaneously
for every `v : S → ℝ`, stationary randomized policy `π`, state `s : S`, and discount `γ ∈ [0, 1]`,
`|T̂_γ^π(v)(s) - T_γ^π(v)(s)| ≤ (η / 2) * (1 + spanNorm v)`
(`appendices/PerturbationBounds.tex`, lines 804–897). -/
theorem cor_sa_rec_tv_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (tvSASet (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (tvSASet P δ) r γ π v s| ≤ (η / 2) * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact sPolicyBellmanOp_singleton_perturbation hP hr hn hω hγ₀ hγ₁ hπ v
      (tvSASet_zero_eq_singleton hP_hat s) (tvSASet_zero_eq_singleton hP s)
  · have hη₀ : 0 ≤ η := eta_nonneg_of_mem_goodEvent hP hπ s hω
    have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
    rw [tvSASet_eq_saLift, tvSASet_eq_saLift,
      sPolicyBellmanOp_saLift
        (fun s' a ↦ ⟨empiricalKernel ω s' a,
          center_mem_tvLocalSet (isTransitionKernel_iff.mp hP_hat s' a) hδ_pos.le⟩)
        (fun _ _ _ hq ↦ (mem_tvLocalSet_iff.mp hq).1) r γ hπ v,
      sPolicyBellmanOp_saLift
        (fun s' a ↦ ⟨P s' a, center_mem_tvLocalSet (isTransitionKernel_iff.mp hP s' a) hδ_pos.le⟩)
        (fun _ _ _ hq ↦ (mem_tvLocalSet_iff.mp hq).1) r γ hπ v,
      saPolicyBellmanOp_apply, saPolicyBellmanOp_apply, ← Finset.sum_sub_distrib]
    calc
      |∑ a : A, (π s a * sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) ''
            tvLocalSet (empiricalKernel ω s a) δ) -
          π s a * sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) ''
            tvLocalSet (P s a) δ))|
        ≤ ∑ a : A, π s a *
            |sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) ''
                tvLocalSet (empiricalKernel ω s a) δ) -
              sInf ((fun q ↦ expect q (stagePayoff r γ v s a)) '' tvLocalSet (P s a) δ)| := by
          simp_rw [← mul_sub]
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hπs.nonneg a)]
      _ ≤ ∑ a : A, π s a * ((η / 2) * spanNorm (stagePayoff r γ v s a)) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπs.nonneg a)
          have h1 := tvLocalSet_sInf_sub_le hδ_pos (isTransitionKernel_iff.mp hP_hat s a)
            (isTransitionKernel_iff.mp hP s a) (stagePayoff r γ v s a)
          have h2 := tvLocalSet_sInf_sub_le hδ_pos (isTransitionKernel_iff.mp hP s a)
            (isTransitionKernel_iff.mp hP_hat s a) (stagePayoff r γ v s a)
          rw [finTvDist_comm (P s a)] at h2
          exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (mul_le_mul_of_nonneg_right
            (finTvDist_empiricalKernel_le_of_mem_goodEvent hP hω s a) (spanNorm_nonneg _))
      _ ≤ (η / 2) * (1 + spanNorm v) :=
          sum_policy_mul_half_eta_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ hη₀ v s

/-- **Corollary 7**: under the S-rectangular total-variation
uncertainty set, on the good relative-error event `goodEvent P n η`, simultaneously for every
`v : S → ℝ`, stationary randomized policy `π`, state `s : S`, and discount `γ ∈ [0, 1]`,
`|T̂_γ^π(v)(s) - T_γ^π(v)(s)| ≤ (η / 2) * (1 + spanNorm v)`
(`appendices/PerturbationBounds.tex`, lines 899–988). -/
theorem cor_s_rec_tv_perturbation [Fintype S] [Nonempty S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (tvSSet (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (tvSSet P δ) r γ π v s| ≤ (η / 2) * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact sPolicyBellmanOp_singleton_perturbation hP hr hn hω hγ₀ hγ₁ hπ v
      (tvSSet_zero_eq_singleton hP_hat s) (tvSSet_zero_eq_singleton hP s)
  · have hA : Nonempty A := (isStationaryPolicy_iff.mp hπ s).nonempty
    have hη₀ : 0 ≤ η := eta_nonneg_of_mem_goodEvent hP hπ s hω
    have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
    have h1 := s_rec_tv_sub_le hδ_pos hP_hat hP r γ hπ v s
    have h2 := s_rec_tv_sub_le hδ_pos hP hP_hat r γ hπ v s
    have h2' : sPolicyBellmanOp (tvSSet P δ) r γ π v s -
        sPolicyBellmanOp (tvSSet (empiricalKernel ω) δ) r γ π v s ≤
        ∑ a : A, finTvDist (empiricalKernel ω s a) (P s a) *
          (π s a * spanNorm (stagePayoff r γ v s a)) := by
      refine h2.trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
      rw [finTvDist_comm]
    calc
      |sPolicyBellmanOp (tvSSet (empiricalKernel ω) δ) r γ π v s -
          sPolicyBellmanOp (tvSSet P δ) r γ π v s|
        ≤ ∑ a : A, finTvDist (empiricalKernel ω s a) (P s a) *
            (π s a * spanNorm (stagePayoff r γ v s a)) := abs_sub_le_iff.mpr ⟨h1, h2'⟩
      _ ≤ ∑ a : A, (η / 2) * (π s a * spanNorm (stagePayoff r γ v s a)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
            (finTvDist_empiricalKernel_le_of_mem_goodEvent hP hω s a)
            (mul_nonneg (hπs.nonneg a) (spanNorm_nonneg _))
      _ = (η / 2) * ∑ a : A, π s a * spanNorm (stagePayoff r γ v s a) := by
          rw [← Finset.mul_sum]
      _ ≤ (η / 2) * (1 + spanNorm v) :=
          mul_le_mul_of_nonneg_left (sum_policy_mul_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ v s)
            (by positivity)

end TVPerturbation

/-! ### 4. Corollaries 8–9: Wasserstein Perturbation Bounds -/

section WassersteinPerturbation

variable {S A : Type*}

private lemma spanNorm_infConv_le [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (w : S → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    spanNorm (fun x : S ↦ sInf ((fun y : S ↦ w y + lam * dist x y ^ ℓ) '' Set.univ)) ≤
      spanNorm w := by
  have hℓ_ne : ℓ ≠ 0 := by linarith
  let f : S → ℝ := fun x ↦ sInf ((fun y : S ↦ w y + lam * dist x y ^ ℓ) '' Set.univ)
  have hf_le : ∀ x : S, f x ≤ Finset.univ.sup' Finset.univ_nonempty w := fun x ↦ by
    have hdiag : f x ≤ w x + lam * dist x x ^ ℓ :=
      csInf_le (Set.toFinite _).bddBelow ⟨x, Set.mem_univ x, rfl⟩
    rw [dist_self, Real.zero_rpow hℓ_ne, mul_zero, add_zero] at hdiag
    exact hdiag.trans (Finset.le_sup' w (Finset.mem_univ x))
  have hf_ge : ∀ x : S, Finset.univ.inf' Finset.univ_nonempty w ≤ f x := fun x ↦ by
    refine le_csInf ⟨w x + lam * dist x x ^ ℓ, x, Set.mem_univ x, rfl⟩ ?_
    rintro _ ⟨y, -, rfl⟩
    have hm : Finset.univ.inf' Finset.univ_nonempty w ≤ w y :=
      Finset.inf'_le w (Finset.mem_univ y)
    have hpen : 0 ≤ lam * dist x y ^ ℓ := mul_nonneg hlam (Real.rpow_nonneg dist_nonneg ℓ)
    linarith
  rw [spanNorm_le_iff]
  intro x x'
  rw [spanNorm_def]
  linarith [hf_le x, hf_ge x']

private lemma bddAbove_wassersteinDual [Fintype S] [PseudoMetricSpace S]
    {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 ≤ δ) {p : S → ℝ} (hp : IsProbDist p) (w : S → ℝ) :
    BddAbove ((fun lam : ℝ ↦ -lam * δ ^ ℓ +
      expect p (fun x ↦ sInf ((fun y : S ↦ w y + lam * dist x y ^ ℓ) '' Set.univ))) ''
      {lam : ℝ | 0 ≤ lam}) := by
  have hℓ_ne : ℓ ≠ 0 := by linarith
  refine ⟨expect p w, ?_⟩
  rintro _ ⟨lam, hlam : 0 ≤ lam, rfl⟩
  have hpt : (fun x : S ↦ sInf ((fun y : S ↦ w y + lam * dist x y ^ ℓ) '' Set.univ)) ≤ w :=
    fun x ↦ by
      have hdiag : sInf ((fun y : S ↦ w y + lam * dist x y ^ ℓ) '' Set.univ) ≤
          w x + lam * dist x x ^ ℓ :=
        csInf_le (Set.toFinite _).bddBelow ⟨x, Set.mem_univ x, rfl⟩
      rwa [dist_self, Real.zero_rpow hℓ_ne, mul_zero, add_zero] at hdiag
  have hexp_le := expect_mono hp.nonneg hpt
  have hpen_nn : 0 ≤ lam * δ ^ ℓ := mul_nonneg hlam (Real.rpow_nonneg hδ ℓ)
  linarith

private lemma bddAbove_s_wassersteinDual [Fintype S] [PseudoMetricSpace S] [Fintype A]
    {ℓ δ : ℝ} (hℓ : 1 ≤ ℓ) (hδ : 0 ≤ δ) {p : A → S → ℝ} (hp : ∀ a, IsProbDist (p a))
    (w : A → S → ℝ) :
    BddAbove ((fun lam : ℝ ↦ -lam * (Fintype.card A : ℝ) * δ ^ ℓ +
      ∑ a : A, expect (p a)
        (fun x ↦ sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ))) ''
      {lam : ℝ | 0 ≤ lam}) := by
  have hℓ_ne : ℓ ≠ 0 := by linarith
  refine ⟨∑ a : A, expect (p a) (w a), ?_⟩
  rintro _ ⟨lam, hlam : 0 ≤ lam, rfl⟩
  have ha_le : ∀ a : A, expect (p a)
      (fun x ↦ sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ)) ≤
      expect (p a) (w a) := fun a ↦
    expect_mono (hp a).nonneg fun x ↦ by
      have hdiag : sInf ((fun y : S ↦ w a y + lam * dist x y ^ ℓ) '' Set.univ) ≤
          w a x + lam * dist x x ^ ℓ :=
        csInf_le (Set.toFinite _).bddBelow ⟨x, Set.mem_univ x, rfl⟩
      rwa [dist_self, Real.zero_rpow hℓ_ne, mul_zero, add_zero] at hdiag
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ ha_le a
  have hpen_nn : 0 ≤ lam * (Fintype.card A : ℝ) * δ ^ ℓ :=
    mul_nonneg (mul_nonneg hlam (Nat.cast_nonneg _)) (Real.rpow_nonneg hδ ℓ)
  linarith

/-- Positive-radius SA-rectangular `ℓ`-Wasserstein fixed-policy Bellman perturbation bound on a
`PseudoMetricSpace` (`appendices/PerturbationBounds.tex`, Corollary 8, lines 990–1053). -/
theorem cor_sa_rec_wasserstein_perturbation_of_pos [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    [Fintype A] {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (wassersteinSASet ℓ (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (wassersteinSASet ℓ P δ) r γ π v s| ≤ (η / 2) * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  have hη₀ : 0 ≤ η := eta_nonneg_of_mem_goodEvent hP hπ s hω
  have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
  rw [lem_sa_rec_wasserstein_dual hℓ hδ hP_hat r γ hπ v s,
    lem_sa_rec_wasserstein_dual hℓ hδ hP r γ hπ v s, ← Finset.sum_sub_distrib]
  calc
    |∑ a : A, (π s a * sSup ((fun lam : ℝ ↦ -lam * δ ^ ℓ + expect (empiricalKernel ω s a)
          (fun x ↦ sInf ((fun y : S ↦ stagePayoff r γ v s a y + lam * dist x y ^ ℓ) ''
            Set.univ))) '' {lam : ℝ | 0 ≤ lam}) -
        π s a * sSup ((fun lam : ℝ ↦ -lam * δ ^ ℓ + expect (P s a)
          (fun x ↦ sInf ((fun y : S ↦ stagePayoff r γ v s a y + lam * dist x y ^ ℓ) ''
            Set.univ))) '' {lam : ℝ | 0 ≤ lam}))|
      ≤ ∑ a : A, π s a *
          |sSup ((fun lam : ℝ ↦ -lam * δ ^ ℓ + expect (empiricalKernel ω s a)
              (fun x ↦ sInf ((fun y : S ↦ stagePayoff r γ v s a y + lam * dist x y ^ ℓ) ''
                Set.univ))) '' {lam : ℝ | 0 ≤ lam}) -
            sSup ((fun lam : ℝ ↦ -lam * δ ^ ℓ + expect (P s a)
              (fun x ↦ sInf ((fun y : S ↦ stagePayoff r γ v s a y + lam * dist x y ^ ℓ) ''
                Set.univ))) '' {lam : ℝ | 0 ≤ lam})| := by
        simp_rw [← mul_sub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hπs.nonneg a)]
    _ ≤ ∑ a : A, π s a * ((η / 2) * spanNorm (stagePayoff r γ v s a)) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (hπs.nonneg a)
        refine abs_sSup_image_sub_le ⟨0, Set.mem_ofPred.mpr le_rfl⟩
          (bddAbove_wassersteinDual hℓ hδ.le (isTransitionKernel_iff.mp hP_hat s a) _)
          (bddAbove_wassersteinDual hℓ hδ.le (isTransitionKernel_iff.mp hP s a) _) ?_
        intro lam (hlam : 0 ≤ lam)
        let f_lam : S → ℝ :=
          fun x ↦ sInf ((fun y : S ↦ stagePayoff r γ v s a y + lam * dist x y ^ ℓ) '' Set.univ)
        have hsub : (-lam * δ ^ ℓ + expect (empiricalKernel ω s a) f_lam) -
            (-lam * δ ^ ℓ + expect (P s a) f_lam) =
            expect (empiricalKernel ω s a) f_lam - expect (P s a) f_lam := by ring
        rw [hsub]
        exact (lem_tv_span (isTransitionKernel_iff.mp hP_hat s a)
          (isTransitionKernel_iff.mp hP s a) f_lam).trans
          (mul_le_mul (finTvDist_empiricalKernel_le_of_mem_goodEvent hP hω s a)
            (spanNorm_infConv_le hℓ (stagePayoff r γ v s a) hlam)
            (spanNorm_nonneg f_lam) (by positivity))
    _ ≤ (η / 2) * (1 + spanNorm v) :=
        sum_policy_mul_half_eta_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ hη₀ v s

/-- Positive-radius S-rectangular `ℓ`-Wasserstein fixed-policy Bellman perturbation bound on a
`PseudoMetricSpace` (`appendices/PerturbationBounds.tex`, Corollary 9, lines 1055–1126). -/
theorem cor_s_rec_wasserstein_perturbation_of_pos [Fintype S] [Nonempty S] [PseudoMetricSpace S]
    [Fintype A] {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (wassersteinSSet ℓ (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (wassersteinSSet ℓ P δ) r γ π v s| ≤ (η / 2) * (1 + spanNorm v) := by
  have hA : Nonempty A := (isStationaryPolicy_iff.mp hπ s).nonempty
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  have hη₀ : 0 ≤ η := eta_nonneg_of_mem_goodEvent hP hπ s hω
  have hπs : IsProbDist (π s) := isStationaryPolicy_iff.mp hπ s
  rw [lem_s_rec_wasserstein_dual hℓ hδ hP_hat r γ hπ v s,
    lem_s_rec_wasserstein_dual hℓ hδ hP r γ hπ v s]
  refine abs_sSup_image_sub_le ⟨0, Set.mem_ofPred.mpr le_rfl⟩
    (bddAbove_s_wassersteinDual hℓ hδ.le (fun a ↦ isTransitionKernel_iff.mp hP_hat s a)
      (fun a y ↦ π s a * stagePayoff r γ v s a y))
    (bddAbove_s_wassersteinDual hℓ hδ.le (fun a ↦ isTransitionKernel_iff.mp hP s a)
      (fun a y ↦ π s a * stagePayoff r γ v s a y)) ?_
  intro lam (hlam : 0 ≤ lam)
  let g_lam : A → S → ℝ := fun a x ↦
    sInf ((fun y : S ↦ π s a * stagePayoff r γ v s a y + lam * dist x y ^ ℓ) '' Set.univ)
  have hsub : (-lam * (Fintype.card A : ℝ) * δ ^ ℓ +
        ∑ a : A, expect (empiricalKernel ω s a) (g_lam a)) -
      (-lam * (Fintype.card A : ℝ) * δ ^ ℓ + ∑ a : A, expect (P s a) (g_lam a)) =
      ∑ a : A, (expect (empiricalKernel ω s a) (g_lam a) - expect (P s a) (g_lam a)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  calc
    |∑ a : A, (expect (empiricalKernel ω s a) (g_lam a) - expect (P s a) (g_lam a))|
      ≤ ∑ a : A, |expect (empiricalKernel ω s a) (g_lam a) - expect (P s a) (g_lam a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : A, (η / 2) * (π s a * spanNorm (stagePayoff r γ v s a)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hsp : spanNorm (g_lam a) ≤ π s a * spanNorm (stagePayoff r γ v s a) := by
          refine (spanNorm_infConv_le hℓ (fun y ↦ π s a * stagePayoff r γ v s a y) hlam).trans_eq ?_
          change spanNorm (π s a • stagePayoff r γ v s a) = _
          exact spanNorm_smul_of_nonneg (hπs.nonneg a) _
        exact (lem_tv_span (isTransitionKernel_iff.mp hP_hat s a)
          (isTransitionKernel_iff.mp hP s a) (g_lam a)).trans
          (mul_le_mul (finTvDist_empiricalKernel_le_of_mem_goodEvent hP hω s a) hsp
            (spanNorm_nonneg (g_lam a)) (by positivity))
    _ = (η / 2) * ∑ a : A, π s a * spanNorm (stagePayoff r γ v s a) := by
        rw [← Finset.mul_sum]
    _ ≤ (η / 2) * (1 + spanNorm v) :=
        mul_le_mul_of_nonneg_left (sum_policy_mul_spanNorm_stagePayoff_le hr hγ₀ hγ₁ hπ v s)
          (by positivity)

private lemma wassersteinDist_nonneg [Fintype S] [PseudoMetricSpace S] (ℓ : ℝ) (q p : S → ℝ) :
    0 ≤ wassersteinDist ℓ q p := by
  rw [wassersteinDist_def]
  refine Real.rpow_nonneg (Real.sInf_nonneg ?_) _
  rintro _ ⟨ξ, hξ, rfl⟩
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)

private lemma eq_of_wassersteinDist_nonpos [Fintype S] [MetricSpace S]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {q p : S → ℝ} (hq : IsProbDist q) (hp : IsProbDist p)
    (hw : wassersteinDist ℓ q p ≤ 0) : q = p := by
  classical
  have hℓ_pos : 0 < ℓ := by linarith
  let C : Set (S → S → ℝ) := {ξ | IsDiscreteCoupling q p ξ}
  have hC_ne : C.Nonempty := ⟨fun x y ↦ q x * p y,
    isDiscreteCoupling_mul ((isWeightVec_iff q).mpr (isProbDist_iff.mp hq))
      ((isWeightVec_iff p).mpr (isProbDist_iff.mp hp))⟩
  let cost : (S → S → ℝ) → ℝ := fun ξ ↦ ∑ x : S, ∑ y : S, dist x y ^ ℓ * ξ x y
  have hcost_cont : Continuous cost := by fun_prop
  obtain ⟨ξ₀, hξ₀, hmin⟩ :=
    (isCompact_setOf_isDiscreteCoupling q p).exists_isMinOn hC_ne hcost_cont.continuousOn
  have hcost_nn : ∀ ξ ∈ C, 0 ≤ cost ξ := fun ξ hξ ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ.nonneg x y)
  have hsInf_eq : sInf {c : ℝ | ∃ ξ : S → S → ℝ, IsDiscreteCoupling q p ξ ∧ c = cost ξ} =
      cost ξ₀ := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨ξ, hξ, rfl⟩; exact hcost_nn ξ hξ⟩ ⟨ξ₀, hξ₀, rfl⟩)
    (le_csInf ⟨cost ξ₀, ξ₀, hξ₀, rfl⟩ fun _ ⟨ξ, hξ, hc⟩ ↦ hc ▸ isMinOn_iff.mp hmin ξ hξ)
  have hw_eq0 : wassersteinDist ℓ q p = 0 := le_antisymm hw (wassersteinDist_nonneg ℓ q p)
  have hcost0 : cost ξ₀ = 0 := by
    have hrpow : (cost ξ₀ ^ (1 / ℓ)) ^ ℓ = 0 ^ ℓ := by
      rw [← hsInf_eq]
      exact congrArg (· ^ ℓ) hw_eq0
    rwa [← Real.rpow_mul (hcost_nn ξ₀ hξ₀), one_div_mul_cancel hℓ_pos.ne', Real.rpow_one,
      Real.zero_rpow hℓ_pos.ne'] at hrpow
  have hterm0 : ∀ x y : S, dist x y ^ ℓ * ξ₀ x y = 0 := fun x y ↦ by
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ₀.nonneg x' y')).mp hcost0
      x (Finset.mem_univ x)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
      mul_nonneg (Real.rpow_nonneg dist_nonneg _) (hξ₀.nonneg x y')).mp hx y (Finset.mem_univ y)
  have hoff : ∀ x y : S, x ≠ y → ξ₀ x y = 0 := fun x y hxy ↦
    (mul_eq_zero.mp (hterm0 x y)).resolve_left (Real.rpow_pos_of_pos (dist_pos.mpr hxy) ℓ).ne'
  ext x
  have hqx : q x = ξ₀ x x := by
    rw [← hξ₀.sum_snd x, ← Finset.add_sum_erase Finset.univ (ξ₀ x) (Finset.mem_univ x),
      Finset.sum_eq_zero fun y hy ↦ hoff x y (Finset.ne_of_mem_erase hy).symm, add_zero]
  have hpx : p x = ξ₀ x x := by
    rw [← hξ₀.sum_fst x, ← Finset.add_sum_erase Finset.univ (fun y ↦ ξ₀ y x) (Finset.mem_univ x),
      Finset.sum_eq_zero fun y hy ↦ hoff y x (Finset.ne_of_mem_erase hy), add_zero]
  exact hqx.trans hpx.symm

private lemma wassersteinSASet_zero_eq_singleton [Fintype S] [MetricSpace S]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (s : S) :
    wassersteinSASet ℓ P 0 s = {P s} := by
  ext q_s
  simp only [mem_wassersteinSASet_iff, mem_wassersteinLocalSet_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun a ↦
    eq_of_wassersteinDist_nonpos hℓ (h a).1 (isTransitionKernel_iff.mp hP s a) (h a).2, ?_⟩
  rintro rfl a
  exact center_mem_wassersteinLocalSet hℓ (isTransitionKernel_iff.mp hP s a) le_rfl

private lemma wassersteinSSet_zero_eq_singleton [Fintype S] [MetricSpace S] [Fintype A]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P) (s : S) :
    wassersteinSSet ℓ P 0 s = {P s} := by
  have hℓ_pos : 0 < ℓ := by linarith
  ext q_s
  simp only [mem_wassersteinSSet_iff, Real.zero_rpow hℓ_pos.ne', mul_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · have hnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ wassersteinDist ℓ (q_s a) (P s a) ^ ℓ :=
      fun a _ ↦ Real.rpow_nonneg (wassersteinDist_nonneg ℓ _ _) ℓ
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
      (le_antisymm h2 (Finset.sum_nonneg hnn))
    refine funext fun a ↦ eq_of_wassersteinDist_nonpos hℓ (h1 a)
      (isTransitionKernel_iff.mp hP s a) ?_
    have hrpow0 := congrArg (· ^ (1 / ℓ)) (ha0 a (Finset.mem_univ a))
    rw [← Real.rpow_mul (wassersteinDist_nonneg ℓ _ _), mul_one_div_cancel hℓ_pos.ne',
      Real.rpow_one, Real.zero_rpow (one_div_ne_zero hℓ_pos.ne')] at hrpow0
    exact hrpow0.le
  · rintro rfl
    refine ⟨fun a ↦ isTransitionKernel_iff.mp hP s a, ?_⟩
    rw [Finset.sum_eq_zero fun a _ ↦ by
      rw [wassersteinDist_self hℓ (isTransitionKernel_iff.mp hP s a), Real.zero_rpow hℓ_pos.ne']]

/-- **Corollary 8**: under the SA-rectangular
`ℓ`-Wasserstein (`ℓ ≥ 1`) uncertainty set, on the good relative-error event `goodEvent P n η`,
simultaneously for every `v : S → ℝ`, stationary randomized policy `π`, state `s : S`, and discount
`γ ∈ [0, 1]`, `|T̂_γ^π(v)(s) - T_γ^π(v)(s)| ≤ (η / 2) * (1 + spanNorm v)`
(`appendices/PerturbationBounds.tex`, lines 990–1053). -/
theorem cor_sa_rec_wasserstein_perturbation [Fintype S] [Nonempty S] [MetricSpace S] [Fintype A]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (wassersteinSASet ℓ (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (wassersteinSASet ℓ P δ) r γ π v s| ≤ (η / 2) * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact sPolicyBellmanOp_singleton_perturbation hP hr hn hω hγ₀ hγ₁ hπ v
      (wassersteinSASet_zero_eq_singleton hℓ hP_hat s)
      (wassersteinSASet_zero_eq_singleton hℓ hP s)
  · exact cor_sa_rec_wasserstein_perturbation_of_pos hℓ hP hr hδ_pos hn hω hγ₀ hγ₁ hπ v s

/-- **Corollary 9**: under the S-rectangular
`ℓ`-Wasserstein (`ℓ ≥ 1`) uncertainty set, on the good relative-error event `goodEvent P n η`,
simultaneously for every `v : S → ℝ`, stationary randomized policy `π`, state `s : S`, and discount
`γ ∈ [0, 1]`, `|T̂_γ^π(v)(s) - T_γ^π(v)(s)| ≤ (η / 2) * (1 + spanNorm v)`
(`appendices/PerturbationBounds.tex`, lines 1055–1126). -/
theorem cor_s_rec_wasserstein_perturbation [Fintype S] [Nonempty S] [MetricSpace S] [Fintype A]
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {P : S → A → S → ℝ} (hP : IsTransitionKernel P)
    {r : S → A → S → ℝ} (hr : IsRewardBounded r)
    {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} {ω : SampleSpace S A n} (hω : ω ∈ goodEvent P n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {π : S → A → ℝ} (hπ : IsStationaryPolicy π) (v : S → ℝ) (s : S) :
    |sPolicyBellmanOp (wassersteinSSet ℓ (empiricalKernel ω) δ) r γ π v s -
      sPolicyBellmanOp (wassersteinSSet ℓ P δ) r γ π v s| ≤ (η / 2) * (1 + spanNorm v) := by
  have hP_hat : IsTransitionKernel (empiricalKernel ω) := isTransitionKernel_empiricalKernel hn ω
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact sPolicyBellmanOp_singleton_perturbation hP hr hn hω hγ₀ hγ₁ hπ v
      (wassersteinSSet_zero_eq_singleton hℓ hP_hat s)
      (wassersteinSSet_zero_eq_singleton hℓ hP s)
  · exact cor_s_rec_wasserstein_perturbation_of_pos hℓ hP hr hδ_pos hn hω hγ₀ hγ₁ hπ v s

end WassersteinPerturbation

end Papers.arxiv_2609_32727
