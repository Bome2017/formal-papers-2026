module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02705.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heavy-Traffic Assumptions and Asymptotic Expansions

This module formalizes the heavy-traffic scaling assumptions, asymptotic parameter identities,
binomial expansion lemmas, exponential limits, and asymptotic normalization behavior for the
history-dependent two-level $M/M/1$ queue (`arXiv:2601.02705`, proved in Lean with standard
axioms).

## Main declarations

- `Papers.arxiv_2601_02705.IsHeavyTraffic`: heavy-traffic scaling and stability assumptions for
  a sequence of two-level $M/M/1$ queues indexed by $n \ge 1$.
- `Papers.arxiv_2601_02705.isHeavyTraffic_iff_tendsto`: equivalence between little-$o$ scaling
  conditions and explicit scaled convergence limits.
- `Papers.arxiv_2601_02705.exists_isHeavyTraffic`: explicit non-degenerate inhabiting sequences
  showing joint consistency of the heavy-traffic assumptions across both $b_1 \ne 0$ and
  $b_1 = 0$.
- `Papers.arxiv_2601_02705.rhoError`: higher-order traffic intensity error
  $g_i(n) = \rho_i^{(n)} - 1 - b_i / \sqrt{n}$.
- `Papers.arxiv_2601_02705.binomErrOne`, `Papers.arxiv_2601_02705.binomErrTwo`,
  `Papers.arxiv_2601_02705.exists_binomial_expand_one`,
  `Papers.arxiv_2601_02705.exists_binomial_expand_two`: first- and second-order binomial
  asymptotic expansions of $(1 + a(n))^{b(n)}$.
- `Papers.arxiv_2601_02705.tendsto_pow_exp_of_tendsto_sqrt_mul` and
  `Papers.arxiv_2601_02705.tendsto_mul_exp_pow_of_tendsto_sqrt_mul`: exponential limits of
  traffic-intensity powers under diffusion scaling.
- `Papers.arxiv_2601_02705.diffLimitNormConst`,
  `Papers.arxiv_2601_02705.stationaryNormSumClosed`,
  `Papers.arxiv_2601_02705.piZeroClosed`, and
  `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_sqrt_mul_piZeroClosed`: diffusion limit
  normalization constant $C_0$ and asymptotic convergence of $\sqrt{n}\pi^{(n)}(0, 1)$.

## Source correspondence

- Section 3 assumptions (a)–(d) and surrounding remarks: `IsHeavyTraffic`,
  `isHeavyTraffic_iff_tendsto`, `IsHeavyTraffic.tendsto_rho12`,
  `IsHeavyTraffic.isLittleO_lam1_sub_mu1`, `IsHeavyTraffic.isLittleO_lam2_sub_mu2`,
  `IsHeavyTraffic.lam1Til_eq_mu1Til`, `IsHeavyTraffic.lam2Til_eq_mu2Til`.
- Section 4 error term $g_i(n)$ and Lemma 4.1: `rhoError`, `binomErrOne`, `binomErrTwo`,
  `exists_binomial_expand_one`, `exists_binomial_expand_two`.
- Remark 2.1 closed-form normalization constant, limiting constant $C_0$, and Lemma 4.2:
  `stationaryNormSumClosed`, `piZeroClosed`, `diffLimitNormConst`,
  `IsHeavyTraffic.tendsto_sqrt_mul_piZeroClosed`.
-/

@[expose] public section

namespace Papers.arxiv_2601_02705

open Filter Asymptotics Finset
open scoped Topology

/-! ### Heavy-traffic scaling assumptions and basic consequences -/

/-- Heavy-traffic scaling regime for a sequence of history-dependent two-level $M/M/1$ queues
indexed by $n \ge 1$, combining structural positivity, stability $\rho_2^{(n)} < 1$, limiting
rates, threshold scaling $\ell_i^{(n)} = \sqrt{n}\widetilde{\ell}_i + o(\sqrt{n})$, and
heavy-traffic traffic-intensity scaling $\rho_i^{(n)} = 1 + b_i / \sqrt{n} + o(1/\sqrt{n})$. -/
def IsHeavyTraffic (ℓd ℓu : ℕ → ℕ) (lam1 lam2 mu1 mu2 : ℕ → ℝ)
    (lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ) : Prop :=
  (∀ n, 1 ≤ n → 0 < ℓd n ∧ ℓd n < ℓu n ∧
      0 < lam1 n ∧ 0 < lam2 n ∧ 0 < mu1 n ∧ 0 < mu2 n) ∧
    (∀ n, 1 ≤ n → rho2 (lam2 n) (mu2 n) < 1) ∧
    (0 < lam1Til ∧ 0 < lam2Til ∧ 0 < mu1Til ∧ 0 < mu2Til) ∧
    (Tendsto lam1 atTop (𝓝 lam1Til) ∧ Tendsto lam2 atTop (𝓝 lam2Til) ∧
      Tendsto mu1 atTop (𝓝 mu1Til) ∧ Tendsto mu2 atTop (𝓝 mu2Til)) ∧
    (0 < ldTil ∧ ldTil < luTil) ∧
    ((fun n : ℕ ↦ (ℓd n : ℝ) - Real.sqrt n * ldTil) =o[atTop] (fun n : ℕ ↦ Real.sqrt n)) ∧
    ((fun n : ℕ ↦ (ℓu n : ℝ) - Real.sqrt n * luTil) =o[atTop] (fun n : ℕ ↦ Real.sqrt n)) ∧
    b2 < 0 ∧
    ((fun n : ℕ ↦ rho1 (lam1 n) (mu1 n) - 1 - b1 / Real.sqrt n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n)) ∧
    ((fun n : ℕ ↦ rho2 (lam2 n) (mu2 n) - 1 - b2 / Real.sqrt n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n))

/-- Unfolding lemma for `IsHeavyTraffic`. -/
lemma isHeavyTraffic_def (ℓd ℓu : ℕ → ℕ) (lam1 lam2 mu1 mu2 : ℕ → ℝ)
    (lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ) :
    IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 =
      ((∀ n, 1 ≤ n → 0 < ℓd n ∧ ℓd n < ℓu n ∧
          0 < lam1 n ∧ 0 < lam2 n ∧ 0 < mu1 n ∧ 0 < mu2 n) ∧
        (∀ n, 1 ≤ n → rho2 (lam2 n) (mu2 n) < 1) ∧
        (0 < lam1Til ∧ 0 < lam2Til ∧ 0 < mu1Til ∧ 0 < mu2Til) ∧
        (Tendsto lam1 atTop (𝓝 lam1Til) ∧ Tendsto lam2 atTop (𝓝 lam2Til) ∧
          Tendsto mu1 atTop (𝓝 mu1Til) ∧ Tendsto mu2 atTop (𝓝 mu2Til)) ∧
        (0 < ldTil ∧ ldTil < luTil) ∧
        ((fun n : ℕ ↦ (ℓd n : ℝ) - Real.sqrt n * ldTil) =o[atTop] (fun n : ℕ ↦ Real.sqrt n)) ∧
        ((fun n : ℕ ↦ (ℓu n : ℝ) - Real.sqrt n * luTil) =o[atTop] (fun n : ℕ ↦ Real.sqrt n)) ∧
        b2 < 0 ∧
        ((fun n : ℕ ↦ rho1 (lam1 n) (mu1 n) - 1 - b1 / Real.sqrt n) =o[atTop]
          (fun n : ℕ ↦ 1 / Real.sqrt n)) ∧
        ((fun n : ℕ ↦ rho2 (lam2 n) (mu2 n) - 1 - b2 / Real.sqrt n) =o[atTop]
          (fun n : ℕ ↦ 1 / Real.sqrt n))) := rfl

section Projections

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

lemma IsHeavyTraffic.ld_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) : 0 < ℓd n :=
  (h.1 n hn).1

lemma IsHeavyTraffic.ld_lt_lu (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) : ℓd n < ℓu n :=
  (h.1 n hn).2.1

lemma IsHeavyTraffic.lam1_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) : 0 < lam1 n :=
  (h.1 n hn).2.2.1

lemma IsHeavyTraffic.lam2_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) : 0 < lam2 n :=
  (h.1 n hn).2.2.2.1

lemma IsHeavyTraffic.mu1_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) : 0 < mu1 n :=
  (h.1 n hn).2.2.2.2.1

lemma IsHeavyTraffic.mu2_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) : 0 < mu2 n :=
  (h.1 n hn).2.2.2.2.2

lemma IsHeavyTraffic.rho1_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) :
    0 < rho1 (lam1 n) (mu1 n) := div_pos (h.lam1_pos hn) (h.mu1_pos hn)

lemma IsHeavyTraffic.rho2_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) :
    0 < rho2 (lam2 n) (mu2 n) := div_pos (h.lam2_pos hn) (h.mu2_pos hn)

lemma IsHeavyTraffic.rho12_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) :
    0 < rho12 (lam1 n) (mu2 n) := div_pos (h.lam1_pos hn) (h.mu2_pos hn)

lemma IsHeavyTraffic.rho2_lt_one (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) {n : ℕ} (hn : 1 ≤ n) :
    rho2 (lam2 n) (mu2 n) < 1 := h.2.1 n hn

lemma IsHeavyTraffic.lam1Til_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : 0 < lam1Til := h.2.2.1.1

lemma IsHeavyTraffic.lam2Til_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : 0 < lam2Til := h.2.2.1.2.1

lemma IsHeavyTraffic.mu1Til_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : 0 < mu1Til := h.2.2.1.2.2.1

lemma IsHeavyTraffic.mu2Til_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : 0 < mu2Til := h.2.2.1.2.2.2

lemma IsHeavyTraffic.tendsto_lam1 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : Tendsto lam1 atTop (𝓝 lam1Til) :=
  h.2.2.2.1.1

lemma IsHeavyTraffic.tendsto_lam2 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : Tendsto lam2 atTop (𝓝 lam2Til) :=
  h.2.2.2.1.2.1

lemma IsHeavyTraffic.tendsto_mu1 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : Tendsto mu1 atTop (𝓝 mu1Til) :=
  h.2.2.2.1.2.2.1

lemma IsHeavyTraffic.tendsto_mu2 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : Tendsto mu2 atTop (𝓝 mu2Til) :=
  h.2.2.2.1.2.2.2

lemma IsHeavyTraffic.ldTil_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : 0 < ldTil := h.2.2.2.2.1.1

lemma IsHeavyTraffic.ldTil_lt_luTil (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : ldTil < luTil := h.2.2.2.2.1.2

lemma IsHeavyTraffic.isLittleO_ld (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ (ℓd n : ℝ) - Real.sqrt n * ldTil) =o[atTop] (fun n : ℕ ↦ Real.sqrt n) :=
  h.2.2.2.2.2.1

lemma IsHeavyTraffic.isLittleO_lu (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ (ℓu n : ℝ) - Real.sqrt n * luTil) =o[atTop] (fun n : ℕ ↦ Real.sqrt n) :=
  h.2.2.2.2.2.2.1

lemma IsHeavyTraffic.b2_neg (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : b2 < 0 := h.2.2.2.2.2.2.2.1

lemma IsHeavyTraffic.isLittleO_rho1 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ rho1 (lam1 n) (mu1 n) - 1 - b1 / Real.sqrt n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := h.2.2.2.2.2.2.2.2.1

lemma IsHeavyTraffic.isLittleO_rho2 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ rho2 (lam2 n) (mu2 n) - 1 - b2 / Real.sqrt n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := h.2.2.2.2.2.2.2.2.2

end Projections

/-! ### Helper filter and little-o equivalence lemmas -/

private lemma eventually_sqrt_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.sqrt n :=
  (eventually_ge_atTop 1).mono fun _ hn ↦ Real.sqrt_pos.mpr (by exact_mod_cast hn)

private lemma eventually_sqrt_ne_zero : ∀ᶠ n : ℕ in atTop, Real.sqrt n ≠ 0 :=
  eventually_sqrt_pos.mono fun _ h ↦ h.ne'

private lemma tendsto_sqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_one_div_sqrt_zero :
    Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_atTop

private lemma tendsto_ite_const {α β : Type*} {l : Filter α} [TopologicalSpace β]
    {P : α → Prop} [DecidablePred P] {f g : α → β} {L : β}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 L)) :
    Tendsto (fun x ↦ if P x then f x else g x) l (𝓝 L) := by
  rw [tendsto_nhds] at hf hg ⊢
  intro s hs hLs
  filter_upwards [hf s hs hLs, hg s hs hLs] with x hfx hgx
  by_cases hP : P x
  · simpa [hP] using hfx
  · simpa [hP] using hgx

/-- Characterization of $f(n) - \sqrt{n}\,c = o(\sqrt{n})$ as $f(n) / \sqrt{n} \to c$. -/
lemma isLittleO_sub_sqrt_iff_tendsto_div_sqrt {f : ℕ → ℝ} {c : ℝ} :
    (fun n : ℕ ↦ f n - Real.sqrt n * c) =o[atTop] (fun n : ℕ ↦ Real.sqrt n) ↔
      Tendsto (fun n : ℕ ↦ f n / Real.sqrt n) atTop (𝓝 c) := by
  rw [isLittleO_iff_tendsto' (eventually_sqrt_ne_zero.mono fun _ h0 h ↦ (h0 h).elim)]
  conv_rhs => rw [← tendsto_sub_nhds_zero_iff]
  constructor <;> intro h <;> refine h.congr' (eventually_sqrt_ne_zero.mono fun n h0 ↦ ?_)
  · rw [sub_div, mul_div_cancel_left₀ _ h0]
  · dsimp only; rw [sub_div, mul_div_cancel_left₀ _ h0]

/-- Characterization of $r(n) - 1 - b/\sqrt{n} = o(1/\sqrt{n})$ as $\sqrt{n}(r(n) - 1) \to b$. -/
lemma isLittleO_sub_one_sub_div_sqrt_iff_tendsto_mul {r : ℕ → ℝ} {b : ℝ} :
    (fun n : ℕ ↦ r n - 1 - b / Real.sqrt n) =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) ↔
      Tendsto (fun n : ℕ ↦ Real.sqrt n * (r n - 1)) atTop (𝓝 b) := by
  have hne : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / Real.sqrt n = 0 →
      r n - 1 - b / Real.sqrt n = 0 :=
    eventually_sqrt_ne_zero.mono fun _ h0 h ↦ by simp [h0] at h
  rw [isLittleO_iff_tendsto' hne]
  conv_rhs => rw [← tendsto_sub_nhds_zero_iff]
  constructor <;> intro h <;> refine h.congr' (eventually_sqrt_ne_zero.mono fun n h0 ↦ ?_)
  · field_simp [h0]
  · field_simp [h0]

/-- Characterization of $r(n) - 1 - b/\sqrt{n} = o(1/\sqrt{n})$ as
$\sqrt{n}(1 - r(n)) \to -b$. -/
lemma isLittleO_sub_one_sub_div_sqrt_iff_tendsto_one_sub {r : ℕ → ℝ} {b : ℝ} :
    (fun n : ℕ ↦ r n - 1 - b / Real.sqrt n) =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) ↔
      Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - r n)) atTop (𝓝 (-b)) := by
  rw [isLittleO_sub_one_sub_div_sqrt_iff_tendsto_mul]
  exact ⟨fun h ↦ by simpa [mul_sub, neg_sub] using h.neg,
    fun h ↦ by simpa [mul_sub, neg_sub] using h.neg⟩

/-- Equivalence between `IsHeavyTraffic` and the limit form of the threshold and traffic
intensity conditions. -/
theorem isHeavyTraffic_iff_tendsto (ℓd ℓu : ℕ → ℕ) (lam1 lam2 mu1 mu2 : ℕ → ℝ)
    (lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ) :
    IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 ↔
      (∀ n, 1 ≤ n → 0 < ℓd n ∧ ℓd n < ℓu n ∧
          0 < lam1 n ∧ 0 < lam2 n ∧ 0 < mu1 n ∧ 0 < mu2 n) ∧
        (∀ n, 1 ≤ n → rho2 (lam2 n) (mu2 n) < 1) ∧
        (0 < lam1Til ∧ 0 < lam2Til ∧ 0 < mu1Til ∧ 0 < mu2Til) ∧
        (Tendsto lam1 atTop (𝓝 lam1Til) ∧ Tendsto lam2 atTop (𝓝 lam2Til) ∧
          Tendsto mu1 atTop (𝓝 mu1Til) ∧ Tendsto mu2 atTop (𝓝 mu2Til)) ∧
        (0 < ldTil ∧ ldTil < luTil) ∧
        Tendsto (fun n : ℕ ↦ (ℓd n : ℝ) / Real.sqrt n) atTop (𝓝 ldTil) ∧
        Tendsto (fun n : ℕ ↦ (ℓu n : ℝ) / Real.sqrt n) atTop (𝓝 luTil) ∧
        b2 < 0 ∧
        Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - rho1 (lam1 n) (mu1 n))) atTop (𝓝 (-b1)) ∧
        Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n))) atTop (𝓝 (-b2)) := by
  simp only [isHeavyTraffic_def, isLittleO_sub_sqrt_iff_tendsto_div_sqrt,
    isLittleO_sub_one_sub_div_sqrt_iff_tendsto_one_sub]

/-! ### Heavy-traffic parameter remarks and derived limits -/

section Remarks

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

/-- Strict positivity of the limiting cross traffic ratio
$\widetilde{\rho}_{12} = \widetilde{\lambda}_1 / \widetilde{\mu}_2$. -/
lemma IsHeavyTraffic.rho12Til_pos (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : 0 < rho12 lam1Til mu2Til :=
  div_pos h.lam1Til_pos h.mu2Til_pos

/-- Convergence $\rho_{12}^{(n)} \to \widetilde{\rho}_{12} = \widetilde{\lambda}_1 /
\widetilde{\mu}_2$. -/
theorem IsHeavyTraffic.tendsto_rho12 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ rho12 (lam1 n) (mu2 n)) atTop (𝓝 (rho12 lam1Til mu2Til)) :=
  h.tendsto_lam1.div h.tendsto_mu2 h.mu2Til_pos.ne'

/-- If $\ell_d^{(n)} < \ell_u^{(n)}$ eventually and
$\ell_i^{(n)} / \sqrt{n} \to \widetilde{\ell}_i$, then
$\widetilde{\ell}_d \le \widetilde{\ell}_u$. -/
lemma ldTil_le_luTil_of_eventually_lt {ℓd ℓu : ℕ → ℕ} {ldTil luTil : ℝ}
    (hlt : ∀ᶠ n in atTop, ℓd n < ℓu n)
    (hd : Tendsto (fun n : ℕ ↦ (ℓd n : ℝ) / Real.sqrt n) atTop (𝓝 ldTil))
    (hu : Tendsto (fun n : ℕ ↦ (ℓu n : ℝ) / Real.sqrt n) atTop (𝓝 luTil)) : ldTil ≤ luTil := by
  refine le_of_tendsto_of_tendsto hd hu ?_
  filter_upwards [hlt, eventually_sqrt_pos] with n hn hsq
  gcongr

/-- Asymptotic drift expansion $\lambda_1^{(n)} - \mu_1^{(n)} =
\frac{b_1}{\sqrt{n}}\mu_1^{(n)} + o(1/\sqrt{n})$. -/
theorem IsHeavyTraffic.isLittleO_lam1_sub_mu1 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ lam1 n - mu1 n - (b1 / Real.sqrt n) * mu1 n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  have hmul : (fun n : ℕ ↦ mu1 n * (rho1 (lam1 n) (mu1 n) - 1 - b1 / Real.sqrt n)) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
    simpa using (h.tendsto_mu1.isBigO_one ℝ).mul_isLittleO h.isLittleO_rho1
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmu : mu1 n ≠ 0 := (h.mu1_pos hn).ne'
  simp only [rho1_apply]
  field_simp [hmu]

/-- Asymptotic drift expansion $\lambda_2^{(n)} - \mu_2^{(n)} =
\frac{b_2}{\sqrt{n}}\mu_2^{(n)} + o(1/\sqrt{n})$. -/
theorem IsHeavyTraffic.isLittleO_lam2_sub_mu2 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ lam2 n - mu2 n - (b2 / Real.sqrt n) * mu2 n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
  have hmul : (fun n : ℕ ↦ mu2 n * (rho2 (lam2 n) (mu2 n) - 1 - b2 / Real.sqrt n)) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := by
    simpa using (h.tendsto_mu2.isBigO_one ℝ).mul_isLittleO h.isLittleO_rho2
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hmu : mu2 n ≠ 0 := (h.mu2_pos hn).ne'
  simp only [rho2_apply]
  field_simp [hmu]

/-- Equality of limiting arrival and service rates $\widetilde{\lambda}_1 = \widetilde{\mu}_1$. -/
theorem IsHeavyTraffic.lam1Til_eq_mu1Til (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : lam1Til = mu1Til := by
  have h0 : Tendsto (fun n : ℕ ↦ lam1 n - mu1 n - (b1 / Real.sqrt n) * mu1 n) atTop (𝓝 0) :=
    h.isLittleO_lam1_sub_mu1.trans_tendsto tendsto_one_div_sqrt_zero
  have hlim : Tendsto (fun n : ℕ ↦ lam1 n - mu1 n - (b1 / Real.sqrt n) * mu1 n) atTop
      (𝓝 (lam1Til - mu1Til - 0 * mu1Til)) :=
    (h.tendsto_lam1.sub h.tendsto_mu1).sub
      ((tendsto_const_nhds.div_atTop tendsto_sqrt_atTop).mul h.tendsto_mu1)
  linarith [tendsto_nhds_unique hlim h0]

/-- Equality of limiting arrival and service rates $\widetilde{\lambda}_2 = \widetilde{\mu}_2$. -/
theorem IsHeavyTraffic.lam2Til_eq_mu2Til (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) : lam2Til = mu2Til := by
  have h0 : Tendsto (fun n : ℕ ↦ lam2 n - mu2 n - (b2 / Real.sqrt n) * mu2 n) atTop (𝓝 0) :=
    h.isLittleO_lam2_sub_mu2.trans_tendsto tendsto_one_div_sqrt_zero
  have hlim : Tendsto (fun n : ℕ ↦ lam2 n - mu2 n - (b2 / Real.sqrt n) * mu2 n) atTop
      (𝓝 (lam2Til - mu2Til - 0 * mu2Til)) :=
    (h.tendsto_lam2.sub h.tendsto_mu2).sub
      ((tendsto_const_nhds.div_atTop tendsto_sqrt_atTop).mul h.tendsto_mu2)
  linarith [tendsto_nhds_unique hlim h0]

lemma IsHeavyTraffic.tendsto_ld_div_sqrt (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ (ℓd n : ℝ) / Real.sqrt n) atTop (𝓝 ldTil) :=
  isLittleO_sub_sqrt_iff_tendsto_div_sqrt.mp h.isLittleO_ld

lemma IsHeavyTraffic.tendsto_lu_div_sqrt (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ (ℓu n : ℝ) / Real.sqrt n) atTop (𝓝 luTil) :=
  isLittleO_sub_sqrt_iff_tendsto_div_sqrt.mp h.isLittleO_lu

lemma IsHeavyTraffic.tendsto_sqrt_mul_rho1_sub_one (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (rho1 (lam1 n) (mu1 n) - 1)) atTop (𝓝 b1) :=
  isLittleO_sub_one_sub_div_sqrt_iff_tendsto_mul.mp h.isLittleO_rho1

lemma IsHeavyTraffic.tendsto_sqrt_mul_rho2_sub_one (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (rho2 (lam2 n) (mu2 n) - 1)) atTop (𝓝 b2) :=
  isLittleO_sub_one_sub_div_sqrt_iff_tendsto_mul.mp h.isLittleO_rho2

lemma IsHeavyTraffic.tendsto_sqrt_mul_one_sub_rho1 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - rho1 (lam1 n) (mu1 n))) atTop (𝓝 (-b1)) :=
  isLittleO_sub_one_sub_div_sqrt_iff_tendsto_one_sub.mp h.isLittleO_rho1

lemma IsHeavyTraffic.tendsto_sqrt_mul_one_sub_rho2 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n))) atTop (𝓝 (-b2)) :=
  isLittleO_sub_one_sub_div_sqrt_iff_tendsto_one_sub.mp h.isLittleO_rho2

private lemma tendsto_one_of_tendsto_sqrt_mul_sub_one {r : ℕ → ℝ} {b : ℝ}
    (hr : Tendsto (fun n : ℕ ↦ Real.sqrt n * (r n - 1)) atTop (𝓝 b)) :
    Tendsto r atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ r n - 1) atTop (𝓝 0) := by
    refine (hr.div_atTop tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_sqrt_ne_zero] with n h0
    rw [mul_div_cancel_left₀ _ h0]
  simpa using hsub.add_const 1

lemma IsHeavyTraffic.tendsto_rho1 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ rho1 (lam1 n) (mu1 n)) atTop (𝓝 1) :=
  tendsto_one_of_tendsto_sqrt_mul_sub_one h.tendsto_sqrt_mul_rho1_sub_one

lemma IsHeavyTraffic.tendsto_rho2 (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ rho2 (lam2 n) (mu2 n)) atTop (𝓝 1) :=
  tendsto_one_of_tendsto_sqrt_mul_sub_one h.tendsto_sqrt_mul_rho2_sub_one

lemma IsHeavyTraffic.rho1_ne_one_eventually (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) (hb1 : b1 ≠ 0) :
    ∀ᶠ n in atTop, rho1 (lam1 n) (mu1 n) ≠ 1 := by
  have hne := h.tendsto_sqrt_mul_one_sub_rho1.eventually_ne (neg_ne_zero.mpr hb1)
  filter_upwards [hne] with n hn heq
  exact hn (by rw [heq]; simp)

end Remarks

/-! ### Non-vacuity of the heavy-traffic assumptions -/

/-- Explicit non-degenerate heavy-traffic queueing sequence for any drift parameters
$b_1 \in \mathbb{R}$, $b_2 < 0$ and threshold limits
$0 < \widetilde{\ell}_d < \widetilde{\ell}_u$. -/
theorem exists_isHeavyTraffic {b1 b2 ldTil luTil : ℝ}
    (hb2 : b2 < 0) (hld : 0 < ldTil) (hlt : ldTil < luTil) :
    ∃ (ℓd ℓu : ℕ → ℕ) (lam1 lam2 mu1 mu2 : ℕ → ℝ),
      IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 1 1 1 1 ldTil luTil b1 b2 := by
  let ℓd : ℕ → ℕ := fun n ↦ Nat.floor (ldTil * Real.sqrt n) + 1
  let ℓu : ℕ → ℕ := fun n ↦ max (ℓd n + 1) (Nat.ceil (luTil * Real.sqrt n))
  let lam1 : ℕ → ℝ := fun n ↦ if 0 < 1 + b1 / Real.sqrt n then 1 + b1 / Real.sqrt n else 1
  let lam2 : ℕ → ℝ := fun n ↦ 1 / (1 + (-b2) / Real.sqrt n)
  let mu1 : ℕ → ℝ := fun _ ↦ 1
  let mu2 : ℕ → ℝ := fun _ ↦ 1
  refine ⟨ℓd, ℓu, lam1, lam2, mu1, mu2, ?_⟩
  rw [isHeavyTraffic_iff_tendsto]
  have hlam1_ev : ∀ᶠ n : ℕ in atTop, lam1 n = 1 + b1 / Real.sqrt n := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 + b1 / Real.sqrt n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop)
    exact (hlim.eventually_const_lt zero_lt_one).mono fun n hn ↦ by simp [lam1, hn]
  have hld_tend : Tendsto (fun n : ℕ ↦ (ℓd n : ℝ) / Real.sqrt n) atTop (𝓝 ldTil) := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        ldTil ≤ (ℓd n : ℝ) / Real.sqrt n ∧ (ℓd n : ℝ) / Real.sqrt n ≤ ldTil + 1 / Real.sqrt n := by
      filter_upwards [eventually_sqrt_pos] with n hsq
      have hfl1 := Nat.lt_floor_add_one (ldTil * Real.sqrt n)
      have hfl2 := Nat.floor_le (mul_nonneg hld.le hsq.le)
      have hcast : (ℓd n : ℝ) = (Nat.floor (ldTil * Real.sqrt n) : ℝ) + 1 := by simp [ℓd]
      rw [hcast]
      exact ⟨(le_div_iff₀ hsq).mpr hfl1.le, (div_le_iff₀ hsq).mpr (by
        rw [add_mul, one_div_mul_cancel hsq.ne']; linarith)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add tendsto_one_div_sqrt_zero)
      (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
  have hlu_ev : ∀ᶠ n : ℕ in atTop, ℓu n = Nat.ceil (luTil * Real.sqrt n) := by
    have hbig : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (luTil - ldTil) * Real.sqrt n :=
      (tendsto_sqrt_atTop.const_mul_atTop (sub_pos.mpr hlt)).eventually_ge_atTop 2
    filter_upwards [hbig, eventually_sqrt_pos] with n hn hsq
    have hfl : (ℓd n + 1 : ℝ) ≤ ldTil * Real.sqrt n + 2 := by
      have := Nat.floor_le (mul_nonneg hld.le hsq.le)
      simp only [ℓd, Nat.cast_add, Nat.cast_one]; linarith
    have hle_ceil : ((ℓd n + 1 : ℕ) : ℝ) ≤ (Nat.ceil (luTil * Real.sqrt n) : ℝ) := by
      push_cast
      exact (show (ℓd n + 1 : ℝ) ≤ luTil * Real.sqrt n by linarith).trans (Nat.le_ceil _)
    exact max_eq_right (by exact_mod_cast hle_ceil)
  have hlu_tend : Tendsto (fun n : ℕ ↦ (ℓu n : ℝ) / Real.sqrt n) atTop (𝓝 luTil) := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        luTil ≤ (Nat.ceil (luTil * Real.sqrt n) : ℝ) / Real.sqrt n ∧
          (Nat.ceil (luTil * Real.sqrt n) : ℝ) / Real.sqrt n ≤ luTil + 1 / Real.sqrt n := by
      filter_upwards [eventually_sqrt_pos] with n hsq
      have hc1 := Nat.le_ceil (luTil * Real.sqrt n)
      have hc2 := Nat.ceil_lt_add_one (mul_nonneg (hld.trans hlt).le hsq.le)
      exact ⟨(le_div_iff₀ hsq).mpr hc1, (div_le_iff₀ hsq).mpr (by
        rw [add_mul, one_div_mul_cancel hsq.ne']; linarith)⟩
    refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add tendsto_one_div_sqrt_zero)
      (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)).congr' ?_
    filter_upwards [hlu_ev] with n hn
    rw [hn]
  have hb2p : 0 < -b2 := neg_pos.mpr hb2
  refine ⟨?_, ?_, by norm_num, ⟨?_, ?_, tendsto_const_nhds, tendsto_const_nhds⟩,
    ⟨hld, hlt⟩, hld_tend, hlu_tend, hb2, ?_, ?_⟩
  · intro n hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hpos1 : 0 < lam1 n := by dsimp only [lam1]; split_ifs with hp <;> [exact hp; exact one_pos]
    have hpos2 : 0 < lam2 n := by dsimp only [lam2]; positivity
    exact ⟨Nat.succ_pos _, Nat.lt_of_succ_le (le_max_left _ _), hpos1, hpos2, one_pos, one_pos⟩
  · intro n hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hgt : 1 < 1 + (-b2) / Real.sqrt n := lt_add_of_pos_right 1 (div_pos hb2p hsq)
    simpa [rho2_apply, lam2, mu2] using inv_lt_one_of_one_lt₀ hgt
  · have hlim1 : Tendsto (fun n : ℕ ↦ 1 + b1 / Real.sqrt n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop)
    exact hlim1.congr' (hlam1_ev.mono fun n hn ↦ hn.symm)
  · have hc1 : Tendsto (fun _ : ℕ ↦ (-b2 : ℝ)) atTop (𝓝 (-b2)) := tendsto_const_nhds
    have hden : Tendsto (fun n : ℕ ↦ 1 + (-b2) / Real.sqrt n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hc1.div_atTop tendsto_sqrt_atTop)
    simpa [lam2, one_div] using hden.inv₀ one_ne_zero
  · have hc1 : Tendsto (fun _ : ℕ ↦ -b1) atTop (𝓝 (-b1)) := tendsto_const_nhds
    refine hc1.congr' ?_
    filter_upwards [hlam1_ev, eventually_sqrt_ne_zero] with n hn h0
    simp only [rho1_apply, mu1, div_one, hn]; field_simp [h0]; ring
  · have hc : Tendsto (fun _ : ℕ ↦ (-b2 : ℝ)) atTop (𝓝 (-b2)) := tendsto_const_nhds
    have hden : Tendsto (fun n : ℕ ↦ 1 + (-b2) / Real.sqrt n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hc.div_atTop tendsto_sqrt_atTop)
    have hlim : Tendsto (fun n : ℕ ↦ (-b2) * (1 + (-b2) / Real.sqrt n)⁻¹) atTop (𝓝 (-b2)) := by
      simpa using (hden.inv₀ one_ne_zero).const_mul (-b2)
    refine hlim.congr' ?_
    filter_upwards [eventually_sqrt_pos] with n hsq
    have hden_ne : 1 + (-b2) / Real.sqrt n ≠ 0 := by positivity
    rw [rho2_apply]
    dsimp only [lam2, mu2]
    rw [div_one]
    field_simp [hsq.ne', hden_ne]
    ring

/-! ### Higher-order traffic intensity error and binomial expansion lemmas -/

/-- Higher-order heavy-traffic error term $g_i(n) = \rho_i^{(n)} - 1 - b_i / \sqrt{n}$. -/
noncomputable def rhoError (rho b : ℝ) (n : ℕ) : ℝ := rho - 1 - b / Real.sqrt n

/-- Unfolding lemma for `rhoError`. -/
lemma rhoError_def (rho b : ℝ) (n : ℕ) : rhoError rho b n = rho - 1 - b / Real.sqrt n := rfl

@[simp, grind =] lemma rhoError_apply (rho b : ℝ) (n : ℕ) :
    rhoError rho b n = rho - 1 - b / Real.sqrt n := rfl

lemma IsHeavyTraffic.isLittleO_rhoError_one {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
    {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ rhoError (rho1 (lam1 n) (mu1 n)) b1 n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := h.isLittleO_rho1

lemma IsHeavyTraffic.isLittleO_rhoError_two {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
    {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    (fun n : ℕ ↦ rhoError (rho2 (lam2 n) (mu2 n)) b2 n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) := h.isLittleO_rho2

/-- If $g(n) = r(n) - 1 - b / \sqrt{n} = o(1/\sqrt{n})$, then $\sqrt{n}\, g(n) \to 0$. -/
lemma tendsto_sqrt_mul_rhoError_of_isLittleO {r : ℕ → ℝ} {b : ℝ}
    (hr : (fun n : ℕ ↦ rhoError (r n) b n) =o[atTop] (fun n ↦ 1 / Real.sqrt n)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * rhoError (r n) b n) atTop (𝓝 0) := by
  refine hr.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_sqrt_ne_zero] with n h0
  rw [div_div_eq_mul_div, div_one, mul_comm]

/-- First-order binomial remainder coefficient in
$(1 + a)^b = 1 + ab(1 + \mathrm{binomErrOne}(a, b))$ for $b \ge 1$. -/
noncomputable def binomErrOne (a : ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ range (b - 1), ((b - 1).choose (j + 1) : ℝ) / ((j : ℝ) + 2) * a ^ (j + 1)

/-- Second-order binomial remainder coefficient in
$(1 + a)^b = 1 + ab\left(1 + \frac{a(b - 1)}{2}(1 + \mathrm{binomErrTwo}(a, b))\right)$ for
$b \ge 2$. -/
noncomputable def binomErrTwo (a : ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ range (b - 2),
    2 * ((b - 2).choose (j + 1) : ℝ) / (((j : ℝ) + 3) * ((j : ℝ) + 2)) * a ^ (j + 1)

private lemma cast_succ_mul_choose_eq (n k : ℕ) :
    ((n : ℝ) + 1) * (n.choose k : ℝ) = ((k : ℝ) + 1) * ((n + 1).choose (k + 1) : ℝ) := by
  have hcast : (((n + 1) * n.choose k : ℕ) : ℝ) =
      (((n + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) :=
    congrArg Nat.cast (Nat.add_one_mul_choose_eq n k)
  push_cast at hcast
  linarith

/-- Exact first-order binomial identity for all $a \in \mathbb{R}$ and $b \ge 1$. -/
theorem pow_one_add_eq_expand_one (a : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    (1 + a) ^ b = 1 + a * (b : ℝ) * (1 + binomErrOne a b) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  have hpow : (1 + a) ^ (m + 1) =
      (∑ j ∈ range m, ((m + 1).choose (j + 2) : ℝ) * a ^ (j + 2)) + 1 + a * ((m + 1 : ℕ) : ℝ) := by
    rw [add_comm 1 a, add_pow a 1 (m + 1), sum_range_succ', sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [show (0 + 1 : ℕ) = 1 by rfl, Nat.choose_one_right]
    have hsum : ∑ x ∈ range m, a ^ (x + 1 + 1) * ((m + 1).choose (x + 1 + 1) : ℝ) =
        ∑ j ∈ range m, ((m + 1).choose (j + 2) : ℝ) * a ^ (j + 2) :=
      sum_congr rfl fun j _ ↦ by simp only [add_assoc]; ring
    rw [hsum]
    ring
  rw [hpow]
  have hterm : ∑ j ∈ range m, ((m + 1).choose (j + 2) : ℝ) * a ^ (j + 2) =
      a * ((m + 1 : ℕ) : ℝ) * binomErrOne a (m + 1) := by
    simp only [binomErrOne, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hid := cast_succ_mul_choose_eq m (j + 1)
    push_cast at hid ⊢
    have hj : (j : ℝ) + 2 ≠ 0 := by positivity
    rw [show a ^ (j + 2) = a * a ^ (j + 1) by ring]
    field_simp [hj]
    linear_combination a * a ^ (j + 1) * hid.symm
  rw [hterm]
  ring

/-- Exact second-order binomial identity for all $a \in \mathbb{R}$ and $b \ge 2$. -/
theorem pow_one_add_eq_expand_two (a : ℝ) {b : ℕ} (hb : 2 ≤ b) :
    (1 + a) ^ b =
      1 + a * (b : ℝ) * (1 + a * ((b : ℝ) - 1) / 2 * (1 + binomErrTwo a b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, (Nat.sub_add_cancel hb).symm⟩
  have hpow : (1 + a) ^ (m + 2) =
      (∑ j ∈ range m, ((m + 2).choose (j + 3) : ℝ) * a ^ (j + 3)) + 1 +
        a * ((m + 2 : ℕ) : ℝ) + a * ((m + 2 : ℕ) : ℝ) * (a * (((m + 2 : ℕ) : ℝ) - 1) / 2) := by
    rw [add_comm 1 a, add_pow a 1 (m + 2), sum_range_succ', sum_range_succ', sum_range_succ']
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [show (0 + 1 + 1 : ℕ) = 2 by rfl, show (0 + 1 : ℕ) = 1 by rfl, Nat.choose_one_right]
    have hch2 : ((m + 2).choose 2 : ℝ) = ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) / 2 := by
      have hid := cast_succ_mul_choose_eq (m + 1) 1
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hid ⊢
      linarith
    have hsum : ∑ x ∈ range m, a ^ (x + 1 + 1 + 1) * ((m + 2).choose (x + 1 + 1 + 1) : ℝ) =
        ∑ j ∈ range m, ((m + 2).choose (j + 3) : ℝ) * a ^ (j + 3) :=
      sum_congr rfl fun j _ ↦ by rw [show j + 1 + 1 + 1 = j + 3 by omega, mul_comm]
    rw [hsum, hch2]
    ring
  rw [hpow]
  have hterm : ∑ j ∈ range m, ((m + 2).choose (j + 3) : ℝ) * a ^ (j + 3) =
      a * ((m + 2 : ℕ) : ℝ) * (a * (((m + 2 : ℕ) : ℝ) - 1) / 2) * binomErrTwo a (m + 2) := by
    simp only [binomErrTwo, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hid1 := cast_succ_mul_choose_eq (m + 1) (j + 2)
    have hid2 := cast_succ_mul_choose_eq m (j + 1)
    push_cast at hid1 hid2 ⊢
    have hid : ((m : ℝ) + 2) * (((m : ℝ) + 2) - 1) * (m.choose (j + 1) : ℝ) =
        ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((m + 2).choose (j + 3) : ℝ) := by
      calc
        ((m : ℝ) + 2) * (((m : ℝ) + 2) - 1) * (m.choose (j + 1) : ℝ)
            = ((m : ℝ) + 2) * (((j : ℝ) + 2) * ((m + 1).choose (j + 2) : ℝ)) := by
              linear_combination ((m : ℝ) + 2) * hid2
        _ = ((j : ℝ) + 2) * (((m : ℝ) + 2) * ((m + 1).choose (j + 2) : ℝ)) := by ring
        _ = ((j : ℝ) + 2) * (((j : ℝ) + 3) * ((m + 2).choose (j + 3) : ℝ)) := by
              linear_combination ((j : ℝ) + 2) * hid1
        _ = ((j : ℝ) + 3) * ((j : ℝ) + 2) * ((m + 2).choose (j + 3) : ℝ) := by ring
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    have hj3 : (j : ℝ) + 3 ≠ 0 := by positivity
    rw [show a ^ (j + 3) = a * a * a ^ (j + 1) by ring]
    field_simp [hj2, hj3]
    linear_combination a ^ 2 * a ^ (j + 1) * hid.symm
  rw [hterm]
  ring

private lemma abs_binomErr_sum_le (a : ℝ) (m : ℕ) :
    ∑ j ∈ range m, (m.choose (j + 1) : ℝ) * |a| ^ (j + 1) = (1 + |a|) ^ m - 1 := by
  have h := add_pow |a| 1 m
  rw [sum_range_succ'] at h
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at h
  have hsum : ∑ x ∈ range m, |a| ^ (x + 1) * (m.choose (x + 1) : ℝ) =
      ∑ j ∈ range m, (m.choose (j + 1) : ℝ) * |a| ^ (j + 1) :=
    sum_congr rfl fun j _ ↦ by ring
  rw [hsum, add_comm |a| 1] at h
  linarith

/-- Uniform norm bound $|\mathrm{binomErrOne}(a, b)| \le (1 + |a|)^b - 1$ for $b \ge 1$. -/
lemma abs_binomErrOne_le (a : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    |binomErrOne a b| ≤ (1 + |a|) ^ b - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  calc
    |binomErrOne a (m + 1)|
        ≤ ∑ j ∈ range m, |((m.choose (j + 1) : ℝ) / ((j : ℝ) + 2) * a ^ (j + 1))| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range m, (m.choose (j + 1) : ℝ) * |a| ^ (j + 1) := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
          gcongr
          exact div_le_self (by positivity) (by linarith)
    _ = (1 + |a|) ^ m - 1 := abs_binomErr_sum_le a m
    _ ≤ (1 + |a|) ^ (m + 1) - 1 := sub_le_sub_right
          (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg a)) (Nat.le_succ m)) 1

/-- Uniform norm bound $|\mathrm{binomErrTwo}(a, b)| \le (1 + |a|)^b - 1$ for $b \ge 2$. -/
lemma abs_binomErrTwo_le (a : ℝ) {b : ℕ} (hb : 2 ≤ b) :
    |binomErrTwo a b| ≤ (1 + |a|) ^ b - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, (Nat.sub_add_cancel hb).symm⟩
  calc
    |binomErrTwo a (m + 2)|
        ≤ ∑ j ∈ range m,
            |(2 * (m.choose (j + 1) : ℝ) / (((j : ℝ) + 3) * ((j : ℝ) + 2)) * a ^ (j + 1))| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range m, (m.choose (j + 1) : ℝ) * |a| ^ (j + 1) := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (by positivity),
            abs_of_nonneg (by positivity)]
          have hj : (2 : ℝ) ≤ ((j : ℝ) + 3) * ((j : ℝ) + 2) := by
            have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            nlinarith
          have hdiv : 2 * (m.choose (j + 1) : ℝ) / (((j : ℝ) + 3) * ((j : ℝ) + 2)) ≤
              (m.choose (j + 1) : ℝ) := by
            rw [div_le_iff₀ (by positivity), mul_comm (m.choose (j + 1) : ℝ)]
            exact mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg a) _)
    _ = (1 + |a|) ^ m - 1 := abs_binomErr_sum_le a m
    _ ≤ (1 + |a|) ^ (m + 2) - 1 := sub_le_sub_right
          (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg a)) (by omega)) 1

private lemma tendsto_one_add_abs_pow_of_mul_tendsto {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hab : Tendsto (fun n ↦ a n * (b n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (1 + |a n|) ^ b n) atTop (𝓝 1) := by
  have hab_abs : Tendsto (fun n ↦ (b n : ℝ) * |a n|) atTop (𝓝 0) := by
    have hcongr : Tendsto (fun n ↦ |a n * (b n : ℝ)|) atTop (𝓝 0) := by simpa using hab.abs
    refine hcongr.congr fun n ↦ ?_
    rw [abs_mul, mul_comm, abs_of_nonneg (Nat.cast_nonneg (b n))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hab_abs.rexp)
    (fun n ↦ one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg (a n)))) fun n ↦ ?_
  calc
    (1 + |a n|) ^ b n ≤ (Real.exp |a n|) ^ b n := by gcongr; linarith [Real.add_one_le_exp |a n|]
    _ = Real.exp ((b n : ℝ) * |a n|) := by rw [← Real.exp_nat_mul]

private lemma tendsto_mul_zero_of_isLittleO {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb_pos : ∀ᶠ n in atTop, 1 ≤ b n)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    Tendsto (fun n ↦ a n * (b n : ℝ)) atTop (𝓝 0) := by
  refine ha.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [hb_pos] with n _
  rw [div_div_eq_mul_div, div_one]

/-- Convergence $(1 + a(n))^{b(n)} \to 1$ whenever $a(n) = o(1 / b(n))$. -/
theorem tendsto_one_add_pow_of_isLittleO {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb_pos : ∀ᶠ n in atTop, 1 ≤ b n)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    Tendsto (fun n ↦ (1 + a n) ^ b n) atTop (𝓝 1) := by
  have h1 := tendsto_one_add_abs_pow_of_mul_tendsto (tendsto_mul_zero_of_isLittleO hb_pos ha)
  have hdiff : Tendsto (fun n ↦ |(1 + a n) ^ b n - 1|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.sub_const 1) (fun _ ↦ abs_nonneg _) fun n ↦ ?_
    have hbin : ∀ x : ℝ, (1 + x) ^ b n - 1 =
        ∑ j ∈ range (b n), x ^ (j + 1) * ((b n).choose (j + 1) : ℝ) := fun x ↦ by
      rw [add_comm 1 x, add_pow x 1 (b n), sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        add_sub_cancel_right]
    rw [hbin (a n), hbin |a n|]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    have hnonneg : |((b n).choose (j + 1) : ℝ)| = ((b n).choose (j + 1) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_pow, hnonneg]
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs] using hdiff

lemma tendsto_binomErrOne {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb_pos : ∀ᶠ n in atTop, 1 ≤ b n)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    Tendsto (fun n ↦ binomErrOne (a n) (b n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ (1 + |a n|) ^ b n - 1) atTop (𝓝 0) := by
    simpa using (tendsto_one_add_abs_pow_of_mul_tendsto
      (tendsto_mul_zero_of_isLittleO hb_pos ha)).sub_const 1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hb_pos] with n hn
  simpa only [Real.norm_eq_abs] using abs_binomErrOne_le (a n) hn

lemma tendsto_binomErrTwo {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb_two : ∀ᶠ n in atTop, 2 ≤ b n)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    Tendsto (fun n ↦ binomErrTwo (a n) (b n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ (1 + |a n|) ^ b n - 1) atTop (𝓝 0) := by
    simpa using (tendsto_one_add_abs_pow_of_mul_tendsto
      (tendsto_mul_zero_of_isLittleO (hb_two.mono fun _ h ↦ by omega) ha)).sub_const 1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [hb_two] with n hn
  simpa only [Real.norm_eq_abs] using abs_binomErrTwo_le (a n) hn

/-- First-order binomial asymptotic expansion: if $b(n) \to \infty$ and $a(n) = o(1/b(n))$, then
$(1 + a(n))^{b(n)} = 1 + a(n)b(n)(1 + o(1))$. -/
theorem exists_binomial_expand_one {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb : Tendsto b atTop atTop)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (1 + a n) ^ b n = 1 + a n * (b n : ℝ) * (1 + e n) := by
  have hb1 : ∀ᶠ n in atTop, 1 ≤ b n := hb.eventually_ge_atTop 1
  exact ⟨fun n ↦ binomErrOne (a n) (b n), tendsto_binomErrOne hb1 ha,
    hb1.mono fun n hn ↦ pow_one_add_eq_expand_one (a n) hn⟩

/-- Second-order binomial asymptotic expansion: if $b(n) \to \infty$ and $a(n) = o(1/b(n))$, then
$(1 + a(n))^{b(n)} = 1 + a(n)b(n)\left(1 + \frac{a(n)(b(n)-1)}{2}(1 + o(1))\right)$. -/
theorem exists_binomial_expand_two {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb : Tendsto b atTop atTop)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        (1 + a n) ^ b n =
          1 + a n * (b n : ℝ) * (1 + a n * ((b n : ℝ) - 1) / 2 * (1 + e n)) := by
  have hb2 : ∀ᶠ n in atTop, 2 ≤ b n := hb.eventually_ge_atTop 2
  exact ⟨fun n ↦ binomErrTwo (a n) (b n), tendsto_binomErrTwo hb2 ha,
    hb2.mono fun n hn ↦ pow_one_add_eq_expand_two (a n) hn⟩

/-- Little-$o$ form of the first-order binomial expansion:
$(1 + a(n))^{b(n)} - 1 - a(n)b(n) = o(a(n)b(n))$. -/
theorem isLittleO_one_add_pow_sub_one_sub_mul {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb : Tendsto b atTop atTop)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    (fun n ↦ (1 + a n) ^ b n - 1 - a n * (b n : ℝ)) =o[atTop]
      (fun n ↦ a n * (b n : ℝ)) := by
  have hb1 : ∀ᶠ n in atTop, 1 ≤ b n := hb.eventually_ge_atTop 1
  have hmul := (isBigO_refl (fun n ↦ a n * (b n : ℝ)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).mpr (tendsto_binomErrOne hb1 ha))
  have h1 : (fun n ↦ a n * (b n : ℝ) * binomErrOne (a n) (b n)) =o[atTop]
      (fun n ↦ a n * (b n : ℝ)) := by simpa only [mul_one] using hmul
  refine h1.congr' (hb1.mono fun n hn ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [pow_one_add_eq_expand_one (a n) hn]; ring

/-- Little-$o$ form of the second-order binomial expansion:
$(1 + a(n))^{b(n)} - 1 - a(n)b(n)\left(1 + \frac{a(n)(b(n)-1)}{2}\right) =
o(a(n)^2 b(n)(b(n)-1))$. -/
theorem isLittleO_one_add_pow_sub_second_order {a : ℕ → ℝ} {b : ℕ → ℕ}
    (hb : Tendsto b atTop atTop)
    (ha : a =o[atTop] fun n ↦ (1 : ℝ) / (b n : ℝ)) :
    (fun n ↦ (1 + a n) ^ b n - 1 - a n * (b n : ℝ) * (1 + a n * ((b n : ℝ) - 1) / 2)) =o[atTop]
      (fun n ↦ (a n) ^ 2 * (b n : ℝ) * ((b n : ℝ) - 1)) := by
  have hb2 : ∀ᶠ n in atTop, 2 ≤ b n := hb.eventually_ge_atTop 2
  have h2_tend : Tendsto (fun n ↦ binomErrTwo (a n) (b n) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_binomErrTwo hb2 ha).div_const 2
  have hmul := (isBigO_refl (fun n ↦ (a n) ^ 2 * (b n : ℝ) * ((b n : ℝ) - 1)) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).mpr h2_tend)
  have h2 : (fun n ↦ (a n) ^ 2 * (b n : ℝ) * ((b n : ℝ) - 1) *
      (binomErrTwo (a n) (b n) / 2)) =o[atTop]
      (fun n ↦ (a n) ^ 2 * (b n : ℝ) * ((b n : ℝ) - 1)) := by
    simpa only [mul_one] using hmul
  refine h2.congr' (hb2.mono fun n hn ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [pow_one_add_eq_expand_two (a n) hn]; ring

/-! ### Exponential limits under diffusion scaling -/

/-- First-order scaling of $e^{\theta/\sqrt{n}}$: $\sqrt{n}(e^{\theta/\sqrt{n}} - 1) \to \theta$. -/
theorem tendsto_sqrt_mul_exp_div_sqrt_sub_one (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (Real.exp (θ / Real.sqrt n) - 1)) atTop (𝓝 θ) := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · have hslope : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using
        (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have hcomp : Tendsto (fun n : ℕ ↦ θ / Real.sqrt n) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_sqrt_atTop,
        eventually_sqrt_ne_zero.mono fun _ h0 ↦ div_ne_zero hθ h0⟩
    have hq := (hslope.comp hcomp).const_mul θ
    rw [mul_one] at hq
    refine hq.congr' (eventually_sqrt_ne_zero.mono fun n h0 ↦ ?_)
    dsimp only [Function.comp_def]; field_simp [hθ, h0]

/-- Little-$o$ expansion $e^{\theta/\sqrt{n}} = 1 + \theta/\sqrt{n} + o(1/\sqrt{n})$. -/
lemma isLittleO_exp_div_sqrt (θ : ℝ) :
    (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n) - 1 - θ / Real.sqrt n) =o[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt n) :=
  isLittleO_sub_one_sub_div_sqrt_iff_tendsto_mul.mpr (tendsto_sqrt_mul_exp_div_sqrt_sub_one θ)

/-- If $\sqrt{n}(r(n) - 1) \to b$ and $m(n)/\sqrt{n} \to c$, then $r(n)^{m(n)} \to e^{bc}$. -/
theorem tendsto_pow_exp_of_tendsto_sqrt_mul {r : ℕ → ℝ} {m : ℕ → ℕ} {b c : ℝ}
    (hr : Tendsto (fun n : ℕ ↦ Real.sqrt n * (r n - 1)) atTop (𝓝 b))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (r n) ^ (m n)) atTop (𝓝 (Real.exp (b * c))) := by
  have hr1 : Tendsto (fun n ↦ r n - 1) atTop (𝓝 0) := by
    refine (hr.div_atTop tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_sqrt_ne_zero] with n h0
    rw [mul_div_cancel_left₀ _ h0]
  have hr1_abs : Tendsto (fun n ↦ |r n - 1|) atTop (𝓝 0) := by
    simpa using hr1.abs
  have hr_ev : ∀ᶠ n in atTop, |r n - 1| ≤ 1 / 2 :=
    hr1_abs.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_err : Tendsto (fun n ↦ (m n : ℝ) * (Real.log (r n) - (r n - 1))) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / Real.sqrt n) *
        |Real.sqrt n * (r n - 1)| * |r n - 1|) atTop (𝓝 (c * |b| * 0)) :=
      (hm.mul hr.abs).mul hr1_abs
    rw [mul_zero] at hbound
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hr_ev, eventually_sqrt_pos] with n hn hsq
    have hpos_r : 0 < r n := by linarith [(abs_le.mp hn).1]
    have hc := Complex.norm_log_one_add_sub_self_le (z := ((r n - 1 : ℝ) : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    have hr_eq : (1 : ℂ) + ((r n - 1 : ℝ) : ℂ) = (r n : ℂ) := by push_cast; ring
    have hlog_eq : Complex.log (1 + ((r n - 1 : ℝ) : ℂ)) = (Real.log (r n) : ℂ) := by
      rw [hr_eq, Complex.ofReal_log hpos_r.le]
    rw [hlog_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs] at hc
    have hinv : (1 - |r n - 1|)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hstep : |Real.log (r n) - (r n - 1)| ≤ |r n - 1| ^ 2 := by
      refine hc.trans ?_
      have : |r n - 1| ^ 2 * (1 - |r n - 1|)⁻¹ / 2 ≤ |r n - 1| ^ 2 * 2 / 2 := by gcongr
      linarith
    calc
      ‖(m n : ℝ) * (Real.log (r n) - (r n - 1))‖
          = (m n : ℝ) * |Real.log (r n) - (r n - 1)| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (m n : ℝ) * |r n - 1| ^ 2 := by gcongr
      _ = ((m n : ℝ) / Real.sqrt n) * |Real.sqrt n * (r n - 1)| * |r n - 1| := by
            rw [abs_mul, abs_of_nonneg hsq.le, sq]; field_simp [hsq.ne']
  have hmul : Tendsto (fun n ↦ (m n : ℝ) * (r n - 1)) atTop (𝓝 (b * c)) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / Real.sqrt n) * (Real.sqrt n * (r n - 1)))
        atTop (𝓝 (c * b)) := hm.mul hr
    rw [mul_comm c b] at hlim
    refine hlim.congr' (eventually_sqrt_ne_zero.mono fun n h0 ↦ ?_)
    dsimp only; field_simp [h0]
  have hlog_mul : Tendsto (fun n ↦ (m n : ℝ) * Real.log (r n)) atTop (𝓝 (b * c)) := by
    simpa using (hlog_err.add hmul).congr fun n ↦ by ring
  refine hlog_mul.rexp.congr' (hr_ev.mono fun n hn ↦ ?_)
  have hpos_r : 0 < r n := by linarith [(abs_le.mp hn).1]
  rw [Real.exp_nat_mul, Real.exp_log hpos_r]

/-- Exponential limit $\left(r(n) e^{\theta / \sqrt{n}}\right)^{m(n)} \to e^{(b + \theta) c}$. -/
theorem tendsto_mul_exp_pow_of_tendsto_sqrt_mul {r : ℕ → ℝ} {m : ℕ → ℕ} {b c : ℝ} (θ : ℝ)
    (hr : Tendsto (fun n : ℕ ↦ Real.sqrt n * (r n - 1)) atTop (𝓝 b))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (r n * Real.exp (θ / Real.sqrt n)) ^ (m n))
      atTop (𝓝 (Real.exp ((b + θ) * c))) := by
  have hr_lim := tendsto_one_of_tendsto_sqrt_mul_sub_one hr
  have hprod : Tendsto (fun n : ℕ ↦ Real.sqrt n * (r n * Real.exp (θ / Real.sqrt n) - 1))
      atTop (𝓝 (b + θ)) := by
    have hsum := (hr_lim.mul (tendsto_sqrt_mul_exp_div_sqrt_sub_one θ)).add hr
    rw [one_mul, add_comm] at hsum
    exact hsum.congr fun n : ℕ ↦ by ring
  exact tendsto_pow_exp_of_tendsto_sqrt_mul hprod hm

/-- Exponential limit $(e^{\theta / \sqrt{n}})^{m(n)} \to e^{\theta c}$ when
$m(n) / \sqrt{n} \to c$. -/
theorem tendsto_exp_div_sqrt_pow_of_tendsto {m : ℕ → ℕ} {c : ℝ} (θ : ℝ)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n) ^ (m n)) atTop (𝓝 (Real.exp (θ * c))) := by
  simpa using tendsto_mul_exp_pow_of_tendsto_sqrt_mul (r := fun _ ↦ 1) (b := 0) θ
    (by simp) hm

section HeavyTrafficExponentials

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

lemma IsHeavyTraffic.tendsto_lu_add_one_div_sqrt (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ((ℓu n + 1 : ℕ) : ℝ) / Real.sqrt n) atTop (𝓝 luTil) := by
  simpa using (h.tendsto_lu_div_sqrt.add tendsto_one_div_sqrt_zero).congr fun n ↦ by ring

lemma IsHeavyTraffic.tendsto_lu_sub_ld_add_two_div_sqrt
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ((ℓu n - ℓd n + 2 : ℕ) : ℝ) / Real.sqrt n)
      atTop (𝓝 (luTil - ldTil)) := by
  have hlim : Tendsto (fun n : ℕ ↦ (ℓu n : ℝ) / Real.sqrt n - (ℓd n : ℝ) / Real.sqrt n +
      2 / Real.sqrt n) atTop (𝓝 (luTil - ldTil)) := by
    simpa using (h.tendsto_lu_div_sqrt.sub h.tendsto_ld_div_sqrt).add
      (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop)
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only; rw [Nat.cast_add, Nat.cast_sub (h.ld_lt_lu hn).le, Nat.cast_ofNat]; ring

lemma IsHeavyTraffic.tendsto_rho1_pow_ld (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ (rho1 (lam1 n) (mu1 n)) ^ (ℓd n)) atTop (𝓝 (Real.exp (b1 * ldTil))) :=
  tendsto_pow_exp_of_tendsto_sqrt_mul h.tendsto_sqrt_mul_rho1_sub_one h.tendsto_ld_div_sqrt

lemma IsHeavyTraffic.tendsto_rho1_pow_lu (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ (rho1 (lam1 n) (mu1 n)) ^ (ℓu n)) atTop (𝓝 (Real.exp (b1 * luTil))) :=
  tendsto_pow_exp_of_tendsto_sqrt_mul h.tendsto_sqrt_mul_rho1_sub_one h.tendsto_lu_div_sqrt

lemma IsHeavyTraffic.tendsto_rho1_pow_lu_succ (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2
    lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ (rho1 (lam1 n) (mu1 n)) ^ (ℓu n + 1)) atTop (𝓝 (Real.exp (b1 * luTil))) :=
  tendsto_pow_exp_of_tendsto_sqrt_mul h.tendsto_sqrt_mul_rho1_sub_one h.tendsto_lu_add_one_div_sqrt

lemma IsHeavyTraffic.tendsto_rho1_pow_lu_sub_ld_add_two
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ (rho1 (lam1 n) (mu1 n)) ^ (ℓu n - ℓd n + 2))
      atTop (𝓝 (Real.exp (b1 * (luTil - ldTil)))) :=
  tendsto_pow_exp_of_tendsto_sqrt_mul h.tendsto_sqrt_mul_rho1_sub_one
    h.tendsto_lu_sub_ld_add_two_div_sqrt

lemma IsHeavyTraffic.tendsto_rho2_pow_lu_sub_ld_add_two
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n ↦ (rho2 (lam2 n) (mu2 n)) ^ (ℓu n - ℓd n + 2))
      atTop (𝓝 (Real.exp (b2 * (luTil - ldTil)))) :=
  tendsto_pow_exp_of_tendsto_sqrt_mul h.tendsto_sqrt_mul_rho2_sub_one
    h.tendsto_lu_sub_ld_add_two_div_sqrt

end HeavyTrafficExponentials

/-! ### Normalization constant $C_0$, closed-form $\pi^{(n)}(0, 1)$, and asymptotics -/

/-- Diffusion-limit normalization constant $C_0$ for the limiting stationary density. -/
noncomputable def diffLimitNormConst (lam1Til mu2Til ldTil luTil b1 b2 : ℝ) : ℝ :=
  let rho12Til := rho12 lam1Til mu2Til
  if b1 ≠ 0 then
    (1 - Real.exp (b1 * (luTil - ldTil)) +
      b1 * (luTil - ldTil) * Real.exp (b1 * luTil) -
      (b1 ^ 2 / b2) * (luTil - ldTil) * rho12Til * Real.exp (b1 * luTil))⁻¹
  else
    ((luTil + ldTil) / 2 - rho12Til / b2)⁻¹

lemma diffLimitNormConst_def (lam1Til mu2Til ldTil luTil b1 b2 : ℝ) :
    diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2 =
      if b1 ≠ 0 then
        (1 - Real.exp (b1 * (luTil - ldTil)) +
          b1 * (luTil - ldTil) * Real.exp (b1 * luTil) -
          (b1 ^ 2 / b2) * (luTil - ldTil) * rho12 lam1Til mu2Til * Real.exp (b1 * luTil))⁻¹
      else
        ((luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2)⁻¹ := rfl

lemma diffLimitNormConst_of_ne_zero {lam1Til mu2Til ldTil luTil b1 b2 : ℝ} (hb1 : b1 ≠ 0) :
    diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2 =
      (1 - Real.exp (b1 * (luTil - ldTil)) +
        b1 * (luTil - ldTil) * Real.exp (b1 * luTil) -
        (b1 ^ 2 / b2) * (luTil - ldTil) * rho12 lam1Til mu2Til * Real.exp (b1 * luTil))⁻¹ := by
  rw [diffLimitNormConst_def, ite_eq_left hb1]

lemma diffLimitNormConst_of_eq_zero (lam1Til mu2Til ldTil luTil b2 : ℝ) :
    diffLimitNormConst lam1Til mu2Til ldTil luTil 0 b2 =
      ((luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2)⁻¹ := by
  simp [diffLimitNormConst_def]

private lemma diffLimit_main_term_pos {ldTil luTil b1 : ℝ}
    (hld : 0 < ldTil) (hlt : ldTil < luTil) (hb1 : b1 ≠ 0) :
    0 < 1 - Real.exp (b1 * (luTil - ldTil)) + b1 * (luTil - ldTil) * Real.exp (b1 * luTil) := by
  set d := luTil - ldTil
  have hd : 0 < d := sub_pos.mpr hlt
  rcases lt_or_gt_of_ne hb1 with hneg | hpos
  · set x := -(b1 * d)
    have hx : 0 < x := neg_pos.mpr (mul_neg_of_neg_of_pos hneg hd)
    have hexp_lt : Real.exp (b1 * luTil) < Real.exp (b1 * d) := Real.exp_lt_exp.mpr (by nlinarith)
    have hmul_le := mul_lt_mul_of_pos_left hexp_lt (show 0 < -b1 * d by nlinarith)
    have h1x : 1 + x < Real.exp x := by linarith [Real.add_one_lt_exp hx.ne']
    have hx_eq : Real.exp (b1 * d) = (Real.exp x)⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have hpos_x : 0 < 1 - (1 + x) * Real.exp (b1 * d) := by
      rw [hx_eq, ← div_eq_mul_inv, sub_pos, div_lt_one (Real.exp_pos x)]; exact h1x
    have hrew : (1 + x) * Real.exp (b1 * d) =
        Real.exp (b1 * d) + (-b1 * d) * Real.exp (b1 * d) := by dsimp [x]; ring
    linarith
  · have hexp_lt : Real.exp (b1 * d) < Real.exp (b1 * luTil) := Real.exp_lt_exp.mpr (by nlinarith)
    have hmul_lt := mul_lt_mul_of_pos_left hexp_lt (mul_pos hpos hd)
    have hneg_x : 1 - (b1 * d) < Real.exp (-(b1 * d)) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (mul_pos hpos hd).ne')]
    have hmul := mul_lt_mul_of_pos_right hneg_x (Real.exp_pos (b1 * d))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith

/-- Positivity of the denominator of `diffLimitNormConst`. -/
lemma diffLimitNormConst_inv_pos {lam1Til mu2Til ldTil luTil b1 b2 : ℝ}
    (hr12 : 0 < rho12 lam1Til mu2Til) (hld : 0 < ldTil) (hlt : ldTil < luTil) (hb2 : b2 < 0) :
    0 < (diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2)⁻¹ := by
  by_cases hb1 : b1 = 0
  · subst hb1
    rw [diffLimitNormConst_of_eq_zero, inv_inv]
    have h1 : 0 < (luTil + ldTil) / 2 := by linarith
    have h2 : rho12 lam1Til mu2Til / b2 < 0 := div_neg_of_pos_of_neg hr12 hb2
    linarith
  · rw [diffLimitNormConst_of_ne_zero hb1, inv_inv]
    have hmain := diffLimit_main_term_pos hld hlt hb1
    have hneg : (b1 ^ 2 / b2) * (luTil - ldTil) * rho12 lam1Til mu2Til *
        Real.exp (b1 * luTil) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (div_neg_of_pos_of_neg (sq_pos_of_ne_zero hb1) hb2) (sub_pos.mpr hlt)) hr12)
        (Real.exp_pos _)
    linarith

/-- Strict positivity of the diffusion-limit normalization constant $C_0$. -/
lemma diffLimitNormConst_pos {lam1Til mu2Til ldTil luTil b1 b2 : ℝ}
    (hr12 : 0 < rho12 lam1Til mu2Til) (hld : 0 < ldTil) (hlt : ldTil < luTil) (hb2 : b2 < 0) :
    0 < diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2 :=
  inv_pos.mp (diffLimitNormConst_inv_pos hr12 hld hlt hb2)

/-- Closed-form expression for $\pi(0, 1)^{-1}$. -/
noncomputable def stationaryNormSumClosed (ℓd ℓu : ℕ) (r1 r2 r12 : ℝ) : ℝ :=
  if r1 ≠ 1 then
    1 / (1 - r1) -
      r1 ^ (ℓu + 1) * ((ℓu - ℓd + 2 : ℕ) : ℝ) / (1 - r1 ^ (ℓu - ℓd + 2)) +
      r12 * (r1 ^ ℓu - r1 ^ (ℓu + 1)) * ((ℓu - ℓd + 2 : ℕ) : ℝ) /
        ((1 - r1 ^ (ℓu - ℓd + 2)) * (1 - r2))
  else
    ((ℓu + ℓd + 1 : ℕ) : ℝ) / 2 + r12 / (1 - r2)

/-- Closed-form expression for $\pi(0, 1)$. -/
noncomputable def piZeroClosed (ℓd ℓu : ℕ) (r1 r2 r12 : ℝ) : ℝ :=
  (stationaryNormSumClosed ℓd ℓu r1 r2 r12)⁻¹

lemma stationaryNormSumClosed_def (ℓd ℓu : ℕ) (r1 r2 r12 : ℝ) :
    stationaryNormSumClosed ℓd ℓu r1 r2 r12 =
      if r1 ≠ 1 then
        1 / (1 - r1) -
          r1 ^ (ℓu + 1) * ((ℓu - ℓd + 2 : ℕ) : ℝ) / (1 - r1 ^ (ℓu - ℓd + 2)) +
          r12 * (r1 ^ ℓu - r1 ^ (ℓu + 1)) * ((ℓu - ℓd + 2 : ℕ) : ℝ) /
            ((1 - r1 ^ (ℓu - ℓd + 2)) * (1 - r2))
      else
        ((ℓu + ℓd + 1 : ℕ) : ℝ) / 2 + r12 / (1 - r2) := rfl

lemma piZeroClosed_def (ℓd ℓu : ℕ) (r1 r2 r12 : ℝ) :
    piZeroClosed ℓd ℓu r1 r2 r12 = (stationaryNormSumClosed ℓd ℓu r1 r2 r12)⁻¹ := rfl

private lemma sum_Icc_eq_phiAux_sub {r : ℝ} {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd ≤ ℓu) :
    ∑ ℓ ∈ Icc ℓd ℓu, r ^ ℓ = phiAux r ℓu - phiAux r (ℓd - 1) := by
  rw [phiAux_sub_eq_sum (by omega : ℓd - 1 ≤ ℓu)]
  refine sum_congr (by ext j; simp only [mem_Icc, mem_Ioc]; omega) fun _ _ ↦ rfl

/-- Equivalence between `stationaryNormSumClosed` and the `phiAux`-sum normalization expression. -/
theorem stationaryNormSumClosed_eq_phiAux {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : r2 ≠ 1) (r12 : ℝ) :
    stationaryNormSumClosed ℓd ℓu r1 r2 r12 =
      phiAux r1 (ℓd - 1) +
        (∑ ℓ ∈ Icc ℓd ℓu, (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1)) +
        r12 * r1 ^ ℓu * ((ℓu - ℓd + 2 : ℕ) : ℝ) / (phiAux r1 (ℓu - ℓd + 1) * (1 - r2)) := by
  have h12 : 1 - r2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  by_cases h1 : r1 = 1
  · subst h1
    rw [stationaryNormSumClosed_def, ite_eq_right (not_not.mpr rfl)]
    simp only [phiAux_eq_closed, ne_eq, not_true_eq_false, ↓reduceIte, one_pow, mul_one]
    have hsum_id : ∑ ℓ ∈ Icc ℓd ℓu, ((ℓu : ℝ) + 1 - (((ℓ - 1 : ℕ) : ℝ) + 1)) =
        ((ℓu - ℓd + 1 : ℕ) : ℝ) * ((ℓu - ℓd + 2 : ℕ) : ℝ) / 2 := by
      have hre : ∑ ℓ ∈ Icc ℓd ℓu, ((ℓu : ℝ) + 1 - (((ℓ - 1 : ℕ) : ℝ) + 1)) =
          ∑ j ∈ range (ℓu - ℓd + 1), ((j + 1 : ℕ) : ℝ) := by
        refine sum_nbij' (fun ℓ ↦ ℓu - ℓ) (fun j ↦ ℓu - j)
          (fun _ hℓm ↦ mem_range.mpr (by rw [mem_Icc] at hℓm; omega))
          (fun _ hj ↦ mem_Icc.mpr (by rw [mem_range] at hj; omega))
          (fun _ hℓm ↦ by rw [mem_Icc] at hℓm; omega)
          (fun _ hj ↦ by rw [mem_range] at hj; omega) fun ℓ hℓm ↦ ?_
        rw [mem_Icc] at hℓm
        rw [Nat.cast_sub (le_trans hℓd hℓm.1), Nat.cast_add, Nat.cast_sub hℓm.2, Nat.cast_one]
        ring
      rw [hre]
      have hsum_nat : ∀ k : ℕ, (∑ j ∈ range k, (j + 1)) * 2 = k * (k + 1) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ]; linarith
      have hreal : (∑ j ∈ range (ℓu - ℓd + 1), ((j + 1 : ℕ) : ℝ)) * 2 =
          ((ℓu - ℓd + 1 : ℕ) : ℝ) * ((ℓu - ℓd + 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat (ℓu - ℓd + 1)
      linarith
    rw [← sum_div, hsum_id]
    have hM0 : ((ℓu - ℓd + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_sub hℓd, Nat.cast_sub hℓ.le, Nat.cast_one,
      Nat.cast_ofNat] at hM0 ⊢
    field_simp [hM0, h12]
    ring
  · rw [stationaryNormSumClosed_def, ite_eq_left h1]
    simp only [phiAux_eq_closed, ne_eq, h1, not_false_eq_true, ↓reduceIte]
    have h1r : 1 - r1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hrM : 1 - r1 ^ (ℓu - ℓd + 2) ≠ 0 := by
      intro h0
      have hpow : r1 ^ (ℓu - ℓd + 2) = 1 := by linarith
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · linarith [pow_lt_one₀ hr1.le hlt (by omega : ℓu - ℓd + 2 ≠ 0)]
      · linarith [one_lt_pow₀ hgt (by omega : ℓu - ℓd + 2 ≠ 0)]
    have hsum_num : ∑ ℓ ∈ Icc ℓd ℓu,
        ((1 - r1 ^ (ℓu + 1)) / (1 - r1) - (1 - r1 ^ (ℓ - 1 + 1)) / (1 - r1)) =
        (((1 - r1 ^ (ℓu + 1)) / (1 - r1) - (1 - r1 ^ ℓd) / (1 - r1)) -
          ((ℓu - ℓd + 1 : ℕ) : ℝ) * r1 ^ (ℓu + 1)) / (1 - r1) := by
      have hcongr : ∑ ℓ ∈ Icc ℓd ℓu,
          ((1 - r1 ^ (ℓu + 1)) / (1 - r1) - (1 - r1 ^ (ℓ - 1 + 1)) / (1 - r1)) =
          ∑ ℓ ∈ Icc ℓd ℓu, (r1 ^ ℓ - r1 ^ (ℓu + 1)) / (1 - r1) := by
        refine sum_congr rfl fun ℓ hℓm ↦ ?_
        rw [mem_Icc] at hℓm
        rw [show ℓ - 1 + 1 = ℓ by omega]; ring
      rw [hcongr, ← sum_div, sum_sub_distrib, sum_Icc_eq_phiAux_sub hℓd hℓ.le,
        phiAux_eq_closed, phiAux_eq_closed, ite_eq_left h1, ite_eq_left h1,
        show ℓd - 1 + 1 = ℓd by omega, sum_const, Nat.card_Icc, nsmul_eq_mul,
        show ℓu + 1 - ℓd = ℓu - ℓd + 1 by omega]
    rw [show ℓd - 1 + 1 = ℓd by omega, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega,
      ← sum_div, hsum_num]
    have hp1 : r1 ^ ℓu = r1 ^ (ℓu - ℓd) * r1 ^ ℓd := by
      rw [← pow_add]; congr 1; omega
    have hp2 : r1 ^ (ℓu + 1) = r1 * (r1 ^ (ℓu - ℓd) * r1 ^ ℓd) := by
      rw [pow_succ', hp1]
    have hp3 : r1 ^ (ℓu - ℓd + 2) = r1 ^ 2 * r1 ^ (ℓu - ℓd) := by
      rw [add_comm, pow_add]
    rw [hp3] at hrM
    rw [hp1, hp2, hp3]
    simp only [Nat.cast_add, Nat.cast_sub hℓ.le, Nat.cast_one, Nat.cast_ofNat]
    field_simp [h1r, hrM, h12]
    ring

lemma stationaryNormSumClosed_pos {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {r1 r2 r12 : ℝ} (hr1 : 0 < r1) (hr2 : r2 < 1) (hr12 : 0 < r12) :
    0 < stationaryNormSumClosed ℓd ℓu r1 r2 r12 := by
  rw [stationaryNormSumClosed_eq_phiAux hℓd hℓ hr1 hr2.ne r12]
  have h1 := phiAux_pos hr1.le (ℓd - 1)
  have hphi := phiAux_pos hr1.le (ℓu - ℓd + 1)
  have h2 : 0 ≤ ∑ ℓ ∈ Icc ℓd ℓu,
      (phiAux r1 ℓu - phiAux r1 (ℓ - 1)) / phiAux r1 (ℓu - ℓd + 1) :=
    sum_nonneg fun ℓ hℓm ↦ div_nonneg (phiAux_sub_pos hr1 (by
      rw [mem_Icc] at hℓm; omega : ℓ - 1 < ℓu)).le hphi.le
  have h3 : 0 < r12 * r1 ^ ℓu * ((ℓu - ℓd + 2 : ℕ) : ℝ) /
      (phiAux r1 (ℓu - ℓd + 1) * (1 - r2)) :=
    div_pos (mul_pos (mul_pos hr12 (pow_pos hr1 _)) (by positivity))
      (mul_pos hphi (sub_pos.mpr hr2))
  linarith

/-! ### Asymptotics of $\sqrt{n} \pi^{(n)}(0, 1)$ -/

section NormalizationAsymptotics

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

/-- Limit of $\mathrm{stationaryNormSumClosed} / \sqrt{n}$ in the non-critical regime
$b_1 \ne 0$. -/
theorem IsHeavyTraffic.tendsto_inv_sqrt_mul_piZeroClosed_of_ne_zero
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (hb1 : b1 ≠ 0) :
    Tendsto (fun n ↦ stationaryNormSumClosed (ℓd n) (ℓu n)
        (rho1 (lam1 n) (mu1 n)) (rho2 (lam2 n) (mu2 n)) (rho12 (lam1 n) (mu2 n)) / Real.sqrt n)
      atTop (𝓝 (1 / (-b1) -
        Real.exp (b1 * luTil) * (luTil - ldTil) / (1 - Real.exp (b1 * (luTil - ldTil))) +
        b1 * (luTil - ldTil) * rho12 lam1Til mu2Til * Real.exp (b1 * luTil) /
          (b2 * (1 - Real.exp (b1 * (luTil - ldTil)))))) := by
  have hd : 0 < luTil - ldTil := sub_pos.mpr h.ldTil_lt_luTil
  have hexp_ne : 1 - Real.exp (b1 * (luTil - ldTil)) ≠ 0 := by
    intro h0
    have heq : Real.exp (b1 * (luTil - ldTil)) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at heq
    rcases mul_eq_zero.mp heq with hz | hz <;> [exact hb1 hz; exact hd.ne' hz]
  have hb2_ne : b2 ≠ 0 := h.b2_neg.ne
  have ht1 : Tendsto (fun n : ℕ ↦ 1 / (Real.sqrt n * (1 - rho1 (lam1 n) (mu1 n))))
      atTop (𝓝 (1 / (-b1))) :=
    tendsto_const_nhds.div h.tendsto_sqrt_mul_one_sub_rho1 (neg_ne_zero.mpr hb1)
  have ht2 : Tendsto (fun n ↦ (rho1 (lam1 n) (mu1 n)) ^ (ℓu n + 1) *
      (((ℓu n - ℓd n + 2 : ℕ) : ℝ) / Real.sqrt n) /
      (1 - (rho1 (lam1 n) (mu1 n)) ^ (ℓu n - ℓd n + 2)))
      atTop (𝓝 (Real.exp (b1 * luTil) * (luTil - ldTil) /
        (1 - Real.exp (b1 * (luTil - ldTil))))) :=
    (h.tendsto_rho1_pow_lu_succ.mul h.tendsto_lu_sub_ld_add_two_div_sqrt).div
      (tendsto_const_nhds.sub h.tendsto_rho1_pow_lu_sub_ld_add_two) hexp_ne
  have ht3 : Tendsto (fun n ↦ (rho12 (lam1 n) (mu2 n) * (rho1 (lam1 n) (mu1 n)) ^ (ℓu n) *
      (Real.sqrt n * (1 - rho1 (lam1 n) (mu1 n))) *
      (((ℓu n - ℓd n + 2 : ℕ) : ℝ) / Real.sqrt n)) /
      ((1 - (rho1 (lam1 n) (mu1 n)) ^ (ℓu n - ℓd n + 2)) *
        (Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n)))))
      atTop (𝓝 (b1 * (luTil - ldTil) * rho12 lam1Til mu2Til * Real.exp (b1 * luTil) /
        (b2 * (1 - Real.exp (b1 * (luTil - ldTil)))))) := by
    have hraw := (((h.tendsto_rho12.mul h.tendsto_rho1_pow_lu).mul
        h.tendsto_sqrt_mul_one_sub_rho1).mul h.tendsto_lu_sub_ld_add_two_div_sqrt).div
      ((tendsto_const_nhds.sub h.tendsto_rho1_pow_lu_sub_ld_add_two).mul
        h.tendsto_sqrt_mul_one_sub_rho2)
      (mul_ne_zero hexp_ne (neg_ne_zero.mpr hb2_ne))
    have heq_lim : rho12 lam1Til mu2Til * Real.exp (b1 * luTil) * (-b1) * (luTil - ldTil) /
        ((1 - Real.exp (b1 * (luTil - ldTil))) * (-b2)) =
        b1 * (luTil - ldTil) * rho12 lam1Til mu2Til * Real.exp (b1 * luTil) /
          (b2 * (1 - Real.exp (b1 * (luTil - ldTil)))) := by
      field_simp [hb2_ne, hexp_ne]
    rwa [heq_lim] at hraw
  refine ((ht1.sub ht2).add ht3).congr' ?_
  filter_upwards [eventually_ge_atTop 1, h.rho1_ne_one_eventually hb1, eventually_sqrt_ne_zero]
    with n hn hr1 hsq
  have hr2 : 1 - rho2 (lam2 n) (mu2 n) ≠ 0 := (sub_pos.mpr (h.rho2_lt_one hn)).ne'
  rw [stationaryNormSumClosed_def, ite_eq_left hr1,
    show rho1 (lam1 n) (mu1 n) ^ ℓu n - rho1 (lam1 n) (mu1 n) ^ (ℓu n + 1) =
      rho1 (lam1 n) (mu1 n) ^ ℓu n * (1 - rho1 (lam1 n) (mu1 n)) by rw [pow_succ]; ring]
  field_simp [hsq, hr2]

/-- Limit of $\sqrt{n}\, \pi^{(n)}(0, 1)$ in the non-critical regime $b_1 \ne 0$. -/
theorem IsHeavyTraffic.tendsto_sqrt_mul_piZeroClosed_of_ne_zero
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (hb1 : b1 ≠ 0) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * piZeroClosed (ℓd n) (ℓu n)
        (rho1 (lam1 n) (mu1 n)) (rho2 (lam2 n) (mu2 n)) (rho12 (lam1 n) (mu2 n)))
      atTop (𝓝 (diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2 *
        b1 * (Real.exp (b1 * (luTil - ldTil)) - 1))) := by
  have hd : 0 < luTil - ldTil := sub_pos.mpr h.ldTil_lt_luTil
  have hexp_ne : Real.exp (b1 * (luTil - ldTil)) - 1 ≠ 0 := by
    intro h0
    have heq : Real.exp (b1 * (luTil - ldTil)) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at heq
    rcases mul_eq_zero.mp heq with hz | hz <;> [exact hb1 hz; exact hd.ne' hz]
  have hexp_ne' : 1 - Real.exp (b1 * (luTil - ldTil)) ≠ 0 := fun h0 ↦ hexp_ne (by linarith)
  have hC0_pos := diffLimitNormConst_pos (b1 := b1)
    h.rho12Til_pos h.ldTil_pos h.ldTil_lt_luTil h.b2_neg
  have hL : (1 / (-b1) -
      Real.exp (b1 * luTil) * (luTil - ldTil) / (1 - Real.exp (b1 * (luTil - ldTil))) +
      b1 * (luTil - ldTil) * rho12 lam1Til mu2Til * Real.exp (b1 * luTil) /
        (b2 * (1 - Real.exp (b1 * (luTil - ldTil))))) =
      (diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2 *
        b1 * (Real.exp (b1 * (luTil - ldTil)) - 1))⁻¹ := by
    rw [diffLimitNormConst_of_ne_zero hb1]
    set den := 1 - Real.exp (b1 * (luTil - ldTil)) +
      b1 * (luTil - ldTil) * Real.exp (b1 * luTil) -
      b1 ^ 2 / b2 * (luTil - ldTil) * rho12 lam1Til mu2Til * Real.exp (b1 * luTil)
    have hden_ne : den ≠ 0 := by
      rw [diffLimitNormConst_of_ne_zero hb1] at hC0_pos
      exact (inv_pos.mp hC0_pos).ne'
    rw [mul_inv, mul_inv, inv_inv]
    dsimp only [den]
    field_simp [hb1, h.b2_neg.ne, hexp_ne', hden_ne]
    ring
  have hinv := (h.tendsto_inv_sqrt_mul_piZeroClosed_of_ne_zero hb1).inv₀
    (hL ▸ inv_ne_zero (mul_ne_zero (mul_ne_zero hC0_pos.ne' hb1) hexp_ne))
  rw [hL, inv_inv] at hinv
  refine hinv.congr' (eventually_sqrt_ne_zero.mono fun n _ ↦ ?_)
  dsimp only; rw [piZeroClosed_def, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]

/-- Limit of $\mathrm{stationaryNormSumClosed} / \sqrt{n}$ in the critical regime
$b_1 = 0$, handling arbitrary mixed sequences where $\rho_1^{(n)} = 1$ or $\rho_1^{(n)} \ne 1$. -/
theorem IsHeavyTraffic.tendsto_inv_sqrt_mul_piZeroClosed_of_eq_zero
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil 0 b2) :
    Tendsto (fun n ↦ stationaryNormSumClosed (ℓd n) (ℓu n)
        (rho1 (lam1 n) (mu1 n)) (rho2 (lam2 n) (mu2 n)) (rho12 (lam1 n) (mu2 n)) / Real.sqrt n)
      atTop (𝓝 ((luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2)) := by
  let r1 : ℕ → ℝ := fun n ↦ rho1 (lam1 n) (mu1 n)
  let r2 : ℕ → ℝ := fun n ↦ rho2 (lam2 n) (mu2 n)
  let r12 : ℕ → ℝ := fun n ↦ rho12 (lam1 n) (mu2 n)
  let g : ℕ → ℝ := fun n ↦ r1 n - 1
  let U : ℕ → ℕ := ℓu
  let D : ℕ → ℕ := ℓd
  let M : ℕ → ℕ := fun n ↦ U n - D n + 2
  let e1 : ℕ → ℝ := fun n ↦ binomErrOne (g n) (U n + 1)
  let e2 : ℕ → ℝ := fun n ↦ binomErrTwo (g n) (M n)
  let A : ℕ → ℝ := fun n ↦ 1 + g n * ((M n : ℝ) - 1) / 2 * (1 + e2 n)
  have hg_zero : Tendsto (fun n : ℕ ↦ Real.sqrt n * g n) atTop (𝓝 0) := by
    simpa [g, r1] using h.tendsto_sqrt_mul_rho1_sub_one
  have hg_littleO : g =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
    simpa [g, r1] using h.isLittleO_rho1
  have hd : 0 < luTil - ldTil := sub_pos.mpr h.ldTil_lt_luTil
  have hg_U : g =o[atTop] (fun n ↦ (1 : ℝ) / ((U n + 1 : ℕ) : ℝ)) := by
    refine hg_littleO.trans_isBigO (isBigO_iff.mpr ⟨2 * luTil, ?_⟩)
    filter_upwards [eventually_sqrt_pos, h.tendsto_lu_add_one_div_sqrt.eventually_le_const
      (by linarith [h.ldTil_pos] : luTil < 2 * luTil)] with n hsq hle
    have hUpos : (0 : ℝ) < ((U n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsq),
      abs_of_pos (div_pos one_pos hUpos)]
    calc
      1 / Real.sqrt n = ((U n + 1 : ℕ) : ℝ) / Real.sqrt n * (1 / ((U n + 1 : ℕ) : ℝ)) := by
        field_simp [hsq.ne', hUpos.ne']
      _ ≤ 2 * luTil * (1 / ((U n + 1 : ℕ) : ℝ)) := by gcongr
  have hg_M : g =o[atTop] (fun n ↦ (1 : ℝ) / (M n : ℝ)) := by
    refine hg_littleO.trans_isBigO (isBigO_iff.mpr ⟨2 * (luTil - ldTil), ?_⟩)
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_pos,
      h.tendsto_lu_sub_ld_add_two_div_sqrt.eventually_le_const
        (by linarith : luTil - ldTil < 2 * (luTil - ldTil))] with n hn hsq hle
    have hMpos : (0 : ℝ) < (M n : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsq),
      abs_of_pos (div_pos one_pos hMpos)]
    calc
      1 / Real.sqrt n = (M n : ℝ) / Real.sqrt n * (1 / (M n : ℝ)) := by
        field_simp [hsq.ne', hMpos.ne']
      _ ≤ 2 * (luTil - ldTil) * (1 / (M n : ℝ)) := by gcongr
  have he1 : Tendsto e1 atTop (𝓝 0) :=
    tendsto_binomErrOne (Eventually.of_forall fun _ ↦ Nat.le_add_left 1 _) hg_U
  have he2 : Tendsto e2 atTop (𝓝 0) := tendsto_binomErrTwo
    ((eventually_ge_atTop 1).mono fun n hn ↦ by have := h.ld_lt_lu hn; dsimp [M, U, D]; omega)
    hg_M
  have hM1_div : Tendsto (fun n : ℕ ↦ ((M n : ℝ) - 1) / Real.sqrt n) atTop (𝓝 (luTil - ldTil)) := by
    simpa using (h.tendsto_lu_sub_ld_add_two_div_sqrt.sub tendsto_one_div_sqrt_zero).congr
      fun n ↦ by ring
  have hgM1 : Tendsto (fun n : ℕ ↦ g n * ((M n : ℝ) - 1)) atTop (𝓝 0) := by
    refine (by simpa using hg_zero.mul hM1_div : Tendsto (fun n : ℕ ↦
      Real.sqrt n * g n * (((M n : ℝ) - 1) / Real.sqrt n)) atTop (𝓝 0)).congr' ?_
    filter_upwards [eventually_sqrt_ne_zero] with n hsq
    field_simp [hsq]
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa [A] using tendsto_const_nhds.add ((hgM1.div_const 2).mul (tendsto_const_nhds.add he2))
  let exprNe : ℕ → ℝ := fun n ↦
    (((U n + 1 : ℕ) : ℝ) / Real.sqrt n * (1 + e1 n) -
      (((M n : ℝ) - 1) / (2 * Real.sqrt n)) * (1 + e2 n)) / A n +
      r12 n * r1 n ^ U n / (A n * (Real.sqrt n * (1 - r2 n)))
  let exprEq : ℕ → ℝ := fun n ↦
    ((U n + D n + 1 : ℕ) : ℝ) / (2 * Real.sqrt n) + r12 n / (Real.sqrt n * (1 - r2 n))
  have hL_ne : Tendsto exprNe atTop (𝓝 ((luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2)) := by
    have hM1_half : Tendsto (fun n : ℕ ↦ ((M n : ℝ) - 1) / (2 * Real.sqrt n))
        atTop (𝓝 ((luTil - ldTil) / 2)) :=
      (hM1_div.div_const 2).congr fun n ↦ by ring
    have htA := ((h.tendsto_lu_add_one_div_sqrt.mul (he1.const_add 1)).sub
      (hM1_half.mul (he2.const_add 1))).div hA one_ne_zero
    have htB := (h.tendsto_rho12.mul (by simpa [r1, U] using h.tendsto_rho1_pow_lu)).div
      (hA.mul h.tendsto_sqrt_mul_one_sub_rho2)
      (mul_ne_zero one_ne_zero (neg_ne_zero.mpr h.b2_neg.ne))
    have hsum := htA.add htB
    have hlim_eq : (luTil * (1 + 0) - (luTil - ldTil) / 2 * (1 + 0)) / 1 +
        rho12 lam1Til mu2Til * 1 / (1 * (-b2)) =
        (luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2 := by field_simp [h.b2_neg.ne]; ring
    rwa [hlim_eq] at hsum
  have hL_eq : Tendsto exprEq atTop (𝓝 ((luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2)) := by
    have htA : Tendsto (fun n : ℕ ↦ ((U n + D n + 1 : ℕ) : ℝ) / (2 * Real.sqrt n))
        atTop (𝓝 ((luTil + ldTil) / 2)) := by
      have hsum : Tendsto (fun n : ℕ ↦ ((U n : ℝ) / Real.sqrt n + (D n : ℝ) / Real.sqrt n +
          1 / Real.sqrt n) / 2) atTop (𝓝 ((luTil + ldTil + 0) / 2)) :=
        ((h.tendsto_lu_div_sqrt.add h.tendsto_ld_div_sqrt).add
          tendsto_one_div_sqrt_zero).div_const 2
      rw [add_zero] at hsum
      refine hsum.congr' (eventually_sqrt_ne_zero.mono fun n hsq ↦ ?_)
      push_cast; field_simp [hsq]
    have htB := h.tendsto_rho12.div h.tendsto_sqrt_mul_one_sub_rho2 (neg_ne_zero.mpr h.b2_neg.ne)
    have hsum := htA.add htB
    have hlim_eq : (luTil + ldTil) / 2 + rho12 lam1Til mu2Til / (-b2) =
        (luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2 := by field_simp [h.b2_neg.ne]; ring
    rwa [hlim_eq] at hsum
  refine (tendsto_ite_const (P := fun n ↦ r1 n ≠ 1) hL_ne hL_eq).congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero, hA.eventually_ne one_ne_zero]
    with n hn hsq hA0
  have hr2 : 1 - r2 n ≠ 0 := (sub_pos.mpr (h.rho2_lt_one hn)).ne'
  rw [stationaryNormSumClosed_def]
  change (if r1 n ≠ 1 then exprNe n else exprEq n) =
    (if r1 n ≠ 1 then
      1 / (1 - r1 n) - r1 n ^ (U n + 1) * (M n : ℝ) / (1 - r1 n ^ M n) +
        r12 n * (r1 n ^ U n - r1 n ^ (U n + 1)) * (M n : ℝ) / ((1 - r1 n ^ M n) * (1 - r2 n))
    else
      ((U n + D n + 1 : ℕ) : ℝ) / 2 + r12 n / (1 - r2 n)) / Real.sqrt n
  split_ifs with hne
  · have hg0 : g n ≠ 0 := sub_ne_zero.mpr hne
    have hMpos : 3 ≤ M n := by have := h.ld_lt_lu hn; dsimp [M, U, D]; omega
    have hM0 : (M n : ℝ) ≠ 0 := by positivity
    have hU_exp : r1 n ^ (U n + 1) = 1 + g n * ((U n + 1 : ℕ) : ℝ) * (1 + e1 n) := by
      rw [show r1 n = 1 + g n by dsimp [g]; ring]
      exact pow_one_add_eq_expand_one (g n) (Nat.le_add_left 1 _)
    have hM_exp : r1 n ^ M n = 1 + g n * (M n : ℝ) * A n := by
      rw [show r1 n = 1 + g n by dsimp [g]; ring]
      exact pow_one_add_eq_expand_two (g n) (by omega)
    have h1r1 : 1 - r1 n = -g n := by dsimp [g]; ring
    have h1rM : 1 - r1 n ^ M n = -g n * (M n : ℝ) * A n := by rw [hM_exp]; ring
    have hsub_pow : r1 n ^ U n - r1 n ^ (U n + 1) = -g n * r1 n ^ U n := by
      rw [pow_succ, show r1 n = 1 + g n by dsimp [g]; ring]; ring
    dsimp only [exprNe]
    rw [hsub_pow, hU_exp, h1r1, h1rM]
    field_simp [hg0, hM0, hA0, hr2, hsq]; ring
  · dsimp only [exprEq]; field_simp [hr2, hsq]

/-- Limit of $\sqrt{n}\,\pi^{(n)}(0, 1)$ in the critical regime $b_1 = 0$. -/
theorem IsHeavyTraffic.tendsto_sqrt_mul_piZeroClosed_of_eq_zero
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil 0 b2) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * piZeroClosed (ℓd n) (ℓu n)
        (rho1 (lam1 n) (mu1 n)) (rho2 (lam2 n) (mu2 n)) (rho12 (lam1 n) (mu2 n)))
      atTop (𝓝 (diffLimitNormConst lam1Til mu2Til ldTil luTil 0 b2)) := by
  have hC0_pos := diffLimitNormConst_pos (b1 := 0)
    h.rho12Til_pos h.ldTil_pos h.ldTil_lt_luTil h.b2_neg
  have hlim_ne : (luTil + ldTil) / 2 - rho12 lam1Til mu2Til / b2 ≠ 0 := by
    rw [diffLimitNormConst_of_eq_zero] at hC0_pos; exact (inv_pos.mp hC0_pos).ne'
  have hinv := h.tendsto_inv_sqrt_mul_piZeroClosed_of_eq_zero.inv₀ hlim_ne
  rw [← diffLimitNormConst_of_eq_zero lam1Til mu2Til ldTil luTil b2] at hinv
  refine hinv.congr' (eventually_sqrt_ne_zero.mono fun n _ ↦ ?_)
  dsimp only; rw [piZeroClosed_def, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]

/-- Unified asymptotic limit of $\sqrt{n}\,\pi^{(n)}(0, 1)$ across both $b_1 \ne 0$ and
$b_1 = 0$. -/
theorem IsHeavyTraffic.tendsto_sqrt_mul_piZeroClosed
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * piZeroClosed (ℓd n) (ℓu n)
        (rho1 (lam1 n) (mu1 n)) (rho2 (lam2 n) (mu2 n)) (rho12 (lam1 n) (mu2 n)))
      atTop (𝓝 (diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2 *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * (luTil - ldTil)) - 1) else 1))) := by
  by_cases hb1 : b1 = 0
  · subst hb1; simpa using h.tendsto_sqrt_mul_piZeroClosed_of_eq_zero
  · simpa [hb1, mul_assoc] using h.tendsto_sqrt_mul_piZeroClosed_of_ne_zero hb1

end NormalizationAsymptotics

end Papers.arxiv_2601_02705
