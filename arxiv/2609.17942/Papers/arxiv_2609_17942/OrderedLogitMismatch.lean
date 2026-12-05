module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sambit Mishra, Urbashi Mitra, "On the
   Identifiability of Mixed Ordinal and Exponential Family Causal DAGs under Linear Parametric
   Models", arXiv:2609.17942 (v1), https://arxiv.org/abs/2609.17942v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2609_17942.LinearParametricModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Representation Mismatch Between the Ordered-Logit and One-Parameter Exponential Families

This module formalizes the fundamental representation mismatch between the ordered-logit cumulative
link model and one-parameter exponential families (`arXiv:2609.17942v1`, Section 2.3.2 & Appendix
A.1) under standard Lean axioms:

1. **One-parameter exponential-family representation predicate**:
   `IsOneParamExpFamilyOn` characterizing when a family of categorical distributions on
   $\mathcal{X} = \{1, \dots, s\}$ indexed by $y \in Y$ admits the form
   $p(x \mid y) = h(x) \exp(\theta(y) T(x) - A(\theta(y)))$ with $h(x) > 0$, together with
   pointwise congruence `IsOneParamExpFamilyOn.congr`.
2. **Ordered-logit reference log-odds-ratios and reparametrization slope calculus**:
   the log-odds-ratio functions `ell21` ($\log(p(2 \mid y) / p(1 \mid y))$) and `ells1`
   ($\log(p(s \mid y) / p(1 \mid y))$), their exact derivatives `hasDerivAt_ell21` and
   `hasDerivAt_ells1`, strict monotonicity `strictMono_ell21`, and the $t = e^z$ reparametrization
   slope decomposition $d\ell_{s1} / d\ell_{21} = F_1(t) + F_2(t)$ (`reparamSlopeF1`,
   `reparamSlopeF2`, `reparamSlope_eq_add`) with monotonicity `reparamSlopeF1_le_reparamSlopeF1`
   and strict monotonicity `reparamSlopeF2_lt_reparamSlopeF2` on $(0, \infty)$.
3. **Non-exponentiality of the ordered-logit conditional**:
   `not_isOneParamExpFamilyOn_orderedLogitCondProb` (and `encard` / `ncard` variants) proving that
   for $s \ge 3$ ordinal categories, strictly ordered cutpoints $\gamma_1 < \dots < \gamma_{s-1}$,
   nonzero weight $w \ne 0$, and any conditioner support $Y \subseteq \mathbb{R}$ with at least
   three distinct points, the ordered-logit conditional is not a one-parameter exponential family
   in the ordinal variable $X$.

## Main declarations

- `Papers.arxiv_2609_17942.IsOneParamExpFamilyOn`,
  `Papers.arxiv_2609_17942.IsOneParamExpFamilyOn.congr`
- `Papers.arxiv_2609_17942.ell21`,
  `Papers.arxiv_2609_17942.ells1`,
  `Papers.arxiv_2609_17942.reparamSlopeF1`,
  `Papers.arxiv_2609_17942.reparamSlopeF2`,
  `Papers.arxiv_2609_17942.ell21_eq_log_div`,
  `Papers.arxiv_2609_17942.ells1_eq_log_div`,
  `Papers.arxiv_2609_17942.hasDerivAt_ell21`,
  `Papers.arxiv_2609_17942.hasDerivAt_ells1`,
  `Papers.arxiv_2609_17942.strictMono_ell21`,
  `Papers.arxiv_2609_17942.reparamSlope_eq_add`,
  `Papers.arxiv_2609_17942.reparamSlopeF1_le_reparamSlopeF1`,
  `Papers.arxiv_2609_17942.reparamSlopeF2_lt_reparamSlopeF2`
- `Papers.arxiv_2609_17942.not_isOneParamExpFamilyOn_orderedLogitCondProb`,
  `Papers.arxiv_2609_17942.not_isOneParamExpFamilyOn_orderedLogitCondProb_of_three_le_encard`,
  `Papers.arxiv_2609_17942.not_isOneParamExpFamilyOn_orderedLogitCondProb_of_three_le_ncard`

## Source correspondence

- `bare_jrnl_0.tex` (`arXiv:2609.17942v1`):
  - Section 2.3.2, Proposition 1, and
    Appendix A.1 (`\label{app:ord_ne}`, `\label{eq:ef_hyp}`–`\label{eq:ef_collinear}`):
    `IsOneParamExpFamilyOn`, `ell21`, `ells1`, `reparamSlopeF1`, `reparamSlopeF2`,
    `ell21_eq_log_div`, `ells1_eq_log_div`, `hasDerivAt_ell21`, `hasDerivAt_ells1`,
    `strictMono_ell21`, `reparamSlope_eq_add`, `reparamSlopeF1_le_reparamSlopeF1`,
    `reparamSlopeF2_lt_reparamSlopeF2`, `not_isOneParamExpFamilyOn_orderedLogitCondProb`,
    `not_isOneParamExpFamilyOn_orderedLogitCondProb_of_three_le_encard`,
    `not_isOneParamExpFamilyOn_orderedLogitCondProb_of_three_le_ncard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_17942

section OrderedLogitMismatch

/-- Strict positivity of $e^a + e^b$ for all $a, b \in \mathbb{R}$. -/
private lemma exp_add_exp_pos (a b : ℝ) : 0 < Real.exp a + Real.exp b := by positivity

/-- Predicate asserting that a family of distributions $p(x \mid y)$ on $\mathcal{X} = \{1, \dots,
s\}$ indexed by $y \in Y$ admits a one-parameter exponential-family representation
$p(x \mid y) = h(x) \exp(\theta(y) T(x) - A(\theta(y)))$ with strictly positive base measure
$h(x) > 0$ on $\{1, \dots, s\}$. -/
def IsOneParamExpFamilyOn (s : ℕ) (Y : Set ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  ∃ (h T : ℕ → ℝ) (θ : ℝ → ℝ) (A : ℝ → ℝ),
    (∀ x ∈ Finset.Icc 1 s, 0 < h x) ∧
    ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y,
      p x y = h x * Real.exp (θ y * T x - A (θ y))

/-- Definitional unfolding of `IsOneParamExpFamilyOn`. -/
lemma isOneParamExpFamilyOn_def (s : ℕ) (Y : Set ℝ) (p : ℕ → ℝ → ℝ) :
    IsOneParamExpFamilyOn s Y p =
      (∃ (h T : ℕ → ℝ) (θ : ℝ → ℝ) (A : ℝ → ℝ),
        (∀ x ∈ Finset.Icc 1 s, 0 < h x) ∧
        ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y,
          p x y = h x * Real.exp (θ y * T x - A (θ y))) := rfl

/-- Characterization of `IsOneParamExpFamilyOn`. -/
@[simp, grind =] theorem isOneParamExpFamilyOn_iff {s : ℕ} {Y : Set ℝ} {p : ℕ → ℝ → ℝ} :
    IsOneParamExpFamilyOn s Y p ↔
      ∃ (h T : ℕ → ℝ) (θ : ℝ → ℝ) (A : ℝ → ℝ),
        (∀ x ∈ Finset.Icc 1 s, 0 < h x) ∧
        ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y,
          p x y = h x * Real.exp (θ y * T x - A (θ y)) := .rfl

/-- Congruence of `IsOneParamExpFamilyOn` under pointwise equality on $\{1, \dots, s\} \times Y$. -/
theorem IsOneParamExpFamilyOn.congr {s : ℕ} {Y : Set ℝ} {p q : ℕ → ℝ → ℝ}
    (hp : IsOneParamExpFamilyOn s Y p)
    (hpq : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y, p x y = q x y) :
    IsOneParamExpFamilyOn s Y q := by
  rcases hp with ⟨h, T, θ, A, hh, hrep⟩
  exact ⟨h, T, θ, A, hh, fun x hx y hy ↦ (hpq x hx y hy).symm.trans (hrep x hx y hy)⟩

/-- The log-odds-ratio function
$\ell_{21}(z) = \log(e^{\gamma_2} - e^{\gamma_1}) - \gamma_1 + z - \log(e^{\gamma_2} + e^z)$ of
category $2$ relative to category $1$ in the ordered-logit model. -/
noncomputable def ell21 (γ : ℕ → ℝ) (z : ℝ) : ℝ :=
  Real.log (Real.exp (γ 2) - Real.exp (γ 1)) - γ 1 + z - Real.log (Real.exp (γ 2) + Real.exp z)

/-- Definitional unfolding of `ell21`. -/
lemma ell21_def (γ : ℕ → ℝ) (z : ℝ) :
    ell21 γ z =
      Real.log (Real.exp (γ 2) - Real.exp (γ 1)) - γ 1 + z -
        Real.log (Real.exp (γ 2) + Real.exp z) := rfl

/-- The log-odds-ratio function
$\ell_{s1}(z) = z + \log(e^{\gamma_1} + e^z) - \gamma_1 - \log(e^{\gamma_{s-1}} + e^z)$ of category
$s$ relative to category $1$ in the ordered-logit model. -/
noncomputable def ells1 (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) : ℝ :=
  z + Real.log (Real.exp (γ 1) + Real.exp z) - γ 1 - Real.log (Real.exp (γ (s - 1)) + Real.exp z)

/-- Definitional unfolding of `ells1`. -/
lemma ells1_def (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) :
    ells1 s γ z =
      z + Real.log (Real.exp (γ 1) + Real.exp z) - γ 1 -
        Real.log (Real.exp (γ (s - 1)) + Real.exp z) := rfl

/-- The first component $F_1(t) = e^{\gamma_{s-1}}(e^{\gamma_2} + t) /
(e^{\gamma_2}(e^{\gamma_{s-1}} + t))$ of the reparametrized slope $d\ell_{s1} / d\ell_{21}$ in terms
of $t = e^z$. -/
noncomputable def reparamSlopeF1 (s : ℕ) (γ : ℕ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (γ (s - 1)) * (Real.exp (γ 2) + t) / (Real.exp (γ 2) * (Real.exp (γ (s - 1)) + t))

/-- Definitional unfolding of `reparamSlopeF1`. -/
lemma reparamSlopeF1_def (s : ℕ) (γ : ℕ → ℝ) (t : ℝ) :
    reparamSlopeF1 s γ t =
      Real.exp (γ (s - 1)) * (Real.exp (γ 2) + t) /
        (Real.exp (γ 2) * (Real.exp (γ (s - 1)) + t)) := rfl

/-- The second component $F_2(t) = t(e^{\gamma_2} + t) / (e^{\gamma_2}(e^{\gamma_1} + t))$ of the
reparametrized slope $d\ell_{s1} / d\ell_{21}$ in terms of $t = e^z$. -/
noncomputable def reparamSlopeF2 (γ : ℕ → ℝ) (t : ℝ) : ℝ :=
  t * (Real.exp (γ 2) + t) / (Real.exp (γ 2) * (Real.exp (γ 1) + t))

/-- Definitional unfolding of `reparamSlopeF2`. -/
lemma reparamSlopeF2_def (γ : ℕ → ℝ) (t : ℝ) :
    reparamSlopeF2 γ t =
      t * (Real.exp (γ 2) + t) / (Real.exp (γ 2) * (Real.exp (γ 1) + t)) := rfl

/-- For $s \ge 3$ and strictly ordered cutpoints $\gamma$, `ell21 γ z` equals the log-ratio
$\log(p(2 \mid z) / p(1 \mid z))$ of the ordered-logit probabilities. -/
theorem ell21_eq_log_orderedLogitProb_div {s : ℕ} {γ : ℕ → ℝ} (hs : 3 ≤ s)
    (hγ : IsOrderedCutpoints s γ) (z : ℝ) :
    ell21 γ z = Real.log (orderedLogitProb s γ z 2 / orderedLogitProb s γ z 1) := by
  have h12 : γ 1 < γ 2 := hγ.lt_of_lt le_rfl Nat.one_lt_two (by omega)
  have hdiff : 0 < Real.exp (γ 2) - Real.exp (γ 1) := sub_pos.mpr (Real.exp_lt_exp.mpr h12)
  have he1 : 0 < Real.exp (γ 1) := Real.exp_pos (γ 1)
  have hz : 0 < Real.exp z := Real.exp_pos z
  have hsum1 : 0 < Real.exp (γ 1) + Real.exp z := exp_add_exp_pos (γ 1) z
  have hsum2 : 0 < Real.exp (γ 2) + Real.exp z := exp_add_exp_pos (γ 2) z
  rw [orderedLogitProb_two_eq_exp_div hs, orderedLogitProb_one_eq_exp_div (by omega)]
  have hquot :
      (Real.exp (γ 2) - Real.exp (γ 1)) * Real.exp z /
          ((Real.exp (γ 1) + Real.exp z) * (Real.exp (γ 2) + Real.exp z)) /
          (Real.exp (γ 1) / (Real.exp (γ 1) + Real.exp z)) =
        (Real.exp (γ 2) - Real.exp (γ 1)) * Real.exp z /
          (Real.exp (γ 1) * (Real.exp (γ 2) + Real.exp z)) := by
    field_simp
  rw [hquot, Real.log_div (by positivity) (by positivity), Real.log_mul hdiff.ne' hz.ne',
    Real.log_mul he1.ne' hsum2.ne', Real.log_exp, Real.log_exp, ell21_def]
  ring

/-- For $s \ge 3$ and strictly ordered cutpoints $\gamma$, `ell21 γ (w * y)` equals
$\log(\mathrm{orderedLogitCondProb}\ s\ \gamma\ w\ y\ 2 /
\mathrm{orderedLogitCondProb}\ s\ \gamma\ w\ y\ 1)$. -/
theorem ell21_eq_log_div {s : ℕ} {γ : ℕ → ℝ} (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ)
    (w y : ℝ) :
    ell21 γ (w * y) =
      Real.log (orderedLogitCondProb s γ w y 2 / orderedLogitCondProb s γ w y 1) :=
  ell21_eq_log_orderedLogitProb_div hs hγ (w * y)

/-- For $s \ge 2$, `ells1 s γ z` equals the log-ratio $\log(p(s \mid z) / p(1 \mid z))$ of the
ordered-logit probabilities. -/
theorem ells1_eq_log_orderedLogitProb_div {s : ℕ} (hs : 2 ≤ s) (γ : ℕ → ℝ) (z : ℝ) :
    ells1 s γ z = Real.log (orderedLogitProb s γ z s / orderedLogitProb s γ z 1) := by
  have he1 : 0 < Real.exp (γ 1) := Real.exp_pos (γ 1)
  have hz : 0 < Real.exp z := Real.exp_pos z
  have hsum1 : 0 < Real.exp (γ 1) + Real.exp z := exp_add_exp_pos (γ 1) z
  have hsums : 0 < Real.exp (γ (s - 1)) + Real.exp z := exp_add_exp_pos (γ (s - 1)) z
  rw [orderedLogitProb_last_eq_exp_div hs, orderedLogitProb_one_eq_exp_div hs]
  have hquot :
      Real.exp z / (Real.exp (γ (s - 1)) + Real.exp z) /
          (Real.exp (γ 1) / (Real.exp (γ 1) + Real.exp z)) =
        Real.exp z * (Real.exp (γ 1) + Real.exp z) /
          (Real.exp (γ 1) * (Real.exp (γ (s - 1)) + Real.exp z)) := by
    field_simp
  rw [hquot, Real.log_div (by positivity) (by positivity), Real.log_mul hz.ne' hsum1.ne',
    Real.log_mul he1.ne' hsums.ne', Real.log_exp, Real.log_exp, ells1_def]
  ring

/-- For strictly ordered cutpoints $\gamma$, `ells1 s γ (w * y)` equals
$\log(\mathrm{orderedLogitCondProb}\ s\ \gamma\ w\ y\ s /
\mathrm{orderedLogitCondProb}\ s\ \gamma\ w\ y\ 1)$. -/
theorem ells1_eq_log_div {s : ℕ} {γ : ℕ → ℝ} (hγ : IsOrderedCutpoints s γ)
    (w y : ℝ) :
    ells1 s γ (w * y) =
      Real.log (orderedLogitCondProb s γ w y s / orderedLogitCondProb s γ w y 1) :=
  ells1_eq_log_orderedLogitProb_div hγ.two_le γ (w * y)

/-- The derivative of $z \mapsto \log(e^a + e^z)$ at $z$ is $e^z / (e^a + e^z)$. -/
private lemma hasDerivAt_log_exp_add_exp (a z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp a + Real.exp t))
      (Real.exp z / (Real.exp a + Real.exp z)) z := by
  have hinner : HasDerivAt (fun t : ℝ ↦ Real.exp a + Real.exp t) (Real.exp z) z := by
    simpa using (Real.hasDerivAt_exp z).const_add (Real.exp a)
  exact hinner.log (exp_add_exp_pos a z).ne'

/-- The derivative of $\ell_{21}(z)$ with respect to $z$ is $\sigma(\gamma_2 - z) > 0$. -/
theorem hasDerivAt_ell21 (γ : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (ell21 γ) (Real.sigmoid (γ 2 - z)) z := by
  have h1 :
      HasDerivAt (fun t : ℝ ↦ Real.log (Real.exp (γ 2) - Real.exp (γ 1)) - γ 1 + t) 1 z := by
    simpa using (hasDerivAt_id z).const_add (Real.log (Real.exp (γ 2) - Real.exp (γ 1)) - γ 1)
  have h2 := hasDerivAt_log_exp_add_exp (γ 2) z
  have hsub : HasDerivAt (ell21 γ) (1 - Real.exp z / (Real.exp (γ 2) + Real.exp z)) z :=
    h1.sub h2
  convert hsub using 1
  rw [← one_sub_sigmoid_sub_eq_exp_div (γ 2) z]
  ring

/-- The derivative of $\ell_{s1}(z)$ with respect to $z$ is
$\sigma(\gamma_{s-1} - z) + \sigma(z - \gamma_1) > 0$. -/
theorem hasDerivAt_ells1 (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) :
    HasDerivAt (ells1 s γ) (Real.sigmoid (γ (s - 1) - z) + Real.sigmoid (z - γ 1)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + Real.log (Real.exp (γ 1) + Real.exp t) - γ 1)
      (1 + Real.exp z / (Real.exp (γ 1) + Real.exp z)) z := by
    simpa using ((hasDerivAt_id z).add (hasDerivAt_log_exp_add_exp (γ 1) z)).sub_const (γ 1)
  have h2 : HasDerivAt (ells1 s γ)
      (1 + Real.exp z / (Real.exp (γ 1) + Real.exp z) -
        Real.exp z / (Real.exp (γ (s - 1)) + Real.exp z)) z :=
    h1.sub (hasDerivAt_log_exp_add_exp (γ (s - 1)) z)
  convert h2 using 1
  rw [← neg_sub (γ 1) z, Real.sigmoid_neg, one_sub_sigmoid_sub_eq_exp_div (γ 1) z,
    ← one_sub_sigmoid_sub_eq_exp_div (γ (s - 1)) z]
  ring

/-- The log-odds-ratio function $\ell_{21}(z)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_ell21 (γ : ℕ → ℝ) : StrictMono (ell21 γ) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(hasDerivAt_ell21 γ z).deriv]
  exact Real.sigmoid_pos (γ 2 - z)

/-- Decomposition of the reparametrized slope ratio
$(\sigma(\gamma_{s-1} - z) + \sigma(z - \gamma_1)) / \sigma(\gamma_2 - z)$ into
$F_1(e^z) + F_2(e^z)$. -/
theorem reparamSlope_eq_add (s : ℕ) (γ : ℕ → ℝ) (z : ℝ) :
    (Real.sigmoid (γ (s - 1) - z) + Real.sigmoid (z - γ 1)) / Real.sigmoid (γ 2 - z) =
      reparamSlopeF1 s γ (Real.exp z) + reparamSlopeF2 γ (Real.exp z) := by
  rw [add_div, ← neg_sub (γ 1) z, Real.sigmoid_neg, one_sub_sigmoid_sub_eq_exp_div (γ 1) z,
    sigmoid_sub_eq_exp_div (γ (s - 1)) z, sigmoid_sub_eq_exp_div (γ 2) z,
    reparamSlopeF1_def, reparamSlopeF2_def]
  have h1 : 0 < Real.exp (γ 1) + Real.exp z := exp_add_exp_pos (γ 1) z
  have h2 : 0 < Real.exp (γ 2) + Real.exp z := exp_add_exp_pos (γ 2) z
  have hs : 0 < Real.exp (γ (s - 1)) + Real.exp z := exp_add_exp_pos (γ (s - 1)) z
  have he2 : 0 < Real.exp (γ 2) := Real.exp_pos (γ 2)
  congr 1 <;> field_simp

/-- For $s \ge 3$, strictly ordered cutpoints $\gamma$, and $0 < t_1 < t_2$, the first slope
component satisfies $F_1(t_1) \le F_1(t_2)$. -/
theorem reparamSlopeF1_le_reparamSlopeF1 {s : ℕ} {γ : ℕ → ℝ} (hs : 3 ≤ s)
    (hγ : IsOrderedCutpoints s γ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    reparamSlopeF1 s γ t₁ ≤ reparamSlopeF1 s γ t₂ := by
  have ht₂ : 0 < t₂ := ht₁.trans ht
  have h2s : γ 2 ≤ γ (s - 1) := hγ.le_of_le (by omega) (by omega) le_rfl
  have hexp : Real.exp (γ 2) ≤ Real.exp (γ (s - 1)) := Real.exp_le_exp.mpr h2s
  have he2 : 0 < Real.exp (γ 2) := Real.exp_pos (γ 2)
  have hes : 0 < Real.exp (γ (s - 1)) := Real.exp_pos (γ (s - 1))
  have hd1 : 0 < Real.exp (γ (s - 1)) + t₁ := by positivity
  have hd2 : 0 < Real.exp (γ (s - 1)) + t₂ := by positivity
  rw [← sub_nonneg, reparamSlopeF1_def, reparamSlopeF1_def]
  have hdiff :
      Real.exp (γ (s - 1)) * (Real.exp (γ 2) + t₂) /
          (Real.exp (γ 2) * (Real.exp (γ (s - 1)) + t₂)) -
          Real.exp (γ (s - 1)) * (Real.exp (γ 2) + t₁) /
            (Real.exp (γ 2) * (Real.exp (γ (s - 1)) + t₁)) =
        Real.exp (γ (s - 1)) * (Real.exp (γ (s - 1)) - Real.exp (γ 2)) * (t₂ - t₁) /
          (Real.exp (γ 2) * (Real.exp (γ (s - 1)) + t₂) * (Real.exp (γ (s - 1)) + t₁)) := by
    field_simp
    ring
  rw [hdiff]
  have hsub1 : 0 ≤ Real.exp (γ (s - 1)) - Real.exp (γ 2) := sub_nonneg.mpr hexp
  have hsub2 : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht.le
  positivity

/-- For any cutpoints $\gamma$ and $0 < t_1 < t_2$, the second slope component is strictly
increasing: $F_2(t_1) < F_2(t_2)$. -/
theorem reparamSlopeF2_lt_reparamSlopeF2 (γ : ℕ → ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ < t₂) :
    reparamSlopeF2 γ t₁ < reparamSlopeF2 γ t₂ := by
  have ht₂ : 0 < t₂ := ht₁.trans ht
  have he1 : 0 < Real.exp (γ 1) := Real.exp_pos (γ 1)
  have he2 : 0 < Real.exp (γ 2) := Real.exp_pos (γ 2)
  have hd1 : 0 < Real.exp (γ 1) + t₁ := by positivity
  have hd2 : 0 < Real.exp (γ 1) + t₂ := by positivity
  rw [← sub_pos, reparamSlopeF2_def, reparamSlopeF2_def]
  have hdiff :
      t₂ * (Real.exp (γ 2) + t₂) / (Real.exp (γ 2) * (Real.exp (γ 1) + t₂)) -
          t₁ * (Real.exp (γ 2) + t₁) / (Real.exp (γ 2) * (Real.exp (γ 1) + t₁)) =
        (t₂ - t₁) *
            (t₁ * t₂ + Real.exp (γ 1) * (t₁ + t₂) + Real.exp (γ 1) * Real.exp (γ 2)) /
          (Real.exp (γ 2) * (Real.exp (γ 1) + t₂) * (Real.exp (γ 1) + t₁)) := by
    field_simp
    ring
  rw [hdiff]
  have hsub : 0 < t₂ - t₁ := sub_pos.mpr ht
  positivity

/-- Helper ordering any three pairwise distinct real numbers in a set `S` into a strictly
increasing triple $z_1 < z_2 < z_3$ in `S`. -/
private lemma exists_lt_lt_of_three {S : Set ℝ}
    (hS : ∃ z₁ ∈ S, ∃ z₂ ∈ S, ∃ z₃ ∈ S, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃) :
    ∃ z₁ ∈ S, ∃ z₂ ∈ S, ∃ z₃ ∈ S, z₁ < z₂ ∧ z₂ < z₃ := by
  rcases hS with ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12, h13, h23⟩
  rcases lt_or_gt_of_ne h12 with h12' | h21'
  · rcases lt_or_gt_of_ne h23 with h23' | h32'
    · exact ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12', h23'⟩
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · exact ⟨z₁, hz₁, z₃, hz₃, z₂, hz₂, h13', h32'⟩
      · exact ⟨z₃, hz₃, z₁, hz₁, z₂, hz₂, h31', h12'⟩
  · rcases lt_or_gt_of_ne h13 with h13' | h31'
    · exact ⟨z₂, hz₂, z₁, hz₁, z₃, hz₃, h21', h13'⟩
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · exact ⟨z₂, hz₂, z₃, hz₃, z₁, hz₁, h23', h31'⟩
      · exact ⟨z₃, hz₃, z₂, hz₂, z₁, hz₁, h32', h21'⟩

/-- For $s \ge 3$ ordinal categories, strictly ordered cutpoints $\gamma_1 < \dots < \gamma_{s-1}$,
nonzero weight $w \ne 0$, and a conditioner support $Y \subseteq \mathbb{R}$ containing at least
three distinct points, the ordered-logit conditional distribution
$(x, y) \mapsto \sigma(\gamma_x - wy) - \sigma(\gamma_{x-1} - wy)$ is not a one-parameter
exponential family in $X \in \{1, \dots, s\}$ indexed by $y \in Y$. -/
theorem not_isOneParamExpFamilyOn_orderedLogitCondProb {s : ℕ} {γ : ℕ → ℝ} {w : ℝ} {Y : Set ℝ}
    (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (hw : w ≠ 0)
    (hY : ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y, y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃) :
    ¬ IsOneParamExpFamilyOn s Y (fun x y ↦ orderedLogitCondProb s γ w y x) := by
  rintro ⟨h, T, θ, A, hhpos, hrep⟩
  dsimp only at hrep
  have h1mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2mem : 2 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsmem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hh1 : 0 < h 1 := hhpos 1 h1mem
  have hh2 : 0 < h 2 := hhpos 2 h2mem
  have hhs : 0 < h s := hhpos s hsmem
  have hlog_pair : ∀ x ∈ Finset.Icc 1 s, ∀ y ∈ Y,
      Real.log (orderedLogitCondProb s γ w y x / orderedLogitCondProb s γ w y 1) =
        Real.log (h x / h 1) + θ y * (T x - T 1) := by
    intro x hx y hy
    have hhx : 0 < h x := hhpos x hx
    rw [hrep x hx y hy, hrep 1 h1mem y hy]
    have hquot :
        h x * Real.exp (θ y * T x - A (θ y)) / (h 1 * Real.exp (θ y * T 1 - A (θ y))) =
          (h x / h 1) * Real.exp (θ y * (T x - T 1)) := by
      rw [mul_sub, sub_eq_add_neg (θ y * T x), sub_eq_add_neg (θ y * T 1),
        Real.exp_add, Real.exp_add, Real.exp_sub]
      have : Real.exp (θ y * T 1) ≠ 0 := (Real.exp_pos _).ne'
      have : Real.exp (-A (θ y)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [hquot, Real.log_mul (div_pos hhx hh1).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hell21_y : ∀ y ∈ Y,
      ell21 γ (w * y) = Real.log (h 2 / h 1) + θ y * (T 2 - T 1) := by
    intro y hy
    rw [ell21_eq_log_div hs hγ w y, hlog_pair 2 h2mem y hy]
  have hells1_y : ∀ y ∈ Y,
      ells1 s γ (w * y) = Real.log (h s / h 1) + θ y * (T s - T 1) := by
    intro y hy
    rw [ells1_eq_log_div hγ w y, hlog_pair s hsmem y hy]
  have hZ3 : ∃ z₁ ∈ (w * ·) '' Y, ∃ z₂ ∈ (w * ·) '' Y, ∃ z₃ ∈ (w * ·) '' Y,
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ := by
    rcases hY with ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, h12, h13, h23⟩
    exact ⟨w * y₁, ⟨y₁, hy₁, rfl⟩, w * y₂, ⟨y₂, hy₂, rfl⟩, w * y₃, ⟨y₃, hy₃, rfl⟩,
      (mul_right_injective₀ hw).ne h12, (mul_right_injective₀ hw).ne h13,
      (mul_right_injective₀ hw).ne h23⟩
  obtain ⟨z₁, ⟨y₁, hy₁, rfl⟩, z₂, ⟨y₂, hy₂, rfl⟩, z₃, ⟨y₃, hy₃, rfl⟩, hz12, hz23⟩ :=
    exists_lt_lt_of_three hZ3
  have hT21 : T 2 - T 1 ≠ 0 := by
    intro hzero
    have heq1 : ell21 γ (w * y₁) = Real.log (h 2 / h 1) := by
      rw [hell21_y y₁ hy₁, hzero, mul_zero, add_zero]
    have heq2 : ell21 γ (w * y₂) = Real.log (h 2 / h 1) := by
      rw [hell21_y y₂ hy₂, hzero, mul_zero, add_zero]
    exact hz12.ne ((strictMono_ell21 γ).injective (heq1.trans heq2.symm))
  let a : ℝ := (T s - T 1) / (T 2 - T 1)
  let b : ℝ := Real.log (h s / h 1) - a * Real.log (h 2 / h 1)
  let g : ℝ → ℝ := fun z ↦ ells1 s γ z - a * ell21 γ z
  have hg_eq : ∀ y ∈ Y, g (w * y) = b := by
    intro y hy
    dsimp only [g, a, b]
    rw [hell21_y y hy, hells1_y y hy]
    field_simp
    ring
  have hg_deriv : ∀ z : ℝ,
      HasDerivAt g
        ((Real.sigmoid (γ (s - 1) - z) + Real.sigmoid (z - γ 1)) - a * Real.sigmoid (γ 2 - z)) z :=
    fun z ↦ (hasDerivAt_ells1 s γ z).sub ((hasDerivAt_ell21 γ z).const_mul a)
  have hg_diff : Differentiable ℝ g := fun z ↦ (hg_deriv z).differentiableAt
  have hg_cont : Continuous g := hg_diff.continuous
  obtain ⟨c₁, ⟨hzc₁, hc₁z₂⟩, hc₁⟩ :=
    exists_hasDerivAt_eq_zero hz12 hg_cont.continuousOn
      ((hg_eq y₁ hy₁).trans (hg_eq y₂ hy₂).symm)
      (fun z _ ↦ hg_deriv z)
  obtain ⟨c₂, ⟨hz₂c₂, hc₂z₃⟩, hc₂⟩ :=
    exists_hasDerivAt_eq_zero hz23 hg_cont.continuousOn
      ((hg_eq y₂ hy₂).trans (hg_eq y₃ hy₃).symm)
      (fun z _ ↦ hg_deriv z)
  have hac₁ : a = reparamSlopeF1 s γ (Real.exp c₁) + reparamSlopeF2 γ (Real.exp c₁) := by
    rw [← reparamSlope_eq_add s γ c₁, eq_div_iff (Real.sigmoid_pos (γ 2 - c₁)).ne']
    linarith
  have hac₂ : a = reparamSlopeF1 s γ (Real.exp c₂) + reparamSlopeF2 γ (Real.exp c₂) := by
    rw [← reparamSlope_eq_add s γ c₂, eq_div_iff (Real.sigmoid_pos (γ 2 - c₂)).ne']
    linarith
  have hc12 : Real.exp c₁ < Real.exp c₂ := Real.exp_lt_exp.mpr (hc₁z₂.trans hz₂c₂)
  have hF1 : reparamSlopeF1 s γ (Real.exp c₁) ≤ reparamSlopeF1 s γ (Real.exp c₂) :=
    reparamSlopeF1_le_reparamSlopeF1 hs hγ (Real.exp_pos c₁) hc12
  have hF2 : reparamSlopeF2 γ (Real.exp c₁) < reparamSlopeF2 γ (Real.exp c₂) :=
    reparamSlopeF2_lt_reparamSlopeF2 γ (Real.exp_pos c₁) hc12
  have halt : a < a := by linarith
  exact lt_irrefl a halt

/-- Variant of `not_isOneParamExpFamilyOn_orderedLogitCondProb` assuming `3 ≤ Y.encard`. -/
theorem not_isOneParamExpFamilyOn_orderedLogitCondProb_of_three_le_encard
    {s : ℕ} {γ : ℕ → ℝ} {w : ℝ} {Y : Set ℝ}
    (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (hw : w ≠ 0) (hY : 3 ≤ Y.encard) :
    ¬ IsOneParamExpFamilyOn s Y (fun x y ↦ orderedLogitCondProb s γ w y x) := by
  obtain ⟨t, htY, ht3⟩ := Set.exists_subset_encard_eq hY
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.mp ht3
  refine not_isOneParamExpFamilyOn_orderedLogitCondProb hs hγ hw
    ⟨y₁, htY (by simp), y₂, htY (by simp), y₃, htY (by simp), h12, h13, h23⟩

/-- Variant of `not_isOneParamExpFamilyOn_orderedLogitCondProb` assuming `3 ≤ Y.ncard`. -/
theorem not_isOneParamExpFamilyOn_orderedLogitCondProb_of_three_le_ncard
    {s : ℕ} {γ : ℕ → ℝ} {w : ℝ} {Y : Set ℝ}
    (hs : 3 ≤ s) (hγ : IsOrderedCutpoints s γ) (hw : w ≠ 0) (hY : 3 ≤ Y.ncard) :
    ¬ IsOneParamExpFamilyOn s Y (fun x y ↦ orderedLogitCondProb s γ w y x) := by
  have hfin : Y.Finite := Set.finite_of_ncard_pos (by omega)
  have hencard : (3 : ℕ∞) ≤ Y.encard := by
    rw [← hfin.cast_ncard_eq]
    exact Nat.cast_le.mpr hY
  exact not_isOneParamExpFamilyOn_orderedLogitCondProb_of_three_le_encard hs hγ hw hencard

end OrderedLogitMismatch

end Papers.arxiv_2609_17942
