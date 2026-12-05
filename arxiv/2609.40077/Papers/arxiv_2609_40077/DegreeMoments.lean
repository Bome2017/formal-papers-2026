module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2609_40077.Bellman

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Growth-Law Moment Inequalities and Uniform Degree-Moment Bounds

This module provides finite-horizon moment inequalities for `GrowthLaw` expectations and
formalizes Section 7.2 of Gałązka and Wdowicka, *Robust and Learned Online Matching in Growing
Trees* (`arXiv:2609.40077v1`), establishing uniform first- and second-moment bounds for the
degree-square sum `sumSqDeg` and conditional expected parent degree `condExpectedParentDeg` under
the uniform--preferential attachment mixture law `mixtureLaw`.

## Main declarations

* `Papers.arxiv_2609_40077.sq_expect_le_expect_sq`,
  `Papers.arxiv_2609_40077.expect_le_sqrt_expect_sq`,
  `Papers.arxiv_2609_40077.expect_mul_le_sqrt_expect_sq`: finite-horizon Jensen and
  Cauchy--Schwarz inequalities for `GrowthLaw.expect`.
* `Papers.arxiv_2609_40077.harmonic_real_nonneg`: nonnegativity of real-cast `harmonic`
  numbers.
* `Papers.arxiv_2609_40077.condExpectedParentDeg`,
  `Papers.arxiv_2609_40077.condExpectedParentDeg_def`,
  `Papers.arxiv_2609_40077.condExpectedParentDeg_nonneg`: conditional expected parent degree
  `\mu_t = \mathbb{E}_\theta[D_t \mid \mathcal{H}_t]` under `mixtureLaw`.
* `Papers.arxiv_2609_40077.condExpectedParentDeg_le`,
  `Papers.arxiv_2609_40077.condExpectedSqParentDeg_le`: pathwise bounds on the first and second
  conditional parent-degree moments in terms of `sumSqDeg`.
* `Papers.arxiv_2609_40077.expect_sumSqDeg_le`,
  `Papers.arxiv_2609_40077.expect_sq_sumSqDeg_le`,
  `Papers.arxiv_2609_40077.expect_sq_condExpectedParentDeg_le`,
  `Papers.arxiv_2609_40077.sqrt_expect_sq_condExpectedParentDeg_le`: uniform harmonic-number
  bounds on `\mathbb{E}_\theta S_t`, `\mathbb{E}_\theta S_t^2`, `\mathbb{E}_\theta \mu_t^2`,
  and `(\mathbb{E}_\theta \mu_t^2)^{1/2}`.

## Source correspondence

* `\label{sec:epoch}` (Section 7.2): `condExpectedParentDeg`.
* `\label{lem:degree-moments}` (Lemma 7.2): `condExpectedParentDeg_le`,
  `condExpectedSqParentDeg_le`, `expect_sumSqDeg_le`, `expect_sq_sumSqDeg_le`,
  `expect_sq_condExpectedParentDeg_le`, `sqrt_expect_sq_condExpectedParentDeg_le`.
* `\label{eq:degree-first}`: `expect_sumSqDeg_le`.
* `\label{eq:degree-second}`: `expect_sq_sumSqDeg_le`.
* `\label{eq:parent-rms}`: `expect_sq_condExpectedParentDeg_le`,
  `sqrt_expect_sq_condExpectedParentDeg_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Finite-horizon Jensen and Cauchy--Schwarz inequalities for `GrowthLaw` -/

/-- Jensen's inequality for squares under finite-horizon expectations of `P : GrowthLaw`:
`(P.expect f)^2 ≤ P.expect (fun h ↦ (f h)^2)`. -/
theorem sq_expect_le_expect_sq (P : GrowthLaw) {t : ℕ} (f : TreeHistory t → ℝ) :
    (P.expect f) ^ 2 ≤ P.expect (fun h ↦ (f h) ^ 2) := by
  have hnonneg : 0 ≤ P.expect (fun h ↦ (f h - P.expect f) ^ 2) :=
    expect_nonneg P (fun _ ↦ sq_nonneg _)
  have hexpand :
      P.expect (fun h ↦ (f h - P.expect f) ^ 2) =
        P.expect (fun h ↦ (f h) ^ 2) - (P.expect f) ^ 2 := by
    have hpoint : (fun h : TreeHistory t ↦ (f h - P.expect f) ^ 2) =
        fun h ↦ (f h) ^ 2 - 2 * P.expect f * f h + (P.expect f) ^ 2 := by
      ext h; ring
    rw [hpoint, expect_add, expect_sub, expect_const_mul, expect_const]
    ring
  linarith

/-- Root-mean-square bound `P.expect f ≤ Real.sqrt (P.expect (fun h ↦ (f h)^2))` under any
`P : GrowthLaw`. -/
theorem expect_le_sqrt_expect_sq (P : GrowthLaw) {t : ℕ} (f : TreeHistory t → ℝ) :
    P.expect f ≤ Real.sqrt (P.expect (fun h ↦ (f h) ^ 2)) := by
  refine le_trans (le_abs_self _) ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_expect_le_expect_sq P f)

/-- Cauchy--Schwarz inequality for finite-horizon expectations under `P : GrowthLaw`:
`\mathbb{E}_P[f g] \le (\mathbb{E}_P[f^2])^{1/2} (\mathbb{E}_P[g^2])^{1/2}`. -/
theorem expect_mul_le_sqrt_expect_sq (P : GrowthLaw) {t : ℕ} (f g : TreeHistory t → ℝ) :
    P.expect (fun h ↦ f h * g h) ≤
      Real.sqrt (P.expect (fun h ↦ (f h) ^ 2)) * Real.sqrt (P.expect (fun h ↦ (g h) ^ 2)) := by
  set A := Real.sqrt (P.expect (fun h ↦ (f h) ^ 2))
  set B := Real.sqrt (P.expect (fun h ↦ (g h) ^ 2))
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = P.expect (fun h ↦ (f h) ^ 2) :=
    Real.sq_sqrt (expect_nonneg P (fun _ ↦ sq_nonneg _))
  have hBsq : B ^ 2 = P.expect (fun h ↦ (g h) ^ 2) :=
    Real.sq_sqrt (expect_nonneg P (fun _ ↦ sq_nonneg _))
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hf_abs : P.expect (fun h ↦ |f h|) ≤ 0 := by
      have h1 := expect_le_sqrt_expect_sq P (fun h ↦ |f h|)
      simp_rw [sq_abs] at h1
      linarith
    let M : ℝ := ∑ h' : TreeHistory t, |g h'|
    have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    have hpoint : ∀ h : TreeHistory t, f h * g h ≤ M * |f h| := by
      intro h
      have hg_le : |g h| ≤ M :=
        Finset.single_le_sum (fun h' _ ↦ abs_nonneg (g h')) (Finset.mem_univ h)
      calc
        f h * g h ≤ |f h * g h| := le_abs_self _
        _ = |f h| * |g h| := abs_mul (f h) (g h)
        _ ≤ |f h| * M := mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
        _ = M * |f h| := mul_comm _ _
    have hexp_le : P.expect (fun h ↦ f h * g h) ≤ M * P.expect (fun h ↦ |f h|) := by
      rw [← expect_const_mul]
      exact expect_mono P hpoint
    have hle0 : P.expect (fun h ↦ f h * g h) ≤ 0 :=
      le_trans hexp_le (mul_nonpos_of_nonneg_of_nonpos hM0 hf_abs)
    nlinarith
  · rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have hg_abs : P.expect (fun h ↦ |g h|) ≤ 0 := by
        have h1 := expect_le_sqrt_expect_sq P (fun h ↦ |g h|)
        simp_rw [sq_abs] at h1
        linarith
      let M : ℝ := ∑ h' : TreeHistory t, |f h'|
      have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
      have hpoint : ∀ h : TreeHistory t, f h * g h ≤ M * |g h| := by
        intro h
        have hf_le : |f h| ≤ M :=
          Finset.single_le_sum (fun h' _ ↦ abs_nonneg (f h')) (Finset.mem_univ h)
        calc
          f h * g h ≤ |f h * g h| := le_abs_self _
          _ = |f h| * |g h| := abs_mul (f h) (g h)
          _ ≤ M * |g h| := mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
      have hexp_le : P.expect (fun h ↦ f h * g h) ≤ M * P.expect (fun h ↦ |g h|) := by
        rw [← expect_const_mul]
        exact expect_mono P hpoint
      have hle0 : P.expect (fun h ↦ f h * g h) ≤ 0 :=
        le_trans hexp_le (mul_nonpos_of_nonneg_of_nonpos hM0 hg_abs)
      nlinarith
    · have hnonneg : 0 ≤ P.expect (fun h ↦ (B * f h - A * g h) ^ 2) :=
        expect_nonneg P (fun _ ↦ sq_nonneg _)
      have hexpand :
          P.expect (fun h ↦ (B * f h - A * g h) ^ 2) =
            2 * (A * B) * (A * B - P.expect (fun h ↦ f h * g h)) := by
        have hfun :
            (fun h : TreeHistory t ↦ (B * f h - A * g h) ^ 2) =
              fun h ↦
                B ^ 2 * (f h) ^ 2 + A ^ 2 * (g h) ^ 2 - 2 * (A * B) * (f h * g h) := by
          ext h; ring
        rw [hfun, expect_sub, expect_add, expect_const_mul, expect_const_mul, expect_const_mul,
          ← hAsq, ← hBsq]
        ring
      rw [hexpand] at hnonneg
      have hAB_pos : 0 < 2 * (A * B) := by positivity
      have hsub : 0 ≤ A * B - P.expect (fun h ↦ f h * g h) :=
        nonneg_of_mul_nonneg_right hnonneg hAB_pos
      linarith

/-! ### 2. Harmonic numbers and conditional parent-degree moments -/

/-- Every harmonic number `H_m` cast to `ℝ` is nonnegative. -/
theorem harmonic_real_nonneg (m : ℕ) : 0 ≤ (harmonic m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [harmonic_succ]; push_cast; positivity

private lemma harmonic_real_step {m : ℕ} (hm : 1 ≤ m) :
    (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + ((m : ℝ))⁻¹ := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have h1 := congrArg (Rat.cast (K := ℝ)) (harmonic_succ (m - 1))
  rw [← hm_eq] at h1
  push_cast at h1
  exact h1

/-- Conditional expected degree `\mu_t = \mathbb{E}_\theta[D_t \mid \mathcal{H}_t]` of the parent
selected at step `t` under `mixtureLaw θ hθ0 hθ1`. -/
noncomputable def condExpectedParentDeg (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℕ} (h : TreeHistory t) : ℝ :=
  ∑ v : Fin t, (mixtureLaw θ hθ0 hθ1).parentProb t h v * (deg h v : ℝ)

/-- Definitional expansion of `condExpectedParentDeg`. -/
theorem condExpectedParentDeg_def (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℕ} (h : TreeHistory t) :
    condExpectedParentDeg θ hθ0 hθ1 h =
      ∑ v : Fin t, (mixtureLaw θ hθ0 hθ1).parentProb t h v * (deg h v : ℝ) := by
  unfold condExpectedParentDeg
  rfl

/-- The conditional expected parent degree `condExpectedParentDeg` is nonnegative. -/
theorem condExpectedParentDeg_nonneg (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {t : ℕ} (h : TreeHistory t) :
    0 ≤ condExpectedParentDeg θ hθ0 hθ1 h := by
  rw [condExpectedParentDeg_def]
  refine Finset.sum_nonneg (fun v _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _))
  rw [mixtureLaw_parentProb]
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Fin.pos v
  exact add_nonneg (div_nonneg (by linarith) (by linarith))
    (div_nonneg (mul_nonneg hθ0 (Nat.cast_nonneg _)) (by linarith))

private lemma sum_deg_real {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) :
    ∑ v : Fin t, (deg h v : ℝ) = 2 * ((t : ℝ) - 1) := by
  rw [← Nat.cast_sum, sum_deg ht2 h, Nat.cast_mul, Nat.cast_two, Nat.cast_sub (by omega)]
  push_cast
  rfl

private lemma sumSqDeg_real {t : ℕ} (h : TreeHistory t) :
    (sumSqDeg h : ℝ) = ∑ v : Fin t, (deg h v : ℝ) ^ 2 := by
  rw [sumSqDeg_def]
  push_cast
  rfl

private lemma sq_sum_deg_le_mul_sumSqDeg {t : ℕ} (ht2 : 2 ≤ t) (h : TreeHistory t) :
    (2 * ((t : ℝ) - 1)) ^ 2 ≤ (t : ℝ) * (sumSqDeg h : ℝ) := by
  have hnonneg :
      0 ≤ ∑ v : Fin t, ((t : ℝ) * (deg h v : ℝ) - 2 * ((t : ℝ) - 1)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hexpand :
      (∑ v : Fin t, ((t : ℝ) * (deg h v : ℝ) - 2 * ((t : ℝ) - 1)) ^ 2) =
        (t : ℝ) * ((t : ℝ) * (sumSqDeg h : ℝ) - (2 * ((t : ℝ) - 1)) ^ 2) := by
    have hpoint : ∀ v : Fin t,
        ((t : ℝ) * (deg h v : ℝ) - 2 * ((t : ℝ) - 1)) ^ 2 =
          (t : ℝ) ^ 2 * (deg h v : ℝ) ^ 2 -
            4 * (t : ℝ) * ((t : ℝ) - 1) * (deg h v : ℝ) +
            (2 * ((t : ℝ) - 1)) ^ 2 := fun _ ↦ by ring
    simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_deg_real ht2 h, ← sumSqDeg_real h]
    ring
  rw [hexpand] at hnonneg
  have ht_pos : 0 < (t : ℝ) := by positivity
  have hsub : 0 ≤ (t : ℝ) * (sumSqDeg h : ℝ) - (2 * ((t : ℝ) - 1)) ^ 2 :=
    nonneg_of_mul_nonneg_right hnonneg ht_pos
  linarith

/-- Pathwise upper bound `\mu_t \le \frac{S_t}{2(t - 1)}` on the conditional expected parent degree
for every `t ≥ 2`, `θ ∈ [0, 1]`, and `h : TreeHistory t`. -/
theorem condExpectedParentDeg_le {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : TreeHistory t) :
    condExpectedParentDeg θ hθ0 hθ1 h ≤ (sumSqDeg h : ℝ) / (2 * ((t : ℝ) - 1)) := by
  rw [condExpectedParentDeg_def]
  have hpoint : ∀ v : Fin t,
      (mixtureLaw θ hθ0 hθ1).parentProb t h v * (deg h v : ℝ) =
        ((1 - θ) / (t : ℝ)) * (deg h v : ℝ) +
          (θ / (2 * ((t : ℝ) - 1))) * (deg h v : ℝ) ^ 2 := by
    intro v
    rw [mixtureLaw_parentProb]
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg_real ht2 h, ← sumSqDeg_real h]
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht_pos : 0 < (t : ℝ) := by linarith
  have ht1_pos : 0 < 2 * ((t : ℝ) - 1) := by linarith
  have hcs := sq_sum_deg_le_mul_sumSqDeg ht2 h
  have hdiv0 :
      (2 * ((t : ℝ) - 1)) / (t : ℝ) ≤ (sumSqDeg h : ℝ) / (2 * ((t : ℝ) - 1)) := by
    rw [div_le_div_iff₀ ht_pos ht1_pos]
    nlinarith
  have hdiv :
      (1 - θ) * ((2 * ((t : ℝ) - 1)) / (t : ℝ)) ≤
        (1 - θ) * ((sumSqDeg h : ℝ) / (2 * ((t : ℝ) - 1))) :=
    mul_le_mul_of_nonneg_left hdiv0 (by linarith)
  have hcomb :
      (1 - θ) * ((sumSqDeg h : ℝ) / (2 * ((t : ℝ) - 1))) +
        (θ / (2 * ((t : ℝ) - 1))) * (sumSqDeg h : ℝ) =
      (sumSqDeg h : ℝ) / (2 * ((t : ℝ) - 1)) := by ring
  have hEq :
      ((1 - θ) / (t : ℝ)) * (2 * ((t : ℝ) - 1)) =
        (1 - θ) * ((2 * ((t : ℝ) - 1)) / (t : ℝ)) := by ring
  linarith

/-- Pathwise upper bound `\mathbb{E}_\theta[D_t^2 \mid \mathcal{H}_t] \le S_t / 2` on the
conditional second moment of the parent degree for every `t ≥ 2`, `θ ∈ [0, 1]`, and
`h : TreeHistory t`. -/
theorem condExpectedSqParentDeg_le {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : TreeHistory t) :
    ∑ v : Fin t, (mixtureLaw θ hθ0 hθ1).parentProb t h v * (deg h v : ℝ) ^ 2 ≤
      (sumSqDeg h : ℝ) / 2 := by
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht_pos : 0 < (t : ℝ) := by linarith
  have ht1_pos : 0 < 2 * ((t : ℝ) - 1) := by linarith
  have hpoint : ∀ v : Fin t,
      (mixtureLaw θ hθ0 hθ1).parentProb t h v * (deg h v : ℝ) ^ 2 ≤
        ((1 - θ) / 2 + θ / 2) * (deg h v : ℝ) ^ 2 := by
    intro v
    rw [mixtureLaw_parentProb]
    have hdeg_lt : deg h v < t := deg_lt ht2 h v
    have hdeg_le : (deg h v : ℝ) ≤ (t : ℝ) - 1 := by
      have : (deg h v : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hdeg_lt
      linarith
    have h1 : (1 - θ) / (t : ℝ) ≤ (1 - θ) / 2 := by
      rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have h2 : θ * (deg h v : ℝ) / (2 * ((t : ℝ) - 1)) ≤ θ / 2 := by
      rw [div_le_div_iff₀ ht1_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine le_trans (Finset.sum_le_sum (fun v _ ↦ hpoint v)) ?_
  rw [← Finset.mul_sum, ← sumSqDeg_real h]
  linarith

/-! ### 3. Uniform degree-moment bounds under `mixtureLaw` -/

/-- Uniform first-moment bound `\mathbb{E}_\theta S_t \le 2(t - 1) H_{t-1}` for the degree-square
sum `S_t` at every time `t ≥ 2` and parameter `θ ∈ [0, 1]`. -/
theorem expect_sumSqDeg_le {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mixtureLaw θ hθ0 hθ1).expect (fun h : TreeHistory t ↦ (sumSqDeg h : ℝ)) ≤
      2 * ((t : ℝ) - 1) * (harmonic (t - 1) : ℝ) := by
  induction t with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le ht2 with hEq | hlt
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [expect_two, sumSqDeg_init]
      simp [harmonic_succ]
      norm_num
    · have hm2 : 2 ≤ m := Nat.le_of_lt_succ hlt
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      set P := mixtureLaw θ hθ0 hθ1
      rw [expect_succ hm2 P]
      have hstep : ∀ h : TreeHistory m,
          ∑ p : Fin m, P.parentProb m h p * (sumSqDeg (extendHistory h p) : ℝ) ≤
            ((m : ℝ) / ((m : ℝ) - 1)) * (sumSqDeg h : ℝ) + 2 := by
        intro h
        have hpoint : ∀ p : Fin m,
            P.parentProb m h p * (sumSqDeg (extendHistory h p) : ℝ) =
              P.parentProb m h p * (sumSqDeg h : ℝ) +
                2 * (P.parentProb m h p * (deg h p : ℝ)) +
                P.parentProb m h p * 2 := by
          intro p
          rw [sumSqDeg_extendHistory hm2 h p]
          push_cast
          ring
        simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          P.sum_parentProb hm2 h, one_mul]
        have hmu := condExpectedParentDeg_le hm2 θ hθ0 hθ1 h
        rw [condExpectedParentDeg_def] at hmu
        have hdiv :
            (sumSqDeg h : ℝ) + 2 * ((sumSqDeg h : ℝ) / (2 * ((m : ℝ) - 1))) + 2 =
              ((m : ℝ) / ((m : ℝ) - 1)) * (sumSqDeg h : ℝ) + 2 := by
          have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hm1_ne]
          ring
        linarith
      refine le_trans (expect_mono P hstep) ?_
      rw [expect_add, expect_const_mul, expect_const]
      have hih := ih hm2
      have hmul :
          ((m : ℝ) / ((m : ℝ) - 1)) * P.expect (fun h : TreeHistory m ↦ (sumSqDeg h : ℝ)) ≤
            ((m : ℝ) / ((m : ℝ) - 1)) * (2 * ((m : ℝ) - 1) * (harmonic (m - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hih (div_nonneg (by linarith) (by linarith))
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
      have hcancel :
          ((m : ℝ) / ((m : ℝ) - 1)) * (2 * ((m : ℝ) - 1) * (harmonic (m - 1) : ℝ)) =
            2 * (m : ℝ) * (harmonic (m - 1) : ℝ) := by
        field_simp [hm1_ne]
      have hharm := harmonic_real_step (by omega : 1 ≤ m)
      have htarget :
          2 * (m : ℝ) * (harmonic (m - 1) : ℝ) + 2 =
            2 * (((m + 1 : ℕ) : ℝ) - 1) * (harmonic m : ℝ) := by
        have hm_ne : (m : ℝ) ≠ 0 := by linarith
        rw [hharm]
        push_cast
        field_simp [hm_ne]
        ring
      simp only [Nat.add_sub_cancel]
      linarith

/-- Uniform second-moment bound `\mathbb{E}_\theta S_t^2 \le t(t - 1)(6 H_{t-1}^2 - 4)` for the
degree-square sum `S_t` at every time `t ≥ 2` and parameter `θ ∈ [0, 1]`. -/
theorem expect_sq_sumSqDeg_le {t : ℕ} (ht2 : 2 ≤ t) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mixtureLaw θ hθ0 hθ1).expect (fun h : TreeHistory t ↦ (sumSqDeg h : ℝ) ^ 2) ≤
      (t : ℝ) * ((t : ℝ) - 1) * (6 * (harmonic (t - 1) : ℝ) ^ 2 - 4) := by
  induction t with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le ht2 with hEq | hlt
    · have hm1 : m = 1 := by omega
      subst hm1
      rw [expect_two, sumSqDeg_init]
      simp [harmonic_succ]
      norm_num
    · have hm2 : 2 ≤ m := Nat.le_of_lt_succ hlt
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      set P := mixtureLaw θ hθ0 hθ1
      rw [expect_succ hm2 P]
      have hstep : ∀ h : TreeHistory m,
          ∑ p : Fin m, P.parentProb m h p * (sumSqDeg (extendHistory h p) : ℝ) ^ 2 ≤
            (((m : ℝ) + 1) / ((m : ℝ) - 1)) * (sumSqDeg h : ℝ) ^ 2 +
              (6 + 4 / ((m : ℝ) - 1)) * (sumSqDeg h : ℝ) + 4 := by
        intro h
        have hpoint : ∀ p : Fin m,
            P.parentProb m h p * (sumSqDeg (extendHistory h p) : ℝ) ^ 2 =
              P.parentProb m h p * ((sumSqDeg h : ℝ) ^ 2 + 4 * (sumSqDeg h : ℝ) + 4) +
                (4 * (sumSqDeg h : ℝ) + 8) * (P.parentProb m h p * (deg h p : ℝ)) +
                4 * (P.parentProb m h p * (deg h p : ℝ) ^ 2) := by
          intro p
          rw [sumSqDeg_extendHistory hm2 h p]
          push_cast
          ring
        simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          P.sum_parentProb hm2 h, one_mul]
        have hmu := condExpectedParentDeg_le hm2 θ hθ0 hθ1 h
        rw [condExpectedParentDeg_def] at hmu
        have hsq := condExpectedSqParentDeg_le hm2 θ hθ0 hθ1 h
        have hS_nonneg : 0 ≤ (sumSqDeg h : ℝ) := Nat.cast_nonneg _
        have hmu_mul :
            (4 * (sumSqDeg h : ℝ) + 8) * (∑ v : Fin m, P.parentProb m h v * (deg h v : ℝ)) ≤
              (4 * (sumSqDeg h : ℝ) + 8) * ((sumSqDeg h : ℝ) / (2 * ((m : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hmu (by linarith)
        have halg :
            ((sumSqDeg h : ℝ) ^ 2 + 4 * (sumSqDeg h : ℝ) + 4) +
              (4 * (sumSqDeg h : ℝ) + 8) * ((sumSqDeg h : ℝ) / (2 * ((m : ℝ) - 1))) +
              4 * ((sumSqDeg h : ℝ) / 2) =
            (((m : ℝ) + 1) / ((m : ℝ) - 1)) * (sumSqDeg h : ℝ) ^ 2 +
              (6 + 4 / ((m : ℝ) - 1)) * (sumSqDeg h : ℝ) + 4 := by
          field_simp [hm1_ne]
          ring
        linarith
      refine le_trans (expect_mono P hstep) ?_
      rw [expect_add, expect_add, expect_const_mul, expect_const_mul, expect_const]
      have hih := ih hm2
      have hm_first := expect_sumSqDeg_le hm2 θ hθ0 hθ1
      have hterm1 :
          (((m : ℝ) + 1) / ((m : ℝ) - 1)) *
              P.expect (fun h : TreeHistory m ↦ (sumSqDeg h : ℝ) ^ 2) ≤
            ((m : ℝ) + 1) * (m : ℝ) * (6 * (harmonic (m - 1) : ℝ) ^ 2 - 4) := by
        have hpos : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) - 1) := div_nonneg (by linarith) hm1_pos.le
        have hmul := mul_le_mul_of_nonneg_left hih hpos
        have hcancel :
            (((m : ℝ) + 1) / ((m : ℝ) - 1)) *
                ((m : ℝ) * ((m : ℝ) - 1) * (6 * (harmonic (m - 1) : ℝ) ^ 2 - 4)) =
              ((m : ℝ) + 1) * (m : ℝ) * (6 * (harmonic (m - 1) : ℝ) ^ 2 - 4) := by
          field_simp [hm1_ne]
        linarith
      have hterm2 :
          (6 + 4 / ((m : ℝ) - 1)) * P.expect (fun h : TreeHistory m ↦ (sumSqDeg h : ℝ)) ≤
            (12 * (m : ℝ) - 4) * (harmonic (m - 1) : ℝ) := by
        have hpos : 0 ≤ 6 + 4 / ((m : ℝ) - 1) := add_nonneg (by norm_num) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hm_first hpos
        have hcancel :
            (6 + 4 / ((m : ℝ) - 1)) * (2 * ((m : ℝ) - 1) * (harmonic (m - 1) : ℝ)) =
              (12 * (m : ℝ) - 4) * (harmonic (m - 1) : ℝ) := by
          field_simp [hm1_ne]
          ring
        linarith
      have hharm := harmonic_real_step (by omega : 1 ≤ m)
      have hH_nonneg : 0 ≤ (harmonic (m - 1) : ℝ) := harmonic_real_nonneg (m - 1)
      have hgap :
          (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * (6 * (harmonic m : ℝ) ^ 2 - 4)) -
            (((m : ℝ) + 1) * (m : ℝ) * (6 * (harmonic (m - 1) : ℝ) ^ 2 - 4) +
              (12 * (m : ℝ) - 4) * (harmonic (m - 1) : ℝ) + 4) =
          16 * (harmonic (m - 1) : ℝ) + 2 + 6 / (m : ℝ) := by
        rw [hharm]
        push_cast
        field_simp [hm_ne]
        ring
      have hgap_nonneg : 0 ≤ 16 * (harmonic (m - 1) : ℝ) + 2 + 6 / (m : ℝ) := by positivity
      simp only [Nat.add_sub_cancel]
      linarith

/-- Uniform second-moment bound `\mathbb{E}_\theta \mu_t^2 \le 3 H_{t-1}^2` on the conditional
expected parent degree `\mu_t` for every `t ≥ 2` and `θ ∈ [0, 1]`. -/
theorem expect_sq_condExpectedParentDeg_le {t : ℕ} (ht2 : 2 ≤ t)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (mixtureLaw θ hθ0 hθ1).expect
        (fun h : TreeHistory t ↦ (condExpectedParentDeg θ hθ0 hθ1 h) ^ 2) ≤
      3 * (harmonic (t - 1) : ℝ) ^ 2 := by
  set P := mixtureLaw θ hθ0 hθ1
  have ht : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have ht1 : 0 < (t : ℝ) - 1 := by linarith
  have h4t1 : 0 < 4 * ((t : ℝ) - 1) ^ 2 := by positivity
  have hpoint : ∀ h : TreeHistory t,
      (condExpectedParentDeg θ hθ0 hθ1 h) ^ 2 ≤
        (1 / (4 * ((t : ℝ) - 1) ^ 2)) * (sumSqDeg h : ℝ) ^ 2 := by
    intro h
    have hmu0 := condExpectedParentDeg_nonneg θ hθ0 hθ1 h
    have hmu := condExpectedParentDeg_le ht2 θ hθ0 hθ1 h
    have hsq : (condExpectedParentDeg θ hθ0 hθ1 h) ^ 2 ≤
        ((sumSqDeg h : ℝ) / (2 * ((t : ℝ) - 1))) ^ 2 :=
      pow_le_pow_left₀ hmu0 hmu 2
    have hEq : ((sumSqDeg h : ℝ) / (2 * ((t : ℝ) - 1))) ^ 2 =
        (1 / (4 * ((t : ℝ) - 1) ^ 2)) * (sumSqDeg h : ℝ) ^ 2 := by
      rw [div_pow, one_div_mul_eq_div]
      ring
    linarith
  refine le_trans (expect_mono P hpoint) ?_
  rw [expect_const_mul]
  have hu := expect_sq_sumSqDeg_le ht2 θ hθ0 hθ1
  have hmul :
      (1 / (4 * ((t : ℝ) - 1) ^ 2)) * P.expect (fun h : TreeHistory t ↦ (sumSqDeg h : ℝ) ^ 2) ≤
        (1 / (4 * ((t : ℝ) - 1) ^ 2)) *
          ((t : ℝ) * ((t : ℝ) - 1) * (6 * (harmonic (t - 1) : ℝ) ^ 2 - 4)) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have hbound :
      (1 / (4 * ((t : ℝ) - 1) ^ 2)) *
          ((t : ℝ) * ((t : ℝ) - 1) * (6 * (harmonic (t - 1) : ℝ) ^ 2 - 4)) ≤
        3 * (harmonic (t - 1) : ℝ) ^ 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ h4t1]
    have hdiff :
        3 * (harmonic (t - 1) : ℝ) ^ 2 * (4 * ((t : ℝ) - 1) ^ 2) -
          (t : ℝ) * ((t : ℝ) - 1) * (6 * (harmonic (t - 1) : ℝ) ^ 2 - 4) =
        ((t : ℝ) - 1) * (6 * ((t : ℝ) - 2) * (harmonic (t - 1) : ℝ) ^ 2 + 4 * (t : ℝ)) := by ring
    have hpos :
        0 ≤ ((t : ℝ) - 1) * (6 * ((t : ℝ) - 2) * (harmonic (t - 1) : ℝ) ^ 2 + 4 * (t : ℝ)) :=
      mul_nonneg (by linarith)
        (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith))
    linarith
  linarith

/-- Uniform root-mean-square bound `(\mathbb{E}_\theta \mu_t^2)^{1/2} \le \sqrt{3}\, H_{t-1}` on
the conditional expected parent degree `\mu_t` for every `t ≥ 2` and `θ ∈ [0, 1]`. -/
theorem sqrt_expect_sq_condExpectedParentDeg_le {t : ℕ} (ht2 : 2 ≤ t)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt ((mixtureLaw θ hθ0 hθ1).expect
        (fun h : TreeHistory t ↦ (condExpectedParentDeg θ hθ0 hθ1 h) ^ 2)) ≤
      Real.sqrt 3 * (harmonic (t - 1) : ℝ) := by
  have hle := Real.sqrt_le_sqrt (expect_sq_condExpectedParentDeg_le ht2 θ hθ0 hθ1)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
    Real.sqrt_sq (harmonic_real_nonneg (t - 1))] at hle
  exact hle

end Papers.arxiv_2609_40077

end
