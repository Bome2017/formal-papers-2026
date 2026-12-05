module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.UnitZeroFree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples and Non-Vacuity Witnesses for Formalization Notes (`arXiv:2607.05366v1`)

This module formalizes genuine-carrier counterexamples and standing-hypothesis non-vacuity
witnesses under standard Lean axioms for the three minor, locally repairable source discrepancies
documented in `README.md#formalization-notes` (all repaired upstream so that every main result
of `arXiv:2607.05366v1` is proved):

1. **Errata Item 1 — Lemma 3.1 (`depth_weighted_trees.tex:366–370`) and Proposition 3.2
   (`depth_weighted_trees.tex:391–402`)**:
   When $\Delta(z) = e^{p \mathrm{Re}(z) + (p - 1)\varepsilon} - p \mathrm{Re}(e^z) < 0$ and
   $0 < c < 1$, multiplying $\mathrm{h}_n \ge c \log n - O(1)$ by $\Delta(z) < 0$ reverses the
   inequality and scales $\log n$ by $c \Delta(z)$, not $\Delta(z) / c$. Using `errataWeight`
   ($f(0) = 1/10$, $f(k) = 1$ for $k \ge 1$) with $c = 1/10$, $p = 3/2$, and $\varepsilon = 1/10$,
   we prove joint inhabitation of all standing hypotheses (`errataWeight_satisfies_hypotheses`)
   and refute the literal $\Delta(z) / c$ bounds of Lemma 3.1 (`not_lemma_3_1_literal_div_c`) and
   both displays of Proposition 3.2 (`not_prop_3_2_literal_div_c`). Repaired upstream in
   `MartingaleIncrements.lean` via `martingaleScaledDelta`.
2. **Errata Item 2 — Lemma 3.11 (`depth_weighted_trees.tex:757–759`)**:
   The display $\mathrm{h}_n = \log n + O(\max_{0 \le k \le d(\mathcal{T}_n)} |S_k|)$ omits an
   additive $+ O(1)$ term: for $f \equiv 1$ (`unitWeight`) and $c = 1$, $S_k = 0$ identically while
   $|\mathrm{h}_n - \log n| \ge 13 / 12$ for all $n \ge n_0$ (`unitWeight_satisfies_hypotheses`,
   `not_lemma_3_11_literal_without_const`). Repaired upstream in `NormalizerAsymptotics.lean`
   (`IsDepthWeightedTreeProcess.ae_abs_invWeightSum_sub_log_le`).
3. **Errata Item 3 — Theorem 3.13 (`depth_weighted_trees.tex:870–889`)**:
   Theorem 3.13 quantifies over $\beta_- < \beta_+ \le 1$, whereas Assumption (A2) fails at the
   boundary $\beta_+ = 1$: combining full-measure non-vacuity of the conditioning event for
   `unitWeight` (`canonical_unit_nonvanishing_prob_eq_one`, from `UnitZeroFree.lean`) with
   record-depth jump divergence of $W_n(z)$, we refute both Assumption (A2) at $\beta_+ = 1$
   (`not_theorem_3_13_A2_at_beta_plus_one`) and the literal four-part statement of Theorem 3.13
   (`not_theorem_3_13_literal_at_beta_plus_one`). Repaired upstream in `EdgeworthProfile.lean`
   (`IsDepthWeightedTreeProcess.theorem_edgeworth_hypotheses` for $\beta_+ < 1$, while
   `IsDepthWeightedTreeProcess.ae_universal_edgeworth_expansion` holds for all $\beta_+ \le 1$).

## Main declarations

* `Papers.arxiv_2607_05366.errataWeight`,
  `Papers.arxiv_2607_05366.errataWeight_satisfies_hypotheses`,
  `Papers.arxiv_2607_05366.not_lemma_3_1_literal_div_c`,
  `Papers.arxiv_2607_05366.not_prop_3_2_literal_div_c`.
* `Papers.arxiv_2607_05366.not_lemma_3_11_literal_without_const`.
* `Papers.arxiv_2607_05366.canonical_unit_nonvanishing_prob_eq_one`,
  `Papers.arxiv_2607_05366.not_theorem_3_13_A2_at_beta_plus_one`,
  `Papers.arxiv_2607_05366.not_theorem_3_13_literal_at_beta_plus_one`.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

private lemma setIntegral_comp_fintype_errata {Ω α E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Ω → α} (hX : Measurable X) {s : Set Ω} (g : α → E) :
    ∫ ω in s, g (X ω) ∂P = ∑ a : α, P.real (s ∩ X ⁻¹' {a}) • g a := by
  classical
  have hdecomp : ∀ ω : Ω, g (X ω) = ∑ a : α, (X ⁻¹' {a}).indicator (fun _ ↦ g a) ω := fun ω ↦ by
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro a _ hne; simp [Set.indicator, hne.symm]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hdecomp]
  rw [integral_finsetSum _ fun a _ ↦
    (integrable_const (g a)).indicator (hX (measurableSet_singleton a))]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [setIntegral_indicator (hX (measurableSet_singleton a)), setIntegral_const]

/-! ### Errata Item 1: Counterexamples to literal $\Delta(z) / c$ in Lemma 3.1 & Proposition 3.2 -/

/-- Bounded centered-ergodic weight sequence $f(0) = 1/10$, $f(k) = 1$ ($k \ge 1$) witnessing the
sign reversal of $\Delta(z) \mathrm{h}_n$ when $\Delta(z) < 0$ and $0 < c < 1$. -/
noncomputable def errataWeight (k : ℕ) : ℝ :=
  if k = 0 then 1 / 10 else 1

theorem errataWeight_def (k : ℕ) : errataWeight k = if k = 0 then 1 / 10 else 1 := by
  rfl

@[simp]
theorem errataWeight_zero : errataWeight 0 = 1 / 10 := by
  simp [errataWeight_def]

@[simp]
theorem errataWeight_succ (k : ℕ) : errataWeight (k + 1) = 1 := by
  simp [errataWeight_def]

private lemma isBoundedWeight_errataWeight : IsBoundedWeight errataWeight (1 / 10) := by
  refine isBoundedWeight_iff.mpr ⟨by norm_num, fun k ↦ ?_⟩
  rcases k with _ | k <;> simp <;> norm_num

private lemma logWeightSum_errataWeight_of_pos {n : ℕ} (hn : 1 ≤ n) :
    logWeightSum errataWeight n = Real.log (1 / 10) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp [logWeightSum_succ]
  | succ d ih =>
    rw [Nat.add_succ, logWeightSum_succ, ih (Nat.le_add_right 1 d), Nat.add_comm 1 d,
      errataWeight_succ, Real.log_one, add_zero]

private lemma hasErgodicLogWeight_errataWeight : HasErgodicLogWeight errataWeight 0 := by
  rw [hasErgodicLogWeight_iff]
  have ht : Tendsto (fun n : ℕ ↦ Real.log (1 / 10 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [logWeightSum_errataWeight_of_pos hn]

/-- Joint non-vacuity witness for the standing hypotheses of Section 3 on `errataWeight` with
$c = 1 / 10$. -/
theorem errataWeight_satisfies_hypotheses :
    IsBoundedWeight errataWeight (1 / 10) ∧
      HasErgodicLogWeight errataWeight 0 ∧
      IsDepthWeightedTreeProcess errataWeight canonicalTreeMeasure
        (canonicalTree errataWeight) :=
  ⟨isBoundedWeight_errataWeight, hasErgodicLogWeight_errataWeight,
    canonicalTree_isDepthWeightedTreeProcess isBoundedWeight_errataWeight.pos⟩

private lemma totalWeight_errataWeight {n : ℕ} (t : RecursiveTree n) :
    t.totalWeight errataWeight = (n : ℝ) + 1 / 10 := by
  rw [RecursiveTree.totalWeight_def, Fin.sum_univ_succ, t.depth_zero, errataWeight_zero]
  have hrest : ∑ i : Fin n, errataWeight (t.depth i.succ) = (n : ℝ) := by
    have h1 : ∀ i : Fin n, errataWeight (t.depth i.succ) = 1 := fun i ↦ by
      have hne : t.depth i.succ ≠ 0 :=
        fun h0 ↦ Fin.succ_ne_zero i ((t.depth_eq_zero_iff i.succ).mp h0)
      rw [errataWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp_rw [h1]
    simp
  linarith

private noncomputable def errataDetNormProd (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Ico (baseStep (1 / 10)) n, (1 + Complex.exp z / ((k : ℂ) + 1 / 10))

private lemma normProd_errataWeight_eq {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k)
    (n : ℕ) (ω : Ω) (z : ℂ) :
    normProd errataWeight (1 / 10) T n ω z = errataDetNormProd n z := by
  rw [normProd_def, errataDetNormProd]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [totalWeight_errataWeight (T k ω)]
  push_cast; rfl

private lemma norm_errataDetNormProd_le {n : ℕ} (hn : baseStep (1 / 10) ≤ n) {x : ℝ}
    (hx : x ≤ 0) : ‖errataDetNormProd n (x : ℂ)‖ ≤ (n : ℝ) := by
  have hn₀_ge1 : 1 ≤ baseStep (1 / 10) := one_le_baseStep (1 / 10)
  have hexp_le1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
  have hre_eq : errataDetNormProd n (x : ℂ) =
      ((∏ k ∈ Finset.Ico (baseStep (1 / 10)) n,
        (1 + Real.exp x / ((k : ℝ) + 1 / 10)) : ℝ) : ℂ) := by
    rw [errataDetNormProd, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast [Complex.ofReal_exp]; rfl
  rw [hre_eq, Complex.norm_real, Real.norm_of_nonneg
    (Finset.prod_nonneg fun k _ ↦ by positivity)]
  have hprod_le : ∏ k ∈ Finset.Ico (baseStep (1 / 10)) n,
      (1 + Real.exp x / ((k : ℝ) + 1 / 10)) ≤
      ∏ k ∈ Finset.Ico (baseStep (1 / 10)) n, (((k : ℝ) + 1) / (k : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (hn₀_ge1.trans (Finset.mem_Ico.mp hk).1)
    have hdiv : Real.exp x / ((k : ℝ) + 1 / 10) ≤ 1 / (k : ℝ) :=
      (div_le_div_of_nonneg_right hexp_le1 (by positivity)).trans
        (one_div_le_one_div_of_le hk_pos (by linarith))
    have hid : 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) := by field_simp [hk_pos.ne']
    linarith
  have htel : ∀ {m : ℕ}, baseStep (1 / 10) ≤ m →
      ∏ k ∈ Finset.Ico (baseStep (1 / 10)) m, (((k : ℝ) + 1) / (k : ℝ)) =
        (m : ℝ) / (baseStep (1 / 10) : ℝ) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero =>
      simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
      have hpos : (0 : ℝ) < baseStep (1 / 10) := Nat.cast_pos.mpr hn₀_ge1
      rw [div_self hpos.ne']
    | succ d ih =>
      rw [Nat.add_succ, Finset.prod_Ico_succ_top (Nat.le_add_right _ d),
        ih (Nat.le_add_right _ d)]
      have hpos1 : (0 : ℝ) < baseStep (1 / 10) := Nat.cast_pos.mpr hn₀_ge1
      have hpos2 : (0 : ℝ) < ((baseStep (1 / 10) + d : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (hn₀_ge1.trans (Nat.le_add_right _ d))
      push_cast
      field_simp [hpos1.ne', hpos2.ne']
  exact hprod_le.trans ((htel hn).trans_le
    (div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hn₀_ge1)))

private lemma exp_one_twentieth_le : Real.exp (1 / 20 : ℝ) ≤ 11 / 10 := by
  have h := Real.add_one_le_exp (-1 / 20 : ℝ)
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (1 / 20 : ℝ)).le
  rw [← Real.exp_add] at hm
  norm_num at hm
  linarith

/-- **Disproof of the literal $\Delta(z) / c$ second display in Lemma 3.1**
(`depth_weighted_trees.tex`, lines 366–370, `arXiv:2607.05366v1`): under all standing and local
hypotheses (`IsBoundedWeight f c`, `HasErgodicLogWeight f 0`, `IsDepthWeightedTreeProcess f P T`,
compact $K \subseteq \mathcal{E}$, $p \in (1, 2)$, $\varepsilon \in (0, 2 - p)$), the literal
exponent $((e^{p \mathrm{Re}(z) + (p - 1)\varepsilon} - p \mathrm{Re}(e^z)) / c) \log n + O(1)$
fails at $z = 0$ for `errataWeight` ($c = 1 / 10$, $p = 3 / 2$, $\varepsilon = 1 / 10$). -/
theorem not_lemma_3_1_literal_div_c :
    ¬ (∀ (f : ℕ → ℝ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (T : (k : ℕ) → Ω → RecursiveTree k),
        IsDepthWeightedTreeProcess f P T →
        IsBoundedWeight f c →
        HasErgodicLogWeight f 0 →
        ∀ (K : Set ℂ), IsCompact K → K ⊆ halfPlaneE →
        ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∀ ε ∈ Set.Ioo (0 : ℝ) (2 - p),
        ∃ B : ℝ, ∃ N : ℕ, ∀ n ≥ max N (baseStep c), ∀ z ∈ K,
          ∫ ω, ((T n ω).profileLaplace f ((p * z.re + (p - 1) * ε : ℝ) : ℂ)).re /
              ‖normProd f c T n ω z‖ ^ p ∂P ≤
            Real.exp (((Real.exp (p * z.re + (p - 1) * ε) - p * (Complex.exp z).re) / c) *
              Real.log (n : ℝ) + B)) := by
  intro hAll
  obtain ⟨hf_bdd, hf_erg, hT⟩ := errataWeight_satisfies_hypotheses
  have hK : IsCompact ({(0 : ℂ)} : Set ℂ) := isCompact_singleton
  have hK_sub : ({(0 : ℂ)} : Set ℂ) ⊆ halfPlaneE := by
    intro z hz; rw [Set.mem_singleton_iff.mp hz, mem_halfPlaneE, Complex.zero_re]; norm_num
  obtain ⟨B, N, hB⟩ := hAll errataWeight (1 / 10) canonicalTreeMeasure
    (canonicalTree errataWeight) hT hf_bdd hf_erg {(0 : ℂ)} hK hK_sub
    (3 / 2) ⟨by norm_num, by norm_num⟩ (1 / 10) ⟨by norm_num, by norm_num⟩
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (Real.exp B)
  let n : ℕ := max (max N (baseStep (1 / 10))) (max M 2)
  have hn_max1 : max N (baseStep (1 / 10)) ≤ n := le_max_left _ _
  have hn_bs : baseStep (1 / 10) ≤ n := (le_max_right _ _).trans hn_max1
  have hn_M : M ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hinst := hB n hn_max1 0 (Set.mem_singleton 0)
  simp only [Complex.zero_re, mul_zero, zero_add, Complex.exp_zero, Complex.one_re, mul_one,
    normProd_errataWeight_eq] at hinst
  rw [show ((3 / 2 : ℝ) - 1) * (1 / 10) = 1 / 20 by ring] at hinst
  have hpt_lb : ∀ ω : CanonicalTreeSample,
      (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (((canonicalTree errataWeight n ω).profileLaplace errataWeight
            ((1 / 20 : ℝ) : ℂ)).re) /
          ‖errataDetNormProd n 0‖ ^ (3 / 2 : ℝ) := fun ω ↦ by
    have hL_ge1 : 1 ≤ (((canonicalTree errataWeight n ω).profileLaplace errataWeight
        ((1 / 20 : ℝ) : ℂ)).re) := by
      rw [RecursiveTree.profileLaplace_ofReal_re]
      have h0 := Finset.single_le_sum
        (f := fun v : Fin (n + 1) ↦
          Real.exp ((1 / 20 : ℝ) * ((canonicalTree errataWeight n ω).depth v : ℝ) -
            logWeightSum errataWeight ((canonicalTree errataWeight n ω).depth v)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (n + 1)))
      simpa using h0
    have hC_pos : 0 < ‖errataDetNormProd n 0‖ := by
      rw [← normProd_errataWeight_eq (canonicalTree errataWeight) n ω 0]
      exact norm_pos_iff.mpr (normProd_ne_zero hf_bdd _ n ω (by simp [mem_halfPlaneEPrime]))
    have hC_ub : ‖errataDetNormProd n 0‖ ≤ (n : ℝ) := by
      simpa using norm_errataDetNormProd_le hn_bs le_rfl
    have hrpow_ub : ‖errataDetNormProd n 0‖ ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hC_pos.le hC_ub (by norm_num)
    rw [Real.rpow_neg hn_pos.le, ← one_div]
    exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hC_pos _) hrpow_ub).trans
      (div_le_div_of_nonneg_right hL_ge1 (by positivity))
  have hint : Integrable (fun ω ↦
      (((canonicalTree errataWeight n ω).profileLaplace errataWeight ((1 / 20 : ℝ) : ℂ)).re) /
        ‖errataDetNormProd n 0‖ ^ (3 / 2 : ℝ)) canonicalTreeMeasure :=
    (Complex.reCLM.integrable_comp (hT.integrable_profileLaplace n _)).div_const _
  have hint_lb : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ∫ ω, (((canonicalTree errataWeight n ω).profileLaplace errataWeight
          ((1 / 20 : ℝ) : ℂ)).re) / ‖errataDetNormProd n 0‖ ^ (3 / 2 : ℝ)
        ∂canonicalTreeMeasure := by
    have h := integral_mono (integrable_const ((n : ℝ) ^ (-(3 / 2 : ℝ)))) hint hpt_lb
    simpa using h
  have hcoef : (Real.exp (1 / 20 : ℝ) - 3 / 2) / (1 / 10 : ℝ) ≤ -4 := by
    linarith [exp_one_twentieth_le]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hrhs_ub : Real.exp (((Real.exp (1 / 20 : ℝ) - 3 / 2) / (1 / 10 : ℝ)) *
      Real.log (n : ℝ) + B) ≤ Real.exp B * (n : ℝ) ^ (-4 : ℝ) := by
    calc Real.exp (((Real.exp (1 / 20 : ℝ) - 3 / 2) / (1 / 10 : ℝ)) * Real.log (n : ℝ) + B)
        ≤ Real.exp (B + (-4 : ℝ) * Real.log (n : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hcoef hlog_nn])
      _ = Real.exp B * (n : ℝ) ^ (-4 : ℝ) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-4)]
  have hcomb : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ Real.exp B * (n : ℝ) ^ (-4 : ℝ) :=
    hint_lb.trans (hinst.trans hrhs_ub)
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hn_pos.le 4)
  rw [← Real.rpow_add hn_pos, show -(3 / 2 : ℝ) + 4 = 5 / 2 by ring, mul_assoc,
    ← Real.rpow_add hn_pos, show (-4 : ℝ) + 4 = 0 by ring, Real.rpow_zero, mul_one] at hmul
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hM_le : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_M
  linarith

private lemma exp_neg_three_halves_log_two_le :
    Real.exp (-(3 / 2 : ℝ) * Real.log 2) ≤ 2 / 5 := by
  have h25 : (5 / 2 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have h52_le : (5 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
  have hexp_eq : Real.exp (-(3 / 2 : ℝ) * Real.log 2) = ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [neg_mul, Real.exp_neg, mul_comm, ← Real.rpow_def_of_pos zero_lt_two]
  rw [hexp_eq]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 2) h52_le
  norm_num at h
  exact h

/-- **Simultaneous disproof of both literal $\Delta(z) / c$ displays in Proposition 3.2**
(`depth_weighted_trees.tex`, lines 391–402, `arXiv:2607.05366v1`): under all standing and local
hypotheses, at $z = -\log 2 \in \mathcal{E}$ with `errataWeight` ($c = 1/10$, $p = 3/2$,
$\varepsilon = 1/10$), $\mathbb{E}[|M_{n+1}(z) - M_n(z)|^{3/2}] = \Omega(n^{-5/2})$, refuting the
window bound $\exp((\Delta(z)/c)\log n + O(1)) = O(n^{-3})$ at $k = 1$ (and *a fortiori* the
one-step bound $n^{-1}\exp((\Delta(z)/c)\log n + O(1)) = O(n^{-4})$). -/
theorem not_prop_3_2_literal_div_c :
    ¬ (∀ (f : ℕ → ℝ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (T : (k : ℕ) → Ω → RecursiveTree k),
        IsDepthWeightedTreeProcess f P T →
        IsBoundedWeight f c →
        HasErgodicLogWeight f 0 →
        ∀ (K : Set ℂ), IsCompact K → K ⊆ halfPlaneE →
        ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∀ ε ∈ Set.Ioo (0 : ℝ) (2 - p),
        ∃ B : ℝ, ∃ N : ℕ, ∀ n ≥ max N (baseStep c), ∀ z ∈ K,
          ∫ ω, ‖profileMartingale f c T (n + 1) ω z -
              profileMartingale f c T n ω z‖ ^ p ∂P ≤
            Real.exp (((Real.exp (p * z.re + (p - 1) * ε) - p * (Complex.exp z).re) / c) *
              Real.log (n : ℝ) + B)) ∧
    ¬ (∀ (f : ℕ → ℝ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (T : (k : ℕ) → Ω → RecursiveTree k),
        IsDepthWeightedTreeProcess f P T →
        IsBoundedWeight f c →
        HasErgodicLogWeight f 0 →
        ∀ (K : Set ℂ), IsCompact K → K ⊆ halfPlaneE →
        ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∀ ε ∈ Set.Ioo (0 : ℝ) (2 - p),
        ∃ B : ℝ, ∃ N : ℕ, ∀ n ≥ max N (baseStep c), ∀ z ∈ K,
          ∫ ω, ‖profileMartingale f c T (n + 1) ω z -
              profileMartingale f c T n ω z‖ ^ p ∂P ≤
            (1 / (n : ℝ)) * Real.exp
              (((Real.exp (p * z.re + (p - 1) * ε) - p * (Complex.exp z).re) / c) *
                Real.log (n : ℝ) + B)) := by
  have hStrong : ¬ (∀ (f : ℕ → ℝ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (T : (k : ℕ) → Ω → RecursiveTree k),
      IsDepthWeightedTreeProcess f P T →
      IsBoundedWeight f c →
      HasErgodicLogWeight f 0 →
      ∀ (K : Set ℂ), IsCompact K → K ⊆ halfPlaneE →
      ∀ p ∈ Set.Ioo (1 : ℝ) 2, ∀ ε ∈ Set.Ioo (0 : ℝ) (2 - p),
      ∃ B : ℝ, ∃ N : ℕ, ∀ n ≥ max N (baseStep c), ∀ z ∈ K,
        ∫ ω, ‖profileMartingale f c T (n + 1) ω z -
            profileMartingale f c T n ω z‖ ^ p ∂P ≤
          Real.exp (((Real.exp (p * z.re + (p - 1) * ε) - p * (Complex.exp z).re) / c) *
            Real.log (n : ℝ) + B)) := by
    intro hAll
    obtain ⟨hf_bdd, hf_erg, hT⟩ := errataWeight_satisfies_hypotheses
    let z₀ : ℂ := ((-Real.log 2 : ℝ) : ℂ)
    have hz₀_E : z₀ ∈ halfPlaneE := by
      rw [mem_halfPlaneE, Complex.ofReal_re]
      linarith [Real.log_pos one_lt_two]
    obtain ⟨B, N, hB⟩ := hAll errataWeight (1 / 10) canonicalTreeMeasure
      (canonicalTree errataWeight) hT hf_bdd hf_erg {z₀} isCompact_singleton
      (fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hz₀_E)
      (3 / 2) ⟨by norm_num, by norm_num⟩ (1 / 10) ⟨by norm_num, by norm_num⟩
    let c₀ : ℝ := (1 / 11 : ℝ) * (5 / 8 : ℝ) ^ (3 / 2 : ℝ)
    have hc₀_pos : 0 < c₀ := by positivity
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((Real.exp B / c₀) ^ 2 + 1)
    let n : ℕ := max (max N (baseStep (1 / 10))) (max M 2)
    have hn_max1 : max N (baseStep (1 / 10)) ≤ n := le_max_left _ _
    have hn_bs : baseStep (1 / 10) ≤ n := (le_max_right _ _).trans hn_max1
    have hn_M : M ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hn2 : 2 ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hinst := hB n hn_max1 z₀ (Set.mem_singleton z₀)
    let g_inc : RecursiveTree (n + 1) → ℝ := fun t' ↦
      ‖t'.profileLaplace errataWeight z₀ / errataDetNormProd (n + 1) z₀ -
        t'.init.profileLaplace errataWeight z₀ / errataDetNormProd n z₀‖ ^ (3 / 2 : ℝ)
    have hfun_eq : (fun ω ↦ ‖profileMartingale errataWeight (1 / 10)
        (canonicalTree errataWeight) (n + 1) ω z₀ -
        profileMartingale errataWeight (1 / 10) (canonicalTree errataWeight) n ω z₀‖ ^
          (3 / 2 : ℝ)) = fun ω ↦ g_inc (canonicalTree errataWeight (n + 1) ω) := by
      ext ω
      dsimp only [g_inc]
      rw [profileMartingale_def, profileMartingale_def, normProd_errataWeight_eq,
        normProd_errataWeight_eq, canonicalTree_init_succ]
    have hint_eq : ∫ ω, ‖profileMartingale errataWeight (1 / 10)
        (canonicalTree errataWeight) (n + 1) ω z₀ -
        profileMartingale errataWeight (1 / 10) (canonicalTree errataWeight) n ω z₀‖ ^
          (3 / 2 : ℝ) ∂canonicalTreeMeasure =
        ∑ t' : RecursiveTree (n + 1),
          canonicalTreeMeasure.real (canonicalTree errataWeight (n + 1) ⁻¹' {t'}) * g_inc t' := by
      rw [hfun_eq, ← setIntegral_univ,
        setIntegral_comp_fintype_errata (hT.measurable_tree (n + 1)) g_inc]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Set.univ_inter, smul_eq_mul]
    have hC1_pos : 0 < ‖errataDetNormProd (n + 1) z₀‖ := by
      rw [← normProd_errataWeight_eq (canonicalTree errataWeight) (n + 1) (fun _ ↦ 0) z₀]
      exact norm_pos_iff.mpr (normProd_ne_zero hf_bdd _ (n + 1) (fun _ ↦ 0)
        (halfPlaneE_subset_halfPlaneEPrime hz₀_E))
    have hC1_ub : ‖errataDetNormProd (n + 1) z₀‖ ≤ (n : ℝ) + 1 := by
      have h := norm_errataDetNormProd_le (by omega : baseStep (1 / 10) ≤ n + 1)
        (x := -Real.log 2) (by linarith [Real.log_pos one_lt_two])
      rwa [Nat.cast_add, Nat.cast_one] at h
    let v₁ : Fin (n + 1) := ⟨1, by omega⟩
    have htree_lb : ∀ t : RecursiveTree n,
        canonicalTreeMeasure.real (canonicalTree errataWeight n ⁻¹' {t}) *
          (c₀ * (n : ℝ) ^ (-(5 / 2 : ℝ))) ≤
          ∑ v : Fin (n + 1),
            canonicalTreeMeasure.real (canonicalTree errataWeight (n + 1) ⁻¹' {t.attach v}) *
              g_inc (t.attach v) := fun t ↦ by
      have hd1 : t.depth v₁ = 1 := by
        have hle := t.depth_le_val v₁
        have hv1_ne : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrArg Fin.val h
        have hne : t.depth v₁ ≠ 0 :=
          fun h0 ↦ hv1_ne ((t.depth_eq_zero_iff v₁).mp h0)
        change t.depth v₁ ≤ 1 at hle
        omega
      let μ_t : ℂ := t.profileLaplace errataWeight z₀ / errataDetNormProd (n + 1) z₀ -
        t.profileLaplace errataWeight z₀ / errataDetNormProd n z₀
      have hjump : ∀ (v : Fin (n + 1)) (d : ℕ), t.depth v = d →
          (t.attach v).profileLaplace errataWeight z₀ / errataDetNormProd (n + 1) z₀ -
            (t.attach v).init.profileLaplace errataWeight z₀ / errataDetNormProd n z₀ =
          μ_t + Complex.exp (z₀ * ((d + 1 : ℕ) : ℂ) -
            (logWeightSum errataWeight (d + 1) : ℂ)) / errataDetNormProd (n + 1) z₀ := by
        intro v d hd
        rw [RecursiveTree.init_attach, RecursiveTree.profileLaplace_attach, hd, add_div]
        dsimp only [μ_t]; ring
      have hexp0 : Complex.exp (z₀ * ((0 + 1 : ℕ) : ℂ) -
          (logWeightSum errataWeight (0 + 1) : ℂ)) = (5 : ℂ) := by
        rw [logWeightSum_errataWeight_of_pos (by omega)]
        dsimp only [z₀]
        have hre : (-Real.log 2 : ℝ) * 1 - Real.log (1 / 10 : ℝ) = Real.log 5 := by
          have h1 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
            rw [one_div, Real.log_inv]
          have h2 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
            rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          linarith
        have hcast : ((-Real.log 2 : ℝ) : ℂ) * ((0 + 1 : ℕ) : ℂ) -
            (Real.log (1 / 10 : ℝ) : ℂ) = (Real.log 5 : ℂ) := by
          simpa using congrArg Complex.ofReal hre
        rw [hcast, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
        norm_num
      have hexp1 : Complex.exp (z₀ * ((1 + 1 : ℕ) : ℂ) -
          (logWeightSum errataWeight (1 + 1) : ℂ)) = (5 / 2 : ℂ) := by
        rw [logWeightSum_errataWeight_of_pos (by omega)]
        dsimp only [z₀]
        have hre : (-Real.log 2 : ℝ) * 2 - Real.log (1 / 10 : ℝ) = Real.log (5 / 2) := by
          have h1 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
            rw [one_div, Real.log_inv]
          have h2 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
            rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          have h3 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
            Real.log_div (by norm_num) (by norm_num)
          linarith
        have hcast : ((-Real.log 2 : ℝ) : ℂ) * ((1 + 1 : ℕ) : ℂ) -
            (Real.log (1 / 10 : ℝ) : ℂ) = (Real.log (5 / 2 : ℝ) : ℂ) := by
          simpa using congrArg Complex.ofReal hre
        rw [hcast, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
        push_cast; rfl
      let a₀ : ℂ := μ_t + (5 : ℂ) / errataDetNormProd (n + 1) z₀
      let a₁ : ℂ := μ_t + (5 / 2 : ℂ) / errataDetNormProd (n + 1) z₀
      have hdiff_norm : (5 / 4 : ℝ) / ((n : ℝ) + 1) ≤ max ‖a₀‖ ‖a₁‖ := by
        have hsub : a₀ - a₁ = (5 / 2 : ℂ) / errataDetNormProd (n + 1) z₀ := by
          dsimp only [a₀, a₁]; ring
        have htri : ‖a₀ - a₁‖ ≤ ‖a₀‖ + ‖a₁‖ := norm_sub_le a₀ a₁
        rw [hsub, norm_div, show ‖(5 / 2 : ℂ)‖ = (5 / 2 : ℝ) by norm_num] at htri
        have hlb : (5 / 2 : ℝ) / ((n : ℝ) + 1) ≤ (5 / 2 : ℝ) / ‖errataDetNormProd (n + 1) z₀‖ :=
          div_le_div_of_nonneg_left (by norm_num) hC1_pos hC1_ub
        have h2_mul : (5 / 2 : ℝ) / ((n : ℝ) + 1) = 2 * ((5 / 4 : ℝ) / ((n : ℝ) + 1)) := by ring
        have hm1 : ‖a₀‖ ≤ max ‖a₀‖ ‖a₁‖ := le_max_left _ _
        have hm2 : ‖a₁‖ ≤ max ‖a₀‖ ‖a₁‖ := le_max_right _ _
        linarith
      have h58 : (5 / 8 : ℝ) / (n : ℝ) ≤ (5 / 4 : ℝ) / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        linarith
      obtain ⟨v_star, hv_depth_wt, hv_norm⟩ :
          ∃ v_star : Fin (n + 1), (1 / 10 : ℝ) ≤ errataWeight (t.depth v_star) ∧
            (5 / 8 : ℝ) / (n : ℝ) ≤
              ‖(t.attach v_star).profileLaplace errataWeight z₀ / errataDetNormProd (n + 1) z₀ -
                (t.attach v_star).init.profileLaplace errataWeight z₀ /
                  errataDetNormProd n z₀‖ := by
        rcases le_total ‖a₀‖ ‖a₁‖ with hle | hle
        · refine ⟨v₁, ((isBoundedWeight_iff.mp hf_bdd).2 _).1, (h58.trans hdiff_norm).trans ?_⟩
          rw [max_eq_right hle, hjump v₁ 1 hd1, hexp1]
        · refine ⟨0, ((isBoundedWeight_iff.mp hf_bdd).2 _).1, (h58.trans hdiff_norm).trans ?_⟩
          rw [max_eq_left hle, hjump 0 0 t.depth_zero, hexp0]
      have hg_lb : ((5 / 8 : ℝ) ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          g_inc (t.attach v_star) := by
        dsimp only [g_inc]
        let a58 : ℝ := 5 / 8
        let p32 : ℝ := 3 / 2
        have ha58_nn : 0 ≤ a58 := by dsimp only [a58]; positivity
        calc a58 ^ p32 * (n : ℝ) ^ (-p32)
            = (a58 / (n : ℝ)) ^ p32 := by
              rw [div_eq_mul_inv, Real.mul_rpow ha58_nn (inv_nonneg.mpr hn_pos.le),
                Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le]
          _ ≤ _ := Real.rpow_le_rpow (by dsimp only [a58]; positivity) hv_norm
              (by dsimp only [p32]; norm_num)
      have hprob_lb : canonicalTreeMeasure.real (canonicalTree errataWeight n ⁻¹' {t}) *
          ((1 / 11 : ℝ) * (n : ℝ) ^ (-1 : ℝ)) ≤
          canonicalTreeMeasure.real
            (canonicalTree errataWeight (n + 1) ⁻¹' {t.attach v_star}) := by
        rw [hT.measureReal_preimage_attach t v_star, totalWeight_errataWeight t]
        refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        rw [Real.rpow_neg_one]
        have h1 : (1 / 10 : ℝ) / (11 / 10 * (n : ℝ)) ≤
            errataWeight (t.depth v_star) / ((n : ℝ) + 1 / 10) :=
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)).trans
            (div_le_div_of_nonneg_right hv_depth_wt (by positivity))
        refine h1.trans_eq' ?_
        field_simp [hn_pos.ne']
      have hsingle := Finset.single_le_sum
        (f := fun v : Fin (n + 1) ↦
          canonicalTreeMeasure.real (canonicalTree errataWeight (n + 1) ⁻¹' {t.attach v}) *
            g_inc (t.attach v))
        (fun v _ ↦ mul_nonneg measureReal_nonneg (by dsimp only [g_inc]; positivity))
        (Finset.mem_univ v_star)
      refine (le_trans ?_ (mul_le_mul hprob_lb hg_lb (by positivity) measureReal_nonneg)).trans
        hsingle
      dsimp only [c₀]
      have hrp : (n : ℝ) ^ (-(5 / 2 : ℝ)) = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hrp]; ring_nf; exact le_rfl
    have hsum_all : c₀ * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤
        ∑ t' : RecursiveTree (n + 1),
          canonicalTreeMeasure.real (canonicalTree errataWeight (n + 1) ⁻¹' {t'}) * g_inc t' := by
      rw [← RecursiveTree.attachEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [RecursiveTree.attachEquiv_apply]
      have hsum_prob : ∑ t : RecursiveTree n,
          canonicalTreeMeasure.real (canonicalTree errataWeight n ⁻¹' {t}) = 1 := by
        have h := setIntegral_comp_fintype_errata (P := canonicalTreeMeasure) (s := Set.univ)
          (hT.measurable_tree n) (fun _ : RecursiveTree n ↦ (1 : ℝ))
        simp at h
        exact h.symm
      calc c₀ * (n : ℝ) ^ (-(5 / 2 : ℝ))
          = ∑ t : RecursiveTree n,
              canonicalTreeMeasure.real (canonicalTree errataWeight n ⁻¹' {t}) *
                (c₀ * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by
            rw [← Finset.sum_mul, hsum_prob, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun t _ ↦ htree_lb t
    have hre_z₀ : z₀.re = -Real.log 2 := Complex.ofReal_re _
    have hexp_z₀ : (Complex.exp z₀).re = 1 / 2 := by
      dsimp only [z₀]
      rw [← Complex.ofReal_exp, Complex.ofReal_re, Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    have hcoef_ub :
        (Real.exp ((3 / 2 : ℝ) * z₀.re + ((3 / 2 : ℝ) - 1) * (1 / 10 : ℝ)) -
          (3 / 2 : ℝ) * (Complex.exp z₀).re) / (1 / 10 : ℝ) ≤ -3 := by
      rw [hre_z₀, hexp_z₀, show (3 / 2 : ℝ) * (-Real.log 2) + ((3 / 2 : ℝ) - 1) * (1 / 10 : ℝ) =
        -(3 / 2 : ℝ) * Real.log 2 + 1 / 20 by ring, Real.exp_add]
      have hm := mul_le_mul exp_neg_three_halves_log_two_le exp_one_twentieth_le
        (Real.exp_pos _).le (by norm_num)
      linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hrhs_ub : Real.exp (((Real.exp ((3 / 2 : ℝ) * z₀.re + ((3 / 2 : ℝ) - 1) * (1 / 10)) -
        (3 / 2 : ℝ) * (Complex.exp z₀).re) / (1 / 10 : ℝ)) * Real.log (n : ℝ) + B) ≤
        Real.exp B * (n : ℝ) ^ (-3 : ℝ) := by
      calc Real.exp (((Real.exp ((3 / 2 : ℝ) * z₀.re + ((3 / 2 : ℝ) - 1) * (1 / 10)) -
              (3 / 2 : ℝ) * (Complex.exp z₀).re) / (1 / 10 : ℝ)) * Real.log (n : ℝ) + B)
          ≤ Real.exp (B + (-3 : ℝ) * Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hcoef_ub hlog_nn])
        _ = Real.exp B * (n : ℝ) ^ (-3 : ℝ) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-3)]
    have hcomb : c₀ * (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ Real.exp B * (n : ℝ) ^ (-3 : ℝ) :=
      hsum_all.trans (hint_eq.symm.trans_le (hinst.trans hrhs_ub))
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hn_pos.le 3)
    have hlhs : c₀ * (n : ℝ) ^ (-(5 / 2 : ℝ)) * (n : ℝ) ^ (3 : ℝ) = c₀ * Real.sqrt (n : ℝ) := by
      rw [mul_assoc c₀, ← Real.rpow_add hn_pos, show -(5 / 2 : ℝ) + 3 = 1 / 2 by ring,
        ← Real.sqrt_eq_rpow]
    have hrhs : Real.exp B * (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ (3 : ℝ) = Real.exp B := by
      rw [mul_assoc (Real.exp B), ← Real.rpow_add hn_pos, show (-3 : ℝ) + 3 = 0 by ring,
        Real.rpow_zero, mul_one]
    rw [hlhs, hrhs] at hmul
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.exp B / c₀ :=
      (le_div_iff₀' hc₀_pos).mpr hmul
    have hn_le_sq : (n : ℝ) ≤ (Real.exp B / c₀) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (n : ℝ)) hsqrt_le 2
      rwa [Real.sq_sqrt hn_pos.le] at hsq
    have hM_le : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_M
    linarith
  refine ⟨hStrong,
    fun hOneStep ↦ hStrong fun f c {Ω} _ P _ T hT hf h_erg K hK hK_sub p hp ε hε ↦ ?_⟩
  obtain ⟨B, N, hB⟩ := hOneStep f c P T hT hf h_erg K hK hK_sub p hp ε hε
  refine ⟨B, N, fun n hn z hz ↦ (hB n hn z hz).trans ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (one_le_baseStep c).trans ((le_max_right N (baseStep c)).trans hn)
  exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one (by positivity)).mpr hn1)

/-! ### Errata Item 2: Counterexample to literal Lemma 3.11 without $+ O(1)$ -/

/-- **Disproof of the literal second claim of Lemma 3.11 without $+ O(1)$**
(`depth_weighted_trees.tex`, lines 757–759, `arXiv:2607.05366v1`): under all standing hypotheses
(`IsBoundedWeight f c`, `HasErgodicLogWeight f 0`, `IsDepthWeightedTreeProcess f P T`), for
`unitWeight` ($f \equiv 1$, $c = 1$) we have $\max_{0 \le k \le d(\mathcal{T}_n)} |S_k| = 0$
identically while $|\mathrm{h}_n - \log n| \ge 13 / 12 > 0$ for all $n \ge n_0$. -/
theorem not_lemma_3_11_literal_without_const :
    ¬ (∀ (f : ℕ → ℝ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (T : (k : ℕ) → Ω → RecursiveTree k),
        IsDepthWeightedTreeProcess f P T →
        IsBoundedWeight f c →
        HasErgodicLogWeight f 0 →
        ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
          |invWeightSum f c T n ω - Real.log (n : ℝ)| ≤
            C * ((Finset.range ((T n ω).treeDepth + 1)).sup' ⟨0, by simp⟩
              fun k ↦ |logWeightSum f k|)) := by
  intro hAll
  obtain ⟨hf_bdd, hf_erg, hT⟩ := unitWeight_satisfies_hypotheses
  have hae := hAll unitWeight 1 canonicalTreeMeasure (canonicalTree unitWeight) hT hf_bdd hf_erg
  have hempty : ∀ ω : CanonicalTreeSample,
      ¬ (∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
          |invWeightSum unitWeight 1 (canonicalTree unitWeight) n ω - Real.log (n : ℝ)| ≤
            C * ((Finset.range (((canonicalTree unitWeight n ω).treeDepth) + 1)).sup'
              ⟨0, by simp⟩ fun k ↦ |logWeightSum unitWeight k|)) := by
    rintro ω ⟨C, _, N, hN⟩
    let n : ℕ := max N (baseStep 1)
    have hn_bs : baseStep 1 ≤ n := le_max_right N (baseStep 1)
    have hn8 : 8 ≤ n := hf_bdd.eight_le_baseStep.trans hn_bs
    have hinst := hN n (le_max_left N (baseStep 1))
    have hsup0 : ((Finset.range (((canonicalTree unitWeight n ω).treeDepth) + 1)).sup'
        ⟨0, by simp⟩ fun k ↦ |logWeightSum unitWeight k|) = 0 := by
      have h0_mem : 0 ∈ Finset.range (((canonicalTree unitWeight n ω).treeDepth) + 1) := by simp
      have hlb := Finset.le_sup' (fun k : ℕ ↦ |logWeightSum unitWeight k|) h0_mem
      rw [logWeightSum_unitWeight, abs_zero] at hlb
      exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by simp) hlb
    rw [hsup0, mul_zero] at hinst
    have hH_all : ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (n : ℝ) := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans <|
        (Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega : 1 ≤ n)).trans_le <|
          by simp
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']; ring
      push_cast; linarith
    have hsplit := Finset.sum_Ico_consecutive (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
      (by omega : 1 ≤ 4) (by omega : 4 ≤ n)
    have hpref : ∑ k ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / ((k : ℝ) + 1) = 13 / 12 := by
      norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
    have hinv_ub : invWeightSum unitWeight 1 (canonicalTree unitWeight) n ω ≤
        ∑ k ∈ Finset.Ico 4 n, (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [invWeightSum_def]
      calc ∑ k ∈ Finset.Ico (baseStep 1) n,
              1 / (canonicalTree unitWeight k ω).totalWeight unitWeight
          = ∑ k ∈ Finset.Ico (baseStep 1) n, (1 : ℝ) / ((k : ℝ) + 1) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [totalWeight_unitWeight]
        _ ≤ ∑ k ∈ Finset.Ico 4 n, (1 : ℝ) / ((k : ℝ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico (by linarith [hf_bdd.eight_le_baseStep] : 4 ≤ baseStep 1)
                le_rfl)
              fun _ _ _ ↦ by positivity
    have hgap : 13 / 12 ≤
        Real.log (n : ℝ) - invWeightSum unitWeight 1 (canonicalTree unitWeight) n ω := by
      linarith
    have habs : 13 / 12 ≤
        |invWeightSum unitWeight 1 (canonicalTree unitWeight) n ω - Real.log (n : ℝ)| :=
      (by linarith : 13 / 12 ≤ -(invWeightSum unitWeight 1 (canonicalTree unitWeight) n ω -
        Real.log (n : ℝ))).trans (neg_le_abs _)
    linarith
  have hfalse : ∀ᵐ _ω ∂canonicalTreeMeasure, False := by
    filter_upwards [hae] with ω hω
    exact hempty ω hω
  have h0 : canonicalTreeMeasure {ω : CanonicalTreeSample | ¬ False} = 0 := ae_iff.mp hfalse
  rw [show ({ω : CanonicalTreeSample | ¬ False} : Set CanonicalTreeSample) = Set.univ by
    ext; simp, measure_univ] at h0
  exact one_ne_zero h0

/-! ### Errata Item 3: Non-vacuity and boundary counterexample to Theorem 3.13 at $\beta_+ = 1$ -/

/-- **Full-measure non-vacuity of the conditioning event in Theorem 3.13** at $\beta_+ = 1$ for
`unitWeight`: for every $\beta_1 < 1$, the event
$\{\omega : \forall x \in (\beta_1, 1), M_\infty(\omega, x) \neq 0\}$ has probability `1`. -/
theorem canonical_unit_nonvanishing_prob_eq_one (β₁ : ℝ) :
    canonicalTreeMeasure {ω | ∀ x ∈ Set.Ioo β₁ 1,
      profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ) ≠ 0} = 1 := by
  let E : Set CanonicalTreeSample := {ω | ∀ x ∈ Set.Ioo β₁ 1,
    profileMartingaleLimit unitWeight 1 (canonicalTree unitWeight) ω (x : ℂ) ≠ 0}
  have h0 : canonicalTreeMeasure Eᶜ = 0 :=
    ae_iff.mp (ae_forall_lt_one_canonical_unit_ne_zero.mono fun _ hω x hx ↦ hω x hx.2)
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = canonicalTreeMeasure Set.univ := measure_univ.symm
    _ ≤ canonicalTreeMeasure E + canonicalTreeMeasure Eᶜ :=
        (measure_mono (Set.univ_subset_iff.mpr (Set.union_compl_self E))).trans
          (measure_union_le E Eᶜ)
    _ = canonicalTreeMeasure E := by rw [h0, add_zero]

/-- **Disproof of Assumption (A2) in Theorem 3.13 at the boundary $\beta_+ = 1$**
(`depth_weighted_trees.tex`, lines 870–878, `arXiv:2607.05366v1`): even though the conditioning
event $\{\forall x \in (\beta_-, 1), M_\infty(x) \neq 0\}$ has probability `1` for `unitWeight`
($f \equiv 1$, $c = 1$), for every $\beta_- < 1$ and every $\eta > 0$ there is a point
$z \in \mathrm{complexStrip}(\beta_-, 1, \eta)$ at which $W_n(z)$ diverges along record-depth
steps almost surely. -/
theorem not_theorem_3_13_A2_at_beta_plus_one :
    ¬ (∀ (f : ℕ → ℝ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (T : (k : ℕ) → Ω → RecursiveTree k),
        IsDepthWeightedTreeProcess f P T →
        IsBoundedWeight f c →
        HasErgodicLogWeight f 0 →
        ∀ (β₁ β₂ : ℝ), β₁ < β₂ → β₂ ≤ 1 →
        ∃ η > (0 : ℝ), ∀ᵐ ω ∂P,
          (∀ x ∈ Set.Ioo β₁ β₂, profileMartingaleLimit f c T ω (x : ℂ) ≠ 0) →
            DifferentiableOn ℂ (profileScaledLimit f c T ω) (complexStrip β₁ β₂ η) ∧
            (∀ x ∈ Set.Ioo β₁ β₂, profileScaledLimit f c T ω (x : ℂ) ≠ 0) ∧
            (∀ K ⊆ complexStrip β₁ β₂ η, IsCompact K →
              TendstoUniformlyOn (fun n z ↦ profileScaledSeq f c T n ω z)
                (profileScaledLimit f c T ω) atTop K)) := by
  intro hAll
  obtain ⟨hf_bdd, hf_erg, hT⟩ := unitWeight_satisfies_hypotheses
  obtain ⟨η, hη_pos, hae_A2⟩ := hAll unitWeight 1 canonicalTreeMeasure
    (canonicalTree unitWeight) hT hf_bdd hf_erg 0 1 zero_lt_one le_rfl
  let u : ℝ := min (η / 2) (Real.pi / 4)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hu_pos : 0 < u := lt_min (half_pos hη_pos) (by positivity)
  have hu_le : u ≤ Real.pi / 4 := min_le_right _ _
  have hu_lt_eta : u < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hcos_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_lt1 : Real.cos u < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr hpi_pos.le) ⟨hu_pos.le, by linarith⟩ hu_pos
  let x : ℝ := max (1 / 2) (1 - (1 - Real.cos u) / 4)
  have hx_gt0 : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hx_lt1 : x < 1 := max_lt (by norm_num) (by linarith)
  have hx_ge : 1 - (1 - Real.cos u) / 4 ≤ x := le_max_right _ _
  let z : ℂ := (x : ℂ) + Complex.I * (u : ℂ)
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = u := by simp [z]
  have hz_mem : z ∈ complexStrip 0 1 η :=
    mem_complexStrip.mpr ⟨by rw [hz_re]; exact hx_gt0, by rw [hz_re]; exact hx_lt1,
      by rw [hz_im, abs_of_pos hu_pos]; exact hu_lt_eta⟩
  have hexp_gap : 0 < x * Real.exp 1 - Real.exp x * Real.cos u := by
    have hexp_le : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx_lt1.le
    have hmul_cos : Real.exp x * Real.cos u ≤ Real.exp 1 * Real.cos u :=
      mul_le_mul_of_nonneg_right hexp_le hcos_pos.le
    have hmul_x : (1 - (1 - Real.cos u) / 4) * Real.exp 1 ≤ x * Real.exp 1 :=
      mul_le_mul_of_nonneg_right hx_ge (Real.exp_pos 1).le
    have hpos_prod : 0 < (3 / 4 : ℝ) * (1 - Real.cos u) * Real.exp 1 := by
      have : 0 < 1 - Real.cos u := sub_pos.mpr hcos_lt1
      positivity
    linarith
  have hfalse : ∀ᵐ _ω ∂canonicalTreeMeasure, False := by
    filter_upwards [hae_A2, ae_forall_lt_one_canonical_unit_ne_zero,
      hT.ae_tendsto_treeDepth_div_log hf_bdd hf_erg,
      hT.ae_tendsto_invWeightSum_div_log hf_bdd hf_erg] with
      ω hA2 hno_zero hd_lim hh_lim
    obtain ⟨_, _, hunif⟩ := hA2 fun y hy ↦ hno_zero y hy.2
    have ht_W : Tendsto
        (fun n ↦ profileScaledSeq unitWeight 1 (canonicalTree unitWeight) n ω z) atTop
        (nhds (profileScaledLimit unitWeight 1 (canonicalTree unitWeight) ω z)) :=
      (hunif {z} (fun w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hz_mem)
        isCompact_singleton).tendsto_at (Set.mem_singleton z)
    let q_seq : ℕ → ℂ := fun n ↦ Complex.exp (-Complex.exp z / ((n : ℂ) + 1))
    have ht_q : Tendsto q_seq atTop (nhds 1) := by
      have ht_arg : Tendsto (fun n : ℕ ↦ -Complex.exp z / ((n : ℂ) + 1)) atTop (nhds 0) := by
        have ht_inv : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (nhds 0) := by
          simpa [Function.comp_def] using
            (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [div_eq_mul_inv] using ht_inv.const_mul (-Complex.exp z)
      simpa [q_seq, Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp ht_arg
    have ht_jump : Tendsto (fun n ↦
        profileScaledSeq unitWeight 1 (canonicalTree unitWeight) (n + 1) ω z -
          q_seq n * profileScaledSeq unitWeight 1 (canonicalTree unitWeight) n ω z)
        atTop (nhds 0) := by
      simpa using (ht_W.comp (tendsto_add_atTop_nat 1)).sub (ht_q.mul ht_W)
    have ht_norm_jump : Tendsto (fun n ↦
        ‖profileScaledSeq unitWeight 1 (canonicalTree unitWeight) (n + 1) ω z -
          q_seq n * profileScaledSeq unitWeight 1 (canonicalTree unitWeight) n ω z‖)
        atTop (nhds 0) := by
      simpa [Function.comp_def] using (continuous_norm.tendsto (0 : ℂ)).comp ht_jump
    obtain ⟨N_conv, hN_conv⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp ht_norm_jump).2 1 zero_lt_one)
    have ht_diff_asymp : Tendsto (fun m : ℕ ↦
        x * (((canonicalTree unitWeight m ω).treeDepth : ℝ) / Real.log (m : ℝ)) -
          (Real.exp x * Real.cos u) *
            (invWeightSum unitWeight 1 (canonicalTree unitWeight) m ω / Real.log (m : ℝ)))
        atTop (nhds (x * Real.exp 1 - Real.exp x * Real.cos u)) := by
      simpa only [mul_one] using
        (hd_lim.const_mul x).sub (hh_lim.const_mul (Real.exp x * Real.cos u))
    obtain ⟨N_asymp, hN_asymp⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp ht_diff_asymp).1 0 hexp_gap)
    -- Infinitely many record-depth steps occur because `treeDepth / log n → e > 0`
    let M₀ : ℕ := max (max N_conv N_asymp) (max (baseStep 1) 2)
    have hex_rec : ∃ n ≥ M₀,
        (canonicalTree unitWeight n ω).treeDepth <
          (canonicalTree unitWeight (n + 1) ω).treeDepth := by
      by_contra hno_rec
      push Not at hno_rec
      have hconst : ∀ k ≥ M₀,
          (canonicalTree unitWeight k ω).treeDepth =
            (canonicalTree unitWeight M₀ ω).treeDepth := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => rfl
        | succ d ih =>
          have hge : (canonicalTree unitWeight (M₀ + d) ω).treeDepth ≤
              (canonicalTree unitWeight (M₀ + d + 1) ω).treeDepth := by
            conv_rhs =>
              rw [← (canonicalTree unitWeight (M₀ + d + 1) ω).attach_init_attachedParent,
                canonicalTree_init_succ, RecursiveTree.treeDepth_attach]
            exact le_max_left _ _
          exact (le_antisymm (hno_rec (M₀ + d) (Nat.le_add_right M₀ d)) hge).trans
            (ih (Nat.le_add_right M₀ d))
      have ht0 : Tendsto
          (fun k : ℕ ↦ ((canonicalTree unitWeight M₀ ω).treeDepth : ℝ) / Real.log (k : ℝ))
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have ht0' : Tendsto
          (fun k : ℕ ↦ ((canonicalTree unitWeight k ω).treeDepth : ℝ) / Real.log (k : ℝ))
          atTop (nhds 0) :=
        ht0.congr' (eventually_ge_atTop M₀ |>.mono fun k hk ↦ by dsimp only; rw [hconst k hk])
      have he0 : Real.exp 1 = 0 := tendsto_nhds_unique hd_lim ht0'
      exact (Real.exp_pos 1).ne' he0
    obtain ⟨n, hn_M₀, hrec⟩ := hex_rec
    have hn_conv : N_conv ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_M₀
    have hn_asymp : N_asymp ≤ n + 1 :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans hn_M₀).trans (Nat.le_succ n)
    have hn_bs : baseStep 1 ≤ n :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn_M₀
    have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_M₀
    -- At record step `n`, `D = (T (n + 1) ω).depth (Fin.last (n + 1)) = (T (n + 1) ω).treeDepth`
    let D : ℕ := (canonicalTree unitWeight (n + 1) ω).depth (Fin.last (n + 1))
    have htree_attach : canonicalTree unitWeight (n + 1) ω =
        (canonicalTree unitWeight n ω).attach
          (canonicalTree unitWeight (n + 1) ω).attachedParent := by
      conv_lhs => rw [← (canonicalTree unitWeight (n + 1) ω).attach_init_attachedParent,
        canonicalTree_init_succ]
    have hD_eq : D = (canonicalTree unitWeight (n + 1) ω).treeDepth := by
      have hmax : (canonicalTree unitWeight (n + 1) ω).treeDepth =
          max (canonicalTree unitWeight n ω).treeDepth D := by
        dsimp only [D]
        conv_lhs => rw [htree_attach]
        conv_rhs => rw [htree_attach]
        rw [RecursiveTree.treeDepth_attach, RecursiveTree.depth_attach_last]
      omega
    -- Exact record-step jump identity for `profileScaledSeq`
    have hjump_eq : profileScaledSeq unitWeight 1 (canonicalTree unitWeight) (n + 1) ω z -
        q_seq n * profileScaledSeq unitWeight 1 (canonicalTree unitWeight) n ω z =
        Complex.exp (-Complex.exp z *
          (invWeightSum unitWeight 1 (canonicalTree unitWeight) (n + 1) ω : ℂ) +
          z * (D : ℂ)) := by
      rw [profileScaledSeq_def, profileScaledSeq_def]
      have hL_succ : (canonicalTree unitWeight (n + 1) ω).profileLaplace unitWeight z =
          (canonicalTree unitWeight n ω).profileLaplace unitWeight z +
            Complex.exp (z * (D : ℂ)) := by
        dsimp only [D]
        conv_lhs => rw [htree_attach]
        conv_rhs => rw [htree_attach]
        rw [RecursiveTree.profileLaplace_attach, RecursiveTree.depth_attach_last,
          logWeightSum_unitWeight, Complex.ofReal_zero, sub_zero]
      have hh_succ : (invWeightSum unitWeight 1 (canonicalTree unitWeight) (n + 1) ω : ℂ) =
          (invWeightSum unitWeight 1 (canonicalTree unitWeight) n ω : ℂ) +
            1 / ((n : ℂ) + 1) := by
        rw [invWeightSum_succ unitWeight 1 _ hn_bs ω, totalWeight_unitWeight]
        push_cast; rfl
      have hprod_exp : q_seq n *
          Complex.exp (-Complex.exp z *
            (invWeightSum unitWeight 1 (canonicalTree unitWeight) n ω : ℂ)) =
          Complex.exp (-Complex.exp z *
            (invWeightSum unitWeight 1 (canonicalTree unitWeight) (n + 1) ω : ℂ)) := by
        dsimp only [q_seq]
        rw [← Complex.exp_add, hh_succ]
        congr 1; ring
      rw [hL_succ, mul_add, ← mul_assoc, hprod_exp, ← Complex.exp_add]
      ring
    have hnorm_jump : ‖profileScaledSeq unitWeight 1 (canonicalTree unitWeight) (n + 1) ω z -
        q_seq n * profileScaledSeq unitWeight 1 (canonicalTree unitWeight) n ω z‖ =
        Real.exp (x * (D : ℝ) -
          (Real.exp x * Real.cos u) *
            invWeightSum unitWeight 1 (canonicalTree unitWeight) (n + 1) ω) := by
      rw [hjump_eq, Complex.norm_exp]
      refine congrArg Real.exp ?_
      have hexp_re : (Complex.exp z).re = Real.exp x * Real.cos u := by
        dsimp only [z]
        rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm Complex.I (u : ℂ),
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, hexp_re, hz_re]
      ring
    have hlog_pos : 0 < Real.log (((n + 1 : ℕ) : ℝ)) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hasymp_pos := hN_asymp (n + 1) hn_asymp
    have hnum_pos : 0 < x * (D : ℝ) -
        (Real.exp x * Real.cos u) *
          invWeightSum unitWeight 1 (canonicalTree unitWeight) (n + 1) ω := by
      rw [hD_eq]
      have hdiv_pos : 0 <
          (x * ((canonicalTree unitWeight (n + 1) ω).treeDepth : ℝ) -
            (Real.exp x * Real.cos u) *
              invWeightSum unitWeight 1 (canonicalTree unitWeight) (n + 1) ω) /
            Real.log (((n + 1 : ℕ) : ℝ)) := by
        refine lt_of_lt_of_eq hasymp_pos ?_
        field_simp [hlog_pos.ne']
      exact (div_pos_iff_of_pos_right hlog_pos).mp hdiv_pos
    have hge1 : 1 ≤ ‖profileScaledSeq unitWeight 1 (canonicalTree unitWeight) (n + 1) ω z -
        q_seq n * profileScaledSeq unitWeight 1 (canonicalTree unitWeight) n ω z‖ := by
      rw [hnorm_jump]
      exact Real.one_le_exp hnum_pos.le
    have hlt1 := hN_conv n hn_conv
    linarith
  have h0 : canonicalTreeMeasure {ω : CanonicalTreeSample | ¬ False} = 0 := ae_iff.mp hfalse
  rw [show ({ω : CanonicalTreeSample | ¬ False} : Set CanonicalTreeSample) = Set.univ by
    ext; simp, measure_univ] at h0
  exact one_ne_zero h0

/-- **Disproof of the literal four-part statement of Theorem 3.13 at $\beta_+ = 1$**
(`depth_weighted_trees.tex`, lines 870–889, `arXiv:2607.05366v1`): matches the signature of
`IsDepthWeightedTreeProcess.theorem_edgeworth_hypotheses` (`EdgeworthProfile.lean`) verbatim except
with $\beta_2 \le 1$ in place of the repaired hypothesis $\beta_2 < 1$. -/
theorem not_theorem_3_13_literal_at_beta_plus_one :
    ¬ (∀ (f : ℕ → ℝ) (c : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (T : (k : ℕ) → Ω → RecursiveTree k),
        IsDepthWeightedTreeProcess f P T →
        IsBoundedWeight f c →
        HasErgodicLogWeight f 0 →
        ∀ (β₁ β₂ : ℝ), β₁ < β₂ → β₂ ≤ 1 →
        ∃ η > (0 : ℝ),
          (∀ (ω : Ω), ∀ β ∈ Set.Ioo β₁ β₂, ∀ n : ℕ,
            Summable fun k : ℤ ↦ |weightedLevelProfile (T n ω) f k| * Real.exp (β * (k : ℝ))) ∧
          (∀ᵐ ω ∂P,
            (∀ x ∈ Set.Ioo β₁ β₂, profileMartingaleLimit f c T ω (x : ℂ) ≠ 0) →
              DifferentiableOn ℂ (profileScaledLimit f c T ω) (complexStrip β₁ β₂ η) ∧
              (∀ x ∈ Set.Ioo β₁ β₂, profileScaledLimit f c T ω (x : ℂ) ≠ 0) ∧
              (∀ K ⊆ complexStrip β₁ β₂ η, IsCompact K →
                TendstoUniformlyOn (fun n z ↦ profileScaledSeq f c T n ω z)
                  (profileScaledLimit f c T ω) atTop K)) ∧
          (∀ K ⊆ complexStrip β₁ β₂ η, IsCompact K →
            ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P,
              (∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ z ∈ K,
                ‖profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z‖ ≤
                  C * (n : ℝ) ^ (-ε)) ∧
              (∀ r : ℝ, 0 ≤ r → ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ K,
                (invWeightSum f c T n ω) ^ r *
                  ‖profileScaledSeq f c T n ω z - profileScaledLimit f c T ω z‖ ≤ δ)) ∧
          (∀ K ⊆ Set.Ioo β₁ β₂, IsCompact K → ∀ a ∈ Set.Ioo (0 : ℝ) Real.pi,
            ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P,
              (∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ β ∈ K,
                Real.exp (-Real.exp β * invWeightSum f c T n ω) *
                  (∫ u in a..Real.pi,
                    ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤
                  C * (n : ℝ) ^ (-ε)) ∧
              (∀ r : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ β ∈ K,
                (invWeightSum f c T n ω) ^ (r : ℝ) *
                  (Real.exp (-Real.exp β * invWeightSum f c T n ω) *
                    ∫ u in a..Real.pi,
                      ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤ δ))) :=
  fun hFull ↦ not_theorem_3_13_A2_at_beta_plus_one
    fun f c {Ω} _ P _ T hT hf h_erg β₁ β₂ hβ₁₂ hβ₂ ↦ by
      obtain ⟨η, hη, _, hA2, _, _⟩ := hFull f c P T hT hf h_erg β₁ β₂ hβ₁₂ hβ₂
      exact ⟨η, hη, hA2⟩

end Papers.arxiv_2607_05366
