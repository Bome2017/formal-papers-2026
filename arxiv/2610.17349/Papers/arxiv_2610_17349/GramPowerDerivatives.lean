module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17349.GramDerivatives

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Higher Derivatives of Powers of the Gram Function

This module establishes the Faà di Bruno asymptotics for the $n$-th and $(n+1)$-st derivatives
of $t_u^n$ for all $n \ge 1$, together with eventual strict negativity of
$\frac{d^{n+1}}{du^{n+1}}(t_u^n)$ as $u \to +\infty$, used in the uniform distribution proof
(`thm:gramunifdist`).

## Main declarations

- `Papers.arxiv_2610_17349.isLittleO_iteratedDeriv_gram_pow_n`:
  $\frac{d^n (t_u^n)}{du^n} = \frac{n! (2\pi)^n}{\log^n u}(1 + o(1))$ for $n \ge 1$.
- `Papers.arxiv_2610_17349.isLittleO_iteratedDeriv_gram_pow_succ`:
  $\frac{d^{n+1} (t_u^n)}{du^{n+1}} = -\frac{n \cdot n! (2\pi)^n}{u \log^{n+1} u}(1 + o(1))$
  for $n \ge 1$.
- `Papers.arxiv_2610_17349.eventually_iteratedDeriv_gram_pow_succ_neg`:
  $\frac{d^{n+1} (t_u^n)}{du^{n+1}} < 0$ eventually as $u \to +\infty$ for $n \ge 1$.

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 3 (`Proof of Theorem \ref{thm:gramunifdist}`, lines 393–426): Faà di Bruno expansions
  (`eq:tnfaadibruno`) for $(t_u^n)^{(n)}$ and $(t_u^n)^{(n+1)}$ and sign of $(t_u^n)^{(n+1)}$.
-/

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2610_17349

public section

/-! ### Higher derivatives of $t_u^n$ (`eq:tnfaadibruno`) -/

private lemma eventually_eight_le_log :
    ∀ᶠ u : ℝ in atTop, 0 < u ∧ 8 ≤ Real.log u := by
  filter_upwards [eventually_ge_atTop (Real.exp 8)] with u hu
  refine ⟨lt_of_lt_of_le (Real.exp_pos 8) hu, ?_⟩
  have := Real.log_le_log (Real.exp_pos 8) hu
  rwa [Real.log_exp] at this

private lemma orderedFinpartition_sum_partSize {j : ℕ} (p : OrderedFinpartition j) :
    ∑ i : Fin p.length, p.partSize i = j := by
  have hcard := Fintype.card_congr p.equivSigma
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

private lemma iteratedDeriv_pow_id (m n : ℕ) (t : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ x ^ n) t = (n.descFactorial m : ℝ) * t ^ (n - m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    cases n with
    | zero =>
      have hd : deriv (fun x : ℝ ↦ (x : ℝ) ^ 0) = (0 : ℝ → ℝ) := by
        ext x; simp
      rw [hd, iteratedDeriv_const_zero]
      simp
    | succ k =>
      have hd : deriv (fun x : ℝ ↦ x ^ (k + 1)) = fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * x ^ k := by
        ext x; simp [mul_comm]
      rw [hd, iteratedDeriv_const_mul_field, ih k, Nat.succ_descFactorial_succ]
      push_cast
      have hexp : k - m = k + 1 - (m + 1) := by omega
      rw [hexp]
      ring

private lemma gram_pow_isBigO (k : ℕ) :
    (fun u : ℝ ↦ gram u ^ k) =O[atTop] (fun u : ℝ ↦ (u / Real.log u) ^ k) := by
  have h1 : gram =O[atTop] (fun u : ℝ ↦ u / Real.log u) := by
    have h0 := hasLogLogAsymp_gram.isBigO
    have hlead : (fun u : ℝ ↦ (2 * Real.pi * u / Real.log u) * (1 + 1 * llRatio u)) =O[atTop]
        (fun u : ℝ ↦ u / Real.log u) := by
      rw [isBigO_iff]
      refine ⟨4 * Real.pi, ?_⟩
      filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
      have hll : |llRatio u| ≤ 1 := by
        rw [llRatio_def, abs_div, abs_of_pos (Real.log_pos (by linarith)),
          abs_of_pos (by linarith), div_le_one (by linarith)]
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log u)
        linarith
      obtain ⟨hll1, hll2⟩ := abs_le.mp hll
      have h1ll : 0 ≤ 1 + 1 * llRatio u := by linarith
      have h1ll_le : 1 + 1 * llRatio u ≤ 2 := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos (by positivity) (by linarith)),
        abs_of_pos (div_pos hu_pos (by linarith)),
        abs_of_nonneg h1ll]
      have hmul_div : 2 * Real.pi * u / Real.log u = (2 * Real.pi) * (u / Real.log u) := by ring
      rw [hmul_div]
      calc
        2 * Real.pi * (u / Real.log u) * (1 + 1 * llRatio u)
            ≤ 2 * Real.pi * (u / Real.log u) * 2 := by gcongr
        _ = 4 * Real.pi * (u / Real.log u) := by ring
    have herr : (fun u : ℝ ↦ (2 * Real.pi * u / Real.log u) * llRatio u) =O[atTop]
        (fun u : ℝ ↦ u / Real.log u) := by
      have hmul := (isBigO_refl (fun u : ℝ ↦ 2 * Real.pi * u / Real.log u) atTop).mul_isLittleO
        isLittleO_llRatio_one
      have hscale : (fun u : ℝ ↦ (2 * Real.pi * u / Real.log u) * 1) =O[atTop]
          (fun u : ℝ ↦ u / Real.log u) := by
        rw [isBigO_iff]
        refine ⟨2 * Real.pi, ?_⟩
        filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
          abs_of_pos (div_pos (by positivity) (by linarith)),
          abs_of_pos (div_pos hu_pos (by linarith))]
        linarith [show 2 * Real.pi * u / Real.log u = 2 * Real.pi * (u / Real.log u) by ring]
      exact hmul.isBigO.trans hscale
    have hadd := (h0.trans herr).add hlead
    refine hadd.congr' ?_ EventuallyEq.rfl
    filter_upwards with u; ring
  exact h1.pow k

private lemma gram_pow_partition_term_isBigO {n m : ℕ} (c : OrderedFinpartition m) :
    (fun u : ℝ ↦ iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
        ∏ j, iteratedDeriv (c.partSize j) gram u) =O[atTop]
      (fun u : ℝ ↦
        let S₂ := Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
        (u / Real.log u) ^ (n - c.length) *
          (1 / (u ^ (m - c.length) * Real.log u ^ (c.length + S₂.card)))) := by
  let S₁ := Finset.univ.filter fun j : Fin c.length ↦ c.partSize j = 1
  let S₂ := Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
  obtain ⟨hcard, hsum2⟩ := partition_part_counts c
  change S₁.card + S₂.card = c.length at hcard
  change ∑ j ∈ S₂, (c.partSize j - 1) = m - c.length at hsum2
  have hg_term : (fun u : ℝ ↦ iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u)) =O[atTop]
      (fun u : ℝ ↦ (u / Real.log u) ^ (n - c.length)) := by
    have h1 := ((gram_pow_isBigO (n - c.length)).const_mul_left (n.descFactorial c.length : ℝ))
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards with u
    rw [iteratedDeriv_pow_id]
  have hprod_split : ∀ u : ℝ,
      ∏ j : Fin c.length, iteratedDeriv (c.partSize j) gram u =
        (∏ _j ∈ S₁, deriv gram u) * (∏ j ∈ S₂, iteratedDeriv (c.partSize j) gram u) := by
    intro u
    have hunion : (Finset.univ : Finset (Fin c.length)) = S₁ ∪ S₂ := by
      ext j
      simp only [Finset.mem_univ, true_iff, Finset.mem_union, S₁, S₂, Finset.mem_filter,
        true_and]
      have := c.partSize_pos j
      omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      omega
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hj, iteratedDeriv_one]
  have hS₁_bigO : (fun u : ℝ ↦ ∏ _j ∈ S₁, deriv gram u) =O[atTop]
      (fun u : ℝ ↦ (Real.log u)⁻¹ ^ S₁.card) := by
    have hd1 : deriv gram =O[atTop] (fun u : ℝ ↦ (Real.log u)⁻¹) := by
      refine (isBigO_iteratedDeriv_gram (le_refl 1)).congr' ?_ ?_
      · filter_upwards with u; rw [iteratedDeriv_one]
      · filter_upwards with u; simp
    simpa using hd1.pow S₁.card
  have hS₂_bigO : (fun u : ℝ ↦ ∏ j ∈ S₂, iteratedDeriv (c.partSize j) gram u) =O[atTop]
      (fun u : ℝ ↦ ∏ j ∈ S₂, (1 / (u ^ (c.partSize j - 1) * Real.log u ^ 2))) := by
    have hgen : ∀ s : Finset (Fin c.length), (∀ j ∈ s, 2 ≤ c.partSize j) →
        (fun u : ℝ ↦ ∏ j ∈ s, iteratedDeriv (c.partSize j) gram u) =O[atTop]
          (fun u : ℝ ↦ ∏ j ∈ s, (1 / (u ^ (c.partSize j - 1) * Real.log u ^ 2))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty]
        exact isBigO_refl _ _
      | @insert j s hj ihs =>
        intro hs
        simp only [Finset.prod_insert hj]
        have hj2 : 2 ≤ c.partSize j := hs j (Finset.mem_insert_self j s)
        have h1 := (isBigO_iteratedDeriv_gram (by omega : 1 ≤ c.partSize j)).congr'
          EventuallyEq.rfl (EventuallyEq.of_eq (funext fun u ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ by omega]))
        exact h1.mul (ihs fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
    exact hgen S₂ fun j hj ↦ (Finset.mem_filter.mp hj).2
  have htot := hg_term.mul (hS₁_bigO.mul hS₂_bigO)
  refine htot.congr' ?_ ?_
  · filter_upwards with u
    rw [hprod_split u]
  · filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
    dsimp only
    have hprod_eq : (∏ j ∈ S₂, (1 / (u ^ (c.partSize j - 1) * Real.log u ^ 2))) =
        1 / (u ^ (m - c.length) * Real.log u ^ (2 * S₂.card)) := by
      simp only [one_div, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
        ← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, hsum2]
    rw [hprod_eq]
    have hexp_log : S₁.card + 2 * S₂.card = c.length + S₂.card := by omega
    rw [inv_pow, ← hexp_log, pow_add]
    field_simp [hu_pos.ne', (by linarith : Real.log u ≠ 0)]

/-- Asymptotic of $\frac{d^n(t_u^n)}{du^n}$ for all $n \ge 1$:
$$
  \frac{d^n (t_u^n)}{du^n} = \frac{n! (2\pi)^n}{\log^n u} (1 + o(1)), \quad u \to +\infty.
$$
-/
theorem isLittleO_iteratedDeriv_gram_pow_n {n : ℕ} (hn : 1 ≤ n) :
    (fun u : ℝ ↦ iteratedDeriv n (fun v : ℝ ↦ gram v ^ n) u -
        (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n)
      =o[atTop] (fun u : ℝ ↦ (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n) := by
  have hatom : (fun u : ℝ ↦
      iteratedDeriv (OrderedFinpartition.atomic n).length (fun t : ℝ ↦ t ^ n) (gram u) *
        ∏ j, iteratedDeriv ((OrderedFinpartition.atomic n).partSize j) gram u -
      (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n) =o[atTop]
      (fun u : ℝ ↦ (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n) := by
    have hpow := hasLogLogAsymp_pow hasLogLogAsymp_deriv_gram (by
      filter_upwards [eventually_eight_le_log] with u ⟨_, hlogu8⟩
      positivity) n
    have hpow_lo : (fun u : ℝ ↦ deriv gram u ^ n - (2 * Real.pi / Real.log u) ^ n) =o[atTop]
        (fun u : ℝ ↦ (2 * Real.pi / Real.log u) ^ n) := by
      have h1 : (fun u : ℝ ↦ (2 * Real.pi / Real.log u) ^ n * ((n : ℝ) * 1 * llRatio u))
          =o[atTop] (fun u : ℝ ↦ (2 * Real.pi / Real.log u) ^ n) := by
        have := (isBigO_refl (fun u : ℝ ↦ (2 * Real.pi / Real.log u) ^ n) atTop).mul_isLittleO
          (isLittleO_llRatio_one.const_mul_left ((n : ℝ) * 1))
        refine this.congr' ?_ ?_
        · filter_upwards with u; ring
        · filter_upwards with u; ring
      have h2 := hpow.isBigO.trans_isLittleO (by
        simpa only [mul_one] using (isBigO_refl
          (fun u : ℝ ↦ (2 * Real.pi / Real.log u) ^ n) atTop).mul_isLittleO isLittleO_llRatio_one)
      refine (h2.add h1).congr' ?_ ?_
      · filter_upwards with u; ring
      · filter_upwards with u; ring
    have hscaled := (isBigO_refl (fun _ : ℝ ↦ (n.factorial : ℝ)) atTop).mul_isLittleO hpow_lo
    refine hscaled.congr' ?_ ?_
    · filter_upwards with u
      simp only [OrderedFinpartition.atomic_partSize, iteratedDeriv_one]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        OrderedFinpartition.atomic_length, iteratedDeriv_pow_id,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      ring
    · filter_upwards with u; ring
  have hrest_bigO : (fun u : ℝ ↦
      ∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition n ↦ c ≠ OrderedFinpartition.atomic n,
        iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
          ∏ j, iteratedDeriv (c.partSize j) gram u) =O[atTop]
      (fun u : ℝ ↦ (Real.log u)⁻¹ ^ (n + 1)) := by
    have hsum_fn : (∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition n ↦
          c ≠ OrderedFinpartition.atomic n,
        fun u : ℝ ↦ iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
          ∏ j, iteratedDeriv (c.partSize j) gram u) =O[atTop]
        (fun u : ℝ ↦ (Real.log u)⁻¹ ^ (n + 1)) :=
      IsBigO.sum fun c hc ↦ ?_
    · refine hsum_fn.congr' ?_ EventuallyEq.rfl
      filter_upwards with u
      simp only [Finset.sum_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hL_pos : 0 < c.length := c.length_pos hn
      have hL_lt : c.length < n :=
        lt_of_le_of_ne c.length_le fun h ↦ hc (orderedFinpartition_eq_atomic h)
      let S₁ := Finset.univ.filter fun j : Fin c.length ↦ c.partSize j = 1
      let S₂ := Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
      obtain ⟨hcard, _⟩ := partition_part_counts c
      change S₁.card + S₂.card = c.length at hcard
      have hS₂_pos : 1 ≤ S₂.card := by
        by_contra h0
        push Not at h0
        have hS₂0 : S₂.card = 0 := by omega
        have hS₁ : S₁ = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Fintype.card_fin]; omega
        have hsum := orderedFinpartition_sum_partSize c
        have hall1 : ∑ j : Fin c.length, c.partSize j = c.length := by
          calc
            ∑ j : Fin c.length, c.partSize j = ∑ _j : Fin c.length, 1 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : j ∈ S₁ := by rw [hS₁]; exact Finset.mem_univ j
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact hj
            _ = c.length := by simp
        omega
      refine (gram_pow_partition_term_isBigO (n := n) c).trans ?_
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
      have hlog1 : 1 ≤ Real.log u := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      calc
        (u / Real.log u) ^ (n - c.length) *
            (1 / (u ^ (n - c.length) * Real.log u ^ (c.length + S₂.card)))
            = 1 / Real.log u ^ (n + S₂.card) := by
              rw [div_pow]
              have hexp_l : (n - c.length) + (c.length + S₂.card) = n + S₂.card := by omega
              rw [← hexp_l, pow_add (Real.log u) (n - c.length), pow_add (Real.log u) c.length]
              field_simp [hu_pos.ne', (by linarith : Real.log u ≠ 0)]
        _ ≤ 1 / Real.log u ^ (n + 1) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              exact pow_le_pow_right₀ hlog1 (by omega)
        _ = (Real.log u)⁻¹ ^ (n + 1) := by rw [one_div, inv_pow]
  have hrest_lo : (fun u : ℝ ↦ (Real.log u)⁻¹ ^ (n + 1)) =o[atTop]
      (fun u : ℝ ↦ (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n) := by
    rw [isLittleO_iff]
    intro ε hε
    let C : ℝ := (n.factorial : ℝ) * (2 * Real.pi) ^ n
    have hC_pos : 0 < C := by
      have : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      dsimp [C]; positivity
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / (ε * C)),
      eventually_eight_le_log] with u hlog ⟨_, hlogu8⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have h2 : (Real.log u)⁻¹ ^ (n + 1) = (Real.log u)⁻¹ * (Real.log u)⁻¹ ^ n := by ring
    have h3 : (n.factorial : ℝ) * (2 * Real.pi / Real.log u) ^ n = C * (Real.log u)⁻¹ ^ n := by
      dsimp [C]; rw [div_pow, inv_pow]; ring
    rw [h2, h3]
    calc
      (Real.log u)⁻¹ * (Real.log u)⁻¹ ^ n
          ≤ (ε * C) * (Real.log u)⁻¹ ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [inv_le_comm₀ (by linarith) (mul_pos hε hC_pos), ← one_div]
            exact hlog
      _ = ε * (C * (Real.log u)⁻¹ ^ n) := by ring
  have htot := (hrest_bigO.trans_isLittleO hrest_lo).add hatom
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop gramThreshold] with u hu
  have hcomp : (fun v : ℝ ↦ gram v ^ n) = (fun t : ℝ ↦ t ^ n) ∘ gram := rfl
  rw [hcomp, iteratedDeriv_comp_eq_sum_orderedFinpartition
    (g := fun t : ℝ ↦ t ^ n) (f := gram)
    ((contDiff_id.pow n).contDiffAt) (contDiffOn_gram.contDiffAt (Ioi_mem_nhds hu))
    (WithTop.coe_le_coe.mpr le_top)]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun c : OrderedFinpartition n ↦
      iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
        ∏ j, iteratedDeriv (c.partSize j) gram u)
    (Finset.mem_univ (OrderedFinpartition.atomic n))
  have herase : Finset.univ.erase (OrderedFinpartition.atomic n) =
      Finset.univ.filter fun c : OrderedFinpartition n ↦ c ≠ OrderedFinpartition.atomic n := by
    ext c; simp
  rw [herase] at hsplit
  rw [← hsplit]
  ring

/-- Combinatorial identity $\sum_{r=1}^n (-1)^{r-1} \binom{n+1}{r+1} = n$ from
$(1 - 1)^{n+1} = 0$. -/
private lemma alternating_sum_choose_eq (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (r - 1) * (((n + 1).choose (r + 1) : ℕ) : ℝ) = (n : ℝ) := by
  have hbinom : ((-1 : ℝ) + 1) ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * (((n + 1).choose k : ℕ) : ℝ) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero n)] at hbinom
  have hsplit : ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * (((n + 1).choose k : ℕ) : ℝ) =
      1 - ((n + 1 : ℕ) : ℝ) +
        ∑ r ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (r - 1) * (((n + 1).choose (r + 1) : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.zero_add,
      Nat.choose_one_right]
    have hshift :
        ∑ x ∈ Finset.range n, (-1 : ℝ) ^ (x + 1 + 1) * (((n + 1).choose (x + 1 + 1) : ℕ) : ℝ) =
        ∑ r ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (r - 1) * (((n + 1).choose (r + 1) : ℕ) : ℝ) := by
      have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext; simp
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hpow : (-1 : ℝ) ^ (x + 1 + 1) = (-1 : ℝ) ^ x := by
        rw [show x + 1 + 1 = x + 2 by omega, pow_add]
        norm_num
      rw [hpow, show 1 + x + 1 = x + 1 + 1 by omega]
    rw [hshift]
    push_cast
    ring
  rw [hsplit] at hbinom
  push_cast at hbinom
  linarith

private lemma fin_val_eq_of_heq' {a b : ℕ} (hab : a = b) {x : Fin a} {y : Fin b}
    (h : x ≍ y) : x.1 = y.1 := by
  subst hab
  exact congrArg Fin.val (eq_of_heq h)

private lemma finset_fin_sup_id_eq_max' {n : ℕ} {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    B.sup id = B.max' hB := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun x hx ↦ Finset.le_max' B x hx
  · exact Finset.le_sup (f := id) (Finset.max'_mem B hB)

private lemma finset_fin_sup_id_mem {n : ℕ} {B : Finset (Fin (n + 1))} (hB : B.Nonempty) :
    B.sup id ∈ B := by
  rw [finset_fin_sup_id_eq_max' hB]
  exact Finset.max'_mem B hB

private noncomputable def subsetToPartFamily {n : ℕ} (A : Finset (Fin (n + 1))) :
    Finset (Finset (Fin (n + 1))) :=
  insert A ((Finset.univ \ A).image singleton)

private lemma subsetToPartFamily_props {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {A : Finset (Fin (n + 1))} (hA : A.card = r + 1) :
    (∀ B ∈ subsetToPartFamily A, B.Nonempty) ∧
    (∀ B₁ ∈ subsetToPartFamily A, ∀ B₂ ∈ subsetToPartFamily A,
      B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    ((subsetToPartFamily A).image fun B ↦ B.sup id).card = n + 1 - r := by
  let P := subsetToPartFamily A
  have hne : ∀ B ∈ P, B.Nonempty := by
    intro B hB
    simp only [P, subsetToPartFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hB
    rcases hB with rfl | ⟨x, _, rfl⟩
    · exact Finset.card_pos.mp (by omega)
    · exact Finset.singleton_nonempty x
  have hdisj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
    intro B₁ hB₁ B₂ hB₂ hne12
    simp only [P, subsetToPartFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hB₁ hB₂
    rcases hB₁ with rfl | ⟨x, hx, rfl⟩ <;> rcases hB₂ with rfl | ⟨y, hy, rfl⟩
    · exact (hne12 rfl).elim
    · exact Finset.disjoint_singleton_right.mpr hy
    · exact Finset.disjoint_singleton_left.mpr hx
    · exact Finset.disjoint_singleton.mpr fun hxy ↦ hne12 (by rw [hxy])
  refine ⟨hne, hdisj, ?_⟩
  have hinj : Set.InjOn (fun B : Finset (Fin (n + 1)) ↦ B.sup id)
      (P : Set (Finset (Fin (n + 1)))) := by
    intro B₁ hB₁ B₂ hB₂ heq
    dsimp only at heq
    by_contra hne12
    have hd := hdisj B₁ hB₁ B₂ hB₂ hne12
    have hm1 : B₁.sup id ∈ B₁ := finset_fin_sup_id_mem (hne B₁ hB₁)
    have hm2 : B₂.sup id ∈ B₂ := finset_fin_sup_id_mem (hne B₂ hB₂)
    rw [heq] at hm1
    exact Finset.disjoint_left.mp hd hm1 hm2
  rw [Finset.card_image_of_injOn hinj]
  dsimp [P, subsetToPartFamily]
  have hA_not_mem : A ∉ (Finset.univ \ A).image singleton := by
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, not_exists, not_and]
    intro x _ hxeq
    have := congrArg Finset.card hxeq
    simp [hA] at this
    omega
  rw [Finset.card_insert_of_notMem hA_not_mem,
    Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA]
  omega

private noncomputable def subsetToOrderedFinpartition {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (A : Finset (Fin (n + 1))) (hA : A.card = r + 1) :
    OrderedFinpartition (n + 1) := by
  let P := subsetToPartFamily A
  obtain ⟨hne, hdisj, hcard_img⟩ := subsetToPartFamily_props hr1 hrn hA
  let M := P.image fun B ↦ B.sup id
  let e : Fin (n + 1 - r) ≃o M := M.orderIsoOfFin hcard_img
  let part : Fin (n + 1 - r) → Finset (Fin (n + 1)) := fun m ↦
    Classical.choose (Finset.mem_image.mp (e m).2)
  have hpart_mem : ∀ m, part m ∈ P := fun m ↦
    (Classical.choose_spec (Finset.mem_image.mp (e m).2)).1
  have hpart_max : ∀ m, (part m).sup id = (e m).1 := fun m ↦
    (Classical.choose_spec (Finset.mem_image.mp (e m).2)).2
  have hpart_ne : ∀ m, (part m).Nonempty := fun m ↦ hne (part m) (hpart_mem m)
  refine
    { length := n + 1 - r
      partSize := fun m ↦ (part m).card
      partSize_pos := fun m ↦ Finset.card_pos.mpr (hpart_ne m)
      emb := fun m ↦ (part m).orderEmbOfFin rfl
      emb_strictMono := fun m ↦ ((part m).orderEmbOfFin rfl).strictMono
      parts_strictMono := ?_
      disjoint := ?_
      cover := ?_ }
  · intro a b hab
    have hmax_a : (part a).orderEmbOfFin rfl
        ⟨(part a).card - 1, Nat.sub_one_lt_of_lt (Finset.card_pos.mpr (hpart_ne a))⟩ =
        (part a).sup id := by
      rw [finset_fin_sup_id_eq_max' (hpart_ne a)]
      exact Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr (hpart_ne a))
    have hmax_b : (part b).orderEmbOfFin rfl
        ⟨(part b).card - 1, Nat.sub_one_lt_of_lt (Finset.card_pos.mpr (hpart_ne b))⟩ =
        (part b).sup id := by
      rw [finset_fin_sup_id_eq_max' (hpart_ne b)]
      exact Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr (hpart_ne b))
    dsimp only
    rw [hmax_a, hmax_b, hpart_max a, hpart_max b]
    exact e.strictMono hab
  · intro a _ b _ hab
    rw [Function.onFun, Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin]
    refine Finset.disjoint_coe.mpr
      (hdisj (part a) (hpart_mem a) (part b) (hpart_mem b) fun heq ↦ hab ?_)
    apply e.injective
    ext
    rw [← hpart_max a, ← hpart_max b, heq]
  · intro x
    have hxP : ∃ B ∈ P, x ∈ B := by
      by_cases hxA : x ∈ A
      · exact ⟨A, Finset.mem_insert_self _ _, hxA⟩
      · refine ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, ?_, rfl⟩),
          Finset.mem_singleton_self x⟩
        simp [hxA]
    obtain ⟨B, hBP, hxB⟩ := hxP
    have hmM : B.sup id ∈ M := Finset.mem_image.mpr ⟨B, hBP, rfl⟩
    let m : Fin (n + 1 - r) := e.symm ⟨B.sup id, hmM⟩
    have hBeq : part m = B := by
      by_contra hne_B
      have hd := hdisj (part m) (hpart_mem m) B hBP hne_B
      have hm1 : (part m).sup id ∈ part m := finset_fin_sup_id_mem (hpart_ne m)
      have hm2 : B.sup id ∈ B := finset_fin_sup_id_mem (hne B hBP)
      have hmax_eq : (part m).sup id = B.sup id := by
        rw [hpart_max m]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨B.sup id, hmM⟩)
      rw [hmax_eq] at hm1
      exact Finset.disjoint_left.mp hd hm1 hm2
    refine ⟨m, ?_⟩
    rw [Finset.range_orderEmbOfFin, hBeq]
    exact hxB

private lemma subsetToOrderedFinpartition_props {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (A : Finset (Fin (n + 1))) (hA : A.card = r + 1) :
    let c := subsetToOrderedFinpartition hr1 hrn A hA
    let S₂ := Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
    c.length = n + 1 - r ∧ S₂.card = 1 ∧
      ∀ j ∈ S₂, c.partSize j = r + 1 := by
  intro c S₂
  refine ⟨rfl, ?_⟩
  obtain ⟨_, hsum2⟩ := partition_part_counts c
  change ∑ j ∈ S₂, (c.partSize j - 1) = n + 1 - c.length at hsum2
  have hsizes : ∀ j : Fin c.length, c.partSize j = 1 ∨ c.partSize j = r + 1 := by
    intro j
    have hj' : j.1 < n + 1 - r := j.2
    let j' : Fin (n + 1 - r) := ⟨j.1, hj'⟩
    let P := subsetToPartFamily A
    let M := P.image fun B ↦ B.sup id
    obtain ⟨_, _, hcard_img⟩ := subsetToPartFamily_props hr1 hrn hA
    let e : Fin (n + 1 - r) ≃o M := M.orderIsoOfFin hcard_img
    let B := Classical.choose (Finset.mem_image.mp (e j').2)
    have hmem : B ∈ P := (Classical.choose_spec (Finset.mem_image.mp (e j').2)).1
    simp only [P, subsetToPartFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hmem
    have hcard_j : c.partSize j = B.card := rfl
    rcases hmem with heq | ⟨x, _, heq⟩
    · right
      rw [hcard_j, heq, hA]
    · left
      rw [hcard_j, ← heq, Finset.card_singleton]
  have hS₂_eq : S₂ = Finset.univ.filter fun j : Fin c.length ↦ c.partSize j = r + 1 := by
    ext j
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hsizes j with h1 | h2 <;> omega
  have hsum_r : ∑ j ∈ S₂, (c.partSize j - 1) = S₂.card * r := by
    calc
      ∑ j ∈ S₂, (c.partSize j - 1) = ∑ _j ∈ S₂, r := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hS₂_eq] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        omega
      _ = S₂.card * r := by simp
  have hlen : c.length = n + 1 - r := rfl
  have hlen_rhs : n + 1 - c.length = r := by omega
  rw [hsum_r, hlen_rhs] at hsum2
  have hS₂_card : S₂.card = 1 := by
    have : S₂.card * r = 1 * r := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) this
  refine ⟨hS₂_card, ?_⟩
  intro j hj
  rw [hS₂_eq] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hj

private lemma subsetToOrderedFinpartition_big_part {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (A : Finset (Fin (n + 1))) (hA : A.card = r + 1) :
    ∃ j : Fin (subsetToOrderedFinpartition hr1 hrn A hA).length,
      (subsetToOrderedFinpartition hr1 hrn A hA).partSize j = r + 1 ∧
      Finset.univ.image ((subsetToOrderedFinpartition hr1 hrn A hA).emb j) = A := by
  let c := subsetToOrderedFinpartition hr1 hrn A hA
  let P := subsetToPartFamily A
  obtain ⟨hne, hdisj, hcard_img⟩ := subsetToPartFamily_props hr1 hrn hA
  let M := P.image fun B ↦ B.sup id
  let e : Fin (n + 1 - r) ≃o M := M.orderIsoOfFin hcard_img
  have hA_mem : A ∈ P := Finset.mem_insert_self _ _
  let j : Fin c.length := e.symm ⟨A.sup id, Finset.mem_image.mpr ⟨A, hA_mem, rfl⟩⟩
  have hpart_eq : Classical.choose (Finset.mem_image.mp (e j).2) = A := by
    by_contra hne_p
    have hd :=
      hdisj _ (Classical.choose_spec (Finset.mem_image.mp (e j).2)).1 A hA_mem hne_p
    have hm1 : (Classical.choose (Finset.mem_image.mp (e j).2)).sup id ∈
        Classical.choose (Finset.mem_image.mp (e j).2) :=
      finset_fin_sup_id_mem (hne _ (Classical.choose_spec (Finset.mem_image.mp (e j).2)).1)
    have hm2 : A.sup id ∈ A := finset_fin_sup_id_mem (hne A hA_mem)
    have hmeq : (Classical.choose (Finset.mem_image.mp (e j).2)).sup id = A.sup id := by
      rw [(Classical.choose_spec (Finset.mem_image.mp (e j).2)).2]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    rw [hmeq] at hm1
    exact Finset.disjoint_left.mp hd hm1 hm2
  refine ⟨j, ?_, ?_⟩
  · change (Classical.choose (Finset.mem_image.mp (e j).2)).card = r + 1
    rw [hpart_eq, hA]
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem_range : c.emb j i ∈ Set.range (c.emb j) := ⟨i, rfl⟩
      change c.emb j i ∈
          Set.range ((Classical.choose (Finset.mem_image.mp (e j).2)).orderEmbOfFin rfl)
        at hmem_range
      rw [Finset.range_orderEmbOfFin, hpart_eq] at hmem_range
      exact hmem_range
    · intro hy
      rw [← hpart_eq] at hy
      have hy' : y ∈
          Set.range ((Classical.choose (Finset.mem_image.mp (e j).2)).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨i, hi⟩ := hy'
      exact ⟨i, hi⟩

private lemma subsetToOrderedFinpartition_bijective {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    Set.BijOn (fun p : {A : Finset (Fin (n + 1)) // A.card = r + 1} ↦
        subsetToOrderedFinpartition hr1 hrn p.1 p.2)
      Set.univ
      {c : OrderedFinpartition (n + 1) |
        (Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j).card = 1 ∧
        c.length = n + 1 - r} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    obtain ⟨hlen, hcard, _⟩ := subsetToOrderedFinpartition_props hr1 hrn p.1 p.2
    exact ⟨hcard, hlen⟩
  · intro p₁ _ p₂ _ heq
    dsimp only at heq
    ext x
    obtain ⟨j₁, hj₁_sz, hj₁_img⟩ := subsetToOrderedFinpartition_big_part hr1 hrn p₁.1 p₁.2
    obtain ⟨j₂, hj₂_sz, hj₂_img⟩ := subsetToOrderedFinpartition_big_part hr1 hrn p₂.1 p₂.2
    let c₂ := subsetToOrderedFinpartition hr1 hrn p₂.1 p₂.2
    change c₂.partSize j₂ = r + 1 at hj₂_sz
    have hex_of_eq : ∀ (a b : OrderedFinpartition (n + 1)), a = b →
        (∃ j : Fin a.length, a.partSize j = r + 1 ∧ Finset.univ.image (a.emb j) = p₁.1) →
        (∃ j : Fin b.length, b.partSize j = r + 1 ∧ Finset.univ.image (b.emb j) = p₁.1) := by
      rintro a _ rfl h; exact h
    obtain ⟨j₁', hj₁'_sz, hj₁'_img⟩ := hex_of_eq _ c₂ heq ⟨j₁, hj₁_sz, hj₁_img⟩
    obtain ⟨_, hS₂_card, _⟩ := subsetToOrderedFinpartition_props hr1 hrn p₂.1 p₂.2
    let S₂ := Finset.univ.filter fun j : Fin c₂.length ↦ 2 ≤ c₂.partSize j
    have hj₁'_mem : j₁' ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hj₂_mem : j₂ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hj_eq : j₁' = j₂ := Finset.card_le_one.mp (le_of_eq hS₂_card) j₁' hj₁'_mem j₂ hj₂_mem
    have hA_eq : p₁.1 = p₂.1 := by
      rw [← hj₁'_img, hj_eq, hj₂_img]
    rw [hA_eq]
  · intro c ⟨hS₂_card, hlen⟩
    let S₂ := Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
    obtain ⟨idx, hS₂_eq⟩ := Finset.card_eq_one.mp hS₂_card
    have hidx_mem : idx ∈ S₂ := by
      dsimp only [S₂]
      rw [hS₂_eq]
      exact Finset.mem_singleton_self idx
    obtain ⟨_, hsum2⟩ := partition_part_counts c
    change ∑ j ∈ S₂, (c.partSize j - 1) = n + 1 - c.length at hsum2
    dsimp only [S₂] at hsum2
    rw [hS₂_eq, Finset.sum_singleton, hlen] at hsum2
    have hidx_sz : c.partSize idx = r + 1 := by omega
    let A : Finset (Fin (n + 1)) := Finset.univ.image (c.emb idx)
    have hA_card : A.card = r + 1 := by
      dsimp [A]
      rw [Finset.card_image_of_injective _ (c.emb_strictMono idx).injective,
        Finset.card_univ, Fintype.card_fin, hidx_sz]
    refine ⟨⟨A, hA_card⟩, Set.mem_univ _, ?_⟩
    let c' := subsetToOrderedFinpartition hr1 hrn A hA_card
    have hlen' : c'.length = c.length := hlen.symm
    let P := subsetToPartFamily A
    obtain ⟨hneP, hdisjP, hcardP⟩ := subsetToPartFamily_props hr1 hrn hA_card
    have hc_img_mem : ∀ j : Fin c.length, Finset.univ.image (c.emb j) ∈ P := by
      intro j
      by_cases hj : j = idx
      · subst hj; exact Finset.mem_insert_self _ _
      · have hj_not : j ∉ S₂ := by
          dsimp only [S₂]
          rw [hS₂_eq]
          simp [hj]
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
        have hj1 : c.partSize j = 1 := by have := c.partSize_pos j; omega
        let x : Fin (n + 1) := c.emb j ⟨0, by omega⟩
        have himg_x : Finset.univ.image (c.emb j) = {x} := by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
            rw [hi0]
          · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
        have hx_not_A : x ∉ A := by
          simp only [A, Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨i, hi⟩
          have hd := c.disjoint (Set.mem_univ idx) (Set.mem_univ j) (Ne.symm hj)
          rw [Function.onFun, Set.disjoint_left] at hd
          exact hd ⟨i, hi⟩ ⟨⟨0, by omega⟩, rfl⟩
        rw [himg_x]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, by simp [hx_not_A], rfl⟩)
    have hparts_eq : ∀ (m : Fin c'.length) (j : Fin c.length), m.1 = j.1 →
        Finset.univ.image (c'.emb m) = Finset.univ.image (c.emb j) := by
      let M := P.image fun B ↦ B.sup id
      have hmax_c : ∀ j : Fin c.length,
          (Finset.univ.image (c.emb j)).sup id =
            c.emb j ⟨c.partSize j - 1, Nat.sub_one_lt_of_lt (c.partSize_pos j)⟩ := by
        intro j
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun y hy ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact (c.emb_strictMono j).monotone (Nat.le_pred_of_lt i.2)
        · exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hmax_c' : ∀ m : Fin c'.length,
          (Finset.univ.image (c'.emb m)).sup id =
            c'.emb m ⟨c'.partSize m - 1, Nat.sub_one_lt_of_lt (c'.partSize_pos m)⟩ := by
        intro m
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun y hy ↦ ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact (c'.emb_strictMono m).monotone (Nat.le_pred_of_lt i.2)
        · exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h_img_max_c : (Finset.univ.image fun j : Fin c.length ↦
          (Finset.univ.image (c.emb j)).sup id) = M := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_image_of_mem _ (hc_img_mem j)
        · have hinj_j : Set.InjOn (fun j : Fin c.length ↦
              (Finset.univ.image (c.emb j)).sup id) (Finset.univ : Finset (Fin c.length)) := by
            intro j₁ _ j₂ _ heq
            dsimp only at heq
            rw [hmax_c j₁, hmax_c j₂] at heq
            exact c.parts_strictMono.injective heq
          rw [Finset.card_image_of_injOn hinj_j, Finset.card_univ, Fintype.card_fin, hlen]
          dsimp only [M, P]
          exact hcardP.le
      have h_img_max_c' : (Finset.univ.image fun m : Fin c'.length ↦
          (Finset.univ.image (c'.emb m)).sup id) = M := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
          let e : Fin (n + 1 - r) ≃o M := M.orderIsoOfFin hcardP
          have himg_part : Finset.univ.image (c'.emb m) =
              Classical.choose (Finset.mem_image.mp (e m).2) := by
            ext z
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              have hmem_range : c'.emb m i ∈
                  Set.range ((Classical.choose (Finset.mem_image.mp (e m).2)).orderEmbOfFin rfl) :=
                ⟨i, rfl⟩
              rw [Finset.range_orderEmbOfFin] at hmem_range
              exact hmem_range
            · intro hz
              have hz' : z ∈ Set.range
                  ((Classical.choose (Finset.mem_image.mp (e m).2)).orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact hz
              obtain ⟨i, hi⟩ := hz'
              exact ⟨i, hi⟩
          rw [himg_part]
          exact Finset.mem_image_of_mem _
            (Classical.choose_spec (Finset.mem_image.mp (e m).2)).1
        · have hinj_m : Set.InjOn (fun m : Fin c'.length ↦
              (Finset.univ.image (c'.emb m)).sup id) (Finset.univ : Finset (Fin c'.length)) := by
            intro m₁ _ m₂ _ heq
            dsimp only at heq
            rw [hmax_c' m₁, hmax_c' m₂] at heq
            exact c'.parts_strictMono.injective heq
          rw [Finset.card_image_of_injOn hinj_m, Finset.card_univ, Fintype.card_fin, hlen', hlen]
          dsimp only [M, P]
          exact hcardP.le
      intro m j hmj
      have hmax_eq : (Finset.univ.image (c'.emb m)).sup id =
          (Finset.univ.image (c.emb j)).sup id := by
        have hlen_c' : c'.length = n + 1 - r := rfl
        let castC' : Fin (n + 1 - r) → Fin c'.length :=
          fun k ↦ ⟨k.1, Nat.lt_of_lt_of_eq k.2 hlen_c'.symm⟩
        let castC : Fin (n + 1 - r) → Fin c.length :=
          fun k ↦ ⟨k.1, Nat.lt_of_lt_of_eq k.2 hlen.symm⟩
        let f₁ : Fin (n + 1 - r) ↪o Fin (n + 1) :=
          ⟨⟨fun k ↦ (Finset.univ.image (c'.emb (castC' k))).sup id,
              fun k₁ k₂ h ↦ by
                change (Finset.univ.image (c'.emb (castC' k₁))).sup id =
                  (Finset.univ.image (c'.emb (castC' k₂))).sup id at h
                rw [hmax_c' (castC' k₁), hmax_c' (castC' k₂)] at h
                have hcast_eq : castC' k₁ = castC' k₂ := c'.parts_strictMono.injective h
                exact Fin.ext (congrArg (fun x : Fin c'.length ↦ x.1) hcast_eq)⟩,
            fun {k₁ k₂} ↦ by
              change (Finset.univ.image (c'.emb (castC' k₁))).sup id ≤
                (Finset.univ.image (c'.emb (castC' k₂))).sup id ↔ k₁ ≤ k₂
              rw [hmax_c' (castC' k₁), hmax_c' (castC' k₂), c'.parts_strictMono.le_iff_le]
              rfl⟩
        let f₂ : Fin (n + 1 - r) ↪o Fin (n + 1) :=
          ⟨⟨fun k ↦ (Finset.univ.image (c.emb (castC k))).sup id,
              fun k₁ k₂ h ↦ by
                change (Finset.univ.image (c.emb (castC k₁))).sup id =
                  (Finset.univ.image (c.emb (castC k₂))).sup id at h
                rw [hmax_c (castC k₁), hmax_c (castC k₂)] at h
                have hcast_eq : castC k₁ = castC k₂ := c.parts_strictMono.injective h
                exact Fin.ext (congrArg (fun x : Fin c.length ↦ x.1) hcast_eq)⟩,
            fun {k₁ k₂} ↦ by
              change (Finset.univ.image (c.emb (castC k₁))).sup id ≤
                (Finset.univ.image (c.emb (castC k₂))).sup id ↔ k₁ ≤ k₂
              rw [hmax_c (castC k₁), hmax_c (castC k₂), c.parts_strictMono.le_iff_le]
              rfl⟩
        have hr1' : Set.range f₁ = (M : Set (Fin (n + 1))) := by
          rw [← h_img_max_c']
          ext z
          dsimp only [f₁]
          constructor
          · rintro ⟨k, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · intro hz
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
            exact ⟨⟨k.1, Nat.lt_of_lt_of_eq k.2 hlen_c'⟩, rfl⟩
        have hr2' : Set.range f₂ = (M : Set (Fin (n + 1))) := by
          rw [← h_img_max_c]
          ext z
          dsimp only [f₂]
          constructor
          · rintro ⟨k, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · intro hz
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
            exact ⟨⟨k.1, Nat.lt_of_lt_of_eq k.2 hlen⟩, rfl⟩
        have hfeq : (f₁ : Fin (n + 1 - r) → Fin (n + 1)) = f₂ :=
          (StrictMono.range_inj_of_wellFoundedLT f₁.strictMono f₂.strictMono).mp
            (hr1'.trans hr2'.symm)
        let m₀ : Fin (n + 1 - r) := ⟨m.1, Nat.lt_of_lt_of_eq m.2 hlen_c'⟩
        have hval := congrArg (fun f ↦ f m₀) hfeq
        change (Finset.univ.image (c'.emb (castC' m₀))).sup id =
          (Finset.univ.image (c.emb (castC m₀))).sup id at hval
        have hm_eq : castC' m₀ = m := Fin.ext rfl
        have hj_eq : castC m₀ = j := Fin.ext hmj
        rw [hm_eq, hj_eq] at hval
        exact hval
      have hm1 : Finset.univ.image (c'.emb m) ∈ P := by
        let e : Fin (n + 1 - r) ≃o M := M.orderIsoOfFin hcardP
        have himg_part : Finset.univ.image (c'.emb m) =
            Classical.choose (Finset.mem_image.mp (e m).2) := by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            have hmem_range : c'.emb m i ∈
                Set.range ((Classical.choose (Finset.mem_image.mp (e m).2)).orderEmbOfFin rfl) :=
              ⟨i, rfl⟩
            rw [Finset.range_orderEmbOfFin] at hmem_range
            exact hmem_range
          · intro hz
            have hz' : z ∈
                Set.range ((Classical.choose (Finset.mem_image.mp (e m).2)).orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hz
            obtain ⟨i, hi⟩ := hz'
            exact ⟨i, hi⟩
        rw [himg_part]
        exact (Classical.choose_spec (Finset.mem_image.mp (e m).2)).1
      by_contra hne_sets
      have hd := hdisjP _ hm1 _ (hc_img_mem j) hne_sets
      have : Nonempty (Fin (c'.partSize m)) := Fin.pos_iff_nonempty.mp (c'.partSize_pos m)
      have : Nonempty (Fin (c.partSize j)) := Fin.pos_iff_nonempty.mp (c.partSize_pos j)
      have hin1 : (Finset.univ.image (c'.emb m)).sup id ∈ Finset.univ.image (c'.emb m) :=
        finset_fin_sup_id_mem (Finset.univ_nonempty.image _)
      have hin2 : (Finset.univ.image (c.emb j)).sup id ∈ Finset.univ.image (c.emb j) :=
        finset_fin_sup_id_mem (Finset.univ_nonempty.image _)
      rw [hmax_eq] at hin1
      exact Finset.disjoint_left.mp hd hin1 hin2
    have hps_mj : ∀ (m : Fin c'.length) (j : Fin c.length), m.1 = j.1 →
        c'.partSize m = c.partSize j := by
      intro m j hmj
      have hp := hparts_eq m j hmj
      have hcard := congrArg Finset.card hp
      rwa [Finset.card_image_of_injective _ (c'.emb_strictMono m).injective,
        Finset.card_image_of_injective _ (c.emb_strictMono j).injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hcard
    refine OrderedFinpartition.ext hlen' ?_ ?_
    · refine Function.hfunext (by rw [hlen']) fun m j hm ↦ ?_
      exact heq_of_eq (hps_mj m j (fin_val_eq_of_heq' hlen' hm))
    · refine Function.hfunext (by rw [hlen']) fun m j hm ↦ ?_
      have hmj : m.1 = j.1 := fin_val_eq_of_heq' hlen' hm
      have hps_eq : c'.partSize m = c.partSize j := hps_mj m j hmj
      have hemb_mj : ∀ (i₁ : Fin (c'.partSize m)) (i₂ : Fin (c.partSize j)),
          i₁.1 = i₂.1 → c'.emb m i₁ = c.emb j i₂ := by
        let g : Fin (c'.partSize m) → Fin (n + 1) := fun i ↦ c.emb j ⟨i.1, hps_eq ▸ i.2⟩
        have hg_mono : StrictMono g := fun a b hab ↦
          c.emb_strictMono j (Fin.mk_lt_mk.mpr hab)
        have hr : Set.range (c'.emb m) = Set.range g := by
          ext z
          have hp := Finset.ext_iff.mp (hparts_eq m j hmj) z
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range, g] at hp ⊢
          constructor
          · intro h
            obtain ⟨i, rfl⟩ := hp.mp h
            exact ⟨⟨i.1, hps_eq.symm ▸ i.2⟩, rfl⟩
          · rintro ⟨i, rfl⟩
            exact hp.mpr ⟨⟨i.1, hps_eq ▸ i.2⟩, rfl⟩
        have heq_fn : c'.emb m = g :=
          (StrictMono.range_inj_of_wellFoundedLT (c'.emb_strictMono m) hg_mono).mp hr
        intro i₁ i₂ hi
        have hval := congrArg (fun f ↦ f i₁) heq_fn
        dsimp [g] at hval
        rw [hval]
        congr 1
        exact Fin.ext hi
      refine Function.hfunext (by rw [hps_eq]) fun i₁ i₂ hi ↦ ?_
      exact heq_of_eq (hemb_mj i₁ i₂ (fin_val_eq_of_heq' hps_eq hi))

/-- Asymptotic of $\frac{d^{n+1}(t_u^n)}{du^{n+1}}$ for all $n \ge 1$:
$$
  \frac{d^{n+1} (t_u^n)}{du^{n+1}} = -\frac{n \cdot n! (2\pi)^n}{u \log^{n+1} u} (1 + o(1)),
  \quad u \to +\infty.
$$
-/
theorem isLittleO_iteratedDeriv_gram_pow_succ {n : ℕ} (hn : 1 ≤ n) :
    (fun u : ℝ ↦ iteratedDeriv (n + 1) (fun v : ℝ ↦ gram v ^ n) u -
        (-(n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1))))
      =o[atTop] (fun u : ℝ ↦ (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
        (u * Real.log u ^ (n + 1))) := by
  let S₂of (c : OrderedFinpartition (n + 1)) : Finset (Fin c.length) :=
    Finset.univ.filter fun j : Fin c.length ↦ 2 ≤ c.partSize j
  have hsubdom_bigO : (fun u : ℝ ↦
      ∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
        c.length ≤ n ∧ 2 ≤ (S₂of c).card,
        iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
          ∏ j, iteratedDeriv (c.partSize j) gram u) =O[atTop]
      (fun u : ℝ ↦ 1 / (u * Real.log u ^ (n + 2))) := by
    have hsum_fn : (∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
          c.length ≤ n ∧ 2 ≤ (S₂of c).card,
        fun u : ℝ ↦ iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
          ∏ j, iteratedDeriv (c.partSize j) gram u) =O[atTop]
        (fun u : ℝ ↦ 1 / (u * Real.log u ^ (n + 2))) :=
      IsBigO.sum fun c hc ↦ ?_
    · refine hsum_fn.congr' ?_ EventuallyEq.rfl
      filter_upwards with u
      simp only [Finset.sum_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨hLn, hS₂⟩
      refine (gram_pow_partition_term_isBigO (n := n) c).trans ?_
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
      have hlog1 : 1 ≤ Real.log u := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have hexp_u : (n + 1 - c.length) = (n - c.length) + 1 := by omega
      calc
        (u / Real.log u) ^ (n - c.length) *
            (1 / (u ^ (n + 1 - c.length) * Real.log u ^ (c.length + (S₂of c).card)))
            = 1 / (u * Real.log u ^ (n + (S₂of c).card)) := by
              rw [div_pow, hexp_u, pow_succ]
              have hexp_l : (n - c.length) + (c.length + (S₂of c).card) = n + (S₂of c).card := by
                omega
              rw [← hexp_l, pow_add (Real.log u) (n - c.length), pow_add (Real.log u) c.length]
              field_simp [hu_pos.ne', (by linarith : Real.log u ≠ 0)]
        _ ≤ 1 / (u * Real.log u ^ (n + 2)) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              have hS₂' : 2 ≤ (S₂of c).card := hS₂
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog1 (by omega)) hu_pos.le
  have hdom_r : ∀ r ∈ Finset.Icc 1 n,
      (fun u : ℝ ↦
        (∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
          (S₂of c).card = 1 ∧ c.length = n + 1 - r,
          iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
            ∏ j, iteratedDeriv (c.partSize j) gram u) -
        ((-1 : ℝ) ^ (r - 1) * (((n + 1).choose (r + 1) : ℕ) : ℝ)) *
          (-(n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1)))) =o[atTop]
      (fun u : ℝ ↦ (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
        (u * Real.log u ^ (n + 1))) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    rcases hr with ⟨hr1, hrn⟩
    let L := n + 1 - r
    have hL1 : 1 ≤ L := by omega
    have hLn : L ≤ n := by omega
    have hterm_r : HasLogLogAsymp
        (fun u : ℝ ↦
          iteratedDeriv L (fun t : ℝ ↦ t ^ n) (gram u) *
            iteratedDeriv (r + 1) gram u * deriv gram u ^ (L - 1))
        (fun u : ℝ ↦
          (-1 : ℝ) ^ r * (n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1)))
        ((n - L : ℕ) + 2 + (L - 1 : ℕ)) := by
      have h1 := hasLogLogAsymp_pow hasLogLogAsymp_gram (by
        filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        positivity) (n - L)
      have h1s : HasLogLogAsymp
          (fun u : ℝ ↦ iteratedDeriv L (fun t : ℝ ↦ t ^ n) (gram u))
          (fun u : ℝ ↦ (n.descFactorial L : ℝ) * (2 * Real.pi * u / Real.log u) ^ (n - L))
          ((n - L : ℕ) * 1) := by
        have hm := (isBigO_refl (fun _ : ℝ ↦ (n.descFactorial L : ℝ)) atTop).mul_isLittleO h1
        refine hm.congr' ?_ ?_
        · filter_upwards with u; rw [iteratedDeriv_pow_id]; ring
        · filter_upwards with u; ring
      have h2 := isLittleO_iteratedDeriv_gram_sub (by omega : 2 ≤ r + 1)
      have h2s : HasLogLogAsymp (iteratedDeriv (r + 1) gram) (gramLeading (r + 1)) 2 := by
        refine h2.congr' ?_ ?_
        · filter_upwards with u; rw [llRatio_def]
        · filter_upwards with u; rw [llRatio_def]
      have h3 := hasLogLogAsymp_pow hasLogLogAsymp_deriv_gram (by
        filter_upwards [eventually_eight_le_log] with u ⟨_, hlogu8⟩
        positivity) (L - 1)
      have h12 := hasLogLogAsymp_mul h1s h2s (by
        filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        have hdf_ne : (n.descFactorial L : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hLn))
        positivity) (by
        filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        have hfac_ne : (((r + 1 - 2).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [gramLeading_def]; positivity)
      have h123 := hasLogLogAsymp_mul h12 h3 (by
        filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        have hdf_ne : (n.descFactorial L : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr hLn))
        have hfac_ne : (((r + 1 - 2).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [gramLeading_def]; positivity) (by
        filter_upwards [eventually_eight_le_log] with u ⟨_, hlogu8⟩
        positivity)
      have hlead_ident : ∀ u : ℝ, 0 < u → Real.log u ≠ 0 →
          (n.descFactorial L : ℝ) * (2 * Real.pi * u / Real.log u) ^ (n - L) *
            gramLeading (r + 1) u * (2 * Real.pi / Real.log u) ^ (L - 1) =
          (-1 : ℝ) ^ r * (n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1)) := by
        intro u hu_pos hlogu_ne
        rw [gramLeading_def]
        have hfac_eq : (n.descFactorial L : ℝ) * (((r + 1 - 2).factorial : ℕ) : ℝ) =
            (n.factorial : ℝ) := by
          have hsub : r + 1 - 2 = n - L := by omega
          rw [hsub, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose,
            mul_comm _ (n.choose L), Nat.choose_mul_factorial_mul_factorial hLn]
        have hsign : (-1 : ℝ) ^ (r + 1 + 1) = (-1 : ℝ) ^ r := by
          rw [show r + 1 + 1 = r + 2 by omega, pow_add]; norm_num
        have hpow_u : u ^ (r + 1 - 1) = u ^ (n - L) * u := by
          rw [show r + 1 - 1 = (n - L) + 1 by omega, pow_succ]
        have hpow_pi : (2 * Real.pi) ^ (n - L) * (2 * Real.pi) * (2 * Real.pi) ^ (L - 1) =
            (2 * Real.pi) ^ n := by
          rw [← pow_succ, ← pow_add, show n - L + 1 + (L - 1) = n by omega]
        have hpow_log : Real.log u ^ (n - L) * Real.log u ^ 2 * Real.log u ^ (L - 1) =
            Real.log u ^ (n + 1) := by
          rw [← pow_add, ← pow_add, show n - L + 2 + (L - 1) = n + 1 by omega]
        rw [div_pow, mul_pow, div_pow, hsign, hpow_u]
        calc
          (n.descFactorial L : ℝ) *
              ((2 * Real.pi) ^ (n - L) * u ^ (n - L) / Real.log u ^ (n - L)) *
              ((-1 : ℝ) ^ r * (2 * Real.pi) * (((r + 1 - 2).factorial : ℕ) : ℝ) /
                (u ^ (n - L) * u * Real.log u ^ 2)) *
              ((2 * Real.pi) ^ (L - 1) / Real.log u ^ (L - 1))
              = ((-1 : ℝ) ^ r * ((n.descFactorial L : ℝ) * (((r + 1 - 2).factorial : ℕ) : ℝ)) *
                  ((2 * Real.pi) ^ (n - L) * (2 * Real.pi) * (2 * Real.pi) ^ (L - 1)) *
                  u ^ (n - L)) /
                (u ^ (n - L) *
                  (u * (Real.log u ^ (n - L) * Real.log u ^ 2 * Real.log u ^ (L - 1)))) := by
                ring
          _ = (-1 : ℝ) ^ r * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
                (u * Real.log u ^ (n + 1)) := by
                rw [hfac_eq, hpow_pi, hpow_log]
                field_simp [hu_pos.ne', hlogu_ne]
      refine h123.congr' ?_ ?_
      · filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        rw [hlead_ident u hu_pos (by linarith)]
        congr 2
        ring
      · filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        rw [hlead_ident u hu_pos (by linarith)]
    have hterm_lo : (fun u : ℝ ↦
        iteratedDeriv L (fun t : ℝ ↦ t ^ n) (gram u) *
          iteratedDeriv (r + 1) gram u * deriv gram u ^ (L - 1) -
        (-1 : ℝ) ^ r * (n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1))) =o[atTop]
        (fun u : ℝ ↦ (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
          (u * Real.log u ^ (n + 1))) := by
      let B : ℝ → ℝ := fun u ↦ (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
        (u * Real.log u ^ (n + 1))
      have hA_O : (fun u : ℝ ↦ (-1 : ℝ) ^ r * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
          (u * Real.log u ^ (n + 1))) =O[atTop] B := by
        rw [isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [eventually_eight_le_log] with u ⟨hu_pos, hlogu8⟩
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [B]
        rw [abs_div, abs_div, abs_mul, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul, abs_of_pos (by positivity), abs_of_pos (by positivity),
          abs_of_pos (by positivity), abs_of_pos (by positivity), one_mul]
        refine div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ u * Real.log u ^ (n + 1))
        nlinarith [show (0 : ℝ) < (n.factorial : ℝ) * (2 * Real.pi) ^ n by positivity]
      have h1 := hterm_r.isBigO.trans_isLittleO (hA_O.mul_isLittleO isLittleO_llRatio_one)
      have h2 := hA_O.mul_isLittleO
        (isLittleO_llRatio_one.const_mul_left (((n - L : ℕ) + 2 + (L - 1 : ℕ) : ℝ)))
      refine (h1.add h2).congr' ?_ ?_
      · filter_upwards with u; ring
      · filter_upwards with u; ring
    have hfiber_card : (Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
        (S₂of c).card = 1 ∧ c.length = n + 1 - r).card = (n + 1).choose (r + 1) := by
      have hbij := subsetToOrderedFinpartition_bijective hr1 hrn
      have hcard_eq := Finset.card_bij
        (s := (Finset.univ : Finset {A : Finset (Fin (n + 1)) // A.card = r + 1}))
        (t := Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
          (S₂of c).card = 1 ∧ c.length = n + 1 - r)
        (fun p _ ↦ subsetToOrderedFinpartition hr1 hrn p.1 p.2)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbij.1 (Set.mem_univ p)⟩)
        (fun p₁ _ p₂ _ h ↦ hbij.2.1 (Set.mem_univ p₁) (Set.mem_univ p₂) h)
        (fun c hc ↦ by
          obtain ⟨p, _, hp⟩ := hbij.2.2 (Finset.mem_filter.mp hc).2
          exact ⟨p, Finset.mem_univ p, hp⟩)
      have huniv_pow :
          (Finset.univ.filter fun x : Finset (Fin (n + 1)) ↦ x.card = r + 1) =
            Finset.powersetCard (r + 1) Finset.univ := by
        ext x; simp
      rw [← hcard_eq, Finset.card_univ, Fintype.card_subtype, huniv_pow,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hfiber_val : ∀ u : ℝ, ∀ c ∈ Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
        (S₂of c).card = 1 ∧ c.length = n + 1 - r,
        iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
          ∏ j, iteratedDeriv (c.partSize j) gram u =
        iteratedDeriv L (fun t : ℝ ↦ t ^ n) (gram u) *
          iteratedDeriv (r + 1) gram u * deriv gram u ^ (L - 1) := by
      intro u c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨hS₂_card, hlen⟩
      obtain ⟨idx, hS₂_eq⟩ := Finset.card_eq_one.mp hS₂_card
      obtain ⟨_, hsum2⟩ := partition_part_counts c
      change ∑ j ∈ S₂of c, (c.partSize j - 1) = n + 1 - c.length at hsum2
      rw [hS₂_eq, Finset.sum_singleton, hlen] at hsum2
      have hidx_sz : c.partSize idx = r + 1 := by omega
      have hprod_eq : ∏ j : Fin c.length, iteratedDeriv (c.partSize j) gram u =
          iteratedDeriv (r + 1) gram u * deriv gram u ^ (L - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), hidx_sz]
        congr 1
        have herase_card : (Finset.univ.erase idx).card = L - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin,
            hlen]
        calc
          ∏ j ∈ Finset.univ.erase idx, iteratedDeriv (c.partSize j) gram u
              = ∏ _j ∈ Finset.univ.erase idx, deriv gram u := by
                refine Finset.prod_congr rfl fun j hj ↦ ?_
                have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
                have hnot : j ∉ S₂of c := by rw [hS₂_eq]; simp [hne]
                simp only [S₂of, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                have hj1 : c.partSize j = 1 := by have := c.partSize_pos j; omega
                rw [hj1, iteratedDeriv_one]
          _ = deriv gram u ^ (L - 1) := by rw [Finset.prod_const, herase_card]
      have hlen_term : iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) =
          iteratedDeriv L (fun t : ℝ ↦ t ^ n) (gram u) := by
        rw [hlen]
      rw [hlen_term, hprod_eq]
      ring
    have hscaled := (isBigO_refl
      (fun _ : ℝ ↦ (((n + 1).choose (r + 1) : ℕ) : ℝ)) atTop).mul_isLittleO hterm_lo
    have hrhs_O : (fun u : ℝ ↦ (((n + 1).choose (r + 1) : ℕ) : ℝ) *
        ((n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
          (u * Real.log u ^ (n + 1)))) =O[atTop]
        (fun u : ℝ ↦ (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
          (u * Real.log u ^ (n + 1))) :=
      isBigO_const_mul_self _ _ _
    refine (hscaled.trans_isBigO hrhs_O).congr' ?_ EventuallyEq.rfl
    filter_upwards with u
    rw [Finset.sum_congr rfl (hfiber_val u), Finset.sum_const, hfiber_card, nsmul_eq_mul]
    have hsign : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      ring
    rw [hsign]
    ring
  have hsum_dom : (fun u : ℝ ↦
      ∑ r ∈ Finset.Icc 1 n,
        ((∑ c ∈ Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
          (S₂of c).card = 1 ∧ c.length = n + 1 - r,
          iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
            ∏ j, iteratedDeriv (c.partSize j) gram u) -
        ((-1 : ℝ) ^ (r - 1) * (((n + 1).choose (r + 1) : ℕ) : ℝ)) *
          (-(n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1))))) =o[atTop]
      (fun u : ℝ ↦ (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
        (u * Real.log u ^ (n + 1))) := by
    refine (IsLittleO.sum hdom_r).congr' ?_ EventuallyEq.rfl
    filter_upwards with u
    simp only [Finset.sum_apply]
  have hsubdom_lo : (fun u : ℝ ↦ 1 / (u * Real.log u ^ (n + 2))) =o[atTop]
      (fun u : ℝ ↦ (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n /
        (u * Real.log u ^ (n + 1))) := by
    rw [isLittleO_iff]
    intro ε hε
    let C : ℝ := (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n
    have hC_pos : 0 < C := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      dsimp [C]; positivity
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / (ε * C)),
      eventually_eight_le_log] with u hlog ⟨hu_pos, hlogu8⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have h1 : 1 ≤ ε * C * Real.log u := by
      have := (div_le_iff₀' (mul_pos hε hC_pos)).mp hlog
      linarith
    have hpow : Real.log u ^ (n + 2) = Real.log u ^ (n + 1) * Real.log u := by
      rw [pow_succ]
    rw [hpow, ← mul_assoc u]
    calc
      1 / (u * Real.log u ^ (n + 1) * Real.log u)
          ≤ (ε * C * Real.log u) / (u * Real.log u ^ (n + 1) * Real.log u) :=
            div_le_div_of_nonneg_right h1 (by positivity)
      _ = ε * (C / (u * Real.log u ^ (n + 1))) := by
            field_simp [hu_pos.ne', (by linarith : Real.log u ≠ 0)]
  have htot := (hsubdom_bigO.trans_isLittleO hsubdom_lo).add hsum_dom
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop gramThreshold] with u hu
  have hcomp : (fun v : ℝ ↦ gram v ^ n) = (fun t : ℝ ↦ t ^ n) ∘ gram := rfl
  rw [hcomp, iteratedDeriv_comp_eq_sum_orderedFinpartition
    (g := fun t : ℝ ↦ t ^ n) (f := gram)
    ((contDiff_id.pow n).contDiffAt) (contDiffOn_gram.contDiffAt (Ioi_mem_nhds hu))
    (WithTop.coe_le_coe.mpr le_top)]
  let F : OrderedFinpartition (n + 1) → ℝ := fun c ↦
    iteratedDeriv c.length (fun t : ℝ ↦ t ^ n) (gram u) *
      ∏ j, iteratedDeriv (c.partSize j) gram u
  have hatom_zero : F (OrderedFinpartition.atomic (n + 1)) = 0 := by
    have hlen_atom : iteratedDeriv (OrderedFinpartition.atomic (n + 1)).length
        (fun t : ℝ ↦ t ^ n) (gram u) = 0 := by
      rw [OrderedFinpartition.atomic_length, iteratedDeriv_pow_id,
        Nat.descFactorial_of_lt (Nat.lt_succ_self n)]
      simp
    change iteratedDeriv (OrderedFinpartition.atomic (n + 1)).length
        (fun t : ℝ ↦ t ^ n) (gram u) *
      ∏ j, iteratedDeriv ((OrderedFinpartition.atomic (n + 1)).partSize j) gram u = 0
    rw [hlen_atom, zero_mul]
  let P_sub := Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
    c.length ≤ n ∧ 2 ≤ (S₂of c).card
  let P_dom := (Finset.Icc 1 n).biUnion fun r ↦
    Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
      (S₂of c).card = 1 ∧ c.length = n + 1 - r
  have huniv_eq : (Finset.univ : Finset (OrderedFinpartition (n + 1))) =
      insert (OrderedFinpartition.atomic (n + 1)) (P_sub ∪ P_dom) := by
    ext c
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_union, P_sub, P_dom,
      Finset.mem_filter, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    by_cases hlen : c.length = n + 1
    · left; exact orderedFinpartition_eq_atomic hlen
    · right
      have hLn : c.length ≤ n := by have := c.length_le; omega
      have hL1 : 1 ≤ c.length := c.length_pos (Nat.succ_pos n)
      obtain ⟨hcard, _⟩ := partition_part_counts c
      have hS₂_pos : 1 ≤ (S₂of c).card := by
        by_contra h0
        push Not at h0
        have hS₂0 : (S₂of c).card = 0 := by omega
        dsimp only [S₂of] at hS₂0
        have hS₁ : (Finset.univ.filter fun j : Fin c.length ↦ c.partSize j = 1) =
            Finset.univ := by
          apply Finset.eq_univ_of_card; rw [Fintype.card_fin]; omega
        have hsum := orderedFinpartition_sum_partSize c
        have hall1 : ∑ j : Fin c.length, c.partSize j = c.length := by
          calc
            ∑ j : Fin c.length, c.partSize j = ∑ _j : Fin c.length, 1 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : j ∈ Finset.univ.filter fun j : Fin c.length ↦ c.partSize j = 1 := by
                rw [hS₁]; exact Finset.mem_univ j
              exact (Finset.mem_filter.mp hj).2
            _ = c.length := by simp
        omega
      rcases eq_or_lt_of_le hS₂_pos with h1 | h2
      · right
        refine ⟨n + 1 - c.length, ⟨by omega, by omega⟩, h1.symm, by omega⟩
      · left
        exact ⟨hLn, h2⟩
  have hnot_mem_atom : OrderedFinpartition.atomic (n + 1) ∉ P_sub ∪ P_dom := by
    simp only [Finset.mem_union, P_sub, P_dom, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, OrderedFinpartition.atomic_length]
    omega
  have hdisj_sub_dom : Disjoint P_sub P_dom := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [P_sub, P_dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc] at hc1 hc2
    rcases hc2 with ⟨r, _, h1, _⟩
    omega
  have hpairwise : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint fun r ↦
      Finset.univ.filter fun c : OrderedFinpartition (n + 1) ↦
        (S₂of c).card = 1 ∧ c.length = n + 1 - r := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    omega
  have huniv_sum : ∑ c : OrderedFinpartition (n + 1), F c =
      F (OrderedFinpartition.atomic (n + 1)) + ∑ x ∈ P_sub ∪ P_dom, F x := by
    rw [huniv_eq, Finset.sum_insert hnot_mem_atom]
  rw [huniv_sum, hatom_zero, zero_add,
    Finset.sum_union hdisj_sub_dom, Finset.sum_biUnion hpairwise]
  have hconst_sum : ∑ r ∈ Finset.Icc 1 n,
      ((-1 : ℝ) ^ (r - 1) * (((n + 1).choose (r + 1) : ℕ) : ℝ)) *
        (-(n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1))) =
      -(n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1)) := by
    rw [← Finset.sum_mul, alternating_sum_choose_eq]
    ring
  dsimp only [F, P_sub]
  rw [← hconst_sum, add_sub_assoc, ← Finset.sum_sub_distrib]

/-- For every $n \ge 1$, the $(n+1)$-st derivative of $t_u^n$ is eventually strictly negative
as $u \to +\infty$. -/
theorem eventually_iteratedDeriv_gram_pow_succ_neg {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ u in atTop, iteratedDeriv (n + 1) (fun v : ℝ ↦ gram v ^ n) u < 0 := by
  have hlo := (isLittleO_iteratedDeriv_gram_pow_succ hn).def (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlo, eventually_eight_le_log] with u hu ⟨hu_pos, hlogu8⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let M : ℝ := (n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hM_pos] at hu
  have habs := (abs_le.mp hu).2
  have hneg_eq : -(n : ℝ) * (n.factorial : ℝ) * (2 * Real.pi) ^ n / (u * Real.log u ^ (n + 1)) =
      -M := by dsimp [M]; ring
  rw [hneg_eq] at habs
  linarith

end

end Papers.arxiv_2610_17349
