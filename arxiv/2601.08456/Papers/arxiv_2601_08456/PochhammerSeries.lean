module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Divergent series in Gauss's
   diary and their extensions", arXiv:2601.08456, https://arxiv.org/abs/2601.08456. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08456.Defs
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Extended $q$-Pochhammer Series, Muir--Rogers Continued Fractions, and Theorem 2

Formalization of the second group of series from Kiyoshi Sogo, *Divergent series in Gauss's diary
and their extensions* (`arXiv:2601.08456`), under standard Lean axioms: Gauss's Entry 7 second
formula (`gauss2_terms_two`, `gauss2CF_numerators_two`) and divergence of
$\sum_{n=0}^\infty (q; q)_n$; parameter matching between `pochhammerSCF`
and `GenContFract.ramanujanCF` (and the Rogers--Ramanujan specialization); Heine evaluations of
$G_0$ and $G_1$, convergence of `pochhammerSCF`/`pochhammerCF`, the formal Muir--Rogers Stieltjes
identity over any commutative ring, explicit series formulas (with the sharp repair of the
intermediate exponent for $G_1$), and $\kappa = 1, 2, 3$ specializations; Theorem 2 (summability,
$p = q^{-1}$ inversion, identities for $\lVert q \rVert < 1$ and $\lVert q \rVert > 1$, divergence
at $\kappa = 1$, and analyticity); $\kappa \to \infty$ asymptotics; and an explicit counterexample
to the misprinted intermediate exponent in $G_1$ plus a non-vacuity witness on $\mathbb{C}$ and
$\mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2601_08456

/-! ### Private Helpers -/

private lemma norm_pow_lt_one_of_pos {𝕜 : Type*} [NormedField 𝕜] {κ : ℕ} (hκ : 1 ≤ κ)
    {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ κ‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

private lemma norm_mul_lt_one_of_lt_one {𝕜 : Type*} [NormedField 𝕜] {a b : 𝕜}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a) hb.le) ha

private lemma mul_pow_ne_one_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) : a * q ^ k ≠ 1 := fun h ↦ by
  have h1 : ‖a * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)) ha
  rw [h, norm_one] at h1; exact lt_irrefl 1 h1

private lemma qPochhammer_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {a q : 𝕜}
    (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ mul_pow_ne_one_of_norm_lt_one ha hq k

private lemma one_sub_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) : 1 - q ≠ 0 := fun h ↦ by
  have : q = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hq; exact lt_irrefl 1 hq

private lemma tri_eq_pred_add (n : ℕ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1))
    rw [Nat.add_sub_cancel] at ht ⊢
    rw [ht, Nat.mul_div_right _ (by decide),
      show (m + 1) * (m + 1 + 1) = 2 * (t + (m + 1)) by linarith, Nat.mul_div_right _ (by decide)]

private lemma prod_neg_add_mul_pow {R : Type*} [CommRing R] (u q Q : R) (n : ℕ) :
    ∏ k ∈ Finset.range n, (-u + u * q * Q ^ k) =
      (-1 : R) ^ n * u ^ n * TauCeti.qPochhammer q Q n := by
  rw [TauCeti.qPochhammer_def, show (-1 : R) ^ n = ∏ _k ∈ Finset.range n, (-1 : R) by simp,
    show u ^ n = ∏ _k ∈ Finset.range n, u by simp, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by ring

private lemma tendsto_finset_prod' {α β ι : Type*} [CommMonoid β] [TopologicalSpace β]
    [ContinuousMul β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma neBot_nhdsWithin_compl_zero {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_seq_limit]
  exact ⟨fun n ↦ q ^ (n + 1), fun n ↦ pow_ne_zero (n + 1) hq0,
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1)⟩

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := hf0 a (Finset.mem_insert_self a s); have ha1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    calc 1 - (f a + ∑ i ∈ s, f i) ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by
            nlinarith [Finset.sum_nonneg hs0]
      _ ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
          mul_le_mul_of_nonneg_left (ih hs0 fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
            (sub_nonneg.mpr ha1)

private lemma real_qPochhammer_antitone {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : Antitone (TauCeti.qPochhammer a q) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [TauCeti.qPochhammer_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg ha0 (pow_nonneg hq0 n)] : 1 - a * q ^ n ≤ 1)
      (TauCeti.qPochhammer_pos ha1 hq0 hq1.le n).le

private lemma qPochhammerInf_real_pos {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : 0 < TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have ha : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0]
  exact lt_of_le_of_ne
    (ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq a) fun n ↦
      (TauCeti.qPochhammer_pos ha1 hq0 hq1.le n).le)
    (Ne.symm (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha))

private lemma qPochhammerInf_le_norm_qPochhammer {𝕜 : Type*} [NormedField 𝕜]
    {a q : 𝕜} {r s : ℝ} (ha : ‖a‖ ≤ r) (hq : ‖q‖ ≤ s) (hr : r < 1) (hs : s < 1) (n : ℕ) :
    TauCeti.qPochhammerInf r s ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg a) ha
  have hs0 : 0 ≤ s := le_trans (norm_nonneg q) hq
  have hs_norm : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs0]
  refine (le_of_tendsto (TauCeti.tendsto_qPochhammer hs_norm r) (Filter.eventually_atTop.mpr
    ⟨n, fun _ hm ↦ real_qPochhammer_antitone hr0 hr hs0 hs hm⟩)).trans ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · linarith [show r * s ^ k ≤ r by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pow_le_one₀ hs0 hs.le) hr0]
  · have h1 : ‖a * q ^ k‖ ≤ r * s ^ k := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg q) hq k) (pow_nonneg (norm_nonneg q) k) hr0
    have h2 : 1 - ‖a * q ^ k‖ ≤ ‖1 - a * q ^ k‖ := by
      have := norm_sub_norm_le (1 : 𝕜) (a * q ^ k); rwa [norm_one] at this
    linarith

/-! ### 1. Gauss's Entry 7 Second Formula and Divergence of Problem 2 -/

/-- Explicit initial values of $(2; 2)_n$ for $n = 0, 1, 2, 3, 4$, matching the terms
$1, -1, 1 \cdot 3, -1 \cdot 3 \cdot 7, 1 \cdot 3 \cdot 7 \cdot 15$ in Gauss's Entry 7
second formula. -/
theorem gauss2_terms_two :
    TauCeti.qPochhammer (2 : ℤ) 2 0 = 1 ∧ TauCeti.qPochhammer (2 : ℤ) 2 1 = -1 ∧
    TauCeti.qPochhammer (2 : ℤ) 2 2 = 3 ∧ TauCeti.qPochhammer (2 : ℤ) 2 3 = -21 ∧
    TauCeti.qPochhammer (2 : ℤ) 2 4 = 315 := by
  simp [TauCeti.qPochhammer_def, Finset.prod_range_succ]

/-- Explicit initial partial numerators of Gauss's second Entry 7 continued fraction at $q = 2$,
yielding $1, 1, 2, 6, 12, 28$. -/
theorem gauss2CF_numerators_two :
    (gauss2CF (2 : ℤ)).s.get? 0 = some ⟨1, 1⟩ ∧ (gauss2CF (2 : ℤ)).s.get? 1 = some ⟨1, 1⟩ ∧
    (gauss2CF (2 : ℤ)).s.get? 2 = some ⟨2, 1⟩ ∧ (gauss2CF (2 : ℤ)).s.get? 3 = some ⟨6, 1⟩ ∧
    (gauss2CF (2 : ℤ)).s.get? 4 = some ⟨12, 1⟩ ∧ (gauss2CF (2 : ℤ)).s.get? 5 = some ⟨28, 1⟩ := by
  simp only [gauss2CF_def, pochhammerSCF_def, GenContFract.stieltjesCF_s_get?_zero,
    GenContFract.stieltjesCF_s_get?_succ, mul_one, pochhammerSCoeff_zero]
  exact ⟨trivial, by simp [pochhammerSCoeff_two_mul_add_one 1 (2 : ℤ) 0],
    by simp [pochhammerSCoeff_two_mul_succ 1 (2 : ℤ) 0],
    by simp [pochhammerSCoeff_two_mul_add_one 1 (2 : ℤ) 1],
    by simp [pochhammerSCoeff_two_mul_succ 1 (2 : ℤ) 1],
    by simp [pochhammerSCoeff_two_mul_add_one 1 (2 : ℤ) 2]⟩

/-- Divergence of $\sum_{n=0}^\infty (q; q)_n$ for $\lVert q \rVert < 1$: the terms converge to
the nonzero infinite product $(q; q)_\infty \ne 0$. -/
theorem not_summable_gaussPochhammer_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ¬ Summable (fun n : ℕ ↦ TauCeti.qPochhammer q q n) := fun hsum ↦
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    (tendsto_nhds_unique (TauCeti.tendsto_qPochhammer hq q) hsum.tendsto_atTop_zero)

/-- Divergence of $\sum_{n=0}^\infty (q; q)_n$ for every real $q > 1$ (specializing to $q = 2$
for Gauss's second Entry 7 series). -/
theorem not_summable_gaussPochhammer_of_one_lt {q : ℝ} (hq : 1 < q) :
    ¬ Summable (fun n : ℕ ↦ TauCeti.qPochhammer q q n) := fun hsum ↦ by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (2 : ℝ))
  have hpos : 0 < ‖TauCeti.qPochhammer q q N‖ := norm_pos_iff.mpr
    (TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦
      ne_of_gt (by nlinarith [one_le_pow₀ (a := q) hq.le (n := k)]))
  have hge : ∀ m, ‖TauCeti.qPochhammer q q N‖ ≤ ‖TauCeti.qPochhammer q q (N + m)‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, TauCeti.qPochhammer_succ, norm_mul]
      have hfac : 1 ≤ ‖1 - q * q ^ (N + m)‖ := by
        have hqge : 2 ≤ q * q ^ (N + m) := by rw [← pow_succ']; exact hN (N + m + 1) (by omega)
        rw [Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
      simpa only [mul_one] using mul_le_mul ih hfac zero_le_one (norm_nonneg _)
  linarith [ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero)
    (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hge m⟩)]

/-! ### 2. Parameter Matching with Ramanujan's Continued Fraction -/

private lemma genContFract_ext {K : Type*} {g₁ g₂ : GenContFract K}
    (hh : g₁.h = g₂.h) (hs : ∀ n : ℕ, g₁.s.get? n = g₂.s.get? n) : g₁ = g₂ := by
  cases g₁; cases g₂; congr 1; exact Stream'.Seq.ext hs

/-- Exact identification of the two-variable Stieltjes continued fraction `pochhammerSCF` with
Ramanujan's continued fraction `GenContFract.ramanujanCF` at base $Q = q^\kappa$ and parameters
$a = -x / q^\kappa$, $\lambda = q x / q^\kappa$, $b = -q x / q^\kappa$. -/
theorem pochhammerSCF_eq_ramanujanCF {K : Type*} [Field K] (κ : ℕ)
    {q : K} (hq0 : q ≠ 0) (x : K) :
    pochhammerSCF κ q x =
      GenContFract.ramanujanCF (-(x / q ^ κ)) (q * x / q ^ κ) (-(q * x / q ^ κ)) (q ^ κ) := by
  have hQ0 : q ^ κ ≠ 0 := pow_ne_zero κ hq0
  refine genContFract_ext
    (by rw [pochhammerSCF_def, GenContFract.stieltjesCF_h, GenContFract.ramanujanCF_h]) fun n ↦ ?_
  rw [pochhammerSCF_def, GenContFract.ramanujanCF_s_get?]
  rcases n with _ | n
  · simp [GenContFract.stieltjesCF_s_get?_zero, pochhammerSCoeff_zero,
      GenContFract.ramanujanCFCoeff_zero]
  · rw [GenContFract.stieltjesCF_s_get?_succ]
    refine congrArg some (congrArg (fun a ↦ GenContFract.Pair.mk a 1) ?_)
    rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩
    · rcases m with _ | m
      · omega
      · rw [hm, pochhammerSCoeff_two_mul_succ, GenContFract.ramanujanCFCoeff_two_mul_succ,
          show (q ^ κ) ^ (m + 1) = q ^ (κ * m) * q ^ κ by rw [pow_succ, ← pow_mul],
          show (q ^ κ) ^ (2 * (m + 1)) = q ^ (κ * m) * q ^ (κ * (m + 1)) * q ^ κ by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring]
        field_simp [hQ0]; ring
    · rw [hm, pochhammerSCoeff_two_mul_add_one, GenContFract.ramanujanCFCoeff_two_mul_add_one,
        show (q ^ κ) ^ (m + 1) = q ^ (κ * m) * q ^ κ by rw [pow_succ, ← pow_mul],
        show (q ^ κ) ^ (2 * m + 1) = q ^ (κ * m) * q ^ (κ * m) * q ^ κ by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring]
      field_simp [hQ0]; rw [pow_succ]; ring

/-- Specialization of `pochhammerSCF_eq_ramanujanCF` at $x = q$, matching `pochhammerCF` with
Ramanujan's continued fraction at $Q = q^\kappa$, $a = -q / q^\kappa$, $\lambda = q^2 / q^\kappa$,
$b = -q^2 / q^\kappa$. -/
theorem pochhammerCF_eq_ramanujanCF {K : Type*} [Field K] (κ : ℕ) {q : K} (hq0 : q ≠ 0) :
    pochhammerCF κ q =
      GenContFract.ramanujanCF (-(q / q ^ κ)) (q ^ 2 / q ^ κ) (-(q ^ 2 / q ^ κ)) (q ^ κ) := by
  rw [pochhammerCF_def, pochhammerSCF_eq_ramanujanCF κ hq0 q, sq]

/-- Specialization of Ramanujan's continued fraction at $(a, \lambda, b) = (0, 1, 0)$ to the
classical Rogers--Ramanujan continued fraction over $\mathbb{C}$ for $\lVert q \rVert < 1$. -/
theorem rogersRamanujan_from_ramanujanCF {q : ℂ} (hq : ‖q‖ < 1) :
    Filter.Tendsto (GenContFract.ramanujanCF (0 : ℂ) 1 0 q).convs Filter.atTop
      (nhds ((∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) /
        (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n))) := by
  have hGne : QCalculus.ramanujanG (0 : ℂ) 1 0 q ≠ 0 := by
    rw [QCalculus.ramanujanG_zero_one_zero, QCalculus.rogersRamanujan_first hq]
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos (by decide) hq
    exact inv_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos (by decide) hq)))
  simpa only [zero_mul, one_mul, QCalculus.ramanujanG_zero_one_zero,
    QCalculus.ramanujanG_zero_self_zero] using
    GenContFract.tendsto_convs_ramanujanCF (0 : ℂ) 1 hq (fun _ ↦ by simp) hGne

/-! ### 3. Heine Evaluations, Continued-Fraction Convergence, and Formal S-Fraction -/

section HeineAndCF

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma phi21_one_left (b c q z : 𝕜) : QCalculus.phi21 1 b c q z = 1 := by
  rw [QCalculus.phi21_eq_tsum, tsum_eq_single 0]; · simp
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [TauCeti.qPochhammer_one_left_succ]

omit [CompleteSpace 𝕜] in
private lemma ramanujanG_zero_params (q : 𝕜) : QCalculus.ramanujanG 0 0 0 q = 1 := by
  rw [QCalculus.ramanujanG_def, tsum_eq_single 0]; · simp
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp

omit [CompleteSpace 𝕜] in
private lemma tendsto_heine_prefactor {q x Q : 𝕜} (hQ : ‖Q‖ < 1) (hqx : ‖q * x‖ < 1) :
    Filter.Tendsto
      (fun τ : 𝕜 ↦ (TauCeti.qPochhammerInf x Q * TauCeti.qPochhammerInf (q * τ) Q) /
        (TauCeti.qPochhammerInf (q * x) Q * TauCeti.qPochhammerInf τ Q))
      (nhdsWithin 0 {(0 : 𝕜)}ᶜ)
      (nhds (TauCeti.qPochhammerInf x Q / TauCeti.qPochhammerInf (q * x) Q)) := by
  have hid : Filter.Tendsto (fun τ : 𝕜 ↦ τ) (nhdsWithin 0 {(0 : 𝕜)}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have h1 := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hQ
    (by simpa only [mul_zero] using hid.const_mul q)
  have h2 := TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hQ hid
  have hden_ne : TauCeti.qPochhammerInf (q * x) Q * 1 ≠ 0 := by
    rw [mul_one]; exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hqx
  have hdiv : Filter.Tendsto
      (fun τ : 𝕜 ↦ (TauCeti.qPochhammerInf x Q * TauCeti.qPochhammerInf (q * τ) Q) /
        (TauCeti.qPochhammerInf (q * x) Q * TauCeti.qPochhammerInf τ Q))
      (nhdsWithin 0 {(0 : 𝕜)}ᶜ)
      (nhds ((TauCeti.qPochhammerInf x Q * 1) / (TauCeti.qPochhammerInf (q * x) Q * 1))) :=
    (h1.const_mul (TauCeti.qPochhammerInf x Q)).div
      (h2.const_mul (TauCeti.qPochhammerInf (q * x) Q)) hden_ne
  simpa only [mul_one] using hdiv

/-- Heine evaluation of Ramanujan's denominator series $G_0$ for $(q, x)$ and $\kappa \ge 1$:
$G(-x / q^\kappa, q x / q^\kappa; -q x / q^\kappa, q^\kappa) =
(x; q^\kappa)_\infty / (q x; q^\kappa)_\infty$. -/
theorem ramanujanG_pochhammer_G0 {κ : ℕ} (hκ : 1 ≤ κ) {q x : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : ‖x‖ < 1) :
    QCalculus.ramanujanG (-(x / q ^ κ)) (q * x / q ^ κ) (-(q * x / q ^ κ)) (q ^ κ) =
      TauCeti.qPochhammerInf x (q ^ κ) / TauCeti.qPochhammerInf (q * x) (q ^ κ) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [ramanujanG_zero_params]
  set Q : 𝕜 := q ^ κ
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hκ hq; have hQ0 : Q ≠ 0 := pow_ne_zero κ hq0
  have _ : (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ).NeBot := neBot_nhdsWithin_compl_zero hq hq0
  set a : 𝕜 := -(x / Q); set lam : 𝕜 := q * x / Q; set b : 𝕜 := -(q * x / Q)
  have hqx_norm : ‖q * x‖ < 1 := norm_mul_lt_one_of_lt_one hq hx
  have hbq : -b * Q = q * x := by simp only [b, neg_neg]; exact div_mul_cancel₀ _ hQ0
  have haq : -a * Q = x := by simp only [a, neg_neg]; exact div_mul_cancel₀ _ hQ0
  have hlama : -lam / a = q := by simp only [a, lam]; field_simp [hQ0, hx0]
  have hlim1 := QCalculus.tendsto_phi21_ramanujanG (a := a) lam (b := b) (q := Q) hQ
    (neg_ne_zero.mpr (div_ne_zero hx0 hQ0))
    (by rw [hbq]; exact mul_pow_ne_one_of_norm_lt_one hqx_norm hQ)
  refine tendsto_nhds_unique hlim1 ((tendsto_heine_prefactor hQ hqx_norm).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one),
    self_mem_nhdsWithin] with τ hτ hτ0
  have hτ_norm : ‖τ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hτ
  have hτne : τ ≠ 0 := hτ0
  rw [haq, hlama, hbq]
  have hheine := QCalculus.heine_second_transform (x / τ) (b := q) (c := q * x) (q := Q)
    (z := τ) hQ hτ_norm hq hq0 (by rwa [mul_div_cancel_left₀ x hq0]) (mul_ne_zero hq0 hx0)
    (mul_pow_ne_one_of_norm_lt_one hqx_norm hQ)
    (fun k ↦ by rw [div_mul_cancel₀ x hτne]; exact mul_pow_ne_one_of_norm_lt_one hx hQ k)
  rw [mul_div_cancel_left₀ x hq0,
    show x / τ * q * τ / (q * x) = 1 by field_simp [hτne, hq0, hx0],
    phi21_one_left, mul_one] at hheine
  exact hheine.symm

private lemma tendsto_phi21_Q_left {κ : ℕ} (hκ : 1 ≤ κ) {q x : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    Filter.Tendsto (fun τ : 𝕜 ↦ QCalculus.phi21 (q ^ κ) q (q * τ) (q ^ κ) x)
      (nhdsWithin 0 {(0 : 𝕜)}ᶜ) (nhds (pochhammerPowerSeries κ q x)) := by
  set Q : 𝕜 := q ^ κ; have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hκ hq
  let δ : ℝ := (1 - ‖Q‖) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hQ)
  have hδ_lt : δ < 1 := by dsimp only [δ]; linarith [norm_nonneg Q]
  have hinf_pos := qPochhammerInf_real_pos hδ_pos.le hδ_lt (norm_nonneg Q) hQ
  let C : ℝ := Real.exp (‖q‖ / (1 - ‖Q‖)) / TauCeti.qPochhammerInf δ ‖Q‖
  have hterm_eq : ∀ τ : 𝕜, QCalculus.phi21 Q q (q * τ) Q x =
      ∑' n : ℕ, TauCeti.qPochhammer q Q n / TauCeti.qPochhammer (q * τ) Q n * x ^ n := fun τ ↦ by
    rw [QCalculus.phi21_eq_tsum]
    exact tsum_congr fun n ↦ by
      rw [mul_div_mul_left _ _ (qPochhammer_ne_zero_of_norm_lt_one hQ hQ n)]
  simp_rw [hterm_eq, pochhammerPowerSeries_def]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C) (fun n ↦ ?_) ?_
  · have hid : Filter.Tendsto (fun τ : 𝕜 ↦ τ) (nhdsWithin 0 {(0 : 𝕜)}ᶜ) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have hden : Filter.Tendsto (fun τ : 𝕜 ↦ TauCeti.qPochhammer (q * τ) Q n)
        (nhdsWithin 0 {(0 : 𝕜)}ᶜ) (nhds 1) := by
      simp_rw [TauCeti.qPochhammer_def]
      simpa only [Finset.prod_const_one] using
        tendsto_finset_prod' (β := 𝕜) (Finset.range n) (b := fun _ ↦ (1 : 𝕜)) fun k _ ↦ by
          simpa only [mul_zero, zero_mul, sub_zero] using
            tendsto_const_nhds.sub ((hid.const_mul q).mul_const (Q ^ k))
    have hdiv : Filter.Tendsto
        (fun τ : 𝕜 ↦ TauCeti.qPochhammer q Q n / TauCeti.qPochhammer (q * τ) Q n * x ^ n)
        (nhdsWithin 0 {(0 : 𝕜)}ᶜ) (nhds (TauCeti.qPochhammer q Q n / 1 * x ^ n)) :=
      (tendsto_const_nhds.div hden one_ne_zero).mul_const (x ^ n)
    simpa only [div_one] using hdiv
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hδ_pos)] with τ hτ n
    have hτ_norm : ‖τ‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hτ
    have hqτ : ‖q * τ‖ ≤ δ := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul hq.le hτ_norm.le (norm_nonneg τ) zero_le_one
    have hden_lb := qPochhammerInf_le_norm_qPochhammer hqτ le_rfl hδ_lt hQ n
    have hnum_ub := QCalculus.norm_qPochhammer_le_exp q hQ n
    rw [norm_mul, norm_div, norm_pow]; dsimp only [C]; gcongr

/-- Heine evaluation of Ramanujan's numerator series $G_1$ for general $(q, x)$ and $\kappa \ge 1$:
$G(-x, q x; -q x / q^\kappa, q^\kappa) =
\frac{(x; q^\kappa)_\infty}{(q x; q^\kappa)_\infty} S_\kappa^{(2)}(x)$. -/
theorem ramanujanG_pochhammer_G1_eq_mul_powerSeries {κ : ℕ} (hκ : 1 ≤ κ) {q x : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : ‖x‖ < 1) :
    QCalculus.ramanujanG (-(x / q ^ κ) * q ^ κ) (q * x / q ^ κ * q ^ κ)
        (-(q * x / q ^ κ)) (q ^ κ) =
      (TauCeti.qPochhammerInf x (q ^ κ) / TauCeti.qPochhammerInf (q * x) (q ^ κ)) *
        pochhammerPowerSeries κ q x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [zero_div, neg_zero, zero_mul, ramanujanG_zero_params, mul_zero,
      TauCeti.qPochhammerInf_zero_left, div_one, one_mul, pochhammerPowerSeries_def]
    rw [tsum_eq_single 0]; · simp
    · intro n hn; simp [zero_pow hn]
  set Q : 𝕜 := q ^ κ
  have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hκ hq; have hQ0 : Q ≠ 0 := pow_ne_zero κ hq0
  have _ : (nhdsWithin (0 : 𝕜) {(0 : 𝕜)}ᶜ).NeBot := neBot_nhdsWithin_compl_zero hq hq0
  set a₁ : 𝕜 := -(x / Q) * Q; set lam₁ : 𝕜 := q * x / Q * Q; set b : 𝕜 := -(q * x / Q)
  have ha₁_eq : a₁ = -x := by simp only [a₁, neg_mul]; rw [div_mul_cancel₀ x hQ0]
  have hlam₁_eq : lam₁ = q * x := div_mul_cancel₀ (q * x) hQ0
  have hqx_norm : ‖q * x‖ < 1 := norm_mul_lt_one_of_lt_one hq hx
  have hxQ_norm : ‖x * Q‖ < 1 := norm_mul_lt_one_of_lt_one hx hQ
  have hbq : -b * Q = q * x := by simp only [b, neg_neg]; exact div_mul_cancel₀ _ hQ0
  have ha₁q : -a₁ * Q = x * Q := by rw [ha₁_eq, neg_neg]
  have hlam₁a₁ : -lam₁ / a₁ = q := by rw [ha₁_eq, hlam₁_eq]; field_simp [hx0]
  have hlim1 := QCalculus.tendsto_phi21_ramanujanG (a := a₁) lam₁ (b := b) (q := Q) hQ
    (by rw [ha₁_eq]; exact neg_ne_zero.mpr hx0)
    (by rw [hbq]; exact mul_pow_ne_one_of_norm_lt_one hqx_norm hQ)
  refine tendsto_nhds_unique hlim1
    (((tendsto_heine_prefactor hQ hqx_norm).mul (tendsto_phi21_Q_left hκ hq hx)).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one),
    self_mem_nhdsWithin] with τ hτ hτ0
  have hτ_norm : ‖τ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hτ
  have hτne : τ ≠ 0 := hτ0
  rw [ha₁q, hlam₁a₁, hbq]
  have hheine := QCalculus.heine_second_transform (x * Q / τ) (b := q) (c := q * x) (q := Q)
    (z := τ) hQ hτ_norm hq hq0 (by rwa [mul_div_cancel_left₀ x hq0]) (mul_ne_zero hq0 hx0)
    (mul_pow_ne_one_of_norm_lt_one hqx_norm hQ) fun k ↦ by
      rw [div_mul_cancel₀ (x * Q) hτne]; exact mul_pow_ne_one_of_norm_lt_one hxQ_norm hQ k
  rw [mul_div_cancel_left₀ x hq0,
    show x * Q / τ * q * τ / (q * x) = Q by field_simp [hτne, hq0, hx0]] at hheine
  exact hheine.symm

private lemma pochhammerSCoeff_zero_right {R : Type*} [CommRing R] {κ : ℕ} (hκ : 1 ≤ κ) :
    ∀ n : ℕ, pochhammerSCoeff κ (0 : R) (n + 2) = 0 := fun n ↦ by
  rcases Nat.even_or_odd' (n + 2) with ⟨m, hm | hm⟩
  · rcases m with _ | m
    · omega
    · rw [hm, pochhammerSCoeff_two_mul_succ, zero_pow (by omega), zero_mul]
  · rcases m with _ | m
    · omega
    · rw [hm, pochhammerSCoeff_two_mul_add_one, zero_pow (by positivity), zero_mul]

/-- Convergence of the two-variable Stieltjes continued fraction `pochhammerSCF κ q x` to
$S_\kappa^{(2)}(x) = \sum_{n=0}^\infty (q; q^\kappa)_n x^n$ over any complete normed field `𝕜`
for $\kappa \ge 1$, $\lVert q \rVert < 1$, and $\lVert x \rVert < 1$. -/
theorem tendsto_convs_pochhammerSCF {κ : ℕ} (hκ : 1 ≤ κ) {q x : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) :
    Filter.Tendsto (pochhammerSCF κ q x).convs Filter.atTop
      (nhds (pochhammerPowerSeries κ q x)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hps : pochhammerPowerSeries κ (0 : 𝕜) x = (1 - x)⁻¹ := by
      rw [pochhammerPowerSeries_def]
      simpa only [TauCeti.qPochhammer_zero_left, one_mul] using tsum_geometric_of_norm_lt_one hx
    have hnum : ∀ k : ℕ, (pochhammerSCF κ (0 : 𝕜) x).nums (k + 1) = 1 := fun k ↦ by
      induction k with
      | zero => simp [pochhammerSCF_def, GenContFract.stieltjesCF_nums,
          GenContFract.stieltjesNumPoly_one]
      | succ k ih =>
        rw [pochhammerSCF_def, GenContFract.stieltjesCF_nums, GenContFract.stieltjesNumPoly_add_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rcases k with _ | k
        · simp [GenContFract.stieltjesNumPoly_one, GenContFract.stieltjesNumPoly_zero]
        · rw [pochhammerSCoeff_zero_right hκ k, zero_mul, zero_mul, sub_zero]
          simpa only [pochhammerSCF_def, GenContFract.stieltjesCF_nums] using ih
    have hden : ∀ k : ℕ, (pochhammerSCF κ (0 : 𝕜) x).dens (k + 2) = 1 - x := fun k ↦ by
      induction k with
      | zero =>
        have he1 : pochhammerSCoeff κ (0 : 𝕜) 1 = 1 := by
          simpa [zero_pow (by omega : κ * 0 + 1 ≠ 0)] using
            pochhammerSCoeff_two_mul_add_one κ (0 : 𝕜) 0
        simp [pochhammerSCF_def, GenContFract.stieltjesCF_dens,
          GenContFract.stieltjesDenPoly_add_two, GenContFract.stieltjesDenPoly_one,
          GenContFract.stieltjesDenPoly_zero, he1]
      | succ k ih =>
        rw [pochhammerSCF_def, GenContFract.stieltjesCF_dens, GenContFract.stieltjesDenPoly_add_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          pochhammerSCoeff_zero_right hκ k, zero_mul, sub_zero]
        simpa only [pochhammerSCF_def, GenContFract.stieltjesCF_dens] using ih
    rw [hps]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change (1 - x)⁻¹ = (pochhammerSCF κ (0 : 𝕜) x).nums (k + 2) /
      (pochhammerSCF κ (0 : 𝕜) x).dens (k + 2)
    rw [hnum (k + 1), hden k, one_div]
  · rw [pochhammerSCF_eq_ramanujanCF κ hq0 x]
    set Q : 𝕜 := q ^ κ
    have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hκ hq
    have hqx_norm : ‖q * x‖ < 1 := norm_mul_lt_one_of_lt_one hq hx
    have hbq : -(-(q * x / Q)) * Q = q * x := by rw [neg_neg, div_mul_cancel₀ _ (pow_ne_zero κ hq0)]
    have hG0 := ramanujanG_pochhammer_G0 hκ hq hq0 hx
    have hG1 := ramanujanG_pochhammer_G1_eq_mul_powerSeries hκ hq hq0 hx
    have hne : TauCeti.qPochhammerInf x Q / TauCeti.qPochhammerInf (q * x) Q ≠ 0 :=
      div_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hx)
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hqx_norm)
    have h := GenContFract.tendsto_convs_ramanujanCF (-(x / Q)) (q * x / Q)
      (b := -(q * x / Q)) (q := Q) hQ
      (by rw [hbq]; exact mul_pow_ne_one_of_norm_lt_one hqx_norm hQ) (by rwa [hG0])
    rwa [hG1, hG0, mul_div_cancel_left₀ _ hne] at h

/-- Convergence of the extended $q$-Pochhammer continued fraction `pochhammerCF κ q` to
$S_\kappa^{(2)}(q) = \sum_{n=0}^\infty q^n (q; q^\kappa)_n$ for $\kappa \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem tendsto_convs_pochhammerCF {κ : ℕ} (hκ : 1 ≤ κ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (pochhammerCF κ q).convs Filter.atTop (nhds (pochhammerSeries κ q)) := by
  rw [pochhammerCF_def, pochhammerSeries_eq_powerSeries]
  exact tendsto_convs_pochhammerSCF hκ hq hq

end HeineAndCF

/-! ### Formal Muir--Rogers S-Fraction Identity in Any Commutative Ring -/

section FormalStieltjes

private lemma stieltjesNumPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : ℕ → R) : ∀ k : ℕ,
    (GenContFract.stieltjesNumPoly e k).map f = GenContFract.stieltjesNumPoly (f ∘ e) k
  | 0 => by simp [GenContFract.stieltjesNumPoly_zero]
  | 1 => by simp [GenContFract.stieltjesNumPoly_one]
  | k + 2 => by
    simp [GenContFract.stieltjesNumPoly_add_two, Polynomial.map_sub, Polynomial.map_mul,
      stieltjesNumPoly_map f e k, stieltjesNumPoly_map f e (k + 1)]

private lemma stieltjesDenPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : ℕ → R) : ∀ k : ℕ,
    (GenContFract.stieltjesDenPoly e k).map f = GenContFract.stieltjesDenPoly (f ∘ e) k
  | 0 => by simp [GenContFract.stieltjesDenPoly_zero]
  | 1 => by simp [GenContFract.stieltjesDenPoly_one]
  | k + 2 => by
    simp [GenContFract.stieltjesDenPoly_add_two, Polynomial.map_sub, Polynomial.map_mul,
      stieltjesDenPoly_map f e k, stieltjesDenPoly_map f e (k + 1)]

private lemma stieltjesPowerSeries_eq_of_pade_lt {R : Type*} [CommRing R] (e : ℕ → R)
    (F : PowerSeries R)
    (hF : ∀ k n : ℕ, n < k → PowerSeries.coeff n
      ((GenContFract.stieltjesDenPoly e k : PowerSeries R) * F -
        (GenContFract.stieltjesNumPoly e k : PowerSeries R)) = 0) :
    GenContFract.stieltjesPowerSeries e = F := by
  refine PowerSeries.ext fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiff : PowerSeries.coeff n
        ((GenContFract.stieltjesDenPoly e (n + 1) : PowerSeries R) *
          (GenContFract.stieltjesPowerSeries e - F)) = 0 := by
      rw [show (GenContFract.stieltjesDenPoly e (n + 1) : PowerSeries R) *
            (GenContFract.stieltjesPowerSeries e - F) =
          ((GenContFract.stieltjesDenPoly e (n + 1) : PowerSeries R) *
              GenContFract.stieltjesPowerSeries e -
            (GenContFract.stieltjesNumPoly e (n + 1) : PowerSeries R)) -
          ((GenContFract.stieltjesDenPoly e (n + 1) : PowerSeries R) * F -
            (GenContFract.stieltjesNumPoly e (n + 1) : PowerSeries R)) by ring,
        map_sub, GenContFract.stieltjesPowerSeries_pade_lt e (n + 1) n (Nat.lt_succ_self n),
        hF (n + 1) n (Nat.lt_succ_self n), sub_zero]
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n) (fun p hp hne ↦ by
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 < n := by by_contra h; exact hne (Prod.ext (by omega) (by omega))
      rw [map_sub, ih p.2 hp2, sub_self, mul_zero]) (by simp),
      Polynomial.coeff_coe, GenContFract.stieltjesDenPoly_coeff_zero, one_mul, map_sub] at hdiff
    exact sub_eq_zero.mp hdiff

private lemma map_stieltjesPowerSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (e : ℕ → R) :
    PowerSeries.map f (GenContFract.stieltjesPowerSeries e) =
      GenContFract.stieltjesPowerSeries (f ∘ e) := by
  symm; refine stieltjesPowerSeries_eq_of_pade_lt (f ∘ e) _ fun k n hn ↦ ?_
  have h1 : PowerSeries.coeff n (PowerSeries.map f
      ((GenContFract.stieltjesDenPoly e k : PowerSeries R) *
        GenContFract.stieltjesPowerSeries e -
        (GenContFract.stieltjesNumPoly e k : PowerSeries R))) = 0 := by
    rw [PowerSeries.coeff_map, GenContFract.stieltjesPowerSeries_pade_lt e k n hn, map_zero]
  have hmap_coe : ∀ P : Polynomial R,
      PowerSeries.map f (P : PowerSeries R) = ((P.map f : Polynomial S) : PowerSeries S) :=
    fun P ↦ PowerSeries.ext fun m ↦ by
      rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  rwa [map_sub, map_mul, hmap_coe, hmap_coe, stieltjesDenPoly_map, stieltjesNumPoly_map] at h1

private lemma map_pochhammerSCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (κ : ℕ) (q : R) : f ∘ pochhammerSCoeff κ q = pochhammerSCoeff κ (f q) := by
  funext n; rcases n with _ | n
  · simp [pochhammerSCoeff_zero]
  · rcases Nat.even_or_odd' (n + 1) with ⟨m, hm | hm⟩
    · rcases m with _ | m
      · omega
      · simp [hm, pochhammerSCoeff_two_mul_succ]
    · simp [hm, pochhammerSCoeff_two_mul_add_one]

private noncomputable def ramanujanTailR (a lam b q : ℝ) (k : ℕ) : ℝ :=
  QCalculus.ramanujanF (a * q ^ ((k + 1) / 2)) (lam * q ^ k) (b * q ^ (k / 2)) q

private lemma ramanujanTailR_rec (a lam b : ℝ) {q : ℝ} (hq : ‖q‖ < 1) (k : ℕ) :
    ramanujanTailR a lam b q k = ramanujanTailR a lam b q (k + 1) +
      GenContFract.ramanujanCFCoeff a lam b q (k + 1) * ramanujanTailR a lam b q (k + 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 := QCalculus.ramanujanF_sub_shift (a * q ^ m) (lam * q ^ (2 * m)) (b * q ^ m) hq
    simp only [ramanujanTailR, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 2 + 1) / 2 = m + 1 by omega,
      GenContFract.ramanujanCFCoeff_two_mul_add_one]
    rw [show a * q ^ m * q = a * q ^ (m + 1) by rw [pow_succ]; ring,
      show lam * q ^ (2 * m) * q = lam * q ^ (2 * m + 1) by rw [pow_succ]; ring,
      show lam * q ^ (2 * m) * q ^ 2 = lam * q ^ (2 * m + 2) by rw [pow_add]; ring,
      show b * q ^ m * q = b * q ^ (m + 1) by rw [pow_succ]; ring] at h1
    linear_combination h1
  · have h2 := QCalculus.ramanujanF_shift_sub (a * q ^ m) (lam * q ^ (2 * m)) (b * q ^ m) hq
    simp only [ramanujanTailR, show (2 * m + 1) / 2 = m by omega,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show 2 * (m + 1) / 2 = m + 1 by omega,
      show (2 * (m + 1) + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 2 + 1) / 2 = m + 2 by omega,
      show (2 * m + 1 + 2) / 2 = m + 1 by omega, GenContFract.ramanujanCFCoeff_two_mul_succ]
    rw [show a * q ^ m * q = a * q ^ (m + 1) by rw [pow_succ]; ring,
      show a * q ^ m * q ^ 2 = a * q ^ (m + 2) by rw [pow_add]; ring,
      show lam * q ^ (2 * m) * q = lam * q ^ (2 * m + 1) by rw [pow_succ]; ring,
      show lam * q ^ (2 * m) * q ^ 2 = lam * q ^ (2 * (m + 1)) by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring,
      show lam * q ^ (2 * m) * q ^ 3 = lam * q ^ (2 * m + 1 + 2) by
        rw [show 2 * m + 1 + 2 = 2 * m + 3 by omega, pow_add]; ring,
      show b * q ^ m * q = b * q ^ (m + 1) by rw [pow_succ]; ring] at h2
    linear_combination h2

private lemma pincherle_inv_R {d H U : ℕ → ℝ}
    (hH : ∀ k : ℕ, H k = H (k + 1) + d (k + 1) * H (k + 2))
    (hU : ∀ n : ℕ, U (n + 2) = U (n + 1) + d (n + 1) * U n) (n : ℕ) :
    U (n + 1) * H (n + 1) + d (n + 1) * U n * H (n + 2) = U 1 * H 1 + d 1 * U 0 * H 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [hU m, ← ih, hH (m + 1)]; ring

private lemma poly_eval_eq_tsum_coeff (P : Polynomial ℝ) (x : ℝ) :
    P.eval x = ∑' n : ℕ, PowerSeries.coeff n (P : PowerSeries ℝ) * x ^ n := by
  rw [Polynomial.eval_eq_sum_range, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_coe]
  · intro n hn; rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma summable_norm_poly_coeff (P : Polynomial ℝ) (x : ℝ) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (P : PowerSeries ℝ) * x ^ n‖ :=
  summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun m hm ↦ by
    rw [Finset.mem_range, not_lt] at hm
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul,
      norm_zero]

private lemma antidiag_poly_mul_mk (P : Polynomial ℝ) (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
        (PowerSeries.coeff p.1 (P : PowerSeries ℝ) * x ^ p.1) * (a p.2 * x ^ p.2) =
      PowerSeries.coeff n ((P : PowerSeries ℝ) * PowerSeries.mk a) * x ^ n := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; rw [PowerSeries.coeff_mk, ← hp, pow_add]; ring

private lemma tsum_coeff_eq_zero_of_div_pow_tendsto_zero {c : ℕ → ℝ} {k : ℕ}
    (hc_sum : ∀ {x : ℝ}, ‖x‖ < 1 → Summable fun m : ℕ ↦ ‖c m * x ^ m‖)
    (hlim : ∀ j < k, Filter.Tendsto (fun x : ℝ ↦ (∑' m : ℕ, c m * x ^ m) / x ^ j)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0)) :
    ∀ j < k, c j = 0 := by
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hM_sum : Summable fun r : ℕ ↦ ‖c (r + (j + 1)) * (1 / 2 : ℝ) ^ (r + (j + 1))‖ :=
      (summable_nat_add_iff (j + 1)).mpr (hc_sum (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
    let M : ℝ := ∑' r : ℕ, ‖c (r + (j + 1)) * (1 / 2 : ℝ) ^ (r + (j + 1))‖
    have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
    have hid : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have htail_zero : Filter.Tendsto (fun x : ℝ ↦ x * ∑' r : ℕ, c (r + (j + 1)) * x ^ r)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by
        simpa only [zero_mul] using
          (tendsto_zero_iff_norm_tendsto_zero.mp hid).mul_const (M * 2 ^ (j + 1)))
      filter_upwards [nhdsWithin_le_nhds hball] with x hx
      have hx_norm : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
      have hle_r : ∀ r : ℕ, ‖c (r + (j + 1)) * x ^ r‖ ≤
          (2 : ℝ) ^ (j + 1) * ‖c (r + (j + 1)) * (1 / 2 : ℝ) ^ (r + (j + 1))‖ := fun r ↦ by
        rw [norm_mul, norm_pow, norm_mul, norm_pow,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h2 : (2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (r + (j + 1)) = (1 / 2 : ℝ) ^ r := by
          rw [pow_add (1 / 2 : ℝ), mul_comm ((1 / 2 : ℝ) ^ r), ← mul_assoc, ← mul_pow]; norm_num
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx_norm.le r)
          (norm_nonneg _)).trans_eq (by rw [← h2]; ring)
      have hsum_r := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_r
        (hM_sum.mul_left ((2 : ℝ) ^ (j + 1)))
      exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum_r).trans <|
        (hsum_r.tsum_le_tsum hle_r (hM_sum.mul_left _)).trans_eq
          (by rw [tsum_mul_left, mul_comm])) (norm_nonneg x)
    have hlim0 : Filter.Tendsto (fun x : ℝ ↦ c j + x * ∑' r : ℕ, c (r + (j + 1)) * x ^ r)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (c j)) := by
      simpa only [add_zero] using tendsto_const_nhds.add htail_zero
    refine tendsto_nhds_unique (hlim0.congr' ?_) (hlim j hj)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with x hx hx0
    have hx_norm : ‖x‖ < 1 := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hx)
      (by norm_num)
    have hxne : x ≠ 0 := hx0
    rw [← ((hc_sum hx_norm).of_norm).sum_add_tsum_nat_add (j + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [ih i hi (lt_trans hi hj), zero_mul], zero_add,
      show (∑' r : ℕ, c (r + (j + 1)) * x ^ (r + (j + 1))) =
        x ^ j * (x * ∑' r : ℕ, c (r + (j + 1)) * x ^ r) by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun r ↦ by rw [pow_add, pow_add, pow_one]; ring]
    field_simp [pow_ne_zero j hxne]

private lemma stieltjesPowerSeries_pochhammerSCoeff_real {κ : ℕ} (hκ : 1 ≤ κ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    GenContFract.stieltjesPowerSeries (pochhammerSCoeff κ q) =
      PowerSeries.mk (fun n ↦ TauCeti.qPochhammer q (q ^ κ) n) := by
  set Q : ℝ := q ^ κ
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hQ_norm : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hκ hq_norm
  have hQ0 : Q ≠ 0 := pow_ne_zero κ hq0.ne'
  set e : ℕ → ℝ := pochhammerSCoeff κ q; set a : ℕ → ℝ := fun n ↦ TauCeti.qPochhammer q Q n
  refine stieltjesPowerSeries_eq_of_pade_lt e (PowerSeries.mk a) fun k n hn ↦ ?_
  set D : Polynomial ℝ := GenContFract.stieltjesDenPoly e k
  set N : Polynomial ℝ := GenContFract.stieltjesNumPoly e k
  set c : ℕ → ℝ := fun m ↦ PowerSeries.coeff m ((D : PowerSeries ℝ) * PowerSeries.mk a -
    (N : PowerSeries ℝ))
  have ha_sum : ∀ {x : ℝ}, ‖x‖ < 1 → Summable fun m : ℕ ↦ ‖a m * x ^ m‖ := fun {x} hx ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hQ_norm m)
        (pow_nonneg (norm_nonneg x) m))
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left (Real.exp (‖q‖ / (1 - ‖Q‖))))
  have hD_sum : ∀ {x : ℝ}, ‖x‖ < 1 →
      Summable fun m : ℕ ↦ ‖PowerSeries.coeff m ((D : PowerSeries ℝ) * PowerSeries.mk a) * x ^ m‖ :=
    fun {x} hx ↦ (summable_norm_sum_mul_antidiagonal_of_summable_norm (summable_norm_poly_coeff D x)
      (ha_sum hx)).congr fun m ↦ by rw [antidiag_poly_mul_mk]
  have hc_sum : ∀ {x : ℝ}, ‖x‖ < 1 → Summable fun m : ℕ ↦ ‖c m * x ^ m‖ := fun {x} hx ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simp only [c, map_sub, sub_mul]; exact norm_sub_le _ _)
      ((hD_sum hx).add (summable_norm_poly_coeff N x))
  have htsum_eq : ∀ {x : ℝ}, ‖x‖ < 1 →
      D.eval x * pochhammerPowerSeries κ q x - N.eval x = ∑' m : ℕ, c m * x ^ m := fun {x} hx ↦ by
    rw [pochhammerPowerSeries_def, poly_eval_eq_tsum_coeff D x, poly_eval_eq_tsum_coeff N x,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (summable_norm_poly_coeff D x) (ha_sum hx)]
    simp_rw [antidiag_poly_mul_mk]
    rw [← (hD_sum hx).of_norm.tsum_sub (summable_norm_poly_coeff N x).of_norm]
    exact tsum_congr fun m ↦ by simp only [c, map_sub, sub_mul]
  have hrem_eq : ∀ {x : ℝ}, ‖x‖ < 1 →
      D.eval x * pochhammerPowerSeries κ q x - N.eval x =
        (∏ j ∈ Finset.range (k + 1), e j) * x ^ k *
          (ramanujanTailR (-(x / Q)) (q * x / Q) (-(q * x / Q)) Q (k + 1) /
            TauCeti.qPochhammerInf x Q) := fun {x} hx ↦ by
    set ax : ℝ := -(x / Q); set lamx : ℝ := q * x / Q; set bx : ℝ := -(q * x / Q)
    set H : ℕ → ℝ := ramanujanTailR ax lamx bx Q
    have hH_rec := ramanujanTailR_rec ax lamx bx hQ_norm
    have hd_eq : ∀ j : ℕ, GenContFract.ramanujanCFCoeff ax lamx bx Q (j + 1) = -(e (j + 1) * x) :=
      fun j ↦ by
        have hget := congrArg (fun g : GenContFract ℝ ↦ g.s.get? (j + 1))
          (pochhammerSCF_eq_ramanujanCF κ hq0.ne' x)
        rw [pochhammerSCF_def, GenContFract.stieltjesCF_s_get?_succ,
          GenContFract.ramanujanCF_s_get?] at hget
        exact (congrArg GenContFract.Pair.a (Option.some.inj hget)).symm
    have hN_inv := pincherle_inv_R (U := fun j ↦ (GenContFract.stieltjesNumPoly e j).eval x)
      hH_rec (fun j ↦ by
        rw [GenContFract.stieltjesNumPoly_add_two, hd_eq j]; simp; ring) k
    have hD_inv := pincherle_inv_R (U := fun j ↦ (GenContFract.stieltjesDenPoly e j).eval x)
      hH_rec (fun j ↦ by
        rw [GenContFract.stieltjesDenPoly_add_two, hd_eq j]; simp; ring) k
    simp only [GenContFract.stieltjesNumPoly_zero, GenContFract.stieltjesNumPoly_one,
      GenContFract.stieltjesDenPoly_zero, GenContFract.stieltjesDenPoly_one,
      Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_C, e, pochhammerSCoeff_zero,
      one_mul, mul_zero, zero_mul, add_zero, mul_one, ← hH_rec 0] at hN_inv hD_inv
    have hew : (GenContFract.stieltjesNumPoly e (k + 1)).eval x * D.eval x -
        N.eval x * (GenContFract.stieltjesDenPoly e (k + 1)).eval x =
        (∏ j ∈ Finset.range (k + 1), e j) * x ^ k := by
      simpa [D, N, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod] using
        congrArg (Polynomial.eval x) (GenContFract.stieltjes_euler_wallis e k)
    have hcomb : D.eval x * H 1 - N.eval x * H 0 =
        (∏ j ∈ Finset.range (k + 1), e j) * x ^ k * H (k + 1) := by
      dsimp only [H, D, N, e] at hew ⊢; rw [← hN_inv, ← hD_inv, ← hew]; ring
    have hqx_norm : ‖q * x‖ < 1 := norm_mul_lt_one_of_lt_one hq_norm hx
    have hbq : -bx * Q = q * x := by simp only [bx, neg_neg]; exact div_mul_cancel₀ _ hQ0
    have hbx : ∀ j : ℕ, (-bx * Q) * Q ^ j ≠ 1 := by
      rw [hbq]; exact mul_pow_ne_one_of_norm_lt_one hqx_norm hQ_norm
    have hqx_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ_norm hqx_norm
    rw [show H 0 = TauCeti.qPochhammerInf x Q by
          simp only [H, ramanujanTailR, show (0 + 1) / 2 = 0 by decide, pow_zero, mul_one]
          rw [QCalculus.ramanujanF_eq_qPochhammerInf_mul_ramanujanG ax lamx hQ_norm hbx,
            ramanujanG_pochhammer_G0 hκ hq_norm hq0.ne' hx, hbq, mul_div_cancel₀ _ hqx_inf],
        show H 1 = TauCeti.qPochhammerInf x Q * pochhammerPowerSeries κ q x by
          simp only [H, ramanujanTailR, show (1 + 1) / 2 = 1 by decide, show 1 / 2 = 0 by decide,
            pow_one, pow_zero, mul_one]
          rw [QCalculus.ramanujanF_eq_qPochhammerInf_mul_ramanujanG (ax * Q) (lamx * Q) hQ_norm hbx,
            ramanujanG_pochhammer_G1_eq_mul_powerSeries hκ hq_norm hq0.ne' hx, hbq, ← mul_assoc,
            mul_div_cancel₀ _ hqx_inf]] at hcomb
    rw [eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ_norm hx)
      (by linear_combination hcomb :
        (D.eval x * pochhammerPowerSeries κ q x - N.eval x) * TauCeti.qPochhammerInf x Q =
          (∏ j ∈ Finset.range (k + 1), e j) * x ^ k * H (k + 1))]; ring
  refine tsum_coeff_eq_zero_of_div_pow_tendsto_zero hc_sum (fun j hj ↦ ?_) n hn
  have hid : Filter.Tendsto (fun x : ℝ ↦ x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have htail := QCalculus.tendsto_ramanujanF_zero hQ_norm
    (by simpa only [zero_div, neg_zero, zero_mul] using
      ((hid.div_const Q).neg).mul_const (Q ^ ((k + 1 + 1) / 2)))
    (by simpa only [mul_zero, zero_div, zero_mul] using
      ((hid.const_mul q).div_const Q).mul_const (Q ^ (k + 1)))
    (by simpa only [mul_zero, zero_div, neg_zero, zero_mul] using
      (((hid.const_mul q).div_const Q).neg).mul_const (Q ^ ((k + 1) / 2)))
  have hpow : Filter.Tendsto (fun x : ℝ ↦ x ^ (k - j)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    simpa only [zero_pow (by omega : k - j ≠ 0)] using hid.pow (k - j)
  have hrhs : Filter.Tendsto
      (fun x : ℝ ↦ (∏ i ∈ Finset.range (k + 1), e i) * x ^ (k - j) *
        (ramanujanTailR (-(x / Q)) (q * x / Q) (-(q * x / Q)) Q (k + 1) /
          TauCeti.qPochhammerInf x Q))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have h0 := (hpow.const_mul (∏ i ∈ Finset.range (k + 1), e i)).mul
      (htail.div (TauCeti.tendsto_qPochhammerInf_of_tendsto_zero hQ_norm hid) one_ne_zero)
    rw [mul_zero, div_one, zero_mul] at h0; exact h0
  refine hrhs.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
    self_mem_nhdsWithin] with x hx hx0
  have hx_norm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hxne : x ≠ 0 := hx0
  rw [← htsum_eq hx_norm, hrem_eq hx_norm,
    show x ^ k = x ^ j * x ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hj.le]]
  field_simp [pow_ne_zero j hxne]

/-- Formal Muir--Rogers Stieltjes continued-fraction identity for $S_\kappa^{(2)}(x)$ in
`PowerSeries R` over any commutative ring `R`: for $\kappa \ge 1$ and arbitrary $q \in R$,
$$\mathrm{stieltjesPowerSeries}(\mathrm{pochhammerSCoeff}\;\kappa\;q)
  = \sum_{n=0}^\infty (q; q^\kappa)_n X^n.$$ -/
theorem stieltjesPowerSeries_pochhammerSCoeff {R : Type*} [CommRing R] {κ : ℕ} (hκ : 1 ≤ κ)
    (q : R) :
    GenContFract.stieltjesPowerSeries (pochhammerSCoeff κ q) =
      PowerSeries.mk (fun n ↦ TauCeti.qPochhammer q (q ^ κ) n) := by
  have hpoly :
      GenContFract.stieltjesPowerSeries (pochhammerSCoeff κ (Polynomial.X : Polynomial ℤ)) =
        PowerSeries.mk (fun n ↦ TauCeti.qPochhammer (Polynomial.X : Polynomial ℤ)
          ((Polynomial.X : Polynomial ℤ) ^ κ) n) := by
    refine PowerSeries.ext fun n ↦ ?_; simp only [PowerSeries.coeff_mk]
    set P : Polynomial ℤ := PowerSeries.coeff n
      (GenContFract.stieltjesPowerSeries (pochhammerSCoeff κ (Polynomial.X : Polynomial ℤ)))
    set Qp : Polynomial ℤ :=
      TauCeti.qPochhammer (Polynomial.X : Polynomial ℤ) ((Polynomial.X : Polynomial ℤ) ^ κ) n
    have hmap_zero : (P - Qp).map (Int.castRingHom ℝ) = 0 := by
      by_contra hne
      refine (Set.Ioo_infinite zero_lt_one) ((Finset.finite_toSet
        ((P - Qp).map (Int.castRingHom ℝ)).roots.toFinset).subset fun r hr ↦ ?_)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, Polynomial.eval_map]
      let f : Polynomial ℤ →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) r
      have hfX : f Polynomial.X = r := Polynomial.eval₂_X _ _
      have hm := map_stieltjesPowerSeries f (pochhammerSCoeff κ (Polynomial.X : Polynomial ℤ))
      rw [map_pochhammerSCoeff, hfX] at hm
      have hP : f P = PowerSeries.coeff n
          (GenContFract.stieltjesPowerSeries (pochhammerSCoeff κ r)) := by
        simpa [PowerSeries.coeff_map, P] using congrArg (PowerSeries.coeff n) hm
      have heq := congrArg (PowerSeries.coeff n)
        (stieltjesPowerSeries_pochhammerSCoeff_real hκ hr.1 hr.2)
      simp only [PowerSeries.coeff_mk] at heq
      change f (P - Qp) = 0
      rw [map_sub, hP, show f Qp = TauCeti.qPochhammer r (r ^ κ) n by
        simp [Qp, TauCeti.map_qPochhammer, hfX], heq, sub_self]
    exact sub_eq_zero.mp (by
      ext k
      exact Int.cast_eq_zero.mp (by
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] using
          congrArg (fun p : Polynomial ℝ ↦ p.coeff k) hmap_zero))
  let f : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hfX : f Polynomial.X = q := Polynomial.eval₂_X _ _
  have hm := map_stieltjesPowerSeries f (pochhammerSCoeff κ (Polynomial.X : Polynomial ℤ))
  rw [map_pochhammerSCoeff, hfX] at hm; rw [← hm, hpoly]
  exact PowerSeries.ext fun n ↦ by
    simp [PowerSeries.coeff_map, PowerSeries.coeff_mk, TauCeti.map_qPochhammer, hfX]

end FormalStieltjes

/-! ### 4. Theorem 2: Summability, Inversion, Identities, and Analyticity -/

section Theorem2

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of the extended $q$-Pochhammer series $S_\kappa^{(2)}(q)$ for $\kappa \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem summable_pochhammerSeries {κ : ℕ} (hκ : 1 ≤ κ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ n * TauCeti.qPochhammer q (q ^ κ) n := by
  have hQ : ‖q ^ κ‖ < 1 := norm_pow_lt_one_of_pos hκ hq
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (Real.exp (‖q‖ / (1 - ‖q ^ κ‖)))))
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (QCalculus.norm_qPochhammer_le_exp q hQ n)
    (pow_nonneg (norm_nonneg q) n)

/-- Summability of the alternative series in Theorem 2 for $\kappa \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem summable_pochhammerAltSeries {κ : ℕ} (hκ : 1 ≤ κ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : 𝕜) ^ n * q ^ pochhammerAltExp κ n / TauCeti.qPochhammer q (q ^ κ) (n + 1) := by
  have hQ : ‖q ^ κ‖ < 1 := norm_pow_lt_one_of_pos hκ hq
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).div_const
      (TauCeti.qPochhammerInf ‖q‖ ‖q ^ κ‖)))
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact div_le_div₀ (pow_nonneg (norm_nonneg q) n)
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by rw [pochhammerAltExp_def]; omega))
    (qPochhammerInf_real_pos (norm_nonneg q) hq (norm_nonneg _) hQ)
    (qPochhammerInf_le_norm_qPochhammer le_rfl le_rfl hq hQ (n + 1))

/-- Summability of the inverted $p = q^{-1}$ series in Theorem 2 for $\kappa \ge 2$ and
$\lVert p \rVert < 1$. -/
theorem summable_pochhammerInvSeries {κ : ℕ} (hκ : 2 ≤ κ) {p : 𝕜} (hp : ‖p‖ < 1) :
    Summable fun n : ℕ ↦
      p ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer p (p ^ κ) (n + 1) := by
  have hP : ‖p ^ κ‖ < 1 := norm_pow_lt_one_of_pos (by omega) hp
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg p) hp).div_const
      (TauCeti.qPochhammerInf ‖p‖ ‖p ^ κ‖)))
  rw [norm_div, norm_pow]
  exact div_le_div₀ (pow_nonneg (norm_nonneg p) n)
    (pow_le_pow_of_le_one (norm_nonneg p) hp.le
      (by have h1 : 1 ≤ κ - 1 := Nat.sub_le_sub_right hκ 1; nlinarith))
    (qPochhammerInf_real_pos (norm_nonneg p) hp (norm_nonneg _) hP)
    (qPochhammerInf_le_norm_qPochhammer le_rfl le_rfl hp hP (n + 1))

/-- Divergence of the inverted $\kappa = 1$ series $\sum_{n=0}^\infty p / (p; p)_{n+1}$ for every
nonzero $p$ with $\lVert p \rVert < 1$. -/
theorem not_summable_pochhammerInvSeries_one {p : 𝕜} (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ p / TauCeti.qPochhammer p p (n + 1)) := fun hsum ↦ by
  have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hp hp
  exact div_ne_zero hp0 hne (tendsto_nhds_unique
    (tendsto_const_nhds.div ((TauCeti.tendsto_qPochhammer hp p).comp
      (Filter.tendsto_add_atTop_nat 1)) hne) hsum.tendsto_atTop_zero)

/-- Exact termwise inversion identity relating the alternative series and the inverted
$p = q^{-1}$ series in Theorem 2. -/
theorem pochhammerAltTerm_eq_invTerm {K : Type*} [Field K] {κ : ℕ} (hκ : 1 ≤ κ)
    {q : K} (hq0 : q ≠ 0) (n : ℕ) (hden : TauCeti.qPochhammer q⁻¹ (q⁻¹ ^ κ) (n + 1) ≠ 0) :
    (-1 : K) ^ n * q ^ pochhammerAltExp κ n / TauCeti.qPochhammer q (q ^ κ) (n + 1) =
      -((q⁻¹) ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer q⁻¹ (q⁻¹ ^ κ) (n + 1)) := by
  have hsum_k : ∑ k ∈ Finset.range (n + 1), (1 + κ * k) =
      pochhammerAltExp κ n + ((κ - 1) * n + 1) := by
    have htri : ∑ k ∈ Finset.range (n + 1), k = n * (n + 1) / 2 := by
      simpa only [Nat.add_sub_cancel, mul_comm] using Finset.sum_range_id (n + 1)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Finset.mul_sum, htri, tri_eq_pred_add, pochhammerAltExp_def, mul_add]
    have hκn : κ * n = (κ - 1) * n + n := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (by omega))]
    linarith
  have hprod : TauCeti.qPochhammer q (q ^ κ) (n + 1) =
      (-1 : K) ^ (n + 1) * q ^ (pochhammerAltExp κ n + ((κ - 1) * n + 1)) *
        TauCeti.qPochhammer q⁻¹ (q⁻¹ ^ κ) (n + 1) := by
    have hsign_p : (-1 : K) ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), (-1 : K) := by simp
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← hsum_k, hsign_p,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show q * (q ^ κ) ^ k = q ^ (1 + κ * k) by rw [← pow_mul, pow_add, pow_one],
      show q⁻¹ * (q⁻¹ ^ κ) ^ k = (q ^ (1 + κ * k))⁻¹ by
        rw [← pow_mul, ← pow_succ', inv_pow, show κ * k + 1 = 1 + κ * k by omega]]
    field_simp [pow_ne_zero (1 + κ * k) hq0]; ring
  have hden_lhs : TauCeti.qPochhammer q (q ^ κ) (n + 1) ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)) hden
  rw [← neg_div, div_eq_div_iff hden_lhs hden, hprod,
    show (q⁻¹) ^ ((κ - 1) * n + 1) = (q ^ ((κ - 1) * n + 1))⁻¹ by rw [inv_pow],
    pow_succ, pow_add]
  field_simp [pow_ne_zero _ hq0]; rw [pow_add, pow_succ]; ring

/-- First equality of Theorem 2: for $\kappa \ge 1$ and $\lVert q \rVert < 1$,
$\sum_{n=0}^\infty q^n (q; q^\kappa)_n =
\sum_{n=0}^\infty (-1)^n q^{n(\kappa n + 4 - \kappa)/2} / (q; q^\kappa)_{n+1}$. -/
theorem theorem_2_lt_one {κ : ℕ} (hκ : 1 ≤ κ) {q : 𝕜} (hq : ‖q‖ < 1) :
    pochhammerSeries κ q = pochhammerAltSeries κ q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [pochhammerSeries_def, pochhammerAltSeries_def, tsum_eq_single 0, tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow (by rw [pochhammerAltExp_def]; omega : pochhammerAltExp κ n ≠ 0)]
    · intro n hn; simp [zero_pow hn]
  set Q : 𝕜 := q ^ κ; have hQ : ‖Q‖ < 1 := norm_pow_lt_one_of_pos hκ hq
  let f : ℕ × ℕ → 𝕜 := fun p ↦
    (-1 : 𝕜) ^ p.1 * Q ^ p.1.choose 2 * QAnalogue.qBinom Q (p.1 + p.2) p.1 * q ^ (2 * p.1 + p.2)
  have hqBinom_eq : ∀ m r : ℕ, QAnalogue.qBinom Q (m + r) m =
      TauCeti.qPochhammer (Q ^ (m + 1)) Q r / TauCeti.qPochhammer Q Q r := fun m r ↦ by
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hQ (Nat.le_add_right m r),
      Nat.add_sub_cancel_left]
    have hadd := TauCeti.qPochhammer_add Q Q m r
    rw [show Q * Q ^ m = Q ^ (m + 1) by rw [pow_succ']] at hadd; rw [hadd]
    field_simp [qPochhammer_ne_zero_of_norm_lt_one hQ hQ m,
      qPochhammer_ne_zero_of_norm_lt_one hQ hQ r]
  have hf_summable : Summable f := by
    have hinf_pos := qPochhammerInf_real_pos (norm_nonneg Q) hQ (norm_nonneg Q) hQ
    let C : ℝ := Real.exp (‖Q‖ / (1 - ‖Q‖)) / TauCeti.qPochhammerInf ‖Q‖ ‖Q‖
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
        (fun _ ↦ by positivity) (fun _ ↦ pow_nonneg (norm_nonneg q) _)))
    dsimp only [f]
    rw [hqBinom_eq p.1 p.2, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_pow, norm_pow]
    have h1 : ‖Q‖ ^ p.1.choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
    have h2 : ‖TauCeti.qPochhammer (Q ^ (p.1 + 1)) Q p.2‖ ≤ Real.exp (‖Q‖ / (1 - ‖Q‖)) := by
      refine (QCalculus.norm_qPochhammer_le_exp (Q ^ (p.1 + 1)) hQ p.2).trans
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (sub_pos.mpr hQ).le))
      rw [norm_pow, pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg Q) (pow_le_one₀ (norm_nonneg Q) hQ.le)
    have h4 : ‖TauCeti.qPochhammer (Q ^ (p.1 + 1)) Q p.2‖ / ‖TauCeti.qPochhammer Q Q p.2‖ ≤ C :=
      div_le_div₀ (Real.exp_nonneg _) h2 hinf_pos
        (qPochhammerInf_le_norm_qPochhammer le_rfl le_rfl hQ hQ p.2)
    have h5 : ‖q‖ ^ (2 * p.1 + p.2) ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg q]) p.1)
        (pow_nonneg (norm_nonneg q) p.2)
    simpa only [Q, norm_pow] using
      ((by gcongr : _ ≤ 1 * C * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)).trans_eq (by ring) :
        ‖Q‖ ^ p.1.choose 2 *
          (‖TauCeti.qPochhammer (Q ^ (p.1 + 1)) Q p.2‖ / ‖TauCeti.qPochhammer Q Q p.2‖) *
          ‖q‖ ^ (2 * p.1 + p.2) ≤ C * ‖q‖ ^ p.1 * ‖q‖ ^ p.2)
  have hrhs : (∑' p : ℕ × ℕ, f p) = pochhammerAltSeries κ q := by
    rw [hf_summable.tsum_prod, pochhammerAltSeries_def]; refine tsum_congr fun m ↦ ?_
    rw [show (∑' r : ℕ, f (m, r)) = (-1 : 𝕜) ^ m * Q ^ m.choose 2 * q ^ (2 * m) *
        ∑' r : ℕ, TauCeti.qPochhammer (Q ^ (m + 1)) Q r / TauCeti.qPochhammer Q Q r * q ^ r by
          rw [← tsum_mul_left]
          exact tsum_congr fun r ↦ by dsimp only [f]; rw [hqBinom_eq m r, pow_add]; ring,
      QCalculus.tsum_qBinomial_pow (m + 1) hQ hq,
      show q ^ pochhammerAltExp κ m = Q ^ m.choose 2 * q ^ (2 * m) by
        rw [pochhammerAltExp_def, pow_add, ← pow_mul, Nat.choose_two_right]]
    ring
  have hlhs : (∑' p : ℕ × ℕ, f p) = pochhammerSeries κ q := by
    let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨n, m⟩ ↦ (m.1, n - m.1)
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
        left_inv := fun ⟨n, ⟨m, hm⟩⟩ ↦ Sigma.ext (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hm))
          ((Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl)
        right_inv := fun ⟨_, _⟩ ↦ by simp }
    rw [← Equiv.tsum_eq e f]
    change (∑' c : Σ n : ℕ, Fin (n + 1), (f ∘ e) c) = pochhammerSeries κ q
    rw [(hf_summable.comp_injective e.injective).tsum_sigma, pochhammerSeries_def]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]; simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ f (m, n - m)),
      QCalculus.qPochhammer_eq_sum_qBinom q Q n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hm
    dsimp only [f]; rw [Nat.add_sub_cancel' hm, show 2 * m + (n - m) = n + m by omega, pow_add]
    ring
  rw [← hlhs, hrhs]

omit [CompleteSpace 𝕜] in
/-- Second equality of Theorem 2: for $\kappa \ge 2$ and $1 < \lVert q \rVert$, the alternative
series equals the convergent inverted $p = q^{-1}$ series. -/
theorem theorem_2_gt_one {κ : ℕ} (hκ : 2 ≤ κ) {q : 𝕜} (hq : 1 < ‖q‖) :
    pochhammerAltSeries κ q = pochhammerInvSeries κ q⁻¹ := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq; linarith
  have hp : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  rw [pochhammerAltSeries_def, pochhammerInvSeries_def, ← tsum_neg]
  exact tsum_congr fun n ↦ pochhammerAltTerm_eq_invTerm (by omega) hq0 n
    (qPochhammer_ne_zero_of_norm_lt_one hp (norm_pow_lt_one_of_pos (by omega) hp) (n + 1))

/-! ### Explicit Series Formulas for $G_0$, $G_1$ and Specializations $\kappa = 1, 2, 3$ -/

/-- Explicit series formula and infinite-product evaluation for Ramanujan's $G_0$ at $x = q$. -/
theorem ramanujanG_pochhammer_G0_series {κ : ℕ} (hκ : 1 ≤ κ) {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.ramanujanG (-(q / q ^ κ)) (q ^ 2 / q ^ κ) (-(q ^ 2 / q ^ κ)) (q ^ κ) =
      (∑' n : ℕ, (-1 : 𝕜) ^ n * (q ^ g0Exp κ n / TauCeti.qPochhammer (q ^ κ) (q ^ κ) n) *
        (TauCeti.qPochhammer q (q ^ κ) n / TauCeti.qPochhammer (q ^ 2) (q ^ κ) n)) ∧
    QCalculus.ramanujanG (-(q / q ^ κ)) (q ^ 2 / q ^ κ) (-(q ^ 2 / q ^ κ)) (q ^ κ) =
      TauCeti.qPochhammerInf q (q ^ κ) / TauCeti.qPochhammerInf (q ^ 2) (q ^ κ) := by
  have hQ0 : q ^ κ ≠ 0 := pow_ne_zero κ hq0
  refine ⟨?_, by simpa only [sq] using ramanujanG_pochhammer_G0 hκ hq hq0 hq⟩
  rw [QCalculus.ramanujanG_def]; refine tsum_congr fun n ↦ ?_
  have hbq : -(-(q ^ 2 / q ^ κ)) * q ^ κ = q ^ 2 := by rw [neg_neg, div_mul_cancel₀ _ hQ0]
  have hprod : ∏ k ∈ Finset.range n, (-(q / q ^ κ) + q ^ 2 / q ^ κ * (q ^ κ) ^ k) =
      (-1 : 𝕜) ^ n * (q / q ^ κ) ^ n * TauCeti.qPochhammer q (q ^ κ) n := by
    simpa only [show q / q ^ κ * q = q ^ 2 / q ^ κ by ring] using
      prod_neg_add_mul_pow (q / q ^ κ) q (q ^ κ) n
  have hexp : (q ^ κ) ^ (n * (n + 1) / 2) * (q / q ^ κ) ^ n = q ^ g0Exp κ n := by
    rw [div_pow, ← pow_mul, ← pow_mul, g0Exp_def, pow_add, tri_eq_pred_add, mul_add, pow_add]
    field_simp [pow_ne_zero (κ * n) hq0]
  rw [hbq, hprod, ← hexp]; ring

omit [CompleteSpace 𝕜] in
/-- Corrected explicit series formula for Ramanujan's $G_1$ at $x = q$, repairing the intermediate
exponent to `g1Exp κ n = κ * (n * (n + 1) / 2) + n`. -/
theorem ramanujanG_pochhammer_G1_series (κ : ℕ) {q : 𝕜} (hq0 : q ≠ 0) :
    QCalculus.ramanujanG (-(q / q ^ κ) * q ^ κ) (q ^ 2 / q ^ κ * q ^ κ)
        (-(q ^ 2 / q ^ κ)) (q ^ κ) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * (q ^ g1Exp κ n / TauCeti.qPochhammer (q ^ κ) (q ^ κ) n) *
        (TauCeti.qPochhammer q (q ^ κ) n / TauCeti.qPochhammer (q ^ 2) (q ^ κ) n) := by
  have hQ0 : q ^ κ ≠ 0 := pow_ne_zero κ hq0
  rw [QCalculus.ramanujanG_def]; refine tsum_congr fun n ↦ ?_
  rw [show -(-(q ^ 2 / q ^ κ)) * q ^ κ = q ^ 2 by rw [neg_neg, div_mul_cancel₀ _ hQ0],
    show -(q / q ^ κ) * q ^ κ = -q by rw [neg_mul, div_mul_cancel₀ _ hQ0],
    show q ^ 2 / q ^ κ * q ^ κ = q ^ 2 by exact div_mul_cancel₀ _ hQ0,
    show ∏ k ∈ Finset.range n, (-q + q ^ 2 * (q ^ κ) ^ k) =
      (-1 : 𝕜) ^ n * q ^ n * TauCeti.qPochhammer q (q ^ κ) n by
        simpa only [sq] using prod_neg_add_mul_pow q q (q ^ κ) n,
    show q ^ g1Exp κ n = (q ^ κ) ^ (n * (n + 1) / 2) * q ^ n by rw [g1Exp_def, pow_add, ← pow_mul]]
  ring

/-- Post-Heine evaluation of Ramanujan's $G_1$ at $x = q$ for arbitrary $\kappa \ge 1$ and
nonzero $q$ with $\lVert q \rVert < 1$. -/
theorem ramanujanG_pochhammer_G1_heine5 {κ : ℕ} (hκ : 1 ≤ κ) {q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    QCalculus.ramanujanG (-(q / q ^ κ) * q ^ κ) (q ^ 2 / q ^ κ * q ^ κ)
        (-(q ^ 2 / q ^ κ)) (q ^ κ) =
      (TauCeti.qPochhammerInf (q ^ (1 + κ)) (q ^ κ) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ κ)) *
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ pochhammerAltExp κ n /
        TauCeti.qPochhammer (q ^ (1 + κ)) (q ^ κ) n := by
  have hQ : ‖q ^ κ‖ < 1 := norm_pow_lt_one_of_pos hκ hq
  have h1q : 1 - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq
  have h1 := ramanujanG_pochhammer_G1_eq_mul_powerSeries hκ hq hq0 hq
  rw [← sq, ← pochhammerSeries_eq_powerSeries, theorem_2_lt_one hκ hq,
    pochhammerAltSeries_def] at h1
  rw [h1, TauCeti.qPochhammerInf_eq_mul_shift hQ q,
    show q * q ^ κ = q ^ (1 + κ) by rw [pow_add, pow_one]]
  have hsplit : (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ pochhammerAltExp κ n /
      TauCeti.qPochhammer q (q ^ κ) (n + 1)) =
      (1 - q)⁻¹ * ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ pochhammerAltExp κ n /
        TauCeti.qPochhammer (q ^ (1 + κ)) (q ^ κ) n := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [TauCeti.qPochhammer_succ_left, show q * q ^ κ = q ^ (1 + κ) by rw [pow_add, pow_one]]
    field_simp [h1q]
  rw [hsplit]; field_simp [h1q]

/-- Evaluation of $G_0$ at $\kappa = 1$: $G(-1, q; -q, q) = 1 - q$ for all $\lVert q \rVert < 1$,
along with its simplified series form. -/
theorem ramanujanG_pochhammer_G0_one {q : 𝕜} (hq : ‖q‖ < 1) :
    QCalculus.ramanujanG (-1 : 𝕜) q (-q) q = 1 - q ∧
      (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (q ^ 2) q n) =
        1 - q := by
  have hser : QCalculus.ramanujanG (-1 : 𝕜) q (-q) q =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer (q ^ 2) q n := by
    rw [QCalculus.ramanujanG_def]; refine tsum_congr fun n ↦ ?_
    have hprod : ∏ k ∈ Finset.range n, ((-1 : 𝕜) + q * q ^ k) =
        (-1 : 𝕜) ^ n * TauCeti.qPochhammer q q n := by
      simpa only [one_mul, one_pow, mul_one] using prod_neg_add_mul_pow (1 : 𝕜) q q n
    rw [hprod, show -(-q) * q = q ^ 2 by ring]
    field_simp [qPochhammer_ne_zero_of_norm_lt_one hq hq n]
  have hval : QCalculus.ramanujanG (-1 : 𝕜) q (-q) q = 1 - q := by
    by_cases hq0 : q = 0
    · subst hq0; rw [hser, tsum_eq_single 0]
      · simp
      · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp [zero_pow (Nat.div_pos (by nlinarith : 2 ≤ (m + 1) * (m + 1 + 1)) (by decide)).ne']
    · have h0 := (ramanujanG_pochhammer_G0_series (κ := 1) le_rfl hq hq0).2
      rw [pow_one, div_self hq0, show q ^ 2 / q = q by field_simp [hq0]] at h0
      rw [h0, TauCeti.qPochhammerInf_eq_mul_shift hq q, ← sq]
      exact mul_div_cancel_right₀ (1 - q)
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_lt_one_of_pos (by decide) hq))
  exact ⟨hval, hser.symm.trans hval⟩

/-- Explicit $\kappa = 1$ specialization of Theorem 2 for $\lVert q \rVert < 1$. -/
theorem pochhammerSeries_one_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    pochhammerSeries 1 q =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 3) / 2) / TauCeti.qPochhammer q q (n + 1) := by
  rw [theorem_2_lt_one le_rfl hq, pochhammerAltSeries_def]
  simp only [pow_one, pochhammerAltExp_one_left]

/-- Explicit $\kappa = 2$ specialization of Theorem 2 for $\lVert q \rVert < 1$. -/
theorem pochhammerSeries_two_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    pochhammerSeries 2 q =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (n + 1)) / TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
  rw [theorem_2_lt_one (by decide) hq, pochhammerAltSeries_def]
  simp only [pochhammerAltExp_two_left]

/-- Explicit $\kappa = 3$ specialization of Theorem 2 for $\lVert q \rVert < 1$. -/
theorem pochhammerSeries_three_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    pochhammerSeries 3 q =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) /
        TauCeti.qPochhammer q (q ^ 3) (n + 1) := by
  rw [theorem_2_lt_one (by decide) hq, pochhammerAltSeries_def]
  simp only [pochhammerAltExp_three_left]

end Theorem2

/-! ### Analyticity on the Unit Disk and Its Exterior -/

section Analyticity

private lemma differentiable_qPochhammer_poly (κ n : ℕ) :
    Differentiable ℂ (fun q : ℂ ↦ TauCeti.qPochhammer q (q ^ κ) n) := by
  induction n with
  | zero => simp only [TauCeti.qPochhammer_zero]; exact differentiable_const 1
  | succ n ih =>
    rw [show (fun q : ℂ ↦ TauCeti.qPochhammer q (q ^ κ) (n + 1)) =
      fun q ↦ TauCeti.qPochhammer q (q ^ κ) n * (1 - q * (q ^ κ) ^ n) from
        funext fun q ↦ TauCeti.qPochhammer_succ q (q ^ κ) n]
    exact ih.mul ((differentiable_const 1).sub
      (differentiable_id.mul ((differentiable_id.pow κ).pow n)))

/-- Analyticity of $S_\kappa^{(2)}(q)$ on the open unit disk $\{q \in \mathbb{C} \mid
\lVert q \rVert < 1\}$ for every $\kappa \ge 1$. -/
theorem analyticOnNhd_pochhammerSeries {κ : ℕ} (hκ : 1 ≤ κ) :
    AnalyticOnNhd ℂ (pochhammerSeries κ) {q : ℂ | ‖q‖ < 1} := fun q₀ hq₀ ↦ by
  rw [Set.mem_ofPred_eq] at hq₀
  let R : ℝ := (‖q₀‖ + 1) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg q₀]
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hRκ : R ^ κ < 1 := pow_lt_one₀ hR_pos.le hR_lt (by omega)
  have hts : DifferentiableOn ℂ
      (fun q : ℂ ↦ ∑' n : ℕ, q ^ n * TauCeti.qPochhammer q (q ^ κ) n) (Metric.ball (0 : ℂ) R) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hR_pos.le hR_lt).mul_left (Real.exp (R / (1 - R ^ κ))))
      (fun n ↦
        ((differentiable_id.pow n).mul (differentiable_qPochhammer_poly κ n)).differentiableOn)
      Metric.isOpen_ball fun n q hq ↦ by
        have hqR : ‖q‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hq
        have hQ_le : ‖q ^ κ‖ ≤ R ^ κ := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg q) hqR.le κ
        have hqp := (QCalculus.norm_qPochhammer_le_exp q
          (norm_pow_lt_one_of_pos hκ (lt_trans hqR hR_lt)) n).trans (Real.exp_le_exp.mpr
            (div_le_div₀ hR_pos.le hqR.le (sub_pos.mpr hRκ) (by linarith)))
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul hqp (pow_le_pow_left₀ (norm_nonneg q) hqR.le n)
          (pow_nonneg (norm_nonneg q) n) (Real.exp_nonneg _)
  exact ((hts.congr fun q _ ↦ pochhammerSeries_def κ q).analyticOnNhd Metric.isOpen_ball) q₀
    (by simp only [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith)

private lemma analyticOnNhd_pochhammerInvSeries {κ : ℕ} (hκ : 2 ≤ κ) :
    AnalyticOnNhd ℂ (pochhammerInvSeries κ) {p : ℂ | ‖p‖ < 1} := fun p₀ hp₀ ↦ by
  rw [Set.mem_ofPred_eq] at hp₀
  let R : ℝ := (‖p₀‖ + 1) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg p₀]
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hRκ : R ^ κ < 1 := pow_lt_one₀ hR_pos.le hR_lt (by omega)
  have hinf_pos := qPochhammerInf_real_pos hR_pos.le hR_lt (pow_nonneg hR_pos.le κ) hRκ
  have hts : DifferentiableOn ℂ
      (fun p : ℂ ↦ ∑' n : ℕ, p ^ ((κ - 1) * n + 1) / TauCeti.qPochhammer p (p ^ κ) (n + 1))
      (Metric.ball (0 : ℂ) R) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hR_pos.le hR_lt).mul_left
        (TauCeti.qPochhammerInf R (R ^ κ))⁻¹)
      (fun n ↦ ((differentiable_id.pow ((κ - 1) * n + 1)).differentiableOn).div
        (differentiable_qPochhammer_poly κ (n + 1)).differentiableOn fun p hp ↦ by
          have hp1 : ‖p‖ < 1 :=
            lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hp) hR_lt
          exact qPochhammer_ne_zero_of_norm_lt_one hp1
            (norm_pow_lt_one_of_pos (by omega) hp1) (n + 1))
      Metric.isOpen_ball fun n p hp ↦ by
        have hpR : ‖p‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hp
        have hP_le : ‖p ^ κ‖ ≤ R ^ κ := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg p) hpR.le κ
        have hnum : ‖p ^ ((κ - 1) * n + 1)‖ ≤ R ^ n := by
          rw [norm_pow]
          exact (pow_le_pow_left₀ (norm_nonneg p) hpR.le _).trans
            (pow_le_pow_of_le_one hR_pos.le hR_lt.le (by
              have h1 : 1 ≤ κ - 1 := Nat.sub_le_sub_right hκ 1; nlinarith))
        rw [norm_div, inv_mul_eq_div]
        exact div_le_div₀ (pow_nonneg hR_pos.le n) hnum hinf_pos
          (qPochhammerInf_le_norm_qPochhammer hpR.le hP_le hR_lt hRκ (n + 1))
  exact ((hts.neg.congr fun p _ ↦ pochhammerInvSeries_def κ p).analyticOnNhd Metric.isOpen_ball)
    p₀ (by simp only [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith)

/-- Analyticity of the alternative series `pochhammerAltSeries κ` on the exterior domain
$\{q \in \mathbb{C} \mid 1 < \lVert q \rVert\}$ for every $\kappa \ge 2$. -/
theorem analyticOnNhd_pochhammerAltSeries_gt_one {κ : ℕ} (hκ : 2 ≤ κ) :
    AnalyticOnNhd ℂ (pochhammerAltSeries κ) {q : ℂ | 1 < ‖q‖} := by
  have hopen : IsOpen {q : ℂ | 1 < ‖q‖} := isOpen_lt continuous_const continuous_norm
  have hinv : AnalyticOnNhd ℂ (fun q : ℂ ↦ q⁻¹) {q : ℂ | 1 < ‖q‖} :=
    (differentiableOn_id.inv fun q hq h ↦ by
      rw [Set.mem_ofPred_eq, h, norm_zero] at hq; linarith).analyticOnNhd hopen
  exact ((analyticOnNhd_pochhammerInvSeries hκ).comp hinv fun q hq ↦ by
    rw [Set.mem_ofPred_eq] at hq ⊢; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq).congr hopen
    fun q hq ↦ (theorem_2_gt_one hκ hq).symm

end Analyticity

/-! ### 5. Asymptotic Limits as $\kappa \to \infty$ -/

section Asymptotics

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma tendsto_qPochhammer_pow_atTop {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    Filter.Tendsto (fun κ : ℕ ↦ TauCeti.qPochhammer q (q ^ κ) (m + 1))
      Filter.atTop (nhds (1 - q)) := by
  have hrew : ∀ κ : ℕ, TauCeti.qPochhammer q (q ^ κ) (m + 1) =
      (1 - q) * ∏ k ∈ Finset.range m, (1 - q * (q ^ κ) ^ (k + 1)) := fun κ ↦ by
    rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_def]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [pow_succ', mul_assoc]
  simp_rw [hrew]
  have hprod := tendsto_finset_prod' (β := 𝕜) (Finset.range m) (b := fun _ ↦ (1 : 𝕜)) fun k _ ↦ by
    have hpow0 : Filter.Tendsto (fun κ : ℕ ↦ (q ^ κ) ^ (k + 1)) Filter.atTop (nhds 0) := by
      have hrew' : (fun κ : ℕ ↦ (q ^ κ) ^ (k + 1)) = fun κ : ℕ ↦ (q ^ (k + 1)) ^ κ :=
        funext fun κ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hrew']
      exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_pow_lt_one_of_pos (by omega) hq)
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hpow0.const_mul q)
  simpa only [Finset.prod_const_one, mul_one] using tendsto_const_nhds.mul hprod

/-- Asymptotic limit $\lim_{\kappa \to \infty} S_\kappa^{(2)}(q) = 1 + q$ for
$\lVert q \rVert < 1$. -/
theorem tendsto_pochhammerSeries_atTop {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun κ : ℕ ↦ pochhammerSeries κ q) Filter.atTop (nhds (1 + q)) := by
  simp_rw [pochhammerSeries_def]
  let g : ℕ → 𝕜 := fun n ↦ if n = 0 then 1 else q ^ n * (1 - q)
  have hsum_g : (∑' n : ℕ, g n) = 1 + q := by
    have hsg : Summable g := by
      rw [← summable_nat_add_iff 1]
      simpa only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ'] using
        ((summable_geometric_of_norm_lt_one hq).mul_left q).mul_right (1 - q)
    rw [hsg.tsum_eq_zero_add]
    have htail : (∑' m : ℕ, g (m + 1)) = q := by
      rw [show (fun m : ℕ ↦ g (m + 1)) = fun m : ℕ ↦ q * (1 - q) * q ^ m from funext fun m ↦ by
        simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [pow_succ']; ring, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
      field_simp [one_sub_ne_zero_of_norm_lt_one hq]
    rw [htail]; rfl
  rw [← hsum_g]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right
      (Real.exp (‖q‖ / (1 - ‖q‖)))) (fun n ↦ ?_) ?_
  · rcases n with _ | m
    · simp [g]
    · simpa only [g, Nat.succ_ne_zero, ↓reduceIte] using
        (tendsto_qPochhammer_pow_atTop hq m).const_mul (q ^ (m + 1))
  · filter_upwards [Filter.eventually_ge_atTop 1] with κ hκ n
    have hQ_le : ‖q ^ κ‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      ((QCalculus.norm_qPochhammer_le_exp q (norm_pow_lt_one_of_pos hκ hq) n).trans
        (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_left (norm_nonneg q) (sub_pos.mpr hq) (by linarith))))
      (pow_nonneg (norm_nonneg q) n)

/-- Asymptotic limit $\lim_{\kappa \to \infty} \mathrm{pochhammerInvSeries}\;\kappa\;p =
-p / (1 - p)$ for $\lVert p \rVert < 1$. -/
theorem tendsto_pochhammerInvSeries_atTop {p : 𝕜} (hp : ‖p‖ < 1) :
    Filter.Tendsto (fun κ : ℕ ↦ pochhammerInvSeries κ p) Filter.atTop (nhds (-p / (1 - p))) := by
  simp_rw [pochhammerInvSeries_def, neg_div]; refine Filter.Tendsto.neg ?_
  let g : ℕ → 𝕜 := fun n ↦ if n = 0 then p / (1 - p) else 0
  rw [show p / (1 - p) = ∑' n : ℕ, g n by
    rw [tsum_eq_single 0]; · simp [g]
    · intro n hn; simp [g, hn]]
  have hinf_pos := qPochhammerInf_real_pos (norm_nonneg p) hp (norm_nonneg p) hp
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg p) hp).div_const
      (TauCeti.qPochhammerInf ‖p‖ ‖p‖)) (fun n ↦ ?_) ?_
  · rcases n with _ | m
    · simp only [g, ↓reduceIte, mul_zero, zero_add, pow_one, TauCeti.qPochhammer_one]
      exact tendsto_const_nhds
    · have hnum : Filter.Tendsto (fun κ : ℕ ↦ p ^ ((κ - 1) * (m + 1) + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).comp
          (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun κ hκ ↦ by
            have h1 : N ≤ κ - 1 := by omega
            nlinarith⟩)
      have hdiv : Filter.Tendsto
          (fun κ : ℕ ↦ p ^ ((κ - 1) * (m + 1) + 1) / TauCeti.qPochhammer p (p ^ κ) (m + 1 + 1))
          Filter.atTop (nhds (0 / (1 - p))) :=
        hnum.div (tendsto_qPochhammer_pow_atTop hp (m + 1)) (one_sub_ne_zero_of_norm_lt_one hp)
      simpa only [g, Nat.succ_ne_zero, ↓reduceIte, zero_div] using hdiv
  · filter_upwards [Filter.eventually_ge_atTop 2] with κ hκ n
    have hP_le : ‖p ^ κ‖ ≤ ‖p‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg p) hp.le (by omega)
    rw [norm_div, norm_pow]
    have hnum : ‖p‖ ^ ((κ - 1) * n + 1) ≤ ‖p‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg p) hp.le (by
        have h1 : 1 ≤ κ - 1 := Nat.sub_le_sub_right hκ 1
        nlinarith)
    exact div_le_div₀ (pow_nonneg (norm_nonneg p) n) hnum hinf_pos
      (qPochhammerInf_le_norm_qPochhammer le_rfl hP_le hp hp (n + 1))

/-- Asymptotic limit $\lim_{\kappa \to \infty} \mathrm{pochhammerAltSeries}\;\kappa\;q =
1 / (1 - q)$ for $1 < \lVert q \rVert$. -/
theorem tendsto_pochhammerAltSeries_atTop_of_one_lt_norm {q : 𝕜} (hq : 1 < ‖q‖) :
    Filter.Tendsto (fun κ : ℕ ↦ pochhammerAltSeries κ q) Filter.atTop (nhds (1 / (1 - q))) := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, norm_zero] at hq; linarith
  have h1q : 1 - q ≠ 0 := fun h ↦ by
    have : q = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hq; exact lt_irrefl 1 hq
  have hp : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  have heq : -q⁻¹ / (1 - q⁻¹) = 1 / (1 - q) := by
    have hq1' : q - 1 ≠ 0 := fun h ↦ h1q (by linear_combination -h)
    rw [show 1 - q⁻¹ = (q - 1) / q by field_simp [hq0]]; field_simp [hq0, h1q, hq1']; ring
  have hlim := tendsto_pochhammerInvSeries_atTop hp
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with κ hκ
  exact (theorem_2_gt_one hκ hq).symm

end Asymptotics

/-! ### 6. Erratum 1 Counterexample and Non-Vacuity Witness -/

/-- Counterexample showing that the literal intermediate series `g1PrintedSeries` for $G_1$
(with exponent $n[\kappa(n-1) + 4]/2$ rather than $n[\kappa(n+1) + 2]/2$) differs from the true
value of $G_1$ at $\kappa = 2$, $q = 1/2$ over $\mathbb{R}$. -/
theorem erratum_g1_printed_counterexample :
    QCalculus.ramanujanG (-((1 / 2 : ℝ) / (1 / 2) ^ 2) * (1 / 2) ^ 2)
        ((1 / 2) ^ 2 / (1 / 2) ^ 2 * (1 / 2) ^ 2)
        (-((1 / 2) ^ 2 / (1 / 2) ^ 2)) ((1 / 2) ^ 2) ≠
      g1PrintedSeries 2 (1 / 2 : ℝ) := by
  rw [ramanujanG_pochhammer_G1_series 2 (by norm_num : (1 / 2 : ℝ) ≠ 0), g1PrintedSeries_def]
  let term : (ℕ → ℕ) → ℕ → ℝ := fun exp n ↦
    (-1 : ℝ) ^ n * ((1 / 2 : ℝ) ^ exp n /
      TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) n) *
      (TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) n /
        TauCeti.qPochhammer ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 2) n)
  let t : ℕ → ℝ := term (g1Exp 2); let s : ℕ → ℝ := term (pochhammerAltExp 2)
  have hden_lb : ∀ n : ℕ, (2 / 3 : ℝ) ≤ TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4 : ℝ) n := fun n ↦ by
    rw [TauCeti.qPochhammer_def]
    have h1 := one_sub_sum_le_prod_one_sub (Finset.range n)
      (f := fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) (fun _ _ ↦ by positivity)
      (fun k _ ↦ by nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (n := k)])
    have hgeom := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).sum_le_tsum (Finset.range n) (fun _ _ ↦ by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hgeom
    rw [← Finset.mul_sum] at h1; linarith
  have hfrac_le : ∀ n : ℕ, |TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4 : ℝ) n /
      (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4 : ℝ) n) ^ 2| ≤ 9 / 4 := fun n ↦ by
    have hpos := (TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) n).le
    have hle1 : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4 : ℝ) n ≤ 1 := by
      simpa only [TauCeti.qPochhammer_zero] using
        real_qPochhammer_antitone (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (Nat.zero_le n)
    rw [abs_of_nonneg (div_nonneg hpos (sq_nonneg _))]
    have hsq : (4 / 9 : ℝ) ≤ (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4 : ℝ) n) ^ 2 := by
      nlinarith [hden_lb n]
    exact (div_le_div₀ zero_le_one hle1 (by norm_num : (0 : ℝ) < 4 / 9) hsq).trans_eq
      (by norm_num)
  have hsum_term : ∀ exp : ℕ → ℕ, (∀ n, n ≤ exp n) → Summable (term exp) := fun exp hexp ↦ by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
        (9 / 4 : ℝ)))
    have hteq : term exp n = (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ exp n *
        (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4 : ℝ) n /
          (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4 : ℝ) n) ^ 2) := by
      dsimp only [term]; rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; ring
    rw [Real.norm_eq_abs, hteq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
    exact (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hexp n))
      (hfrac_le n) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsum_t : Summable t := hsum_term (g1Exp 2) fun n ↦ by rw [g1Exp_def]; omega
  have hsum_s : Summable s := hsum_term (pochhammerAltExp 2) fun n ↦ by
    rw [pochhammerAltExp_def]; omega
  have hterm_le : ∀ n, 2 ≤ n → |t n - s n| ≤ (9 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := fun n hn ↦ by
    have hdiff : t n - s n =
        (-1 : ℝ) ^ n * ((1 / 2 : ℝ) ^ g1Exp 2 n - (1 / 2 : ℝ) ^ pochhammerAltExp 2 n) *
          (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 4 : ℝ) n /
            (TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4 : ℝ) n) ^ 2) := by
      dsimp only [t, s, term]; rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; ring
    rw [hdiff, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hexp_le : pochhammerAltExp 2 n ≤ g1Exp 2 n := by
      rw [pochhammerAltExp_two_left, g1Exp_def,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))]; omega
    have habs_pow : |(1 / 2 : ℝ) ^ g1Exp 2 n - (1 / 2 : ℝ) ^ pochhammerAltExp 2 n| ≤
        (1 / 4 : ℝ) ^ (n + 1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le)),
        neg_sub]
      have hle2 : (1 / 2 : ℝ) ^ pochhammerAltExp 2 n ≤ (1 / 4 : ℝ) ^ (n + 1) := by
        rw [pochhammerAltExp_two_left, show (1 / 4 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ (2 * (n + 1))
          by rw [pow_mul]; norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ g1Exp 2 n by positivity]
    exact (mul_le_mul habs_pow (hfrac_le n) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  intro heq
  have hsum_diff : Summable fun n : ℕ ↦ t n - s n := hsum_t.sub hsum_s
  have h0 : (∑' n : ℕ, (t n - s n)) = 0 := by rw [hsum_t.tsum_sub hsum_s]; exact sub_eq_zero.mpr heq
  rw [← hsum_diff.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one] at h0
  have hts0 : t 0 - s 0 = 0 := by simp [t, s, term]
  have hts1 : t 1 - s 1 = 1 / 9 := by
    simp only [t, s, term, g1Exp_def, pochhammerAltExp_two_left, TauCeti.qPochhammer_one]; norm_num
  have hgeo_sum : Summable fun m : ℕ ↦ (9 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m + 2 + 1) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      ((9 / 4 : ℝ) * (1 / 4 : ℝ) ^ 3)).congr fun m ↦ by
        rw [show m + 2 + 1 = 3 + m by omega, pow_add]; ring
  have hsum_abs : Summable fun m : ℕ ↦ |t (m + 2) - s (m + 2)| :=
    ((summable_nat_add_iff 2).mpr hsum_diff).abs
  have hle_norm : |∑' m : ℕ, (t (m + 2) - s (m + 2))| ≤ ∑' m : ℕ, |t (m + 2) - s (m + 2)| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (hsum_abs.congr fun _ ↦ (Real.norm_eq_abs _).symm)
  have htail_bound : |∑' m : ℕ, (t (m + 2) - s (m + 2))| ≤ 3 / 64 := by
    refine hle_norm.trans <|
      (hsum_abs.tsum_le_tsum (fun m ↦ hterm_le (m + 2) (by omega)) hgeo_sum).trans_eq ?_
    rw [show (fun m : ℕ ↦ (9 / 4 : ℝ) * (1 / 4 : ℝ) ^ (m + 2 + 1)) =
        fun m : ℕ ↦ (9 / 256 : ℝ) * (1 / 4 : ℝ) ^ m from
          funext fun m ↦ by rw [show m + 2 + 1 = 3 + m by omega, pow_add]; norm_num; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [hts0, zero_add, hts1] at h0
  have hval : ∑' m : ℕ, (t (m + 2) - s (m + 2)) = -(1 / 9 : ℝ) := by linarith
  rw [hval, abs_neg, abs_of_pos (by norm_num)] at htail_bound; norm_num at htail_bound

/-- Concrete non-vacuity witness for Theorem 2, continued-fraction convergence, and the formal
Muir--Rogers Stieltjes identity on $\mathbb{C}$ and $\mathbb{Z}$. -/
theorem theorem_2_nonvacuity_witness :
    pochhammerSeries 2 (1 / 2 : ℂ) = pochhammerAltSeries 2 (1 / 2 : ℂ) ∧
    pochhammerAltSeries 2 (2 : ℂ) = pochhammerInvSeries 2 (1 / 2 : ℂ) ∧
    Filter.Tendsto (pochhammerCF 2 (1 / 2 : ℂ)).convs Filter.atTop
      (nhds (pochhammerSeries 2 (1 / 2 : ℂ))) ∧
    GenContFract.stieltjesPowerSeries (pochhammerSCoeff 2 (2 : ℤ)) =
      PowerSeries.mk (fun n ↦ TauCeti.qPochhammer (2 : ℤ) ((2 : ℤ) ^ 2) n) := by
  have h12 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨theorem_2_lt_one (by decide) h12,
    by simpa only [one_div] using theorem_2_gt_one (by decide) (by norm_num : 1 < ‖(2 : ℂ)‖),
    tendsto_convs_pochhammerCF (by decide) h12,
    stieltjesPowerSeries_pochhammerSCoeff (by decide) (2 : ℤ)⟩

end Papers.arxiv_2601_08456
