module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2609_16426.Defs
public import Papers.arxiv_2609_16426.SeqOperators

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Nat.Prime.Nth
import Papers.arxiv_2609_16426.OneDimBound
import Papers.arxiv_2609_16426.StructureCRT
import Papers.arxiv_2609_16426.Transference
import Papers.arxiv_2609_16426.ZModOperators

/-!
# Main Theorem: Sharp Lower Bound in the Ionescu--Wainger Theorem for Canonical Fractions

This module proves Theorem 1.5 (`thm:IW:lower_new`) of Wojciech Słomian, *Sharp bounds in
Ionescu--Wainger multiplier theorem for canonical fractions* (`arXiv:2609.16426`), under
standard Lean axioms:

For every $p \in (1, \infty) \setminus \{2\}$, there exists $c_p \in (0, 1)$ (and an implicit
constant $C_p > 0$ depending only on $p$, here $C_p = 1$) such that for every Schwartz
multiplier $\mathfrak{m} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ supported in $[-1/2, 1/2]$
with $\mathfrak{m}(0) = 1$ and every sequence $(\varepsilon_N)_{N \geq 1}$ satisfying
$0 < \varepsilon_N \leq N^{-2}$, infinitely many $N \in \mathbb{N}$ satisfy
$$\|\mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon_N, \mathcal{R}_{\leq N}}[\mathfrak{m}]
  \mathcal{F}_{\mathbb{Z}}(\cdot))\|_{\ell^p(\mathbb{Z}) \to \ell^p(\mathbb{Z})}
  \geq C_p N^{c_p / \log\log N}.$$

It also provides a joint non-vacuity witness (`nonempty_standing_hypotheses`) exhibiting
concrete parameters $p \in (1, \infty) \setminus \{2\}$, a nontrivial Schwartz multiplier
$\mathfrak{m}$, and a scale sequence $(\varepsilon_N)$ satisfying every hypothesis
simultaneously.

## Main declarations

- `Papers.arxiv_2609_16426.ionescuWainger_sharp_lower_bound`: Main theorem (`thm:IW:lower_new`).
- `Papers.arxiv_2609_16426.ionescuWainger_sharp_lower_bound_forall`: Threshold formulation
  $\forall M_0,\, \exists N \geq M_0$.
- `Papers.arxiv_2609_16426.canonicalTestMultiplier`: Explicit smooth bump multiplier supported
  in $[-1/2, 1/2]$ with value $1$ at $0$.
- `Papers.arxiv_2609_16426.nonempty_standing_hypotheses`: Joint non-vacuity check on genuine
  carriers.

## Source correspondence

- `main.tex` (Section 1 `thm:IW:lower_new`; Section 4 lines
  692–739; Section 3 `eq:3:trans`; Section 5 `lem:one-dimensional-lower`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators SchwartzMap

public section

private lemma zmodLpOpNorm_projCanonical_congr {Q₁ Q₂ N₁ N₂ : ℕ}
    (hQ₁ : NeZero Q₁) (hQ₂ : NeZero Q₂) (hQ : Q₁ = Q₂) (hN : N₁ = N₂)
    {p : ℝ} (hp : 1 ≤ p) :
    @zmodLpOpNorm Q₁ hQ₁ p hp (@projCanonicalZModLM Q₁ N₁ hQ₁) =
      @zmodLpOpNorm Q₂ hQ₂ p hp (@projCanonicalZModLM Q₂ N₂ hQ₂) := by
  subst hQ hN
  rw [Subsingleton.elim hQ₁ hQ₂]

private lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      rw [pow_succ']
      omega

private lemma le_primeBlockCutoff {j₀ K : ℕ} (hK : 1 ≤ K) :
    K ≤ primeBlockCutoff j₀ K := by
  have h2pow : 2 ^ K ≤ primeBlockProd j₀ K := by
    rw [primeBlockProd_def]
    calc 2 ^ K = ∏ _i : Fin K, 2 := by simp
      _ ≤ ∏ i : Fin K, shiftedPrimeSeq j₀ K i :=
          Finset.prod_le_prod fun i _ ↦ (shiftedPrimeSeq_prime j₀ K i).two_le
  have hsucc : K + 1 ≤ 2 ^ K := nat_succ_le_two_pow K
  rw [primeBlockCutoff_def]
  omega

/-- Main theorem (`thm:IW:lower_new`): for every $p \in (1, \infty) \setminus \{2\}$, there exist
$c_p \in (0, 1)$ and $C_p > 0$ depending only on $p$ such that for every Schwartz multiplier
$\mathfrak{m}$ supported in $[-1/2, 1/2]$ with $\mathfrak{m}(0) = 1$ and every scale sequence
$0 < \varepsilon_N \leq N^{-2}$, infinitely many $N \in \mathbb{N}$ satisfy
$C_p N^{c_p / \log\log N} \leq
\|\mathcal{F}_{\mathbb{Z}}^{-1}(\Delta_{\varepsilon_N, \mathcal{R}_{\leq N}}[\mathfrak{m}]
\mathcal{F}_{\mathbb{Z}}(\cdot))\|_{\ell^p(\mathbb{Z}) \to \ell^p(\mathbb{Z})}$. -/
theorem ionescuWainger_sharp_lower_bound {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ c_p : ℝ, 0 < c_p ∧ c_p < 1 ∧ ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (m : 𝓢(ℝ, ℂ)),
        Function.support (m : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) → m 0 = 1 →
        ∀ (ε : ℕ → ℝ) (hε : ∀ N : ℕ, 1 ≤ N → 0 < ε N ∧ ε N ≤ ((N : ℝ) ^ 2)⁻¹),
          { N : ℕ | ∃ hN : 3 ≤ N,
            C_p * (N : ℝ) ^ (c_p / Real.log (Real.log (N : ℝ))) ≤
              ionescuWaingerOpNorm (ε N) (hε N (by omega)).1 N m p hp.le }.Infinite := by
  obtain ⟨η_p, hη_pos, q_p, _hq2, h1d⟩ := one_dim_lower hp hp2
  have htend : Filter.Tendsto (fun j : ℕ ↦ Nat.nth Nat.Prime j) Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop q_p)
  let j₀ : ℕ := max 1 j₁
  have hj₀ : q_p ≤ Nat.nth Nat.Prime j₀ := hj₁ j₀ (le_max_right _ _)
  obtain ⟨c_p, hc0, hc1, K₀, hK₀2, hexp⟩ := exists_exp_rate_le_pow_sub_one j₀ hη_pos
  refine ⟨c_p, hc0, hc1, 1, one_pos, fun m hm_supp hm0 ε hε ↦ ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro M₀
  let K : ℕ := max K₀ (M₀ + 1)
  have hK_K₀ : K₀ ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by omega
  let Q : ℕ := primeBlockProd j₀ K
  let N : ℕ := primeBlockCutoff j₀ K
  have hM₀_lt : M₀ < N := lt_of_lt_of_le (by omega : M₀ < K) (le_primeBlockCutoff hK1)
  obtain ⟨hN3, hN_pow⟩ := hexp K hK_K₀
  have hQ_pos : 0 < Q := primeBlockProd_pos j₀ K
  have hQ2 : 2 ≤ Q := two_le_primeBlockProd hK1
  have hQ_eq : N + 1 = Q := by
    dsimp only [N, Q]
    rw [primeBlockCutoff_def]
    omega
  have hN1 : 1 ≤ N := by omega
  have hεN_pos : 0 < ε N := (hε N hN1).1
  have hεN_le : ε N ≤ ((N : ℝ) ^ 2)⁻¹ := (hε N hN1).2
  let instQ : NeZero Q := ⟨hQ_pos.ne'⟩
  let instN1 : NeZero (N + 1) := ⟨Nat.succ_ne_zero N⟩
  have h1d_block :
      let _ : ∀ i, NeZero (shiftedPrimeSeq j₀ K i) :=
        fun i ↦ ⟨(shiftedPrimeSeq_prime j₀ K i).ne_zero⟩
      ∀ i : Fin K, 1 + η_p ≤
        zmodLpOpNorm (shiftedPrimeSeq j₀ K i) p hp.le
          (subAvgZModLM (shiftedPrimeSeq j₀ K i)) := by
    intro _ i
    let _ : NeZero (shiftedPrimeSeq j₀ K i) := ⟨(shiftedPrimeSeq_prime j₀ K i).ne_zero⟩
    exact h1d (shiftedPrimeSeq j₀ K i) (hj₀.trans (shiftedPrimeSeq_ge j₀ K i))
  have hP_lb : (1 + η_p) ^ K - 1 ≤
      @zmodLpOpNorm Q instQ p hp.le (@projCanonicalZModLM Q N instQ) :=
    pow_sub_one_le_projCanonical_primeBlock hK1 hp.le hη_pos.le h1d_block
  have htrans := zmodLpOpNorm_projCanonical_le_ionescuWaingerOpNorm hN3 hεN_pos hεN_le hm_supp
    hm0 hp.le
  dsimp only at htrans
  have hcongr := zmodLpOpNorm_projCanonical_congr (N₁ := N) (N₂ := N) instN1 instQ hQ_eq rfl hp.le
  refine ⟨N, ⟨hN3, ?_⟩, hM₀_lt⟩
  rw [one_mul]
  calc (N : ℝ) ^ (c_p / Real.log (Real.log (N : ℝ)))
      ≤ (1 + η_p) ^ K - 1 := hN_pow
    _ ≤ @zmodLpOpNorm Q instQ p hp.le (@projCanonicalZModLM Q N instQ) := hP_lb
    _ = @zmodLpOpNorm (N + 1) instN1 p hp.le (@projCanonicalZModLM (N + 1) N instN1) :=
        hcongr.symm
    _ ≤ ionescuWaingerOpNorm (ε N) (hε N (by omega)).1 N m p hp.le := by
        convert htrans

/-- Threshold formulation of `ionescuWainger_sharp_lower_bound`: for every lower bound
$M_0 \in \mathbb{N}$, there exists $N \geq M_0$ ($N \geq 3$) witnessing the lower bound. -/
theorem ionescuWainger_sharp_lower_bound_forall {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ c_p : ℝ, 0 < c_p ∧ c_p < 1 ∧ ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (m : 𝓢(ℝ, ℂ)),
        Function.support (m : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) → m 0 = 1 →
        ∀ (ε : ℕ → ℝ) (hε : ∀ N : ℕ, 1 ≤ N → 0 < ε N ∧ ε N ≤ ((N : ℝ) ^ 2)⁻¹),
        ∀ M₀ : ℕ, ∃ N : ℕ, M₀ ≤ N ∧ ∃ hN : 3 ≤ N,
          C_p * (N : ℝ) ^ (c_p / Real.log (Real.log (N : ℝ))) ≤
            ionescuWaingerOpNorm (ε N) (hε N (by omega)).1 N m p hp.le := by
  obtain ⟨c_p, hc0, hc1, C_p, hC_pos, hinf⟩ := ionescuWainger_sharp_lower_bound hp hp2
  refine ⟨c_p, hc0, hc1, C_p, hC_pos, fun m hm_supp hm0 ε hε M₀ ↦ ?_⟩
  obtain ⟨N, ⟨hN3, hbd⟩, hgt⟩ := (hinf m hm_supp hm0 ε hε).exists_gt M₀
  exact ⟨N, hgt.le, hN3, hbd⟩

private noncomputable def canonicalTestBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Explicit smooth compactly supported Schwartz multiplier $\mathfrak{m} \in
\mathcal{S}(\mathbb{R}, \mathbb{C})$ supported in $[-1/2, 1/2]$ with $\mathfrak{m}(0) = 1$. -/
noncomputable def canonicalTestMultiplier : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : ℝ ↦ ((canonicalTestBump x : ℝ) : ℂ))
    (canonicalTestBump.hasCompactSupport.comp_left Complex.ofReal_zero)
    ((Complex.ofRealCLM.contDiff.of_le (mod_cast le_top)).comp canonicalTestBump.contDiff)

lemma canonicalTestMultiplier_zero : canonicalTestMultiplier 0 = 1 := by
  change ((canonicalTestBump 0 : ℝ) : ℂ) = 1
  simp [canonicalTestBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self canonicalTestBump.rIn_pos.le)]

lemma support_canonicalTestMultiplier :
    Function.support (canonicalTestMultiplier : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  intro x hx
  have hx' : canonicalTestBump x ≠ 0 := by
    intro h0
    apply hx
    change ((canonicalTestBump x : ℝ) : ℂ) = 0
    simp [h0]
  have hball : x ∈ Metric.ball (0 : ℝ) (1 / 2 : ℝ) := by
    change x ∈ Metric.ball (0 : ℝ) canonicalTestBump.rOut
    rw [← canonicalTestBump.support_eq]
    exact Function.mem_support.mpr hx'
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hball
  exact ⟨by linarith [hball.1], by linarith [hball.2]⟩

/-- Joint non-vacuity check: the standing hypotheses of `ionescuWainger_sharp_lower_bound`
are simultaneously satisfied by genuine exponents $p \in (1, 2)$ and $p \in (2, \infty)$,
the Schwartz multiplier `canonicalTestMultiplier`, and the scale sequence
$\varepsilon_N = (2 N^2)^{-1}$. -/
theorem nonempty_standing_hypotheses :
    ∃ (p₁ p₂ : ℝ) (m : 𝓢(ℝ, ℂ)) (ε : ℕ → ℝ),
      (1 < p₁ ∧ p₁ < 2) ∧ (2 < p₂) ∧
      Function.support (m : ℝ → ℂ) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ m 0 = 1 ∧
      (∀ N : ℕ, 1 ≤ N → 0 < ε N ∧ ε N ≤ ((N : ℝ) ^ 2)⁻¹) := by
  refine ⟨3 / 2, 3, canonicalTestMultiplier, fun N ↦ (2 * (N : ℝ) ^ 2)⁻¹,
    ⟨by norm_num, by norm_num⟩, by norm_num,
    support_canonicalTestMultiplier, canonicalTestMultiplier_zero, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  refine ⟨by positivity, ?_⟩
  exact inv_anti₀ hsq (by linarith)

end

end Papers.arxiv_2609_16426
