module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.DynamicProgram
public import Papers.arxiv_2606_07443.EGamma
public import Papers.arxiv_2606_07443.LrDistance
public import Papers.arxiv_2606_07443.Reduction
public import Papers.arxiv_2606_07443.SPROptimality

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End DP Optimality, Rényi Divergence, $E_\gamma$ Recovery, and Multi-Output $\ell_r$

This module completes the formalization of `arXiv:2606.07443v1` by connecting the structural
extreme-point theorem, the exact dynamic programming algorithm, and the closed-form mechanism
results across four headline consequences:

1. **End-to-end global $\varepsilon$-LDP optimality of the dynamic program**:
   `Papers.arxiv_2606_07443.optimalSPRChannel_isMax_constrained`,
   `Papers.arxiv_2606_07443.optimalSPRChannel_isMax_unconstrained`,
   `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel_isMax_constrained`,
   `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel_isMax_unconstrained`,
   `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel_isMax_constrained_fDiv`,
   `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel_isMax_unconstrained_fDiv`, and
   `Papers.arxiv_2606_07443.dp_optimal_general_unconstrained`.
2. **SPR and $O(\ell k^2)$ dynamic program optimality for Rényi divergences ($\alpha > 0$)**:
   `Papers.arxiv_2606_07443.renyiOrderGen`,
   `Papers.arxiv_2606_07443.convexOn_renyiOrderGen`,
   `Papers.arxiv_2606_07443.renyiDiv_toPMF_le_iff_discreteFDiv_renyiOrderGen_le`,
   `Papers.arxiv_2606_07443.exists_spr_optimal_renyiDiv_unconstrained`,
   `Papers.arxiv_2606_07443.exists_spr_optimal_renyiDiv_constrained`,
   `Papers.arxiv_2606_07443.dp_optimal_renyiDiv_unconstrained`, and
   `Papers.arxiv_2606_07443.dp_optimal_renyiDiv_constrained`.
3. **Recovery of the $E_\gamma$ upper bound directly from SPR optimality**:
   `Papers.arxiv_2606_07443.eGammaDiv_sprChannel_one`,
   `Papers.arxiv_2606_07443.eGammaDiv_sprChannel_eq`,
   `Papers.arxiv_2606_07443.sum_spr_block_eGamma_excess_le`,
   `Papers.arxiv_2606_07443.eGammaDiv_sprChannel_le`,
   `Papers.arxiv_2606_07443.eGammaDiv_pushforward_le_of_spr`, and
   `Papers.arxiv_2606_07443.hockeyStickDivReal_pushforward_le_of_spr`.
4. **Multi-output attainment ($2 \le |Y|$) for $\ell_r$ and $\ell_\infty$ (`PiLp`) maximization**:
   `Papers.arxiv_2606_07443.exists_binary_rr_isMaxOn_piLp_norm` and
   `Papers.arxiv_2606_07443.exists_binary_rr_isMaxOn_piLp_top_norm`.

## Main declarations

- `Papers.arxiv_2606_07443.optimalSPRChannel_isMax_constrained`,
  `Papers.arxiv_2606_07443.optimalSPRChannel_isMax_unconstrained`,
  `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel_isMax_constrained`,
  `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel_isMax_unconstrained`,
  `Papers.arxiv_2606_07443.dp_optimal_general_unconstrained`: end-to-end global optimality of
  the dynamic program output over all $\varepsilon$-LDP channels (both output-constrained and
  unconstrained).
- `Papers.arxiv_2606_07443.renyiOrderGen`,
  `Papers.arxiv_2606_07443.exists_spr_optimal_renyiDiv_unconstrained`,
  `Papers.arxiv_2606_07443.exists_spr_optimal_renyiDiv_constrained`,
  `Papers.arxiv_2606_07443.dp_optimal_renyiDiv_unconstrained`,
  `Papers.arxiv_2606_07443.dp_optimal_renyiDiv_constrained`: unified SPR and dynamic
  programming optimality for `InformationTheory.renyiDiv` at every finite order $\alpha > 0$
  (covering both $\alpha = 1$ KL divergence and $\alpha \ne 1$).
- `Papers.arxiv_2606_07443.eGammaDiv_sprChannel_eq`,
  `Papers.arxiv_2606_07443.sum_spr_block_eGamma_excess_le`,
  `Papers.arxiv_2606_07443.eGammaDiv_sprChannel_le`,
  `Papers.arxiv_2606_07443.eGammaDiv_pushforward_le_of_spr`,
  `Papers.arxiv_2606_07443.hockeyStickDivReal_pushforward_le_of_spr`: direct recovery of the
  $\varepsilon$-LDP $E_\gamma$ upper bound from SPR optimality and block decomposition (both
  for `eGammaDiv` and canonical `InformationTheory.hockeyStickDivReal`).
- `Papers.arxiv_2606_07443.exists_binary_rr_isMaxOn_piLp_norm`,
  `Papers.arxiv_2606_07443.exists_binary_rr_isMaxOn_piLp_top_norm`: exact attainment of
  $2^{1/r} \tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$ and
  $\tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$ (via `PiLp` and `ProbabilityTheory.finTvDist`)
  by binary randomized response inside every output alphabet $Y$ with $|Y| \ge 2$.

## Source correspondence

From `arXiv:2606.07443v1` (`sections/03_main_results.tex`,
`sections/05_dynamic_program.tex`, and
`appendix/D_egamma_proofs.tex`), proved under standard Lean axioms:
- Section 3.2 & Section 5: `optimalSPRChannel_isMax_constrained`,
  `optimalSPRChannel_isMax_unconstrained`, `unsortedOptimalSPRChannel_isMax_constrained`,
  `unsortedOptimalSPRChannel_isMax_unconstrained`, `dp_optimal_general_unconstrained`.
- Section 3.4: `renyiOrderGen`,
  `convexOn_renyiOrderGen`, `renyiDiv_toPMF_le_iff_discreteFDiv_renyiOrderGen_le`,
  `exists_spr_optimal_renyiDiv_unconstrained`, `exists_spr_optimal_renyiDiv_constrained`,
  `dp_optimal_renyiDiv_unconstrained`, `dp_optimal_renyiDiv_constrained`.
- Appendix D, Corollary: `eGammaDiv_sprChannel_one`, `eGammaDiv_sprChannel_eq`,
  `sum_spr_block_eGamma_excess_le`, `eGammaDiv_sprChannel_le`,
  `eGammaDiv_pushforward_le_of_spr`, `hockeyStickDivReal_pushforward_le_of_spr`.
- Section 3.4: `exists_binary_rr_isMaxOn_piLp_norm`,
  `exists_binary_rr_isMaxOn_piLp_top_norm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

section EndToEndDynamicProgramOptimality

private lemma comp_equiv_mem_ldpChannelSet {X X' Y : Type*} [Fintype Y] (e : X' ≃ X)
    {ε : ℝ} {Q : X → Y → ℝ} :
    (fun i y ↦ Q (e i) y) ∈ ldpChannelSet X' Y ε ↔ Q ∈ ldpChannelSet X Y ε := by
  rw [mem_ldpChannelSet_iff, mem_ldpChannelSet_iff, isLDPChannel_iff, isLDPChannel_iff,
    InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one,
    InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun ⟨⟨hnn, hsum⟩, hldp⟩ ↦ ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x x' y ↦ ?_⟩,
    fun ⟨⟨hnn, hsum⟩, hldp⟩ ↦ ⟨⟨fun i y ↦ hnn (e i) y, fun i ↦ hsum (e i)⟩,
      fun i i' y ↦ hldp (e i) (e i') y⟩⟩
  · simpa using hnn (e.symm x) y
  · simpa using hsum (e.symm x)
  · simpa using hldp (e.symm x) (e.symm x') y

private lemma pushforwardDist_comp_equiv {X X' Y : Type*} [Fintype X] [Fintype X']
    (e : X' ≃ X) (Q : X → Y → ℝ) (p : X → ℝ) :
    pushforwardDist (fun i y ↦ Q (e i) y) (p ∘ e) = pushforwardDist Q p := by
  ext y
  simp only [pushforwardDist_apply, Function.comp_apply]
  exact Equiv.sum_comp e (fun x ↦ p x * Q x y)

/-- **End-to-end constrained dynamic program optimality (LR-sorted alphabet)**: for
$1 \le \ell \le k$, $\varepsilon > 0$, LR-sorted $p, q$, and convex
$f : (0, \infty) \to \mathbb{R}$, zero-padding `optimalSPRChannel` to $\mathrm{Fin}\,\ell$ yields a
feasible channel in $\mathcal{Q}_{\varepsilon,\ell}$ that attains `optimalSPRValue` and
maximizes `discreteFDiv f` over all $Q \in \mathcal{Q}_{\varepsilon,\ell}$. -/
theorem optimalSPRChannel_isMax_constrained {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {ε : ℝ} (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hsrt : IsLRSorted p q) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    let hk : 0 < k := lt_of_lt_of_le hℓ1 hℓk
    let sStar := optimalSPRBlockCount f ε p q hk hℓ1
    let hsℓ : sStar ≤ ℓ := (optimalSPRBlockCount_mem_and_eq f ε p q hk hℓ1).1.2
    let Q_opt := relabelPad (Fin.castLEEmb hsℓ) (optimalSPRChannel f ε p q hk hℓ1 hℓk)
    1 ≤ sStar ∧ sStar ≤ ℓ ∧
      Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε ∧
      IsRelabeledZeroPadded (optimalSPRChannel f ε p q hk hℓ1 hℓk) Q_opt ∧
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        optimalSPRValue f ε p q hk hℓ1 ∧
      ∀ Q ∈ ldpChannelSet (Fin k) (Fin ℓ) ε,
        discreteFDiv f (pushforwardDist Q p) (pushforwardDist Q q) ≤
          discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) := by
  intro hk sStar hsℓ Q_opt
  have hs1 : 1 ≤ sStar := (optimalSPRBlockCount_mem_and_eq f ε p q hk hℓ1).1.1
  have hspr_mem := optimalSPRChannel_mem_ldpChannelSet f hε.le p q hk hℓ1 hℓk
  have hQ_opt_mem : Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε :=
    relabelPad_mem_ldpChannelSet (Fin.castLEEmb hsℓ) hspr_mem
  have hQ_opt_eq :
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        optimalSPRValue f ε p q hk hℓ1 := by
    rw [discreteFDiv_pushforwardDist_relabelPad,
      discreteFDiv_optimalSPRChannel_eq f hε.le p hq hk hℓ1 hℓk]
  refine ⟨hs1, hsℓ, hQ_opt_mem, relabelPad_isRelabeledZeroPadded _ _, hQ_opt_eq, fun Q hQ ↦ ?_⟩
  obtain ⟨s, π, Q_spr, hs1', hsℓ', _, _, hspr_eq, hspr_max⟩ :=
    exists_spr_optimal_constrained hℓ1 hℓk hε hp hq hsrt hf
  calc
    discreteFDiv f (pushforwardDist Q p) (pushforwardDist Q q)
        ≤ discreteFDiv f (pushforwardDist Q_spr p) (pushforwardDist Q_spr q) := hspr_max Q hQ
    _ = discreteFDiv f (pushforwardDist (sprChannel ε π) p)
          (pushforwardDist (sprChannel ε π) q) := hspr_eq
    _ ≤ discreteFDiv f (pushforwardDist (optimalSPRChannel f ε p q hk hℓ1 hℓk) p)
          (pushforwardDist (optimalSPRChannel f ε p q hk hℓ1 hℓk) q) :=
        discreteFDiv_sprChannel_le_optimalSPRChannel f hε.le p hq hk hℓ1 hℓk hs1' hsℓ' π
    _ = discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) := by
        rw [hQ_opt_eq, discreteFDiv_optimalSPRChannel_eq f hε.le p hq hk hℓ1 hℓk]

/-- **End-to-end unconstrained dynamic program optimality (LR-sorted alphabet)**: setting
$\ell = k$, `optimalSPRChannel` belongs to $\mathcal{Q}_{\varepsilon}(k, s^\star)$ with
$1 \le s^\star \le k$, attains `optimalSPRValue`, and maximizes `discreteFDiv f` across all
finite output alphabets $Y$ and all $Q \in \mathcal{Q}_{\varepsilon}(k, Y)$. -/
theorem optimalSPRChannel_isMax_unconstrained {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hsrt : IsLRSorted p q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    let sStar := optimalSPRBlockCount f ε p q hk hk
    let Q_opt := optimalSPRChannel f ε p q hk hk le_rfl
    1 ≤ sStar ∧ sStar ≤ k ∧
      Q_opt ∈ ldpChannelSet (Fin k) (Fin sStar) ε ∧
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        optimalSPRValue f ε p q hk hk ∧
      ∀ (Y : Type*) [Fintype Y] (Q : Fin k → Y → ℝ),
        Q ∈ ldpChannelSet (Fin k) Y ε →
        discreteFDiv f (pushforwardDist Q p) (pushforwardDist Q q) ≤
          discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) := by
  intro sStar Q_opt
  have hb := (optimalSPRBlockCount_mem_and_eq f ε p q hk hk).1
  refine ⟨hb.1, hb.2, optimalSPRChannel_mem_ldpChannelSet f hε.le p q hk hk le_rfl,
    discreteFDiv_optimalSPRChannel_eq f hε.le p hq hk hk le_rfl, fun Y _ Q hQ ↦ ?_⟩
  obtain ⟨s, π, hs1, hsk, _, hmax⟩ := exists_spr_optimal_unconstrained hε hp hq hsrt hf
  exact (hmax Y Q hQ).trans
    (discreteFDiv_sprChannel_le_optimalSPRChannel f hε.le p hq hk hk le_rfl hs1 hsk π)

/-- **End-to-end constrained dynamic program optimality (arbitrary $\mathrm{Fin}\,k$ pair)**:
without assuming $p, q$ are pre-sorted, sorting via `lrSortEquiv p q`, running `dpTable` with
budget $1 \le \ell \le k$, and zero-padding `unsortedOptimalSPRChannel` to $\mathrm{Fin}\,\ell$
yields a channel maximizing `discreteFDiv f` over all $Q \in \mathcal{Q}_{\varepsilon,\ell}$. -/
theorem unsortedOptimalSPRChannel_isMax_constrained {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {ε : ℝ} (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    let hk : 0 < k := lt_of_lt_of_le hℓ1 hℓk
    let σ := lrSortEquiv p q
    let sStar := optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hℓ1
    let hsℓ : sStar ≤ ℓ := (optimalSPRBlockCount_mem_and_eq f ε (p ∘ σ) (q ∘ σ) hk hℓ1).1.2
    let Q_opt := relabelPad (Fin.castLEEmb hsℓ) (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk)
    1 ≤ sStar ∧ sStar ≤ ℓ ∧
      Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε ∧
      IsRelabeledZeroPadded (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk) Q_opt ∧
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        optimalSPRValue f ε (p ∘ σ) (q ∘ σ) hk hℓ1 ∧
      ∀ Q ∈ ldpChannelSet (Fin k) (Fin ℓ) ε,
        discreteFDiv f (pushforwardDist Q p) (pushforwardDist Q q) ≤
          discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) := by
  intro hk σ sStar hsℓ Q_opt
  obtain ⟨hp_s, hq_s, hsrt⟩ := isLRSorted_comp_lrSortEquiv hp hq
  obtain ⟨hs1, hsℓ', _, _, hval, hopt⟩ :=
    optimalSPRChannel_isMax_constrained hℓ1 hℓk hε hp_s hq_s hsrt hf
  obtain ⟨hmem_u, hp_u, hq_u, hval_u⟩ :=
    discreteFDiv_unsortedOptimalSPRChannel_eq f hε.le p hq hk hℓ1 hℓk
  have hQ_opt_mem : Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε :=
    relabelPad_mem_ldpChannelSet (Fin.castLEEmb hsℓ) hmem_u
  have hQ_opt_val :
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        optimalSPRValue f ε (p ∘ σ) (q ∘ σ) hk hℓ1 := by
    rw [discreteFDiv_pushforwardDist_relabelPad, hval_u]
  refine ⟨hs1, hsℓ', hQ_opt_mem, relabelPad_isRelabeledZeroPadded _ _, hQ_opt_val, fun Q hQ ↦ ?_⟩
  let Q_s : Fin k → Fin ℓ → ℝ := fun i y ↦ Q (σ i) y
  have hQ_s_mem : Q_s ∈ ldpChannelSet (Fin k) (Fin ℓ) ε :=
    (comp_equiv_mem_ldpChannelSet σ).mpr hQ
  have hle := hopt Q_s hQ_s_mem
  rw [pushforwardDist_comp_equiv σ Q p, pushforwardDist_comp_equiv σ Q q, hval] at hle
  exact hle.trans_eq hQ_opt_val.symm

/-- **End-to-end unconstrained dynamic program optimality (arbitrary $\mathrm{Fin}\,k$ pair)**:
`unsortedOptimalSPRChannel` at budget $\ell = k$ maximizes `discreteFDiv f` across all finite
output alphabets $Y$ and all $Q \in \mathcal{Q}_{\varepsilon}(\mathrm{Fin}\,k, Y)$. -/
theorem unsortedOptimalSPRChannel_isMax_unconstrained {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    let σ := lrSortEquiv p q
    let sStar := optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hk
    let Q_opt := unsortedOptimalSPRChannel f ε p q hk hk le_rfl
    1 ≤ sStar ∧ sStar ≤ k ∧
      Q_opt ∈ ldpChannelSet (Fin k) (Fin sStar) ε ∧
      discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) =
        optimalSPRValue f ε (p ∘ σ) (q ∘ σ) hk hk ∧
      ∀ (Y : Type*) [Fintype Y] (Q : Fin k → Y → ℝ),
        Q ∈ ldpChannelSet (Fin k) Y ε →
        discreteFDiv f (pushforwardDist Q p) (pushforwardDist Q q) ≤
          discreteFDiv f (pushforwardDist Q_opt p) (pushforwardDist Q_opt q) := by
  intro σ sStar Q_opt
  obtain ⟨hp_s, hq_s, hsrt⟩ := isLRSorted_comp_lrSortEquiv hp hq
  obtain ⟨hs1, hsk, _, hval, hopt⟩ :=
    optimalSPRChannel_isMax_unconstrained hk hε hp_s hq_s hsrt hf
  obtain ⟨hmem_u, _, _, hval_u⟩ :=
    discreteFDiv_unsortedOptimalSPRChannel_eq f hε.le p hq hk hk le_rfl
  refine ⟨hs1, hsk, hmem_u, hval_u, fun Y _ Q hQ ↦ ?_⟩
  let Q_s : Fin k → Y → ℝ := fun i y ↦ Q (σ i) y
  have hQ_s_mem : Q_s ∈ ldpChannelSet (Fin k) Y ε :=
    (comp_equiv_mem_ldpChannelSet σ).mpr hQ
  have hle := hopt Y Q_s hQ_s_mem
  rw [pushforwardDist_comp_equiv σ Q p, pushforwardDist_comp_equiv σ Q q, hval] at hle
  exact hle.trans_eq hval_u.symm

/-- Measure-theoretic `InformationTheory.fDiv` companion to
`unsortedOptimalSPRChannel_isMax_constrained` when $f(1) = 0$. -/
theorem unsortedOptimalSPRChannel_isMax_constrained_fDiv {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {ε : ℝ} (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    let hk : 0 < k := lt_of_lt_of_le hℓ1 hℓk
    let σ := lrSortEquiv p q
    let sStar := optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hℓ1
    let hsℓ : sStar ≤ ℓ := (optimalSPRBlockCount_mem_and_eq f ε (p ∘ σ) (q ∘ σ) hk hℓ1).1.2
    let Q_opt := relabelPad (Fin.castLEEmb hsℓ) (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk)
    ∃ hQ_opt : Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε,
      1 ≤ sStar ∧ sStar ≤ ℓ ∧
      ∀ (Q : Fin k → Fin ℓ → ℝ) (hQ : Q ∈ ldpChannelSet (Fin k) (Fin ℓ) ε),
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq
            (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure := by
  intro hk σ sStar hsℓ Q_opt
  obtain ⟨hs1, hsℓ', hQ_opt_mem, _, _, hmax⟩ :=
    unsortedOptimalSPRChannel_isMax_constrained hℓ1 hℓk hε hp hq hf
  refine ⟨hQ_opt_mem, hs1, hsℓ', fun Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_opt :
      (pushforwardDist Q_opt p, pushforwardDist Q_opt q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q_opt, hQ_opt_mem, rfl, rfl⟩
  have hle := ENNReal.ofReal_le_ofReal (hmax Q hQ)
  convert hle using 1
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_Q
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_opt

/-- Measure-theoretic `InformationTheory.fDiv` companion to
`unsortedOptimalSPRChannel_isMax_unconstrained` when $f(1) = 0$. -/
theorem unsortedOptimalSPRChannel_isMax_unconstrained_fDiv {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    let σ := lrSortEquiv p q
    let sStar := optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hk
    let Q_opt := unsortedOptimalSPRChannel f ε p q hk hk le_rfl
    ∃ hQ_opt : Q_opt ∈ ldpChannelSet (Fin k) (Fin sStar) ε,
      1 ≤ sStar ∧ sStar ≤ k ∧
      ∀ (Y : Type*) [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
        (Q : Fin k → Y → ℝ) (hQ : Q ∈ ldpChannelSet (Fin k) Y ε),
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.fDiv f
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq
            (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure := by
  intro σ sStar Q_opt
  obtain ⟨hs1, hsk, hQ_opt_mem, _, hmax⟩ :=
    unsortedOptimalSPRChannel_isMax_unconstrained hk hε hp hq hf
  refine ⟨hQ_opt_mem, hs1, hsk, fun Y _ _ _ Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_opt :
      (pushforwardDist Q_opt p, pushforwardDist Q_opt q) ∈ jointRange ε p q (Fin sStar) :=
    mem_jointRange_iff.mpr ⟨Q_opt, hQ_opt_mem, rfl, rfl⟩
  have hle := ENNReal.ofReal_le_ofReal (hmax Y Q hQ)
  convert hle using 1
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_Q
  · exact fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange hp hq hf hf1 huv_opt

/-- **End-to-end DP optimality on an arbitrary finite input alphabet**: identifying $X$ with
$\mathrm{Fin}\,|X|$ via `Fintype.equivFin X`, `unsortedOptimalSPRChannel` produces a feasible
$\varepsilon$-LDP channel on $X$ with $1 \le s^\star \le |X|$ active outputs maximizing
`discreteFDiv f` across all finite output alphabets $Y$ and all
$Q \in \mathcal{Q}_{\varepsilon}(X, Y)$. -/
theorem dp_optimal_general_unconstrained {X : Type*} [Fintype X] {ε : ℝ} (hε : 0 < ε)
    {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    let hk : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨hP₀.exists_pos.choose⟩
    let p := P₀ ∘ e
    let q := P₁ ∘ e
    let σ := lrSortEquiv p q
    let sStar := optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hk
    let Q_opt : X → Fin sStar → ℝ :=
      fun x j ↦ unsortedOptimalSPRChannel f ε p q hk hk le_rfl (e.symm x) j
    1 ≤ sStar ∧ sStar ≤ Fintype.card X ∧
      Q_opt ∈ ldpChannelSet X (Fin sStar) ε ∧
      discreteFDiv f (pushforwardDist Q_opt P₀) (pushforwardDist Q_opt P₁) =
        optimalSPRValue f ε (p ∘ σ) (q ∘ σ) hk hk ∧
      ∀ (Y : Type*) [Fintype Y] (Q : X → Y → ℝ),
        Q ∈ ldpChannelSet X Y ε →
        discreteFDiv f (pushforwardDist Q P₀) (pushforwardDist Q P₁) ≤
          discreteFDiv f (pushforwardDist Q_opt P₀) (pushforwardDist Q_opt P₁) := by
  intro e hk p q σ sStar Q_opt
  have hp : IsProbDist p :=
    isProbDist_iff.mpr ⟨fun i ↦ hP₀.nonneg (e i), (Equiv.sum_comp e P₀).trans hP₀.sum_eq_one⟩
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun i ↦ hP₁.nonneg (e i), (Equiv.sum_comp e P₁).trans hP₁.sum_eq_one⟩
  obtain ⟨hs1, hsk, hmem_u, hval_u, hmax_u⟩ :=
    unsortedOptimalSPRChannel_isMax_unconstrained hk hε hp hq hf
  have hQ_opt_mem : Q_opt ∈ ldpChannelSet X (Fin sStar) ε :=
    (comp_equiv_mem_ldpChannelSet e.symm).mpr (by simpa [Q_opt] using hmem_u)
  have hp_opt : pushforwardDist Q_opt P₀ =
      pushforwardDist (unsortedOptimalSPRChannel f ε p q hk hk le_rfl) p := by
    ext j
    simp only [pushforwardDist_apply, Q_opt, p, Function.comp_apply]
    exact (Equiv.sum_comp e (fun x ↦ P₀ x *
      unsortedOptimalSPRChannel f ε (P₀ ∘ e) (P₁ ∘ e) hk hk le_rfl (e.symm x) j)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [e.symm_apply_apply])
  have hq_opt : pushforwardDist Q_opt P₁ =
      pushforwardDist (unsortedOptimalSPRChannel f ε p q hk hk le_rfl) q := by
    ext j
    simp only [pushforwardDist_apply, Q_opt, q, Function.comp_apply]
    exact (Equiv.sum_comp e (fun x ↦ P₁ x *
      unsortedOptimalSPRChannel f ε (P₀ ∘ e) (P₁ ∘ e) hk hk le_rfl (e.symm x) j)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [e.symm_apply_apply])
  refine ⟨hs1, hsk, hQ_opt_mem, by rw [hp_opt, hq_opt, hval_u], fun Y _ Q hQ ↦ ?_⟩
  let Q_e : Fin (Fintype.card X) → Y → ℝ := fun i y ↦ Q (e i) y
  have hQ_e_mem : Q_e ∈ ldpChannelSet (Fin (Fintype.card X)) Y ε :=
    (comp_equiv_mem_ldpChannelSet e).mpr hQ
  have hle := hmax_u Y Q_e hQ_e_mem
  rw [pushforwardDist_comp_equiv e Q P₀, pushforwardDist_comp_equiv e Q P₁, ← hp_opt, ← hq_opt]
    at hle
  exact hle

end EndToEndDynamicProgramOptimality

section RenyiDivergenceOptimality

variable {X Y Y₁ Y₂ : Type*}

/-- Unified convex $f$-divergence generator for Rényi divergences of all finite positive orders
$\alpha > 0$: `klGen` ($t \log t$) for $\alpha = 1$, and `renyiGen α` for $\alpha \ne 1$. -/
noncomputable def renyiOrderGen (α t : ℝ) : ℝ :=
  if α = 1 then klGen t else renyiGen α t

/-- Unfolding formula for `Papers.arxiv_2606_07443.renyiOrderGen`. -/
lemma renyiOrderGen_def (α t : ℝ) :
    renyiOrderGen α t = if α = 1 then klGen t else renyiGen α t := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.renyiOrderGen`. -/
@[simp, grind =]
lemma renyiOrderGen_apply (α t : ℝ) :
    renyiOrderGen α t = if α = 1 then klGen t else renyiGen α t := by rfl

/-- At $t = 1$, `renyiOrderGen α 1 = 0` for every $\alpha \in \mathbb{R}$. -/
theorem renyiOrderGen_one (α : ℝ) : renyiOrderGen α 1 = 0 := by
  rw [renyiOrderGen_def]
  split_ifs <;> simp

/-- Convexity of `renyiOrderGen α` on $(0, \infty)$ for every finite order $\alpha > 0$. -/
theorem convexOn_renyiOrderGen {α : ℝ} (hα : 0 < α) : ConvexOn ℝ (Set.Ioi 0) (renyiOrderGen α) := by
  by_cases hα₁ : α = 1
  · subst hα₁
    have hfun : renyiOrderGen 1 = klGen := by ext t; simp
    rw [hfun]
    exact convexOn_klGen
  · have hfun : renyiOrderGen α = renyiGen α := by
      ext t; simp [ite_eq_right hα₁]
    rw [hfun]
    exact convexOn_renyiGen hα hα₁

private lemma jointRange_pos_support [Fintype X] [Fintype Y] {ε : ℝ} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {u v : Y → ℝ} (huv : (u, v) ∈ jointRange ε p q Y)
    (y : Y) : (u y = 0 ∧ v y = 0) ∨ (0 < u y ∧ 0 < v y) := by
  obtain ⟨Q, hQ, rfl, rfl⟩ := mem_jointRange_iff.mp huv
  rw [mem_ldpChannelSet_iff] at hQ
  by_cases hy : IsActiveCol Q y
  · exact Or.inr ⟨pushforwardDist_pos_of_isActiveCol hp hQ.1 hQ.2 hy,
      pushforwardDist_pos_of_isActiveCol hq hQ.1 hQ.2 hy⟩
  · exact Or.inl ⟨pushforwardDist_eq_zero_of_not_isActiveCol hy,
      pushforwardDist_eq_zero_of_not_isActiveCol hy⟩

/-- Unified monotone equivalence between `InformationTheory.renyiDiv (ENNReal.ofReal α)` and
`discreteFDiv (renyiOrderGen α)` across possibly distinct finite output alphabets $Y_1, Y_2$ for
every finite order $\alpha > 0$ (both $\alpha = 1$ and $\alpha \ne 1$). -/
theorem renyiDiv_toPMF_le_iff_discreteFDiv_renyiOrderGen_le [Fintype X] [Fintype Y₁] [Fintype Y₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁] [MeasurableSpace Y₂]
    [MeasurableSingletonClass Y₂] {α ε : ℝ} (hα : 0 < α) {p q : X → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) {u₁ v₁ : Y₁ → ℝ} (huv₁ : (u₁, v₁) ∈ jointRange ε p q Y₁)
    {u₂ v₂ : Y₂ → ℝ} (huv₂ : (u₂, v₂) ∈ jointRange ε p q Y₂) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
        (isProbDist_of_mem_jointRange hp hq huv₁).1.toPMF.toMeasure
        (isProbDist_of_mem_jointRange hp hq huv₁).2.toPMF.toMeasure ≤
      InformationTheory.renyiDiv (ENNReal.ofReal α)
        (isProbDist_of_mem_jointRange hp hq huv₂).1.toPMF.toMeasure
        (isProbDist_of_mem_jointRange hp hq huv₂).2.toPMF.toMeasure ↔
      discreteFDiv (renyiOrderGen α) u₁ v₁ ≤ discreteFDiv (renyiOrderGen α) u₂ v₂ := by
  classical
  by_cases hα₁ : α = 1
  · subst hα₁
    have hfun : renyiOrderGen 1 = klGen := by ext t; simp
    rw [ENNReal.ofReal_one, renyiDiv_one_toPMF_eq_ofReal_discreteFDiv hp hq huv₁,
      renyiDiv_one_toPMF_eq_ofReal_discreteFDiv hp hq huv₂, hfun]
    have hnn₂ : 0 ≤ discreteFDiv klGen u₂ v₂ :=
      discreteFDiv_nonneg_of_pos_support convexOn_klGen klGen_one
        (isProbDist_of_mem_jointRange hp hq huv₂).1
        (isProbDist_of_mem_jointRange hp hq huv₂).2 (jointRange_pos_support hp hq huv₂)
    exact ENNReal.ofReal_le_ofReal_iff hnn₂
  · have hfun : renyiOrderGen α = renyiGen α := by
      ext t; simp [ite_eq_right hα₁]
    rw [hfun]
    obtain ⟨hH₁_pos, hHI₁⟩ := hellingerIntegral_toPMF_eq_ofReal_jointRange hα hp hq huv₁
    obtain ⟨hH₂_pos, hHI₂⟩ := hellingerIntegral_toPMF_eq_ofReal_jointRange hα hp hq huv₂
    let hu₁ := (isProbDist_of_mem_jointRange hp hq huv₁).1
    let hv₁ := (isProbDist_of_mem_jointRange hp hq huv₁).2
    let hu₂ := (isProbDist_of_mem_jointRange hp hq huv₂).1
    let hv₂ := (isProbDist_of_mem_jointRange hp hq huv₂).2
    set H₁ : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y₁ ↦ 0 < v₁ y), v₁ y * (u₁ y / v₁ y) ^ α
    set H₂ : ℝ := ∑ y ∈ Finset.univ.filter (fun y : Y₂ ↦ 0 < v₂ y), v₂ y * (u₂ y / v₂ y) ^ α
    have hD₁ :
        InformationTheory.renyiDiv (ENNReal.ofReal α) hu₁.toPMF.toMeasure hv₁.toPMF.toMeasure =
          ENNReal.ofReal ((α - 1)⁻¹ * Real.log H₁) := by
      rw [InformationTheory.renyiDiv_ofReal hα hα₁, hHI₁, ENNReal.log_ofReal_of_pos hH₁_pos,
        ← EReal.coe_mul, EReal.real_coe_toENNReal]
    have hD₂ :
        InformationTheory.renyiDiv (ENNReal.ofReal α) hu₂.toPMF.toMeasure hv₂.toPMF.toMeasure =
          ENNReal.ofReal ((α - 1)⁻¹ * Real.log H₂) := by
      rw [InformationTheory.renyiDiv_ofReal hα hα₁, hHI₂, ENNReal.log_ofReal_of_pos hH₂_pos,
        ← EReal.coe_mul, EReal.real_coe_toENNReal]
    have hH₁_eq : H₁ = if 1 < α then 1 + discreteFDiv (renyiGen α) u₁ v₁
        else 1 - discreteFDiv (renyiGen α) u₁ v₁ :=
      hellingerSum_eq_discreteFDiv_renyiGen hα₁ hv₁
    have hH₂_eq : H₂ = if 1 < α then 1 + discreteFDiv (renyiGen α) u₂ v₂
        else 1 - discreteFDiv (renyiGen α) u₂ v₂ :=
      hellingerSum_eq_discreteFDiv_renyiGen hα₁ hv₂
    have hnn₂ : 0 ≤ (α - 1)⁻¹ * Real.log H₂ := by
      have hnn := discreteFDiv_nonneg_of_pos_support (convexOn_renyiGen hα hα₁)
        (renyiGen_one α) hu₂ hv₂ (jointRange_pos_support hp hq huv₂)
      rcases lt_or_gt_of_ne hα₁ with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le)] at hH₂_eq
        exact mul_nonneg_of_nonpos_of_nonpos
          (inv_lt_zero.mpr (sub_lt_zero.mpr hlt)).le (Real.log_nonpos hH₂_pos.le (by linarith))
      · rw [ite_eq_left hgt] at hH₂_eq
        exact mul_nonneg (inv_pos.mpr (sub_pos.mpr hgt)).le (Real.log_nonneg (by linarith))
    rw [hD₁, hD₂, ENNReal.ofReal_le_ofReal_iff hnn₂]
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hinv_neg : (α - 1)⁻¹ < 0 := inv_lt_zero.mpr (sub_lt_zero.mpr hlt)
      rw [mul_le_mul_left_of_neg hinv_neg, Real.log_le_log_iff hH₂_pos hH₁_pos]
      rw [ite_eq_right (not_lt.mpr hlt.le)] at hH₁_eq hH₂_eq
      rw [hH₁_eq, hH₂_eq]
      constructor <;> intro h <;> linarith
    · have hinv_pos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt)
      rw [mul_le_mul_iff_of_pos_left hinv_pos, Real.log_le_log_iff hH₁_pos hH₂_pos]
      rw [ite_eq_left hgt] at hH₁_eq hH₂_eq
      rw [hH₁_eq, hH₂_eq]
      constructor <;> intro h <;> linarith

/-- **Unconstrained SPR optimality for Rényi divergences (Proposition
`prop:renyi_divergence_optimality`)**: for every finite order $\alpha > 0$, privacy parameter
$\varepsilon > 0$, and probability distributions $P_0, P_1$ on $X$, there exists a sorting
permutation $\sigma : \mathrm{Fin}\,|X| \simeq X$ and an SPR mechanism $Q^\pi \circ \sigma^{-1}$
with $1 \le s \le |X|$ active outputs maximizing $D_\alpha(Q^\top P_0 \| Q^\top P_1)$ over all
finite-output $\varepsilon$-LDP channels. -/
theorem exists_spr_optimal_renyiDiv_unconstrained {X : Type*} [Fintype X] {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    ∃ (σ : Fin (Fintype.card X) ≃ X) (s : ℕ) (π : LRPartition (Fintype.card X) s)
      (hspr : (fun x j ↦ sprChannel ε π (σ.symm x) j) ∈ ldpChannelSet X (Fin s) ε),
      1 ≤ s ∧ s ≤ Fintype.card X ∧
      IsLRSorted (P₀ ∘ σ) (P₁ ∘ σ) ∧
      ∀ (Y : Type*) [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
        (Q : X → Y → ℝ) (hQ : Q ∈ ldpChannelSet X Y ε),
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hP₁ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hspr).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hP₁
            (mem_ldpChannelSet_iff.mp hspr).1).toPMF.toMeasure := by
  obtain ⟨σ, s, π, hs1, hsX, hσ_srt, hspr, hmax⟩ :=
    exists_spr_optimal_unconstrained_general hε hP₀ hP₁ (convexOn_renyiOrderGen hα)
  refine ⟨σ, s, π, hspr, hs1, hsX, hσ_srt, fun Y _ _ _ Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q P₀, pushforwardDist Q P₁) ∈ jointRange ε P₀ P₁ Y :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_spr :
      (pushforwardDist (fun x j ↦ sprChannel ε π (σ.symm x) j) P₀,
       pushforwardDist (fun x j ↦ sprChannel ε π (σ.symm x) j) P₁) ∈
        jointRange ε P₀ P₁ (Fin s) :=
    mem_jointRange_iff.mpr ⟨_, hspr, rfl, rfl⟩
  have hiff := renyiDiv_toPMF_le_iff_discreteFDiv_renyiOrderGen_le hα hP₀ hP₁ huv_Q huv_spr
  convert hiff.mpr (hmax Y Q hQ) using 1

/-- **Output-constrained SPR optimality for Rényi divergences (Proposition
`prop:renyi_divergence_optimality`)**: for every finite order $\alpha > 0$, output budget
$1 \le \ell \le k$, $\varepsilon > 0$, and LR-sorted $p, q$, there exists a relabeled/zero-padded
SPR channel $Q_{\mathrm{opt}} \in \mathcal{Q}_{\varepsilon,\ell}$ with $1 \le s \le \ell$ active
outputs maximizing $D_\alpha(Q^\top p \| Q^\top q)$ over $\mathcal{Q}_{\varepsilon,\ell}$. -/
theorem exists_spr_optimal_renyiDiv_constrained {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) (hsrt : IsLRSorted p q) :
    ∃ (s : ℕ) (π : LRPartition k s) (Q_opt : Fin k → Fin ℓ → ℝ)
      (hQ_opt : Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε),
      1 ≤ s ∧ s ≤ ℓ ∧
      IsRelabeledZeroPadded (sprChannel ε π) Q_opt ∧
      ∀ (Q : Fin k → Fin ℓ → ℝ) (hQ : Q ∈ ldpChannelSet (Fin k) (Fin ℓ) ε),
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq
            (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure := by
  obtain ⟨s, π, Q_opt, hs1, hsℓ, hQ_opt, hpad, _, hmax⟩ :=
    exists_spr_optimal_constrained hℓ1 hℓk hε hp hq hsrt (convexOn_renyiOrderGen hα)
  refine ⟨s, π, Q_opt, hQ_opt, hs1, hsℓ, hpad, fun Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_opt :
      (pushforwardDist Q_opt p, pushforwardDist Q_opt q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q_opt, hQ_opt, rfl, rfl⟩
  have hiff := renyiDiv_toPMF_le_iff_discreteFDiv_renyiOrderGen_le hα hp hq huv_Q huv_opt
  convert hiff.mpr (hmax Q hQ) using 1

/-- **End-to-end $O(k^3)$ dynamic program optimality for Rényi divergences (Proposition
`prop:renyi_divergence_optimality`)**: for every finite order $\alpha > 0$, $\varepsilon > 0$, and
arbitrary $p, q : \mathrm{Fin}\,k \to \mathbb{R}$, running `unsortedOptimalSPRChannel` with
`renyiOrderGen α` at budget $\ell = k$ yields an SPR channel maximizing `InformationTheory.renyiDiv
(ENNReal.ofReal α)` across all finite output alphabets $Y$ and $Q \in \mathcal{Q}_\varepsilon$. -/
theorem dp_optimal_renyiDiv_unconstrained {k : ℕ} (hk : 0 < k) {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    let σ := lrSortEquiv p q
    let f := renyiOrderGen α
    let sStar := optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hk
    let Q_opt := unsortedOptimalSPRChannel f ε p q hk hk le_rfl
    ∃ hQ_opt : Q_opt ∈ ldpChannelSet (Fin k) (Fin sStar) ε,
      1 ≤ sStar ∧ sStar ≤ k ∧
      ∀ (Y : Type*) [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
        (Q : Fin k → Y → ℝ) (hQ : Q ∈ ldpChannelSet (Fin k) Y ε),
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq
            (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure := by
  intro σ f sStar Q_opt
  obtain ⟨hs1, hsk, hQ_opt_mem, _, hmax⟩ :=
    unsortedOptimalSPRChannel_isMax_unconstrained hk hε hp hq (convexOn_renyiOrderGen hα)
  refine ⟨hQ_opt_mem, hs1, hsk, fun Y _ _ _ Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_opt :
      (pushforwardDist Q_opt p, pushforwardDist Q_opt q) ∈ jointRange ε p q (Fin sStar) :=
    mem_jointRange_iff.mpr ⟨Q_opt, hQ_opt_mem, rfl, rfl⟩
  have hiff := renyiDiv_toPMF_le_iff_discreteFDiv_renyiOrderGen_le hα hp hq huv_Q huv_opt
  convert hiff.mpr (hmax Y Q hQ) using 1

/-- **End-to-end $O(\ell k^2)$ constrained dynamic program optimality for Rényi divergences
(Proposition `prop:renyi_divergence_optimality`)**: for every finite order $\alpha > 0$,
$1 \le \ell \le k$, $\varepsilon > 0$, and arbitrary $p, q : \mathrm{Fin}\,k \to \mathbb{R}$,
zero-padding `unsortedOptimalSPRChannel (renyiOrderGen α)` to $\mathrm{Fin}\,\ell$ yields a
channel maximizing `InformationTheory.renyiDiv (ENNReal.ofReal α)` over
$\mathcal{Q}_{\varepsilon,\ell}$. -/
theorem dp_optimal_renyiDiv_constrained {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    let hk : 0 < k := lt_of_lt_of_le hℓ1 hℓk
    let σ := lrSortEquiv p q
    let f := renyiOrderGen α
    let sStar := optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hℓ1
    let hsℓ : sStar ≤ ℓ := (optimalSPRBlockCount_mem_and_eq f ε (p ∘ σ) (q ∘ σ) hk hℓ1).1.2
    let Q_opt := relabelPad (Fin.castLEEmb hsℓ) (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk)
    ∃ hQ_opt : Q_opt ∈ ldpChannelSet (Fin k) (Fin ℓ) ε,
      1 ≤ sStar ∧ sStar ≤ ℓ ∧
      ∀ (Q : Fin k → Fin ℓ → ℝ) (hQ : Q ∈ ldpChannelSet (Fin k) (Fin ℓ) ε),
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (isProbDist_pushforwardDist hp (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure
          (isProbDist_pushforwardDist hq
            (mem_ldpChannelSet_iff.mp hQ_opt).1).toPMF.toMeasure := by
  intro hk σ f sStar hsℓ Q_opt
  obtain ⟨hs1, hsℓ', hQ_opt_mem, _, _, hmax⟩ :=
    unsortedOptimalSPRChannel_isMax_constrained hℓ1 hℓk hε hp hq (convexOn_renyiOrderGen hα)
  refine ⟨hQ_opt_mem, hs1, hsℓ', fun Q hQ ↦ ?_⟩
  have huv_Q : (pushforwardDist Q p, pushforwardDist Q q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q, hQ, rfl, rfl⟩
  have huv_opt :
      (pushforwardDist Q_opt p, pushforwardDist Q_opt q) ∈ jointRange ε p q (Fin ℓ) :=
    mem_jointRange_iff.mpr ⟨Q_opt, hQ_opt_mem, rfl, rfl⟩
  have hiff := renyiDiv_toPMF_le_iff_discreteFDiv_renyiOrderGen_le hα hp hq huv_Q huv_opt
  convert hiff.mpr (hmax Q hQ) using 1

end RenyiDivergenceOptimality

section EGammaFromSPROptimality

/-- For a $1$-block SPR mechanism $\pi \in \mathrm{LRPartition}\,k\,1$, the channel is
input-independent ($M_0^\pi = M_1^\pi$), hence $E_\gamma(M_0^\pi \| M_1^\pi) = 0$
for $\gamma \ge 1$. -/
theorem eGammaDiv_sprChannel_one {k : ℕ} {ε γ : ℝ} (hγ : 1 ≤ γ)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (π : LRPartition k 1) :
    eGammaDiv γ (pushforwardDist (sprChannel ε π) p) (pushforwardDist (sprChannel ε π) q) = 0 := by
  have hmem : ∀ x : Fin k, x ∈ π.block 0 := fun x ↦ by
    obtain ⟨j, hj⟩ := π.cover x
    exact Subsingleton.elim j 0 ▸ hj
  have hspr : ∀ x : Fin k, sprChannel ε π x 0 = 1 := fun x ↦ by
    rw [sprChannel_apply, ite_eq_left (hmem x)]
    have hden : Real.exp ε ≠ 0 := Real.exp_ne_zero ε
    have h1 : Real.exp ε + ((1 : ℕ) : ℝ) - 1 = Real.exp ε := by norm_num
    rw [h1, div_self hden]
  have hp0 : pushforwardDist (sprChannel ε π) p 0 = 1 := by
    rw [pushforwardDist_apply]
    simp_rw [hspr, mul_one]
    exact hp.sum_eq_one
  have hq0 : pushforwardDist (sprChannel ε π) q 0 = 1 := by
    rw [pushforwardDist_apply]
    simp_rw [hspr, mul_one]
    exact hq.sum_eq_one
  rw [eGammaDiv_def, Fin.sum_univ_one, hp0, hq0]
  exact max_eq_left (by linarith)

/-- **SPR partition $E_\gamma$ formula (`eq:egamma-spr-partition-value`)**: for $\varepsilon > 0$
and probability distributions $p, q$ on $\mathrm{Fin}\,k$ ($k > 0$),
$$E_\gamma((Q^\pi)^\top p \| (Q^\pi)^\top q)
= \frac{e^\varepsilon - 1}{e^\varepsilon + s - 1}
\sum_{j=1}^s \max\!\left(0,\, p(B_j) - \gamma q(B_j)
  - \frac{\gamma - 1}{e^\varepsilon - 1}\right).$$ -/
theorem eGammaDiv_sprChannel_eq {k s : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (γ : ℝ)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (π : LRPartition k s) :
    eGammaDiv γ (pushforwardDist (sprChannel ε π) p) (pushforwardDist (sprChannel ε π) q) =
      ((Real.exp ε - 1) / (Real.exp ε + (s : ℝ) - 1)) *
        ∑ j : Fin s,
          max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) -
            (γ - 1) / (Real.exp ε - 1)) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast π.one_le_of_pos hk
  have hexp_sub_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_pos : 0 < Real.exp ε + (s : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hfac_pos : 0 < (Real.exp ε - 1) / (Real.exp ε + (s : ℝ) - 1) :=
    div_pos hexp_sub_pos hden_pos
  have hpush : ∀ (r : Fin k → ℝ), IsProbDist r → ∀ j : Fin s,
      pushforwardDist (sprChannel ε π) r j =
        (1 + (Real.exp ε - 1) * ∑ i ∈ π.block j, r i) / (Real.exp ε + (s : ℝ) - 1) := by
    intro r hr j
    rw [pushforwardDist_apply]
    have hpt : ∀ i : Fin k, r i * sprChannel ε π i j =
        (r i + (Real.exp ε - 1) * (if i ∈ π.block j then r i else 0)) /
          (Real.exp ε + (s : ℝ) - 1) := by
      intro i
      rw [sprChannel_apply]
      by_cases hi : i ∈ π.block j
      · rw [ite_eq_left hi, ite_eq_left hi]; ring
      · rw [ite_eq_right hi, ite_eq_right hi]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hr.sum_eq_one]
    have hfilt : (∑ i : Fin k, if i ∈ π.block j then r i else 0) = ∑ i ∈ π.block j, r i := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [hfilt]
  rw [eGammaDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hpush p hp j, hpush q hq j]
  have hid :
      (1 + (Real.exp ε - 1) * ∑ i ∈ π.block j, p i) / (Real.exp ε + (s : ℝ) - 1) -
          γ * ((1 + (Real.exp ε - 1) * ∑ i ∈ π.block j, q i) / (Real.exp ε + (s : ℝ) - 1)) =
        ((Real.exp ε - 1) / (Real.exp ε + (s : ℝ) - 1)) *
          ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) -
            (γ - 1) / (Real.exp ε - 1)) := by
    field_simp [hexp_sub_pos.ne', hden_pos.ne']
    ring
  rw [hid, mul_max_of_nonneg _ _ hfac_pos.le, mul_zero]

/-- **Block-positive bound (`eq:block-positive-bound`)**: for any $\varepsilon > 0$, $\gamma \ge 1$,
and LR-contiguous partition $\pi$ of $[k]$,
$$\sum_{j=1}^s \max\!\left(0,\, p(B_j) - \gamma q(B_j) - \frac{\gamma - 1}{e^\varepsilon - 1}\right)
\le \max\!\left(0,\, E_\gamma(p \| q) - \frac{\gamma - 1}{e^\varepsilon - 1}\right).$$ -/
theorem sum_spr_block_eGamma_excess_le {k s : ℕ} {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 ≤ γ)
    (p q : Fin k → ℝ) (π : LRPartition k s) :
    ∑ j : Fin s,
        max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) -
          (γ - 1) / (Real.exp ε - 1)) ≤
      max 0 (eGammaDiv γ p q - (γ - 1) / (Real.exp ε - 1)) := by
  classical
  set c : ℝ := (γ - 1) / (Real.exp ε - 1)
  have hexp_sub_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hc_nonneg : 0 ≤ c := div_nonneg (sub_nonneg.mpr hγ) hexp_sub_pos.le
  let Pos : Finset (Fin s) := Finset.univ.filter fun j : Fin s ↦
    c < (∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i)
  rcases Finset.eq_empty_or_nonempty Pos with hPos_empty | hPos_ne
  · have hzero : ∀ j : Fin s,
        max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) - c) = 0 := by
      intro j
      have hnot : j ∉ Pos := hPos_empty ▸ Finset.notMem_empty j
      have hle : (∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) ≤ c := by
        simpa [Pos, Finset.mem_filter, Finset.mem_univ, true_and] using hnot
      exact max_eq_left (sub_nonpos.mpr hle)
    simp_rw [hzero, Finset.sum_const_zero]
    exact le_max_left 0 _
  · have hsum_pos_eq :
        ∑ j : Fin s, max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) - c) =
          (∑ j ∈ Pos, ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i))) -
            (Pos.card : ℝ) * c := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin s ↦ c < (∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i))
        (fun j : Fin s ↦ max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) - c))).symm
      have hrest :
          ∑ j ∈ Finset.univ.filter
              (fun j : Fin s ↦ ¬ c < (∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i)),
            max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) - c) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hle : (∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) ≤ c :=
          not_lt.mp (Finset.mem_filter.mp hj).2
        exact max_eq_left (sub_nonpos.mpr hle)
      rw [hsplit, hrest, add_zero]
      have hpos_terms :
          ∑ j ∈ Pos, max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) - c) =
            ∑ j ∈ Pos, ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) - c) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hgt : c < (∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) :=
          (Finset.mem_filter.mp hj).2
        exact max_eq_right (sub_nonneg.mpr hgt.le)
      change ∑ j ∈ Pos, _ = _
      rw [hpos_terms, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_ge1 : (1 : ℝ) ≤ (Pos.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPos_ne
    have hcard_mul : c ≤ (Pos.card : ℝ) * c := le_mul_of_one_le_left hc_nonneg hcard_ge1
    have hblock_le :
        ∑ j ∈ Pos, ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i)) ≤
          eGammaDiv γ p q := by
      have h1 :
          ∑ j ∈ Pos, ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i)) =
            ∑ j ∈ Pos, ∑ i ∈ π.block j, (p i - γ * q i) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      have h2 :
          ∑ j ∈ Pos, ∑ i ∈ π.block j, (p i - γ * q i) ≤
            ∑ j ∈ Pos, ∑ i ∈ π.block j, max 0 (p i - γ * q i) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ le_max_right 0 _
      have h3 :
          ∑ j ∈ Pos, ∑ i ∈ π.block j, max 0 (p i - γ * q i) =
            ∑ i ∈ Pos.biUnion π.block, max 0 (p i - γ * q i) := by
        refine (Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ π.disjoint hne).symm
      have h4 :
          ∑ i ∈ Pos.biUnion π.block, max 0 (p i - γ * q i) ≤
            ∑ i : Fin k, max 0 (p i - γ * q i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_left 0 _
      rw [h1, eGammaDiv_def]
      exact h2.trans (h3.trans_le h4)
    refine le_trans ?_ (le_max_right 0 _)
    linarith [hsum_pos_eq]

/-- $E_\gamma$ upper bound for every SPR mechanism `sprChannel ε π`, proved by combining
`eGammaDiv_sprChannel_eq` and `sum_spr_block_eGamma_excess_le`. -/
theorem eGammaDiv_sprChannel_le {k s : ℕ} (hk : 0 < k) {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 ≤ γ)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (π : LRPartition k s) :
    eGammaDiv γ (pushforwardDist (sprChannel ε π) p) (pushforwardDist (sprChannel ε π) q) ≤
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv γ p q +
        (1 - γ) / (Real.exp ε + 1)) := by
  have hs1 : 1 ≤ s := π.one_le_of_pos hk
  rcases eq_or_lt_of_le hs1 with rfl | hs2
  · rw [eGammaDiv_sprChannel_one hγ hp hq π]
    exact le_max_left 0 _
  · have hexp_sub_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hden1_pos : 0 < Real.exp ε + 1 := by positivity
    have hdens_pos : 0 < Real.exp ε + (s : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith [Real.exp_pos ε]
    have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    have hfac_le :
        (Real.exp ε - 1) / (Real.exp ε + (s : ℝ) - 1) ≤
          (Real.exp ε - 1) / (Real.exp ε + 1) :=
      div_le_div_of_nonneg_left hexp_sub_pos.le hden1_pos (by linarith)
    have hfac1_nonneg : 0 ≤ (Real.exp ε - 1) / (Real.exp ε + 1) :=
      div_nonneg hexp_sub_pos.le hden1_pos.le
    have hfacs_nonneg : 0 ≤ (Real.exp ε - 1) / (Real.exp ε + (s : ℝ) - 1) :=
      div_nonneg hexp_sub_pos.le hdens_pos.le
    rw [eGammaDiv_sprChannel_eq hk hε γ hp hq π]
    calc
      ((Real.exp ε - 1) / (Real.exp ε + (s : ℝ) - 1)) *
          ∑ j : Fin s,
            max 0 ((∑ i ∈ π.block j, p i) - γ * (∑ i ∈ π.block j, q i) -
              (γ - 1) / (Real.exp ε - 1))
          ≤ ((Real.exp ε - 1) / (Real.exp ε + (s : ℝ) - 1)) *
              max 0 (eGammaDiv γ p q - (γ - 1) / (Real.exp ε - 1)) :=
            mul_le_mul_of_nonneg_left (sum_spr_block_eGamma_excess_le hε hγ p q π) hfacs_nonneg
      _ ≤ ((Real.exp ε - 1) / (Real.exp ε + 1)) *
              max 0 (eGammaDiv γ p q - (γ - 1) / (Real.exp ε - 1)) :=
            mul_le_mul_of_nonneg_right hfac_le (le_max_left 0 _)
      _ = max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv γ p q +
              (1 - γ) / (Real.exp ε + 1)) := by
            rw [mul_max_of_nonneg _ _ hfac1_nonneg, mul_zero]
            congr 1
            field_simp [hexp_sub_pos.ne', hden1_pos.ne']
            ring

/-- **Appendix D Corollary (`sec:proof-optimal-egamma`)**: recovery of the $\varepsilon$-LDP
$E_\gamma$ upper bound for every finite-output $\varepsilon$-LDP mechanism directly from SPR
optimality (`exists_spr_optimal_unconstrained_general`) and `eGammaDiv_sprChannel_le`. -/
theorem eGammaDiv_pushforward_le_of_spr {X Y : Type*} [Fintype X] [Fintype Y] {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ} (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁)
    {Q : X → Y → ℝ} (hQ : Q ∈ ldpChannelSet X Y ε) :
    eGammaDiv γ (pushforwardDist Q P₀) (pushforwardDist Q P₁) ≤
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) * eGammaDiv γ P₀ P₁ +
        (1 - γ) / (Real.exp ε + 1)) := by
  have hcvx : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ max 0 (t - γ)) :=
    (convexOn_eGammaGen γ).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  obtain ⟨σ, s, π, _, _, _, hspr_mem, hmax⟩ :=
    exists_spr_optimal_unconstrained_general hε hP₀ hP₁ hcvx
  let Q_spr : X → Fin s → ℝ := fun x j ↦ sprChannel ε π (σ.symm x) j
  have hQ_mem := mem_ldpChannelSet_iff.mp hQ
  have hspr_mem' := mem_ldpChannelSet_iff.mp hspr_mem
  have hM₁_nn : ∀ y : Y, 0 ≤ pushforwardDist Q P₁ y :=
    (isProbDist_pushforwardDist hP₁ hQ_mem.1).nonneg
  have hM_ac : ∀ y : Y, pushforwardDist Q P₁ y = 0 → pushforwardDist Q P₀ y = 0 := fun y hy ↦
    (pushforwardDist_eq_zero_iff hP₀ hP₁ hQ_mem.1 hQ_mem.2 y).mpr hy
  have hS₁_nn : ∀ j : Fin s, 0 ≤ pushforwardDist Q_spr P₁ j :=
    (isProbDist_pushforwardDist hP₁ hspr_mem'.1).nonneg
  have hS_ac : ∀ j : Fin s, pushforwardDist Q_spr P₁ j = 0 → pushforwardDist Q_spr P₀ j = 0 :=
    fun j hj ↦ (pushforwardDist_eq_zero_iff hP₀ hP₁ hspr_mem'.1 hspr_mem'.2 j).mpr hj
  have hdiv_le :
      eGammaDiv γ (pushforwardDist Q P₀) (pushforwardDist Q P₁) ≤
        eGammaDiv γ (pushforwardDist Q_spr P₀) (pushforwardDist Q_spr P₁) := by
    rw [eGammaDiv_eq_discreteFDiv_of_ac γ hM₁_nn hM_ac,
      eGammaDiv_eq_discreteFDiv_of_ac γ hS₁_nn hS_ac]
    exact hmax Y Q hQ
  have hP₀_s : IsProbDist (P₀ ∘ σ) :=
    isProbDist_iff.mpr ⟨fun i ↦ hP₀.nonneg (σ i), (Equiv.sum_comp σ P₀).trans hP₀.sum_eq_one⟩
  have hP₁_s : IsProbDist (P₁ ∘ σ) :=
    isProbDist_iff.mpr ⟨fun i ↦ hP₁.nonneg (σ i), (Equiv.sum_comp σ P₁).trans hP₁.sum_eq_one⟩
  have hpush0 :
      pushforwardDist Q_spr P₀ = pushforwardDist (sprChannel ε π) (P₀ ∘ σ) := by
    ext j
    simp only [pushforwardDist_apply, Q_spr, Function.comp_apply]
    exact (Equiv.sum_comp σ (fun x ↦ P₀ x * sprChannel ε π (σ.symm x) j)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [σ.symm_apply_apply])
  have hpush1 :
      pushforwardDist Q_spr P₁ = pushforwardDist (sprChannel ε π) (P₁ ∘ σ) := by
    ext j
    simp only [pushforwardDist_apply, Q_spr, Function.comp_apply]
    exact (Equiv.sum_comp σ (fun x ↦ P₁ x * sprChannel ε π (σ.symm x) j)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [σ.symm_apply_apply])
  have hE_eq : eGammaDiv γ (P₀ ∘ σ) (P₁ ∘ σ) = eGammaDiv γ P₀ P₁ := by
    simp only [eGammaDiv_def, Function.comp_apply]
    exact Equiv.sum_comp σ (fun x ↦ max 0 (P₀ x - γ * P₁ x))
  have hk : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨hP₀.exists_pos.choose⟩
  refine hdiv_le.trans ?_
  rw [hpush0, hpush1]
  exact (eGammaDiv_sprChannel_le hk hε hγ hP₀_s hP₁_s π).trans_eq (by rw [hE_eq])

/-- Canonical `InformationTheory.hockeyStickDivReal` version of
`eGammaDiv_pushforward_le_of_spr` (Appendix D Corollary). -/
theorem hockeyStickDivReal_pushforward_le_of_spr {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 ≤ γ) {P₀ P₁ : X → ℝ}
    (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) {Q : X → Y → ℝ}
    (hQ : Q ∈ ldpChannelSet X Y ε) :
    InformationTheory.hockeyStickDivReal γ
        (isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure
        (isProbDist_pushforwardDist hP₁ (mem_ldpChannelSet_iff.mp hQ).1).toPMF.toMeasure ≤
      max 0 (((Real.exp ε - 1) / (Real.exp ε + 1)) *
          InformationTheory.hockeyStickDivReal γ hP₀.toPMF.toMeasure hP₁.toPMF.toMeasure +
        (1 - γ) / (Real.exp ε + 1)) := by
  have hM₀ := isProbDist_pushforwardDist hP₀ (mem_ldpChannelSet_iff.mp hQ).1
  have hM₁ := isProbDist_pushforwardDist hP₁ (mem_ldpChannelSet_iff.mp hQ).1
  rw [← eGammaDiv_eq_hockeyStickDivReal hγ hM₀ hM₁,
    ← eGammaDiv_eq_hockeyStickDivReal hγ hP₀ hP₁]
  exact eGammaDiv_pushforward_le_of_spr hε hγ hP₀ hP₁ hQ

end EGammaFromSPROptimality

section LrDistanceMultiOutputAttainment

/-- **Multi-output $\ell_r$ optimality ($1 \le r < \infty$, Proposition `prop:optimality_l_p`)**:
for any finite output alphabet $Y$ with $|Y| \ge 2$, $\varepsilon \ge 0$, $1 \le r$, and
$p, q \in \Delta_X$, embedding `genBinaryMech ε 1 p q` into $Y$ via `relabelPad` produces a
feasible channel $Q_{\mathrm{bin}} \in \mathcal{Q}_\varepsilon(X, Y)$ attaining
$2^{1/r} \tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$ and maximizing
$\|Q^\top p - Q^\top q\|_r$ (`PiLp (ENNReal.ofReal r)`) over all
$Q \in \mathcal{Q}_\varepsilon(X, Y)$. -/
theorem exists_binary_rr_isMaxOn_piLp_norm {X Y : Type*} [Fintype X] [Fintype Y]
    (hY : 2 ≤ Fintype.card Y) {ε r : ℝ} (hε : 0 ≤ ε) (hr : 1 ≤ r)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ∃ Q_bin ∈ ldpChannelSet X Y ε,
      IsRelabeledZeroPadded (genBinaryMech ε 1 p q) Q_bin ∧
      ‖WithLp.toLp (ENNReal.ofReal r)
          (pushforwardDist Q_bin p - pushforwardDist Q_bin q)‖ =
        (2 : ℝ) ^ (1 / r) * Real.tanh (ε / 2) * finTvDist p q ∧
      IsMaxOn (fun Q ↦ ‖WithLp.toLp (ENNReal.ofReal r)
            (pushforwardDist Q p - pushforwardDist Q q)‖)
        (ldpChannelSet X Y ε) Q_bin := by
  classical
  let emb : Fin 2 ↪ Y := (Fin.castLEEmb hY).trans (Fintype.equivFin Y).symm.toEmbedding
  let Q_bin : X → Y → ℝ := relabelPad emb (genBinaryMech ε 1 p q)
  have hQ_mem : Q_bin ∈ ldpChannelSet X Y ε :=
    relabelPad_mem_ldpChannelSet emb (genBinaryMech_mem_ldpChannelSet hε 1 p q)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hsum_eq :
      ∑ y : Y, |(pushforwardDist Q_bin p - pushforwardDist Q_bin q) y| ^ r =
        ∑ j : Fin 2, |(pushforwardDist (genBinaryMech ε 1 p q) p -
          pushforwardDist (genBinaryMech ε 1 p q) q) j| ^ r := by
    have hsub :
        ∑ y : Y, |(pushforwardDist Q_bin p - pushforwardDist Q_bin q) y| ^ r =
          ∑ y ∈ Finset.univ.image emb,
            |(pushforwardDist Q_bin p - pushforwardDist Q_bin q) y| ^ r := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm
      have hnot : y ∉ Set.range emb := fun ⟨j, hj⟩ ↦
        hy (hj ▸ Finset.mem_image_of_mem emb (Finset.mem_univ j))
      simp only [Pi.sub_apply, Q_bin, pushforwardDist_relabelPad_of_notMem_range emb _ _ hnot,
        sub_self, abs_zero, Real.zero_rpow hr_pos.ne']
    rw [hsub, Finset.sum_image fun j₁ _ j₂ _ h ↦ emb.injective h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply, Q_bin, pushforwardDist_relabelPad_emb]
  have hval :
      ‖WithLp.toLp (ENNReal.ofReal r)
          (pushforwardDist Q_bin p - pushforwardDist Q_bin q)‖ =
        (2 : ℝ) ^ (1 / r) * Real.tanh (ε / 2) * finTvDist p q := by
    rw [piLp_norm_ofReal_eq_rpow hr, hsum_eq, ← piLp_norm_ofReal_eq_rpow hr,
      genBinaryMech_one_attains_piLp_norm hε hr hp hq]
  refine ⟨Q_bin, hQ_mem, relabelPad_isRelabeledZeroPadded emb _, hval, fun Q hQ ↦ ?_⟩
  change ‖WithLp.toLp (ENNReal.ofReal r) (pushforwardDist Q p - pushforwardDist Q q)‖ ≤
    ‖WithLp.toLp (ENNReal.ofReal r) (pushforwardDist Q_bin p - pushforwardDist Q_bin q)‖
  rw [hval]
  exact piLp_norm_sub_pushforward_le hε hr hp hq hQ

/-- **Multi-output $\ell_\infty$ optimality (Proposition `prop:optimality_l_p`, $r = \infty$)**:
for any finite output alphabet $Y$ with $|Y| \ge 2$, $\varepsilon \ge 0$, and $p, q \in \Delta_X$,
embedding `genBinaryMech ε 1 p q` into $Y$ via `relabelPad` produces a feasible channel
$Q_{\mathrm{bin}} \in \mathcal{Q}_\varepsilon(X, Y)$ attaining
$\tanh(\varepsilon / 2)\, d_{\mathrm{TV}}(p, q)$ and maximizing
$\|Q^\top p - Q^\top q\|_\infty$ (`PiLp ⊤`) over all $Q \in \mathcal{Q}_\varepsilon(X, Y)$. -/
theorem exists_binary_rr_isMaxOn_piLp_top_norm {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] (hY : 2 ≤ Fintype.card Y) {ε : ℝ} (hε : 0 ≤ ε)
    {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    ∃ Q_bin ∈ ldpChannelSet X Y ε,
      IsRelabeledZeroPadded (genBinaryMech ε 1 p q) Q_bin ∧
      ‖WithLp.toLp (⊤ : ℝ≥0∞)
          (pushforwardDist Q_bin p - pushforwardDist Q_bin q)‖ =
        Real.tanh (ε / 2) * finTvDist p q ∧
      IsMaxOn (fun Q ↦ ‖WithLp.toLp (⊤ : ℝ≥0∞)
            (pushforwardDist Q p - pushforwardDist Q q)‖)
        (ldpChannelSet X Y ε) Q_bin := by
  classical
  let emb : Fin 2 ↪ Y := (Fin.castLEEmb hY).trans (Fintype.equivFin Y).symm.toEmbedding
  let Q_bin : X → Y → ℝ := relabelPad emb (genBinaryMech ε 1 p q)
  have hQ_mem : Q_bin ∈ ldpChannelSet X Y ε :=
    relabelPad_mem_ldpChannelSet emb (genBinaryMech_mem_ldpChannelSet hε 1 p q)
  let Δ₀ := pushforwardDist (genBinaryMech ε 1 p q) p -
    pushforwardDist (genBinaryMech ε 1 p q) q
  let Δ_bin := pushforwardDist Q_bin p - pushforwardDist Q_bin q
  have hbdd₀ : BddAbove (Set.range fun j' : Fin 2 ↦ ‖Δ₀ j'‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hbdd_bin : BddAbove (Set.range fun y : Y ↦ ‖Δ_bin y‖) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hnorm_eq : ‖WithLp.toLp (⊤ : ℝ≥0∞) Δ_bin‖ = ‖WithLp.toLp (⊤ : ℝ≥0∞) Δ₀‖ := by
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    dsimp only
    apply le_antisymm
    · refine ciSup_le fun y ↦ ?_
      by_cases hy : y ∈ Set.range emb
      · obtain ⟨j, rfl⟩ := hy
        have hj : Δ_bin (emb j) = Δ₀ j := by
          simp only [Δ_bin, Δ₀, Pi.sub_apply, Q_bin, pushforwardDist_relabelPad_emb]
        rw [hj]
        exact le_ciSup hbdd₀ j
      · have hy0 : Δ_bin y = 0 := by
          simp only [Δ_bin, Pi.sub_apply, Q_bin]
          rw [pushforwardDist_relabelPad_of_notMem_range emb _ _ hy,
            pushforwardDist_relabelPad_of_notMem_range emb _ _ hy, sub_self]
        rw [hy0, norm_zero]
        exact le_trans (norm_nonneg (Δ₀ (0 : Fin 2))) (le_ciSup hbdd₀ (0 : Fin 2))
    · refine ciSup_le fun j ↦ ?_
      have hj : Δ₀ j = Δ_bin (emb j) := by
        simp only [Δ_bin, Δ₀, Pi.sub_apply, Q_bin, pushforwardDist_relabelPad_emb]
      rw [hj]
      exact le_ciSup hbdd_bin (emb j)
  have hval :
      ‖WithLp.toLp (⊤ : ℝ≥0∞) (pushforwardDist Q_bin p - pushforwardDist Q_bin q)‖ =
        Real.tanh (ε / 2) * finTvDist p q :=
    hnorm_eq.trans (genBinaryMech_one_attains_piLp_top_norm hε hp hq)
  refine ⟨Q_bin, hQ_mem, relabelPad_isRelabeledZeroPadded emb _, hval, fun Q hQ ↦ ?_⟩
  change ‖WithLp.toLp (⊤ : ℝ≥0∞) (pushforwardDist Q p - pushforwardDist Q q)‖ ≤
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (pushforwardDist Q_bin p - pushforwardDist Q_bin q)‖
  rw [hval]
  exact piLp_top_norm_sub_pushforward_le hε hp hq hQ

end LrDistanceMultiOutputAttainment

end Papers.arxiv_2606_07443
