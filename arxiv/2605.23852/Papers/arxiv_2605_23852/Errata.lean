module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Xu, Vinayak Jagadish, "Convexity and
   non-Markovianity of Weyl Maps", arXiv:2605.23852 (v1), https://arxiv.org/abs/2605.23852.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2605_23852.IrreducibleENM
public import Papers.arxiv_2605_23852.PhaseSpaceSubgroups
public import Papers.arxiv_2605_23852.SemigroupMixtures
public import Papers.arxiv_2605_23852.WeylMaps

import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standalone Counterexamples for Convexity and Non-Markovianity of Weyl Maps

Self-contained Lean 4 counterexamples on genuine discrete phase-space and operator-space carriers
for the mathematical discrepancies identified in `Final.tex`
(`arXiv:2605.23852v1`), paired with references to the sharp repaired theorems formalized in
`Papers/arxiv_2605_23852/IrreducibleENM.lean` and
`Papers/arxiv_2605_23852/SemigroupMixtures.lean`.

## Main declarations

- `Papers.arxiv_2605_23852.erratum1_lemma3_even_two_disproof`:
  Qubit ($d = 2$) counterexample at $u = (0, 1)$ ($\ell = 2$), $r = 1/4$, $c = 1$ showing that
  the Weyl dephasing map $\mathcal{E}_u^p(t)$ with $p(t) = r(1 - e^{-ct})$ is CPTP for all
  $t \ge 0$, Weyl-Markovian with strictly positive decay rate
  $\gamma_{(0,1)}(t) = \frac{e^{-t}}{2(1 + e^{-t})} > 0$, and not eternally non-Markovian.
- `Papers.arxiv_2605_23852.erratum1_even_four_last_channel_positive`:
  Dimension-$4$ counterexample at $u = (0, 1)$ ($\ell = 4$), $r = 1/4$, $c = 1$, $t = 1$ showing
  that the $(\ell - 1)$-th channel $\alpha = 3 \cdot u$ has strictly positive decay rate
  $\gamma_{3 \cdot u}(1) > 0$, whereas $\gamma_{2 \cdot u}(1) < 0$.
- `Papers.arxiv_2605_23852.erratum2_theorem2_overlap_disproof`:
  Dimension-$4$ counterexample ($d = 4$, $K = 4$, $N = 3$) using `counterexampleSubgroups` with
  uniform weights $x_k = 1/3$ and $c = 1$ showing that $2 \le N < \min\{(d^2 - 1)/(K - 1),
  \mathcal{N}(K)\} = 5$ holds, the mixture is CPTP for all $t \ge 0$, all $15$ nonzero decay rates
  are nonnegative for all $t \ge 0$ (Weyl-Markovian), and the mixture is not eternally
  non-Markovian.
- `Papers.arxiv_2605_23852.qutritRemark6Subgroups`,
  `Papers.arxiv_2605_23852.erratum3_remark6_formula_disproof`:
  Three-way uniform qutrit ($d = 3$) mixture of $G_0 = \langle (0, 1) \rangle$,
  $G_1 = \langle (1, 0) \rangle$, and $G_2 = \langle (1, 2) \rangle$ with $x_k = 1/3$, $c' = 1$,
  $c = 3c' = 3$, showing that at $t = 1$ the uncovered decay rate for $\alpha = (1, 1)$ equals
  $-\frac{2}{3}\frac{e^3 - 1}{e^3 + 2}$ and differs strictly from the printed expression
  $-\frac{2}{3}\frac{e^2 - e}{e^2 + 2e}$.
- `Papers.arxiv_2605_23852.weylOp_adjoint_phase_disproof`:
  Qubit ($d = 2$) witness at $u = (1, 1)$ showing that $U_{(1,1)}^\dagger = -U_{-(1,1)} \neq
  U_{-(1,1)}$.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2605.23852v1`):
- Section IV.A (Lemma 3) and Appendix E (case 2(i)): `erratum1_lemma3_even_two_disproof`,
  `erratum1_even_four_last_channel_positive`; repaired in `lem_ENM_Weyl_dephasing_repaired`,
  `isWeylMarkovian_of_cyclicOrder_eq_two`, and `not_ENM_of_cyclicOrder_eq_two`
  (`IrreducibleENM.lean`).
- Section IV.B (Theorem 2) and Appendix F: `erratum2_theorem2_overlap_disproof`; repaired in
  `theorem2_repaired`, `theorem2_of_pairwise_disjoint_duals`, and `theorem2_of_prime_dim`
  (`SemigroupMixtures.lean`).
- Section V.A (Remark 6, Eq. (29) and line 572): `qutritRemark6Subgroups`,
  `erratum3_remark6_formula_disproof`.
- Section II.A (adjoint display immediately after the definition of $U_{kl}$):
  `weylOp_adjoint_phase_disproof` (companion to `weylOp_conjTranspose` in `WeylMaps.lean`).

## Formalization notes

- **Discrepancy 1 (Section IV.A, Lemma 3, and Appendix E)**: The statement of Lemma 3 includes even
  cyclic order $\ell \ge 2$ with $0 < r \le 1/2$, and Appendix E (case 2(i)) asserts that
  $\gamma_{\ell - 1}(t) < 0$ for all $t > 0$. When $\ell = 2$, the only nonzero index in
  $\{1, \dots, \ell - 1\}$ is $y = 1$, giving $\gamma_u(t) = \frac{r c e^{-ct}}{1 - 2r(1 -
  e^{-ct})} > 0$ for all $t \ge 0$, so the map is Weyl-Markovian rather than eternally
  non-Markovian (`erratum1_lemma3_even_two_disproof`). For even $\ell \ge 4$, the odd index
  $y = \ell - 1$ gives $(-p(t))^{\ell - 2} = p(t)^{\ell - 2} > 0$ and thus
  $\gamma_{(\ell - 1) \cdot u}(t) > 0$ (`erratum1_even_four_last_channel_positive`), while even
  indices such as $y = 2$ yield negative rates. Restricting the even case to $\ell \ge 4$ yields
  the sharp theorem `lem_ENM_Weyl_dephasing_repaired` (`IrreducibleENM.lean`).
- **Discrepancy 2 (Section IV.B, Theorem 2, and Appendix F)**: When dual subgroups have nontrivial
  overlap $S_{\mathrm{int}} = \bigcup_{i \neq j}(G_i^\perp \cap G_j^\perp)$, the uncovered index
  $\alpha \notin \bigcup_{k=1}^N G_k$ need not admit a choice orthogonal to $S_{\mathrm{int}}$. For
  $d = 4$, $K = 4$, $N = 3$ with `counterexampleSubgroups`, $2 \le 3 < \min\{5, 7\} = 5$ holds, yet
  every uncovered channel has $\gamma_\alpha(t) = 0$ and every covered channel has
  $\gamma_\alpha(t) > 0$, so the uniform mixture is Weyl-Markovian and not eternally
  non-Markovian (`erratum2_theorem2_overlap_disproof`). Adding the existence of
  $\alpha \in S_{\mathrm{int}}^\perp \setminus \bigcup_{k=1}^N G_k$ repairs the criterion
  (`theorem2_repaired`), which holds unconditionally under trivial pairwise dual intersections
  (`theorem2_of_pairwise_disjoint_duals`) and in prime dimensions with $K = d$
  (`theorem2_of_prime_dim` in `SemigroupMixtures.lean`).
- **Discrepancy 3 (Section V.A, Remark 6, line 572)**: For the three-way uniform qutrit mixture
  with $x_k = 1/3$ and $c = 3c'$, Eq. (29) gives
  $\gamma_4(t) = \gamma_8(t) = -\frac{2c'}{3}\frac{e^{3c't} - 1}{e^{3c't} + 2}$, whereas the
  display in line 572 prints $-\frac{2c'}{3}\frac{e^{2c't} - e^{c't}}{e^{2c't} + 2e^{c't}} =
  -\frac{2c'}{3}\frac{e^{c't} - 1}{e^{c't} + 2}$ (`erratum3_remark6_formula_disproof`).
- **Discrepancy 4 (Section II.A, adjoint display after the definition of $U_{kl}$)**: The adjoint
  display prints $U_{kl}^\dagger = U_{-k,-l}$ without the phase $\omega^{kl}$ established in
  `weylOp_conjTranspose` (`WeylMaps.lean`), which is nontrivial for $d = 2$ and $(k, l) = (1, 1)$
  (`weylOp_adjoint_phase_disproof`).
-/

@[expose] public section

namespace Papers.arxiv_2605_23852

open Matrix

/-! ### 1. Discrepancy 1: Even cyclic order in Weyl dephasing maps -/

section Discrepancy1

private noncomputable def expRiseParamDerivLocal (r c t : ℝ) : ℝ :=
  r * (c * Real.exp (-c * t))

private lemma hasDerivAt_expRiseParamLocal (r c t : ℝ) :
    HasDerivAt (fun s ↦ expRiseParam r c s) (expRiseParamDerivLocal r c t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-c * s)) (c * Real.exp (-c * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub h1.exp using 1
    ring
  have hfun : (fun s ↦ expRiseParam r c s) = fun s ↦ r * (1 - Real.exp (-c * s)) :=
    funext fun s ↦ expRiseParam_def r c s
  rw [hfun]
  exact h2.const_mul r

private lemma deriv_dephasingWeights_expRise (d : ℕ) (u : PhaseSpace d) (r c t : ℝ) :
    (fun v ↦ deriv (fun s ↦ dephasingWeights d u (expRiseParam r c s) v) t) =
      dephasingWeightsDeriv d u (expRiseParamDerivLocal r c t) :=
  funext fun v ↦ (hasDerivAt_dephasingWeights d u (hasDerivAt_expRiseParamLocal r c t) v).deriv

/-- Counterexample in qubit dimension $d = 2$ with generator $u = (0, 1)$ ($\ell = 2$),
amplitude $r = 1/4 \in (0, 1/2]$, and $c = 1 > 0$: for $p(t) = \frac{1}{4}(1 - e^{-t})$, the
Weyl dephasing map $\mathcal{E}_u^p(t)$ is CPTP for all $t \ge 0$, has strictly positive GKLS
decay rate $\gamma_{(0,1)}(t) = \frac{e^{-t}}{2(1 + e^{-t})} > 0$ for all $t \ge 0$, is
Weyl-Markovian, and is not eternally non-Markovian (contrasting with the odd and $\ell \ge 4$
even cases in `lem_ENM_Weyl_dephasing_repaired`; see `isWeylMarkovian_of_cyclicOrder_eq_two`
and `not_ENM_of_cyclicOrder_eq_two`). -/
theorem erratum1_lemma3_even_two_disproof :
    ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 ∧
      cyclicOrder 2 ((0 : ZMod 2), (1 : ZMod 2)) = 2 ∧
      Even (cyclicOrder 2 ((0 : ZMod 2), (1 : ZMod 2))) ∧
      2 ≤ cyclicOrder 2 ((0 : ZMod 2), (1 : ZMod 2)) ∧
      (∀ t : ℝ, 0 ≤ t →
        Matrix.IsCPTP
          (dephasingWeylMap 2 ((0 : ZMod 2), (1 : ZMod 2)) (expRiseParam (1 / 4) 1) t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        decayRate 2
          (dephasingWeights 2 ((0 : ZMod 2), (1 : ZMod 2)) (expRiseParam (1 / 4) 1 t))
          (fun v ↦ deriv (fun s ↦ dephasingWeights 2 ((0 : ZMod 2), (1 : ZMod 2))
            (expRiseParam (1 / 4) 1 s) v) t)
          ((0 : ZMod 2), (1 : ZMod 2)) =
          Real.exp (-t) / (2 * (1 + Real.exp (-t))) ∧
        0 < Real.exp (-t) / (2 * (1 + Real.exp (-t)))) ∧
      IsWeylMarkovian 2
        (fun t ↦ dephasingWeights 2 ((0 : ZMod 2), (1 : ZMod 2)) (expRiseParam (1 / 4) 1 t)) ∧
      ¬ IsWeylEternallyNonMarkovian 2
        (fun t ↦ dephasingWeights 2 ((0 : ZMod 2), (1 : ZMod 2)) (expRiseParam (1 / 4) 1 t)) := by
  let u : PhaseSpace 2 := ((0 : ZMod 2), (1 : ZMod 2))
  have hu0 : u ≠ 0 := by decide
  have hord : cyclicOrder 2 u = 2 := by
    rw [cyclicOrder_def, phaseGcd_def]
    change 2 / Nat.gcd (Nat.gcd (0 : ZMod 2).val (1 : ZMod 2).val) 2 = 2
    rw [ZMod.val_zero, ZMod.val_one]
    norm_num
  have heven : Even (cyclicOrder 2 u) := ⟨1, by omega⟩
  have hord2 : 2 ≤ cyclicOrder 2 u := by omega
  have hcptp : ∀ t : ℝ, 0 ≤ t →
      Matrix.IsCPTP (dephasingWeylMap 2 u (expRiseParam (1 / 4) 1) t) := by
    intro t ht
    refine dephasingWeylMap_isCPTP 2 u ?_ ?_
    · rw [expRiseParam_def]
      have hexp : Real.exp (-1 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · rw [expRiseParam_def]
      have hexp : 0 < Real.exp (-1 * t) := Real.exp_pos _
      linarith
  have hrate : ∀ t : ℝ, 0 ≤ t →
      decayRate 2 (dephasingWeights 2 u (expRiseParam (1 / 4) 1 t))
        (fun v ↦ deriv (fun s ↦ dephasingWeights 2 u (expRiseParam (1 / 4) 1 s) v) t) u =
        Real.exp (-t) / (2 * (1 + Real.exp (-t))) ∧
      0 < Real.exp (-t) / (2 * (1 + Real.exp (-t))) := by
    intro t ht
    rw [deriv_dephasingWeights_expRise]
    have hpos : 0 < Real.exp (-t) / (2 * (1 + Real.exp (-t))) := by positivity
    refine ⟨?_, hpos⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [expRiseParam_zero, decayRate_dephasingWeights_at_zero_self 2 hu0]
      dsimp only [expRiseParamDerivLocal]
      norm_num
    · have hexp_pos : 0 < Real.exp (-1 * t) := Real.exp_pos _
      have hexp_lt : Real.exp (-1 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hp0 : 0 < expRiseParam (1 / 4) 1 t := by
        rw [expRiseParam_def]
        linarith
      have hp_quarter : expRiseParam (1 / 4) 1 t < 1 / 4 := by
        rw [expRiseParam_def]
        linarith
      have hp1 : expRiseParam (1 / 4) 1 t < 1 := by linarith
      have hden_pos : 0 < (1 - expRiseParam (1 / 4) 1 t) ^ cyclicOrder 2 u -
          (-expRiseParam (1 / 4) 1 t) ^ cyclicOrder 2 u := by
        rw [hord]
        have hlin : (1 - expRiseParam (1 / 4) 1 t) ^ 2 - (-expRiseParam (1 / 4) 1 t) ^ 2 =
            1 - 2 * expRiseParam (1 / 4) 1 t := by ring
        rw [hlin]
        linarith
      have hgoal :
          decayRate 2 (dephasingWeights 2 u (expRiseParam (1 / 4) 1 t))
            (dephasingWeightsDeriv 2 u (expRiseParamDerivLocal (1 / 4) 1 t)) u =
          decayRate 2 (dephasingWeights 2 u (expRiseParam (1 / 4) 1 t))
            (dephasingWeightsDeriv 2 u (expRiseParamDerivLocal (1 / 4) 1 t)) (1 • u) := by
        rw [one_nsmul]
      rw [hgoal, decayRate_dephasingWeights_zsmul 2 hu0 (expRiseParam (1 / 4) 1 t)
        (expRiseParamDerivLocal (1 / 4) 1 t) le_rfl (by omega) hp0 hp1 hden_pos.ne', hord]
      dsimp only [expRiseParamDerivLocal]
      rw [expRiseParam_def, show -(1 : ℝ) * t = -t by ring]
      calc 1 / 4 * (1 * Real.exp (-t)) * (-(1 / 4 * (1 - Real.exp (-t)))) ^ (1 - 1) *
            (1 - 1 / 4 * (1 - Real.exp (-t))) ^ (2 - 1 - 1) /
            ((1 - 1 / 4 * (1 - Real.exp (-t))) ^ 2 -
              (-(1 / 4 * (1 - Real.exp (-t)))) ^ 2)
          = (1 / 4 * Real.exp (-t)) / ((1 + Real.exp (-t)) / 2) := by
            ring
        _ = Real.exp (-t) / (2 * (1 + Real.exp (-t))) := by
            have hne : 1 + Real.exp (-t) ≠ 0 := by positivity
            exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by ring)
  exact ⟨hu0, hord, heven, hord2, hcptp, hrate,
    isWeylMarkovian_of_cyclicOrder_eq_two 2 hord (by norm_num) (by norm_num) (by norm_num),
    not_ENM_of_cyclicOrder_eq_two 2 hord (by norm_num) (by norm_num) (by norm_num)⟩

/-- Counterexample in dimension $d = 4$ with generator $u = (0, 1)$ ($\ell = 4$), amplitude
$r = 1/4$, $c = 1$, and time $t = 1$: the last nonzero channel $\alpha = (\ell - 1) \cdot u =
3 \cdot u$ has strictly positive decay rate $\gamma_{3 \cdot u}(1) > 0$, whereas the even
channel $\alpha = 2 \cdot u$ used in `lem_ENM_Weyl_dephasing_repaired` has strictly negative
decay rate $\gamma_{2 \cdot u}(1) < 0$. -/
theorem erratum1_even_four_last_channel_positive :
    ((0 : ZMod 4), (1 : ZMod 4)) ≠ 0 ∧
      cyclicOrder 4 ((0 : ZMod 4), (1 : ZMod 4)) = 4 ∧
      Even (cyclicOrder 4 ((0 : ZMod 4), (1 : ZMod 4))) ∧
      ((3 : ℕ) • ((0 : ZMod 4), (1 : ZMod 4))) ≠ 0 ∧
      0 < decayRate 4
        (dephasingWeights 4 ((0 : ZMod 4), (1 : ZMod 4)) (expRiseParam (1 / 4) 1 1))
        (fun v ↦ deriv (fun s ↦ dephasingWeights 4 ((0 : ZMod 4), (1 : ZMod 4))
          (expRiseParam (1 / 4) 1 s) v) 1)
        ((3 : ℕ) • ((0 : ZMod 4), (1 : ZMod 4))) ∧
      decayRate 4
        (dephasingWeights 4 ((0 : ZMod 4), (1 : ZMod 4)) (expRiseParam (1 / 4) 1 1))
        (fun v ↦ deriv (fun s ↦ dephasingWeights 4 ((0 : ZMod 4), (1 : ZMod 4))
          (expRiseParam (1 / 4) 1 s) v) 1)
        ((2 : ℕ) • ((0 : ZMod 4), (1 : ZMod 4))) < 0 := by
  let u : PhaseSpace 4 := ((0 : ZMod 4), (1 : ZMod 4))
  have hu0 : u ≠ 0 := by decide
  have hord : cyclicOrder 4 u = 4 := by
    rw [cyclicOrder_def, phaseGcd_def]
    change 4 / Nat.gcd (Nat.gcd (0 : ZMod 4).val (1 : ZMod 4).val) 4 = 4
    have hv1 : (1 : ZMod 4).val = 1 := by decide
    rw [ZMod.val_zero, hv1]
    norm_num
  have heven : Even (cyclicOrder 4 u) := ⟨2, by omega⟩
  have h3u : ((3 : ℕ) • u) ≠ 0 := by decide
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp_eq : expRiseParam (1 / 4) 1 1 = 1 / 4 * (1 - Real.exp (-1)) := by
    rw [expRiseParam_def, show -(1 : ℝ) * 1 = -1 by norm_num]
  have hp0 : 0 < expRiseParam (1 / 4) 1 1 := by
    rw [hp_eq]
    linarith
  have hp_lt_half : expRiseParam (1 / 4) 1 1 < 1 / 2 := by
    rw [hp_eq]
    linarith
  have hp1 : expRiseParam (1 / 4) 1 1 < 1 := by linarith
  have hp_lt_1p : expRiseParam (1 / 4) 1 1 < 1 - expRiseParam (1 / 4) 1 1 := by linarith
  have hden_pos4 : 0 < (1 - expRiseParam (1 / 4) 1 1) ^ 4 -
      (-expRiseParam (1 / 4) 1 1) ^ 4 := by
    have hpow4 : (-expRiseParam (1 / 4) 1 1) ^ 4 = (expRiseParam (1 / 4) 1 1) ^ 4 := by ring
    have hpow_lt : (expRiseParam (1 / 4) 1 1) ^ 4 < (1 - expRiseParam (1 / 4) 1 1) ^ 4 :=
      pow_lt_pow_left₀ hp_lt_1p hp0.le (by norm_num)
    linarith
  have hden_pos : 0 < (1 - expRiseParam (1 / 4) 1 1) ^ cyclicOrder 4 u -
      (-expRiseParam (1 / 4) 1 1) ^ cyclicOrder 4 u := by
    rwa [hord]
  have hp'_pos : 0 < expRiseParamDerivLocal (1 / 4) 1 1 := by
    dsimp only [expRiseParamDerivLocal]
    positivity
  have hrate3 :
      0 < decayRate 4 (dephasingWeights 4 u (expRiseParam (1 / 4) 1 1))
        (fun v ↦ deriv (fun s ↦ dephasingWeights 4 u (expRiseParam (1 / 4) 1 s) v) 1)
        ((3 : ℕ) • u) := by
    rw [deriv_dephasingWeights_expRise, decayRate_dephasingWeights_zsmul 4 hu0
      (expRiseParam (1 / 4) 1 1) (expRiseParamDerivLocal (1 / 4) 1 1)
      (by norm_num) (by omega) hp0 hp1 hden_pos.ne', hord]
    refine div_pos ?_ hden_pos4
    have hsq : 0 < (-expRiseParam (1 / 4) 1 1) ^ (3 - 1) := by
      rw [show 3 - 1 = 2 by norm_num, neg_pow_two]
      exact sq_pos_of_pos hp0
    have h1p : 0 < (1 - expRiseParam (1 / 4) 1 1) ^ (4 - 1 - 3) := by
      rw [show 4 - 1 - 3 = 0 by norm_num, pow_zero]
      exact zero_lt_one
    exact mul_pos (mul_pos hp'_pos hsq) h1p
  have hrate2 :
      decayRate 4 (dephasingWeights 4 u (expRiseParam (1 / 4) 1 1))
        (fun v ↦ deriv (fun s ↦ dephasingWeights 4 u (expRiseParam (1 / 4) 1 s) v) 1)
        ((2 : ℕ) • u) < 0 := by
    rw [deriv_dephasingWeights_expRise, decayRate_dephasingWeights_zsmul 4 hu0
      (expRiseParam (1 / 4) 1 1) (expRiseParamDerivLocal (1 / 4) 1 1)
      (by norm_num) (by omega) hp0 hp1 hden_pos.ne', hord]
    refine div_neg_of_neg_of_pos ?_ hden_pos4
    have hpow1 :
        expRiseParamDerivLocal (1 / 4) 1 1 * (-expRiseParam (1 / 4) 1 1) ^ (2 - 1) < 0 := by
      rw [show 2 - 1 = 1 by norm_num, pow_one]
      exact mul_neg_of_pos_of_neg hp'_pos (neg_lt_zero.mpr hp0)
    have h1p : 0 < (1 - expRiseParam (1 / 4) 1 1) ^ (4 - 1 - 2) := pow_pos (by linarith) _
    exact mul_neg_of_neg_of_pos hpow1 h1p
  exact ⟨hu0, hord, heven, h3u, hrate3, hrate2⟩

end Discrepancy1

/-! ### 2. Discrepancy 2: Convex mixtures with nontrivial dual overlap -/

section Discrepancy2

private lemma cs_zero_eq : counterexampleSubgroups 0 = hnfSubgroup 4 1 0 4 := rfl
private lemma cs_one_eq : counterexampleSubgroups 1 = hnfSubgroup 4 1 2 4 := rfl
private lemma cs_two_eq : counterexampleSubgroups 2 = hnfSubgroup 4 2 0 2 := rfl

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma validHNF_cs0 : IsValidHNF 4 1 0 4 :=
  (isValidHNF_def 4 1 0 4).mpr ⟨⟨4, rfl⟩, ⟨1, rfl⟩, by decide, by decide⟩

private lemma validHNF_cs1 : IsValidHNF 4 1 2 4 :=
  (isValidHNF_def 4 1 2 4).mpr ⟨⟨4, rfl⟩, ⟨1, rfl⟩, by decide, by decide⟩

private lemma validHNF_cs2 : IsValidHNF 4 2 0 2 :=
  (isValidHNF_def 4 2 0 2).mpr ⟨⟨2, rfl⟩, ⟨2, rfl⟩, by decide, by decide⟩

private lemma zmod4_two_mul_zero_iff (c : ZMod 4) :
    (2 : ZMod 4) * c = 0 ↔ c = 0 ∨ c = 2 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> decide⟩
  have hval : ((2 : ZMod 4) * c).val = 0 := by rw [h, ZMod.val_zero]
  rw [ZMod.val_mul] at hval
  have h2 : (2 : ZMod 4).val = 2 := by decide
  have hc : c.val < 4 := ZMod.val_lt c
  rw [h2] at hval
  rcases (show c.val = 0 ∨ c.val = 2 by omega) with hc0 | hc2
  · exact Or.inl ((ZMod.val_eq_zero c).mp hc0)
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val c, hc2]; norm_num)

private lemma mem_cs_union_iff (α : PhaseSpace 4) :
    (∃ k : Fin 3, α ∈ counterexampleSubgroups k) ↔ α.2 = 0 ∨ α.2 = 2 := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hm0 : α ∈ counterexampleSubgroups 0 ↔ α.2 = 0 := by
    rw [cs_zero_eq, hnfSubgroup_mem_iff validHNF_cs0]
    refine ⟨by rintro ⟨u, v, rfl⟩; simp [h4], fun h ↦
      ⟨⟨α.1.val, ZMod.val_lt α.1⟩, ⟨0, by decide⟩, Prod.ext (by simp) (by simp [h4, h])⟩⟩
  have hm1 : α ∈ counterexampleSubgroups 1 ↔ (2 : ZMod 4) * α.1 - α.2 = 0 := by
    rw [cs_one_eq, hnfSubgroup_mem_iff validHNF_cs1]
    refine ⟨by rintro ⟨u, v, rfl⟩; simp only [h4, zero_mul, add_zero, Nat.cast_ofNat]; ring,
      fun h ↦ ⟨⟨α.1.val, ZMod.val_lt α.1⟩, ⟨0, by decide⟩, Prod.ext (by simp)
        (by simp only [h4, zero_mul, add_zero, Nat.cast_ofNat, ZMod.natCast_zmod_val]
            linear_combination -h)⟩⟩
  have hm2 : α ∈ counterexampleSubgroups 2 ↔
      (2 : ZMod 4) * α.1 = 0 ∧ (2 : ZMod 4) * α.2 = 0 := by
    rw [cs_two_eq, hnfSubgroup_mem_iff validHNF_cs2]
    refine ⟨by rintro ⟨u, v, rfl⟩; simp only [Nat.cast_ofNat]
               exact ⟨by linear_combination (u.1 : ZMod 4) * h4,
                 by linear_combination (v.1 : ZMod 4) * h4⟩, ?_⟩
    rintro ⟨h1, h2⟩
    have hex : ∀ c : ZMod 4, (2 : ZMod 4) * c = 0 →
        ∃ w : Fin (4 / 2), (2 : ZMod 4) * (w.1 : ZMod 4) = c := fun c hc ↦ by
      rcases (zmod4_two_mul_zero_iff c).mp hc with rfl | rfl
      · exact ⟨⟨0, by decide⟩, by decide⟩
      · exact ⟨⟨1, by decide⟩, by decide⟩
    obtain ⟨u, hu⟩ := hex α.1 h1
    obtain ⟨v, hv⟩ := hex α.2 h2
    exact ⟨u, v, Prod.ext (by simpa using hu.symm) (by simpa using hv.symm)⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hmem⟩
    rcases fin3_cases k with rfl | rfl | rfl
    · exact Or.inl (hm0.mp hmem)
    · have h1 := hm1.mp hmem
      exact (zmod4_two_mul_zero_iff α.2).mp (by linear_combination α.1 * h4 - 2 * h1)
    · exact (zmod4_two_mul_zero_iff α.2).mp (hm2.mp hmem).2
  · rintro (h0 | h2)
    · exact ⟨0, hm0.mpr h0⟩
    · rcases (zmod4_two_mul_zero_iff ((2 : ZMod 4) * α.1)).mp
        (by linear_combination α.1 * h4) with h10 | h12
      · exact ⟨2, hm2.mpr ⟨h10, by rw [h2]; decide⟩⟩
      · exact ⟨1, hm1.mpr (by rw [h12, h2]; decide)⟩

private lemma mem_sympDual_closure_iff' {d : ℕ} (S : Set (PhaseSpace d)) (u : PhaseSpace d) :
    u ∈ sympDual (AddSubgroup.closure S) ↔ ∀ g ∈ S, sympInner g u = 0 := by
  rw [mem_sympDual]
  refine ⟨fun hu g hg ↦ hu g (AddSubgroup.subset_closure hg), fun h ↦ ?_⟩
  let K : AddSubgroup (PhaseSpace d) :=
    { carrier := {g : PhaseSpace d | sympInner g u = 0}
      zero_mem' := sympInner_zero_left u
      add_mem' := fun {a b} ha hb ↦ by
        change sympInner (a + b) u = 0; rw [sympInner_add_left, ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by
        change sympInner (-a) u = 0; rw [sympInner_neg_left, ha, neg_zero] }
  have hle : AddSubgroup.closure S ≤ K := (AddSubgroup.closure_le (K := K)).mpr h
  exact fun g hg ↦ hle hg

private lemma dualOverlapSet_cs_eq :
    dualOverlapSet 4 3 counterexampleSubgroups = {0, ((2 : ZMod 4), (0 : ZMod 4))} := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hd0 : ∀ u : PhaseSpace 4, u ∈ sympDual (counterexampleSubgroups 0) ↔ u.2 = 0 := fun u ↦ by
    rw [cs_zero_eq, hnfSubgroup_def, mem_sympDual_closure_iff']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      sympInner_def, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, h4, zero_mul, one_mul,
      sub_zero, zero_sub, neg_eq_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
  have hd1 : ∀ u : PhaseSpace 4,
      u ∈ sympDual (counterexampleSubgroups 1) ↔ (2 : ZMod 4) * u.1 - u.2 = 0 := fun u ↦ by
    rw [cs_one_eq, hnfSubgroup_def, mem_sympDual_closure_iff']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      sympInner_def, Nat.cast_ofNat, Nat.cast_one, h4, zero_mul, one_mul, sub_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩
  have hd2 : ∀ u : PhaseSpace 4, u ∈ sympDual (counterexampleSubgroups 2) ↔
      (2 : ZMod 4) * u.1 = 0 ∧ (2 : ZMod 4) * u.2 = 0 := fun u ↦ by
    rw [cs_two_eq, hnfSubgroup_def, mem_sympDual_closure_iff']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      sympInner_def, Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero, zero_sub, neg_eq_zero,
      and_comm]
  ext u
  rw [mem_dualOverlapSet, Finset.mem_insert, Finset.mem_singleton]
  have hpair : (∃ i j : Fin 3, i ≠ j ∧ u ∈ sympDual (counterexampleSubgroups i) ∧
      u ∈ sympDual (counterexampleSubgroups j)) ↔ (2 : ZMod 4) * u.1 = 0 ∧ u.2 = 0 := by
    refine ⟨?_, fun ⟨hu1, hu2⟩ ↦ ⟨0, 1, by decide,
      (hd0 u).mpr hu2, (hd1 u).mpr (by rw [hu1, hu2, sub_zero])⟩⟩
    rintro ⟨i, j, hij, hui, huj⟩
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact ⟨by linear_combination (hd1 u).mp huj + (hd0 u).mp hui, (hd0 u).mp hui⟩
    · exact ⟨((hd2 u).mp huj).1, (hd0 u).mp hui⟩
    · exact ⟨by linear_combination (hd1 u).mp hui + (hd0 u).mp huj, (hd0 u).mp huj⟩
    · exact (hij rfl).elim
    · exact ⟨((hd2 u).mp huj).1, by linear_combination -(hd1 u).mp hui + ((hd2 u).mp huj).1⟩
    · exact ⟨((hd2 u).mp hui).1, (hd0 u).mp huj⟩
    · exact ⟨((hd2 u).mp hui).1, by linear_combination -(hd1 u).mp huj + ((hd2 u).mp hui).1⟩
    · exact (hij rfl).elim
  rw [hpair, zmod4_two_mul_zero_iff]
  rcases u with ⟨c, e⟩
  simp only [Prod.mk.injEq, Prod.zero_eq_mk]
  tauto

private lemma two_zero_mem_sympDual_cs (k : Fin 3) :
    ((2 : ZMod 4), (0 : ZMod 4)) ∈ sympDual (counterexampleSubgroups k) := by
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [cs_zero_eq, hnfSubgroup_def, mem_sympDual_closure_iff']
    rintro g (rfl | rfl) <;> rw [sympInner_def] <;> decide
  · rw [cs_one_eq, hnfSubgroup_def, mem_sympDual_closure_iff']
    rintro g (rfl | rfl) <;> rw [sympInner_def] <;> decide
  · rw [cs_two_eq, hnfSubgroup_def, mem_sympDual_closure_iff']
    rintro g (rfl | rfl) <;> rw [sympInner_def] <;> decide

private lemma rootOfUnity_zmod4_two_eq :
    WeylHeisenberg.rootOfUnity (2 : ZMod 4) = -1 := by
  rw [WeylHeisenberg.rootOfUnity_def]
  have hval : ((2 : ZMod 4).val : ℂ) = 2 := by
    have hv : (2 : ZMod 4).val = 2 := by decide
    rw [hv]; norm_num
  have h4 : ((4 : ℕ) : ℂ) = 4 := by norm_num
  rw [hval, h4]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * 2 / 4 = (Real.pi : ℂ) * Complex.I := by ring
  rw [hexp, Complex.exp_pi_mul_I]

/-- Concrete dimension-$4$ counterexample ($d = 4, K = 4, N = 3$) using `counterexampleSubgroups`
with uniform mixing weights $x_k = 1/3$ and decay constant $c = 1$: the three subgroups of order $4$
satisfy $2 \le N < \min\{(d^2 - 1)/(K - 1), \mathcal{N}(K)\} = 5$, the convex mixture is CPTP for
all $t \ge 0$, all $15$ nonzero GKLS decay rates remain nonnegative for all $t \ge 0$
(Weyl-Markovian), and hence the mixture is not eternally non-Markovian (unlike the repaired
criterion in `theorem2_repaired` and its prime-dimensional specialization
`theorem2_of_prime_dim`). -/
theorem erratum2_theorem2_overlap_disproof :
    Function.Injective counterexampleSubgroups ∧
      (∀ k : Fin 3, Nat.card (counterexampleSubgroups k) = 4) ∧
      2 ≤ 3 ∧ 3 < min ((4 ^ 2 - 1) / (4 - 1)) (subgroupCount 4 4) ∧
      (∀ t : ℝ, 0 ≤ t →
        Matrix.IsCPTP (mixWeylMap 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1 t)) ∧
      IsWeylMarkovian 4 (mixWeights 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1) ∧
      ¬ IsWeylEternallyNonMarkovian 4
        (mixWeights 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1) := by
  classical
  obtain ⟨hinj, hcard, hN2, hN_lt, _, hnot_enm⟩ := theorem2_unrepaired_counterexample
  have hcptp : ∀ t : ℝ, 0 ≤ t →
      Matrix.IsCPTP (mixWeylMap 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1 t) := by
    intro t ht
    refine mixWeylMap_isCPTP 4 4 3 counterexampleSubgroups (fun k ↦ by rw [hcard k]; decide)
      (fun _ ↦ by norm_num) ?_ zero_le_one ht
    rw [Fin.sum_univ_three]
    norm_num
  have hmark : IsWeylMarkovian 4 (mixWeights 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1) := by
    rw [isWeylMarkovian_iff_of_hasDerivAt 4
      (p' := mixWeightsDeriv 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1)
      (fun t _ u ↦ hasDerivAt_mixWeights 4 4 3 counterexampleSubgroups (fun _ ↦ 1 / 3) 1 t u)]
    let x : Fin 3 → ℝ := fun _ ↦ 1 / 3
    have hx0 : ∀ k : Fin 3, 0 ≤ x k := fun _ ↦ by dsimp [x]; norm_num
    have hx1 : ∑ k : Fin 3, x k = 1 := by rw [Fin.sum_univ_three]; dsimp [x]; norm_num
    have herase : (dualOverlapSet 4 3 counterexampleSubgroups).erase 0 =
        {((2 : ZMod 4), (0 : ZMod 4))} := by
      rw [dualOverlapSet_cs_eq]
      ext u
      simp only [Finset.mem_erase, ne_eq, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨hu0, rfl | rfl⟩
        · exact (hu0 rfl).elim
        · rfl
      · rintro rfl
        exact ⟨by decide, Or.inr rfl⟩
    have hgap (t : ℝ) :
        overlapGap 4 3 counterexampleSubgroups x 1 ((2 : ZMod 4), (0 : ZMod 4)) t =
          3 * rateAuxFunc 1 t (1 / 3) - 1 := by
      have hk := two_zero_mem_sympDual_cs
      rw [overlapGap_def, dualWeightSum_def]
      have hterm1 : ∀ k : Fin 3,
          (if ((2 : ZMod 4), (0 : ZMod 4)) ∈ sympDual (counterexampleSubgroups k) then
            rateAuxFunc 1 t (x k) else 0) = rateAuxFunc 1 t (1 / 3) := fun k ↦
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hk k)))
      have hterm2 : ∀ k : Fin 3,
          (if ((2 : ZMod 4), (0 : ZMod 4)) ∈ sympDual (counterexampleSubgroups k) then
            x k else 0) = 1 / 3 := fun k ↦
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hk k)))
      simp_rw [hterm1, hterm2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, rateAuxFunc_one, Nat.cast_ofNat]
    intro t ht ⟨a, b⟩ hα0
    by_cases hcov : ∃ k : Fin 3, (a, b) ∈ counterexampleSubgroups k
    · obtain ⟨k₀, hk₀⟩ := hcov
      have hb_even : b = 0 ∨ b = 2 := (mem_cs_union_iff (a, b)).mp ⟨k₀, hk₀⟩
      have hsymp0 : -sympInner (a, b) ((2 : ZMod 4), (0 : ZMod 4)) = 0 := by
        rw [sympInner_def]
        simp only [mul_zero, sub_zero]
        rcases hb_even with rfl | rfl <;> decide
      have hdual_card (k : Fin 3) :
          (Nat.card (sympDual (counterexampleSubgroups k)) : ℝ) = 4 := by
        have hc := card_sympDual_eq_sq_div 4 4 (by decide) (hcard k)
        rw [hc]
        norm_num
      have hf_nonneg : 0 ≤ rateAuxFunc 1 t (1 / 3) :=
        rateAuxFunc_nonneg zero_le_one t (by norm_num) (by norm_num)
      have hf_le : rateAuxFunc 1 t (1 / 3) ≤ 1 :=
        rateAuxFunc_le_self zero_le_one ht (by norm_num) (by norm_num)
      have hsum_ge : rateAuxFunc 1 t (1 / 3) ≤ ∑ j : Fin 3,
          (if (a, b) ∈ counterexampleSubgroups j then
            (Nat.card (sympDual (counterexampleSubgroups j)) : ℝ) - 1 else -1) *
            rateAuxFunc 1 t (x j) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk₀)), hdual_card k₀]
        have herase_ge : (∑ _j ∈ Finset.univ.erase k₀, (-rateAuxFunc 1 t (1 / 3))) ≤
            ∑ j ∈ Finset.univ.erase k₀, (if (a, b) ∈ counterexampleSubgroups j then
              (Nat.card (sympDual (counterexampleSubgroups j)) : ℝ) - 1 else -1) *
              rateAuxFunc 1 t (x j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hdual_card j]
          dsimp only [x]
          by_cases hj : (a, b) ∈ counterexampleSubgroups j
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj))]
            linarith
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h))]
            linarith
        have herase_val : (∑ _j ∈ Finset.univ.erase k₀, (-rateAuxFunc 1 t (1 / 3))) =
            -(2 * rateAuxFunc 1 t (1 / 3)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
            Fintype.card_fin]
          norm_num
        dsimp only [x]
        linarith
      rw [decayRate_mixWeights_covered 4 4 3 counterexampleSubgroups hx0 hx1 (by decide) hcard
        1 t hα0, herase, Finset.sum_singleton, hsymp0, WeylHeisenberg.rootOfUnity_zero,
        Complex.one_re, one_mul, hgap t]
      refine mul_nonneg (by norm_num) ?_
      linarith
    · push Not at hcov
      have hb_not_even : ¬ (b = 0 ∨ b = 2) :=
        mt (mem_cs_union_iff (a, b)).mpr (not_exists.mpr hcov)
      have hb_odd : b = 1 ∨ b = 3 := by
        have hb_lt : b.val < 4 := ZMod.val_lt b
        have hb0 : b.val ≠ 0 := fun h ↦ hb_not_even (Or.inl ((ZMod.val_eq_zero b).mp h))
        have hb2 : b.val ≠ 2 := fun h ↦
          hb_not_even (Or.inr (by rw [← ZMod.natCast_zmod_val b, h]; norm_num))
        rcases (show b.val = 1 ∨ b.val = 3 by omega) with h1 | h3
        · exact Or.inl (by rw [← ZMod.natCast_zmod_val b, h1]; norm_num)
        · exact Or.inr (by rw [← ZMod.natCast_zmod_val b, h3]; norm_num)
      have hsymp2 : -sympInner (a, b) ((2 : ZMod 4), (0 : ZMod 4)) = 2 := by
        rw [sympInner_def]
        simp only [mul_zero, sub_zero]
        rcases hb_odd with rfl | rfl <;> decide
      rw [decayRate_mixWeights_uncovered 4 4 3 counterexampleSubgroups hx0 hx1 (by decide) hcard
        1 t hα0 hcov, herase, Finset.sum_singleton, hsymp2, rootOfUnity_zmod4_two_eq,
        Complex.neg_re, Complex.one_re, hgap t, Fin.sum_univ_three]
      dsimp only [x]
      linarith
  exact ⟨hinj, hcard, hN2, hN_lt, hcptp, hmark, hnot_enm⟩

end Discrepancy2

/-! ### 3. Discrepancy 3: Three-way qutrit mixture decay-rate display -/

section Discrepancy3

/-- Three distinct cyclic subgroups of order $3$ in $\mathbb{Z}_3 \times \mathbb{Z}_3$:
$G_0 = \langle (0, 1) \rangle$, $G_1 = \langle (1, 0) \rangle$, and
$G_2 = \langle (1, 2) \rangle$. -/
def qutritRemark6Subgroups : Fin 3 → AddSubgroup (PhaseSpace 3)
  | 0 => AddSubgroup.zmultiples ((0 : ZMod 3), (1 : ZMod 3))
  | 1 => AddSubgroup.zmultiples ((1 : ZMod 3), (0 : ZMod 3))
  | 2 => AddSubgroup.zmultiples ((1 : ZMod 3), (2 : ZMod 3))

/-- Definitional expansion of `qutritRemark6Subgroups`. -/
theorem qutritRemark6Subgroups_def :
    qutritRemark6Subgroups = fun k : Fin 3 ↦ match k with
      | 0 => AddSubgroup.zmultiples ((0 : ZMod 3), (1 : ZMod 3))
      | 1 => AddSubgroup.zmultiples ((1 : ZMod 3), (0 : ZMod 3))
      | 2 => AddSubgroup.zmultiples ((1 : ZMod 3), (2 : ZMod 3)) := rfl

private lemma qutritRemark6Subgroups_zero :
    qutritRemark6Subgroups 0 = AddSubgroup.zmultiples ((0 : ZMod 3), (1 : ZMod 3)) := rfl

private lemma qutritRemark6Subgroups_one :
    qutritRemark6Subgroups 1 = AddSubgroup.zmultiples ((1 : ZMod 3), (0 : ZMod 3)) := rfl

private lemma qutritRemark6Subgroups_two :
    qutritRemark6Subgroups 2 = AddSubgroup.zmultiples ((1 : ZMod 3), (2 : ZMod 3)) := rfl

private lemma mem_qutrit0_iff (α : PhaseSpace 3) :
    α ∈ qutritRemark6Subgroups 0 ↔ α.1 = 0 := by
  rw [qutritRemark6Subgroups_zero, AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, fun h ↦ ⟨(α.2.val : ℤ), Prod.ext (by simp [h])
    (by change (α.2.val : ℤ) • (1 : ZMod 3) = α.2; simp)⟩⟩
  rintro ⟨z, rfl⟩
  change z • (0 : ZMod 3) = 0
  simp

private lemma mem_qutrit1_iff (α : PhaseSpace 3) :
    α ∈ qutritRemark6Subgroups 1 ↔ α.2 = 0 := by
  rw [qutritRemark6Subgroups_one, AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, fun h ↦ ⟨(α.1.val : ℤ), Prod.ext
    (by change (α.1.val : ℤ) • (1 : ZMod 3) = α.1; simp) (by simp [h])⟩⟩
  rintro ⟨z, rfl⟩
  change z • (0 : ZMod 3) = 0
  simp

private lemma mem_qutrit2_iff (α : PhaseSpace 3) :
    α ∈ qutritRemark6Subgroups 2 ↔ (2 : ZMod 3) * α.1 - α.2 = 0 := by
  rw [qutritRemark6Subgroups_two, AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, fun h ↦ ⟨(α.1.val : ℤ), Prod.ext
    (by change (α.1.val : ℤ) • (1 : ZMod 3) = α.1; simp)
    (by change (α.1.val : ℤ) • (2 : ZMod 3) = α.2
        rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        linear_combination h)⟩⟩
  rintro ⟨z, rfl⟩
  change (2 : ZMod 3) * (z • (1 : ZMod 3)) - z • (2 : ZMod 3) = 0
  simp only [zsmul_eq_mul]
  ring

private lemma qutritRemark6Subgroups_card (k : Fin 3) :
    Nat.card (qutritRemark6Subgroups k) = 3 := by
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [qutritRemark6Subgroups_zero, card_zmultiples_eq_cyclicOrder, cyclicOrder_def, phaseGcd_def]
    change 3 / Nat.gcd (Nat.gcd (0 : ZMod 3).val (1 : ZMod 3).val) 3 = 3
    rw [ZMod.val_zero, ZMod.val_one]
    norm_num
  · rw [qutritRemark6Subgroups_one, card_zmultiples_eq_cyclicOrder, cyclicOrder_def, phaseGcd_def]
    change 3 / Nat.gcd (Nat.gcd (1 : ZMod 3).val (0 : ZMod 3).val) 3 = 3
    rw [ZMod.val_zero, ZMod.val_one]
    norm_num
  · rw [qutritRemark6Subgroups_two, card_zmultiples_eq_cyclicOrder, cyclicOrder_def, phaseGcd_def]
    change 3 / Nat.gcd (Nat.gcd (1 : ZMod 3).val (2 : ZMod 3).val) 3 = 3
    have h1 : (1 : ZMod 3).val = 1 := by decide
    have h2 : (2 : ZMod 3).val = 2 := by decide
    rw [h1, h2]
    norm_num

private lemma qutritRemark6Subgroups_injective :
    Function.Injective qutritRemark6Subgroups := by
  intro i j hij
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · rfl
  · exfalso
    have hm : ((0 : ZMod 3), (1 : ZMod 3)) ∈ qutritRemark6Subgroups 1 := by
      rw [← hij, mem_qutrit0_iff]
    rw [mem_qutrit1_iff] at hm
    exact absurd hm (by decide)
  · exfalso
    have hm : ((0 : ZMod 3), (1 : ZMod 3)) ∈ qutritRemark6Subgroups 2 := by
      rw [← hij, mem_qutrit0_iff]
    rw [mem_qutrit2_iff] at hm
    exact absurd hm (by decide)
  · exfalso
    have hm : ((1 : ZMod 3), (0 : ZMod 3)) ∈ qutritRemark6Subgroups 0 := by
      rw [← hij, mem_qutrit1_iff]
    rw [mem_qutrit0_iff] at hm
    exact absurd hm (by decide)
  · rfl
  · exfalso
    have hm : ((1 : ZMod 3), (0 : ZMod 3)) ∈ qutritRemark6Subgroups 2 := by
      rw [← hij, mem_qutrit1_iff]
    rw [mem_qutrit2_iff] at hm
    exact absurd hm (by decide)
  · exfalso
    have hm : ((1 : ZMod 3), (2 : ZMod 3)) ∈ qutritRemark6Subgroups 0 := by
      rw [← hij, mem_qutrit2_iff]
      decide
    rw [mem_qutrit0_iff] at hm
    exact absurd hm (by decide)
  · exfalso
    have hm : ((1 : ZMod 3), (2 : ZMod 3)) ∈ qutritRemark6Subgroups 1 := by
      rw [← hij, mem_qutrit2_iff]
      decide
    rw [mem_qutrit1_iff] at hm
    exact absurd hm (by decide)
  · rfl

private lemma dualOverlapSet_qutrit_eq :
    dualOverlapSet 3 3 qutritRemark6Subgroups = {0} := by
  have hd0 : ∀ u : PhaseSpace 3, u ∈ sympDual (qutritRemark6Subgroups 0) ↔ u.1 = 0 := fun u ↦ by
    rw [qutritRemark6Subgroups_zero, mem_sympDual]
    refine ⟨fun hu ↦ ?_, fun hu1 g hg ↦ ?_⟩
    · have h := hu ((0 : ZMod 3), (1 : ZMod 3)) (AddSubgroup.mem_zmultiples _)
      rw [sympInner_mk, one_mul, zero_mul, sub_zero] at h
      exact h
    · rw [AddSubgroup.mem_zmultiples_iff] at hg
      obtain ⟨z, rfl⟩ := hg
      rw [sympInner_zsmul_left, sympInner_mk, hu1]
      simp
  have hd1 : ∀ u : PhaseSpace 3, u ∈ sympDual (qutritRemark6Subgroups 1) ↔ u.2 = 0 := fun u ↦ by
    rw [qutritRemark6Subgroups_one, mem_sympDual]
    refine ⟨fun hu ↦ ?_, fun hu2 g hg ↦ ?_⟩
    · have h := hu ((1 : ZMod 3), (0 : ZMod 3)) (AddSubgroup.mem_zmultiples _)
      rw [sympInner_mk, zero_mul, one_mul, zero_sub, neg_eq_zero] at h
      exact h
    · rw [AddSubgroup.mem_zmultiples_iff] at hg
      obtain ⟨z, rfl⟩ := hg
      rw [sympInner_zsmul_left, sympInner_mk, hu2, zero_mul, mul_zero, sub_self, zsmul_zero]
  have hd2 : ∀ u : PhaseSpace 3,
      u ∈ sympDual (qutritRemark6Subgroups 2) ↔ (2 : ZMod 3) * u.1 - u.2 = 0 := fun u ↦ by
    rw [qutritRemark6Subgroups_two, mem_sympDual]
    refine ⟨fun hu ↦ ?_, fun hu2 g hg ↦ ?_⟩
    · have h := hu ((1 : ZMod 3), (2 : ZMod 3)) (AddSubgroup.mem_zmultiples _)
      rwa [sympInner_mk, one_mul] at h
    · rw [AddSubgroup.mem_zmultiples_iff] at hg
      obtain ⟨z, rfl⟩ := hg
      rw [sympInner_zsmul_left, sympInner_mk, one_mul, hu2, zsmul_zero]
  ext u
  rw [mem_dualOverlapSet, Finset.mem_singleton]
  refine ⟨?_, fun hu0 ↦ ⟨0, 1, by decide,
    hu0 ▸ (sympDual (qutritRemark6Subgroups 0)).zero_mem,
    hu0 ▸ (sympDual (qutritRemark6Subgroups 1)).zero_mem⟩⟩
  rintro ⟨i, j, hij, hui, huj⟩
  have h12 : u.1 = 0 ∧ u.2 = 0 := by
    have h4_eq : (4 : ZMod 3) = 1 := by decide
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact ⟨(hd0 u).mp hui, (hd1 u).mp huj⟩
    · exact ⟨(hd0 u).mp hui, by linear_combination -(hd2 u).mp huj + 2 * (hd0 u).mp hui⟩
    · exact ⟨(hd0 u).mp huj, (hd1 u).mp hui⟩
    · exact (hij rfl).elim
    · have h2u : (2 : ZMod 3) * u.1 = 0 := by
        linear_combination (hd2 u).mp huj + (hd1 u).mp hui
      have hu1 : u.1 = 0 := by
        calc u.1 = (4 : ZMod 3) * u.1 := by rw [h4_eq, one_mul]
          _ = 2 * ((2 : ZMod 3) * u.1) := by ring
          _ = 0 := by rw [h2u, mul_zero]
      exact ⟨hu1, (hd1 u).mp hui⟩
    · exact ⟨(hd0 u).mp huj, by linear_combination -(hd2 u).mp hui + 2 * (hd0 u).mp huj⟩
    · have h2u : (2 : ZMod 3) * u.1 = 0 := by
        linear_combination (hd2 u).mp hui + (hd1 u).mp huj
      have hu1 : u.1 = 0 := by
        calc u.1 = (4 : ZMod 3) * u.1 := by rw [h4_eq, one_mul]
          _ = 2 * ((2 : ZMod 3) * u.1) := by ring
          _ = 0 := by rw [h2u, mul_zero]
      exact ⟨hu1, (hd1 u).mp huj⟩
    · exact (hij rfl).elim
  exact Prod.ext h12.1 h12.2

/-- Three-way uniform qutrit ($d = 3$) mixture of $G_0 = \langle(0,1)\rangle$,
$G_1 = \langle(1,0)\rangle$, and $G_2 = \langle(1,2)\rangle$ with $x_k = 1/3$, $c' = 1$, and
$c = 3c' = 3$: the mixture is CPTP for all $t \ge 0$ and eternally non-Markovian, and at $t = 1$
the uncovered decay rate for $\alpha = (1, 1)$ (single index $4 = 3 \cdot 1 + 1$) equals
$-\frac{2}{3}\frac{e^3 - 1}{e^3 + 2}$ and differs strictly from
$-\frac{2}{3}\frac{e^2 - e}{e^2 + 2e}$. -/
theorem erratum3_remark6_formula_disproof :
    Function.Injective qutritRemark6Subgroups ∧
      (∀ k : Fin 3, Nat.card (qutritRemark6Subgroups k) = 3) ∧
      (∀ t : ℝ, 0 ≤ t →
        Matrix.IsCPTP (mixWeylMap 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 t)) ∧
      IsWeylEternallyNonMarkovian 3
        (mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3) ∧
      decayRate 3
        (mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 1)
        (fun v ↦ deriv (fun s ↦ mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 s v) 1)
        ((1 : ZMod 3), (1 : ZMod 3)) =
        -(2 / 3) * ((Real.exp 3 - 1) / (Real.exp 3 + 2)) ∧
      decayRate 3
        (mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 1)
        (fun v ↦ deriv (fun s ↦ mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 s v) 1)
        ((1 : ZMod 3), (1 : ZMod 3)) ≠
        -(2 / 3) * ((Real.exp 2 - Real.exp 1) / (Real.exp 2 + 2 * Real.exp 1)) := by
  have hx0 : ∀ _k : Fin 3, (0 : ℝ) < 1 / 3 := fun _ ↦ by norm_num
  have hx1 : (∑ _k : Fin 3, (1 / 3 : ℝ)) = 1 := by rw [Fin.sum_univ_three]; norm_num
  have hcptp : ∀ t : ℝ, 0 ≤ t →
      Matrix.IsCPTP (mixWeylMap 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 t) := by
    intro t ht
    exact mixWeylMap_isCPTP 3 3 3 qutritRemark6Subgroups
      (fun k ↦ by rw [qutritRemark6Subgroups_card k]; decide)
      (fun k ↦ (hx0 k).le) hx1 (by norm_num) ht
  have henm : IsWeylEternallyNonMarkovian 3
      (mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3) :=
    theorem2_of_prime_dim 3 3 Nat.prime_three qutritRemark6Subgroups
      qutritRemark6Subgroups_injective hx0 hx1 qutritRemark6Subgroups_card
      ⟨by decide, by decide⟩ (by norm_num)
  have hderiv :
      (fun v ↦ deriv (fun s ↦ mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 s v) 1) =
        mixWeightsDeriv 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 1 :=
    funext fun v ↦
      (hasDerivAt_mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 1 v).deriv
  have huncov : ∀ k : Fin 3, ((1 : ZMod 3), (1 : ZMod 3)) ∉ qutritRemark6Subgroups k := by
    intro k hk
    rcases fin3_cases k with rfl | rfl | rfl
    · rw [mem_qutrit0_iff] at hk; exact absurd hk (by decide)
    · rw [mem_qutrit1_iff] at hk; exact absurd hk (by decide)
    · rw [mem_qutrit2_iff] at hk; exact absurd hk (by decide)
  have herase : (dualOverlapSet 3 3 qutritRemark6Subgroups).erase 0 = ∅ := by
    rw [dualOverlapSet_qutrit_eq]
    simp
  have hrate :
      decayRate 3
        (mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 1)
        (fun v ↦ deriv (fun s ↦ mixWeights 3 3 3 qutritRemark6Subgroups (fun _ ↦ 1 / 3) 3 s v) 1)
        ((1 : ZMod 3), (1 : ZMod 3)) =
        -(2 / 3) * ((Real.exp 3 - 1) / (Real.exp 3 + 2)) := by
    rw [hderiv, decayRate_mixWeights_uncovered 3 3 3 qutritRemark6Subgroups
      (fun k ↦ (hx0 k).le) hx1 (by decide) qutritRemark6Subgroups_card 3 1 (by decide) huncov,
      herase, Finset.sum_empty, sub_zero, Fin.sum_univ_three, rateAuxFunc_def]
    rw [show -(3 : ℝ) * 1 = -3 by norm_num, Real.exp_neg]
    have hexp3_ne : Real.exp 3 ≠ 0 := (Real.exp_pos 3).ne'
    have hinv : Real.exp 3 * (Real.exp 3)⁻¹ = 1 := mul_inv_cancel₀ hexp3_ne
    have hf : (3 : ℝ) * (1 / 3) / (1 / 3 + (1 - 1 / 3) * (Real.exp 3)⁻¹) =
        3 * Real.exp 3 / (Real.exp 3 + 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination -2 * hinv
    rw [hf]
    have hpos : Real.exp 3 + 2 ≠ 0 := by positivity
    refine mul_right_cancel₀ hpos ?_
    calc (1 / (3 : ℝ) ^ 2) * (3 - (3 * Real.exp 3 / (Real.exp 3 + 2) +
          3 * Real.exp 3 / (Real.exp 3 + 2) + 3 * Real.exp 3 / (Real.exp 3 + 2))) *
          (Real.exp 3 + 2)
        = (1 / 9 : ℝ) * (3 * (Real.exp 3 + 2) - 9 * ((Real.exp 3 / (Real.exp 3 + 2)) *
            (Real.exp 3 + 2))) := by ring
      _ = (1 / 9 : ℝ) * (3 * (Real.exp 3 + 2) - 9 * Real.exp 3) := by
            rw [div_mul_cancel₀ _ hpos]
      _ = -(2 / 3 : ℝ) * (Real.exp 3 - 1) := by ring
      _ = -(2 / 3 : ℝ) * (((Real.exp 3 - 1) / (Real.exp 3 + 2)) * (Real.exp 3 + 2)) := by
            rw [div_mul_cancel₀ _ hpos]
      _ = -(2 / 3 : ℝ) * ((Real.exp 3 - 1) / (Real.exp 3 + 2)) * (Real.exp 3 + 2) := by ring
  have hne :
      -(2 / 3) * ((Real.exp 3 - 1) / (Real.exp 3 + 2)) ≠
        -(2 / 3) * ((Real.exp 2 - Real.exp 1) / (Real.exp 2 + 2 * Real.exp 1)) := by
    have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp3_pos : 0 < Real.exp 3 := Real.exp_pos 3
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num]
    have hsimp : (Real.exp 2 - Real.exp 1) / (Real.exp 2 + 2 * Real.exp 1) =
        (Real.exp 1 - 1) / (Real.exp 1 + 2) := by
      rw [hexp2]
      exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by ring)
    have hexp_lt : Real.exp 1 < Real.exp 3 := Real.exp_lt_exp.mpr (by norm_num)
    have hfrac_lt : (Real.exp 1 - 1) / (Real.exp 1 + 2) <
        (Real.exp 3 - 1) / (Real.exp 3 + 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [hsimp]
    exact ne_of_lt (by linarith)
  exact ⟨qutritRemark6Subgroups_injective, qutritRemark6Subgroups_card, hcptp, henm, hrate,
    hrate ▸ hne⟩

end Discrepancy3

/-! ### 4. Discrepancy 4: Weyl operator adjoint phase factor -/

section Discrepancy4

/-- Qubit ($d = 2$) counterexample at $u = (1, 1)$ showing that the discrete Weyl operator
adjoint carries a nontrivial phase factor $\omega^{kl} = -1$ (`weylOp_conjTranspose`), so
$U_{(1,1)}^\dagger = -U_{-(1,1)} \neq U_{-(1,1)}$. -/
theorem weylOp_adjoint_phase_disproof :
    (weylOp 2 ((1 : ZMod 2), (1 : ZMod 2)))ᴴ =
      (-1 : ℂ) • weylOp 2 (-((1 : ZMod 2), (1 : ZMod 2))) ∧
    (weylOp 2 ((1 : ZMod 2), (1 : ZMod 2)))ᴴ ≠
      weylOp 2 (-((1 : ZMod 2), (1 : ZMod 2))) := by
  have hroot : WeylHeisenberg.rootOfUnity ((1 : ZMod 2) * (1 : ZMod 2)) = -1 := by
    rw [mul_one, WeylHeisenberg.rootOfUnity_def]
    have hval : ((1 : ZMod 2).val : ℂ) = 1 := by
      have hv : (1 : ZMod 2).val = 1 := by decide
      rw [hv]
      norm_num
    have h2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
    rw [hval, h2]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I := by ring
    rw [hexp, Complex.exp_pi_mul_I]
  have hadj : (weylOp 2 ((1 : ZMod 2), (1 : ZMod 2)))ᴴ =
      (-1 : ℂ) • weylOp 2 (-((1 : ZMod 2), (1 : ZMod 2))) := by
    rw [weylOp_conjTranspose, hroot]
  refine ⟨hadj, fun heq ↦ ?_⟩
  rw [hadj] at heq
  have hentry := congrArg (fun M : Matrix (ZMod 2) (ZMod 2) ℂ ↦ M 0 1) heq
  have hneg : (-((1 : ZMod 2), (1 : ZMod 2))) = ((1 : ZMod 2), (1 : ZMod 2)) := by decide
  rw [Matrix.smul_apply, hneg, weylOp_apply] at hentry
  split_ifs at hentry with h
  · simp only [mul_zero, WeylHeisenberg.rootOfUnity_zero, smul_eq_mul, mul_one] at hentry
    norm_num at hentry
  · exact absurd (by decide : (1 : ZMod 2) = (0 : ZMod 2) + 1) h

end Discrepancy4

end Papers.arxiv_2605_23852
