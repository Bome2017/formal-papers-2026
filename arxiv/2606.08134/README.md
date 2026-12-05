# Homogenization in Fractional Phase Transitions at the Critical Scale (`arXiv:2606.08134v1`)

Lean 4 formalization of **"Homogenization in fractional phase transitions at the critical scale"** by Andrea Braides and Abdilaziz Zoir Ugli Komilov (`arXiv:2606.08134v1`, `arXiv:2606.08134v1`, June 2026).

## Formalization Notes

- **Paper**: Andrea Braides, Abdilaziz Zoir Ugli Komilov, *"Homogenization in fractional phase transitions at the critical scale"*, `arXiv:2606.08134v1` (`arXiv:2606.08134v1`, 2026), https://arxiv.org/abs/2606.08134

None.

## Source & Attribution

- **Title**: *Homogenization in fractional phase transitions at the critical scale*
- **Author(s)**: Andrea Braides, Abdilaziz Zoir Ugli Komilov
- **Copyright**: Copyright © 2026 Andrea Braides, Abdilaziz Zoir Ugli Komilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08134 (`arXiv:2606.08134v1`, version `arXiv:2606.08134v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, theorems, and remarks in `arXiv:2606.08134v1` are formalized and proved inside `namespace Papers.arxiv_2606_08134` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses.

Given a continuous double-well potential $W : \mathbb{R} \to [0, +\infty)$ satisfying quadratic growth `(A1)` and vanishing locus $W^{-1}(0) = \{-1, 1\}$ `(A2)`, a continuous symmetric $(1, 1)$-periodic coefficient $a : \mathbb{R}^2 \to [\alpha_a, \beta_a]$ ($\alpha_a > 0$) `(A3)`, and an oscillation scale $\delta(\varepsilon) \to 0^+$ with $\lim_{\varepsilon \to 0^+} \frac{\log \delta(\varepsilon)}{\log \varepsilon} = \lambda_0$, the critical-scale $H^{1/2}$ phase-transition functionals
$$F_\varepsilon(u) = \frac{1}{\varepsilon |\log \varepsilon|} \int_0^1 W(u(t))\,dt + \frac{1}{|\log \varepsilon|} \int_0^1 \int_0^1 a\!\left(\frac{s}{\delta(\varepsilon)}, \frac{t}{\delta(\varepsilon)}\right) \frac{|u(s) - u(t)|^2}{|s - t|^2}\,ds\,dt$$
on $L^2(0, 1)$ (`Lp ℝ 2 (volume.restrict (Ioo 0 1))`) satisfy:

1. **Strong $L^2(0, 1)$ Compactness (`Theorem 2.1(i)` / `Proposition 3.4`)**: Every sequence with $\sup_n F_{\varepsilon_n}(u_n) < \infty$ along $\varepsilon_n \to 0^+$ is strongly relatively compact in $L^2(0, 1)$, and every $L^2(0, 1)$ limit point belongs to $\mathrm{BV}((0, 1); \{-1, 1\})$ (`MeasureTheory.MemBinaryBV 0 1`).
2. **Sharp-Interface $\Gamma$-Limit (`Theorem 2.1(ii)` / `Theorem 4.1`)**: With $\lambda = \min\{\lambda_0, 1\}$, $a_{\min} = \min_{t \in [0, 1]} a(t, t)$, and $\bar{a} = \int_0^1 \int_0^1 a(s, t)\,dt\,ds$, $F_\varepsilon$ $\Gamma$-converges with respect to the strong $L^2(0, 1)$ topology (both along the filter $\varepsilon \to 0^+$ via `TauCeti.TendstoGammaFilter` and along every sequence $\varepsilon_n \to 0^+$ via `TauCeti.TendstoGamma`) to
   $$F(u) = \begin{cases} 8\big((1 - \lambda) a_{\min} + \lambda \bar{a}\big) \#S(u) & \text{if } u \in \mathrm{BV}((0, 1); \{-1, 1\}), \\ +\infty & \text{otherwise.} \end{cases}$$
3. **Invariance under Potential Heterogeneities (`Remark 2.2`)**: Replacing $W(u(t))$ by $a_{\mathrm{pot}}(t / \delta(\varepsilon)) W(u(t))$ for any continuous $1$-periodic $a_{\mathrm{pot}} : \mathbb{R} \to [\alpha_p, \beta_p]$ ($\alpha_p > 0$) and any $\delta(\varepsilon)$ always yields the homogeneous Alberti–Bouchitté–Seppecher $\Gamma$-limit $8 \#S(u)$.

## Module Map

| Module | Source Section | Main Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_08134/Basic.lean` | Sections 2 & 4 | `IsDoubleWellPotential`, `IsPeriodicKernel`, `symmKernel`, `IsCriticalOscillationScale`, `effScaleExponent`, `effectiveSurfaceDensity`, `criticalEnergy`, `sharpInterfaceLimit` |
| `Papers/arxiv_2606_08134/Discretization.lean` | Sections 3, 3.1, 3.2 | `lower_bound_lemma` (Lemma 3.1), `discretization_unit_partition_eventually` & `discretization_unit_bad_card_bdd` (Proposition 3.2), `tendsto_measure_infDist_wells` (Proposition 3.3) |
| `Papers/arxiv_2606_08134/Compactness.lean` | Section 3.2 | `discreteApprox`, `exists_subseq_tendsto_ae_of_card_binaryJumpSet_le`, `compactness` (Proposition 3.4) |
| `Papers/arxiv_2606_08134/HarmonicSum.lean` | Section 4.1 | `rearrangement_lemma` (Lemma 4.2), `tendsto_well_measure_toReal_around_jump`, `harmonic_sum_density` & `harmonic_sum_double_bound` (Proposition 4.3) |
| `Papers/arxiv_2606_08134/SmallScaleLiminf.lean` | Section 4.1 (Step 1) | `periodicMeshCount`, `periodicMesh`, `step1_small_scale_lower_bound` |
| `Papers/arxiv_2606_08134/Liminf.lean` | Section 4.1 (Step 2) | `step2_periodic_averaging_lower_bound`, `local_jump_liminf`, `gamma_liminf_seq`, `gamma_liminf_filter` (Theorem 4.1(i)) |
| `Papers/arxiv_2606_08134/AsymptoticIntegrals.lean` | Section 4.2 | `integral_add_inv_sq`, `tendsto_integral_inv_sq_continuous` (Lemma 4.4), `harmonic_sum_lemma` (Lemma 4.5) |
| `Papers/arxiv_2606_08134/SingleJumpRecovery.lean` | Section 4.2 (Cases 1–2) | `singleJumpProfile`, `recoveryJumpCenter`, `tendsto_case1_singleJumpProfile_energy`, `tendsto_case2_singleJumpProfile_energy`, `tendsto_singleJumpProfile_energy` |
| `Papers/arxiv_2606_08134/Limsup.lean` | Section 4.2 | `recoveryProfileLp`, `tendsto_recoveryProfileLp`, `tendsto_criticalEnergyOn_recoveryProfileFun_prefix`, `gamma_limsup_seq`, `gamma_limsup_filter` (Theorem 4.1(ii)) |
| `Papers/arxiv_2606_08134/Main.lean` | Sections 1, 2, 4 | `sub_main_seq`, `sub_main_filter` (Theorem 4.1), `main_compactness`, `main_tendstoGammaFilter`, `main_tendstoGamma`, `main_theorem` (Theorem 2.1), `sharpInterfaceLimit_le_freeDiscontinuityEnergy`, `tendstoGammaFilter_potentialHetEnergy` (Remark 2.2), `intended_domain_joint_witness` |
| `Papers/arxiv_2606_08134.lean` | Umbrella | Public export of `Papers.arxiv_2606_08134` |

Shared paper-independent prerequisites used by this formalization live in `PaperLib/Analysis/BoundedVariation/BinaryJump.lean`, `PaperLib/Analysis/Sobolev/FractionalInterval/Rearrangement.lean`, and `PaperLib/Analysis/Sobolev/FractionalInterval/TransitionLowerBound.lean`, together with `PaperLib/Analysis/CalculusOfVariations/FilterGamma.lean` and `TauCeti/Topology/Semicontinuity/GammaConvergence.lean`.
