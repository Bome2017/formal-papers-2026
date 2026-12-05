# From Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO

Lean 4 formalization of Marouan Mizmizi and Sanzhar Yergaliev, *"From Focusing to Con-Focusing:
Optimal Power Transfer in Line-of-Sight Near-Field MIMO"*, `arXiv:2606.28454v1` (2026), covering
both the main paper (`main.tex`) and the proof appendices (`supplementary.tex`).

## Scope

- **Mathematical coverage**: All analytical definitions, lemmas, propositions, theorems,
  corollaries, remarks, and the acquisition algorithm from Sections I–IV of `main.tex` and
  Appendices A–E of `supplementary.tex` are formalized inside `namespace Papers.arxiv_2606_28454`
  on canonical geometric, operator-theoretic, special-function, and statistical carriers
  (`EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℂ (Fin N)`,
  `MeasureTheory.finiteFourierKernelOp`, `Real.sineIntegral`, `Real.fresnelC`, `Real.fresnelS`,
  `ProbabilityTheory.gaussianReal`, `Measure.pi`, and `InformationTheory.fisherInfo`).
- **Scope notes**:
  - Section V of `main.tex` consists of numerical case-study simulations and figures; the 30 GHz
    benchmark link (`L_t = 0.64 m`, `L_r = 0.32 m`, `D = 20 m`, `λ = 0.01 m`, `ρ = 1/2`,
    `NF = 128/125`) is instantiated as `benchmarkLink30GHz` and verified across the discretization,
    path-loss, landscape, tilted-link, and acquisition modules.
  - For Corollary 1(b) (`cor:map`(b)), the formalization certifies the unique equal-aperture
    crossover `NFs(1) ∈ (1.94718, 1.94720)` with gain `(0.36615, 0.36618)`, the explicit crossing
    confinement window `[0.157 / σ(ρ), 13.9 / ρ]` for all `ρ ∈ [0.1, 1]`, and a certified
    three-crossing witness at `ρ = 0.19` (inside the lobe-jump band near `ρ ≈ 0.20`). The
    qualitative numerical remark asserting uniqueness at all other values of `ρ ∈ [0.1, 1]` outside
    the two lobe-jump neighborhoods (`ρ ≈ 0.20`, `ρ ≈ 0.11`) is not claimed as a continuum-wide
    exhaustion.
  - Two minor discrepancies in `arXiv:2606.28454v1` — the missing `(1 + ε)²` denominator in the
    outer 3-dB-loss threshold of Lemma 2 (`lem:dof`) and the unqualified "no zero" clause of
    Proposition 2(b) (`prop:roll`(b)) — are documented in [Formalization Notes](#formalization-notes), witnessed by
    compiling counterexamples on physical links in `Errata.lean`, and proved in repaired form in
    `Landscape.lean` and `Rotations.lean`.

## Section-to-Module Map

| Source Location (`arXiv:2606.28454v1`) | Lean Module (`Papers/arxiv_2606_28454/`) | Main Formalized Declarations |
| --- | --- | --- |
| Sec. I–II (`eq:NF`–`eq:gAB`, paraxial expansion) | `Model.lean` | `LinearApertureLink`, `fresnelNumber`, `nuPlus`, `nuMinus`, `symRatio`, `losChannelMatrix`, `arrayGain`, `abs_pathLength_sub_fresnel_le`, `curvatureA`, `curvatureB`, `omegaDet`, `continuousGain`, `benchmarkLink30GHz` |
| Lemma 1(ii), Theorem 4(ii), App. A & C (eigenbound) | `Eigenbound.lean` | `fresnelChannelOp`, `eigenboundCont`, `continuousGain_le_eigenboundCont`, `eigenboundCont_asymptotic`, `discreteEigenbound`, `abs_discreteEigenbound_fresnel_uniformGrid_sub_eigenboundCont_le` |
| Theorem 1 (`thm:closedform`), `eq:dnuphi`, App. B | `ClosedForm.lean` | `fresnelF`, `steeringPhi`, `hasDerivAt_mul_steeringPhi`, `focusingGain`, `steeringGain`, `continuousGain_focusing_eq`, `continuousGain_steering_eq`, `strictAntiOn_focusingGain` |
| Lemma S1, Lemma 1(i) (`lem:delta`), App. A | `Oscillatory.lean` | `exists_const_norm_quadOscIntegral_unit_sub_le`, `exists_bounds_continuousGain_of_min_eig_ge`, `exists_threshold_abs_omegaDet_mul_continuousGain_sub_pi_sq_lt` |
| Theorem 2(a)–(c) (`thm:regions`), Cor. 1(a),(c), App. B | `Regimes.lean` | `theorem_regions_part_a`, `theorem_regions_part_b`, `theorem_regions_part_c`, `crossoverNF`, `corollary_map_part_a`, `corollary_map_part_c` |
| Theorem 2(d) (`eq:NFstar`), Cor. 1(b) (`cor:map`), App. B | `CrossoverCert.lean` | `crossoverEqual`, `theorem_regions_part_d`, `corollary_map_part_b_equal`, `corollary_map_part_b_window`, `corollary_map_part_b_multi_crossing` |
| Proposition 1(a) (`prop:amplitude`), Prop. S1, App. C | `Discretization.lean` | `NyquistSampled`, quadrature error bounds, sub-Nyquist grating-focus counterexample |
| Proposition 1(b) (`prop:amplitude`), Prop. S2, App. C | `PathLoss.lean` | `pathLossTaper`, `pathLossEta`, `exists_pathLoss_relative_bounds`, `benchmarkLink30GHz_discretization_witness` |
| Theorem 3 (`thm:landscape`), Theorem 4 (`thm:confocus`), Remarks 2 & 5, Lemma 2 (`lem:dof`), App. D | `Landscape.lean` | `theorem_landscape_part_{a,b,c,d}`, `theorem_confocus_part_{i,ii,iii,iv}`, `beamFootprintWidth`, `lemma_dof_inner`, `lemma_dof_outer_repaired`, `lemma_dof_absolute_form`, `benchmarkLink30GHz_landscape_witness` |
| Sec. III.A (`eq:lawcos`, `eq:offb-exp`), Cor. 2, Prop. 2 (`prop:roll`), Remarks 1 & 6, App. E | `Rotations.lean` | `TiltedApertureLink`, `tiltedPathLength_sq_eq`, `abs_tiltedPathLength_sub_paraxial_le`, `corollary_rotations`, `omegaDet_rolled_steering`, `proposition_roll_part_b`, `proposition_roll_part_c`, `planarFocusingGain_disk_invariant`, `planarFocusingGain_square_invariant_quarter_turn`, `remark_geometry_square_crossover` |
| Sec. IV (`eq:rx`–`eq:fisher`, `alg:acq`) | `Acquisition.lean` | `complexGaussianMeasure`, `pilotNoiseMeasure`, `gainEstimator`, `expectation_gainEstimator`, `variance_gainEstimator`, `toReal_fisherInfo_pi_gaussianReal_comp_hasDerivAt`, `cramerRao_unbiased_multiProbe_gaussian`, `noiseless_range_recovery_unique`, `acqStopping_implies_within_3dB`, `acqExtConfocalDepths_eq_extConfocal` |
| Compiled source discrepancy witnesses | `Errata.lean` | `tendsto_detunedConfocalGain_atTop`, `counterexample_lemma_dof_symmetric`, `counterexample_lemma_dof_30GHz`, `counterexample_prop_roll_fixed_roll`, `counterexample_prop_roll_fixed_NFe` |

### Supporting Reusable Library Modules (`PaperLib`)

The finite-Fourier Hilbert–Schmidt prolate operator eigenbound (`‖T_N‖² ≤ 1 / N` and asymptotic
sharpness `‖T_N‖² → 1 / N` for the prolate integral operator on `[-1/2, 1/2]`) is formalized as
paper-independent modules in `PaperLib/Analysis/Fourier/ProlateEigenbound/{Window,Energy,Operator}.lean`.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:

- **Authors**: Marouan Mizmizi, Sanzhar Yergaliev
- **Title**: *From Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO*
- **Source**: `arXiv:2606.28454` (`v1`), https://arxiv.org/abs/2606.28454
- **Original License**: Copyright (c) 2026 the author(s), licensed under **CC BY 4.0**
  (https://creativecommons.org/licenses/by/4.0/; full legal text at
  https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
- **Modifications**: Mathematical definitions, statements, and proofs were translated and
  formalized in Lean 4, with the two scope adjustments noted in [Formalization Notes](#formalization-notes). No
  endorsement by the original authors is implied.

## Formalization Notes

This file records the mathematical discrepancies identified during the formalization of Marouan
Mizmizi and Sanzhar Yergaliev, *"From Focusing to Con-Focusing: Optimal Power Transfer in
Line-of-Sight Near-Field MIMO"*, `arXiv:2606.28454v1` (`main.tex` and `supplementary.tex`). Each
item cites the exact compiled location, states the discrepancy, points to a compiling counterexample
on genuine physical link carriers in `Papers/arxiv_2606_28454/Errata.lean`, and points to the
repaired statement proved in the formalization.

---

### 1. Outer 3-dB-Loss Threshold in Lemma 2 (Depth of Focus)

- **Compiled source (`arXiv:2606.28454v1`)**: `main.tex`, Lemma 2 (, lines
  1147–1152); proof in `supplementary.tex`, Appendix D, Steps 1–3 (lines 387–425).
- **Stated claim**: With the con-focusing pair built at estimated range $\widehat{D} = (1+\varepsilon)D$,
  the gain falls more than 3 dB below the optimum for all $|\varepsilon| \ge 16 / (\pi \nu_+)$.
- **Discrepancy**: In Step 1 of Appendix D, the applied curvature $1/\widehat{D} = 1/((1+\varepsilon)D)$
  is linearized as $(1 - \varepsilon)/D + O(\varepsilon^2)$, yielding an approximate discriminant
  $4\pi^2 N_{\mathrm{F}} \nu_+ |\varepsilon|$. Computing the exact off-ridge discriminant without
  dropping the denominator (`omegaDet_detuned_confocal` in `Landscape.lean`) gives
  $$AB - \pi^2 N_{\mathrm{F}}^2 \;=\; -\frac{4\pi^2 N_{\mathrm{F}} \nu_+ \varepsilon}{(1 + \varepsilon)^2}.$$
  For large positive range overestimation $\varepsilon \to +\infty$, the factor $(1 + \varepsilon)^{-2}$
  sends the discriminant back to $0$ rather than to $\infty$. On any symmetric link ($L_{\mathrm{t}} = L_{\mathrm{r}}$),
  as $\varepsilon \to +\infty$ the detuned curvatures $(A(\varepsilon), B(\varepsilon))$ converge
  to $(-\pi N_{\mathrm{F}}, -\pi N_{\mathrm{F}})$, which is the conjugate confocal (steering) point,
  and the gain converges back to the optimal value $G_{\star}(N_{\mathrm{F}})$ (0 dB loss rather
  than $> 3$ dB loss). (In Step 3, line 420 of `supplementary.tex`, the power factor $1/4$ is also
  more conservative than 3 dB $= 1/2$, which only strengthens the bound where the discriminant is
  large and does not cause the failure at large $\varepsilon$.)
- **Verified counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2606_28454.tendsto_detunedConfocalGain_atTop`: for every symmetric
    `LinearApertureLink`, `detunedConfocalGain L ε → confocusingGain (fresnelNumber L)` as
    `ε → +∞`.
  - `Papers.arxiv_2606_28454.counterexample_lemma_dof_symmetric`: for every symmetric
    `LinearApertureLink` with `10 ≤ fresnelNumber L` and every target fraction `c < 1` (including
    `c = 1/2`), there exists `ε > 0` with `16 / (π ν_+) ≤ |ε|` and
    `detunedConfocalGain L ε > c * confocusingGain (fresnelNumber L)`.
  - `Papers.arxiv_2606_28454.counterexample_lemma_dof_30GHz`: explicit instantiation on the
    symmetric 30 GHz near-field link `symmetricLink30GHz` (`L_t = L_r = 0.5 m`, `D = 2 m`,
    `λ = 0.01 m`, `NF = 12.5`).
- **Repaired theorem (`Landscape.lean`)**: `Papers.arxiv_2606_28454.lemma_dof_outer_repaired`
  replaces `16 / (π ν_+) ≤ |ε|` with the exact discriminant condition
  `16 / (π ν_+) ≤ |ε| / (1 + ε) ^ 2` (for `ε > -1` and large `NF`), which enforces
  `detunedConfocalGain L ε ≤ (1 / 2) * confocusingGain (fresnelNumber L)`.

---

### 2. Unqualified "No Zero" Clause in Proposition 2(b) (Roll)

- **Compiled source (`arXiv:2606.28454v1`)**: `main.tex`, Proposition 2(b) (,
  lines 1303–1317); proof in `supplementary.tex`, Appendix E, part (b) (lines 546–559).
- **Stated claim**: For $\phi \in (0, \pi/2]$, $G_{\mathrm{foc}}$ is increasing in $\phi$ with
  $G_{\mathrm{foc}} \to 1$ as $\phi \to \pi/2$, *"hence $G_{\mathrm{foc}} - G_{\mathrm{ff}}$ has
  no zero, and $G_{\mathrm{foc}} > G_{\mathrm{ff}}$ for all $\phi$ beyond a threshold $\phi_c$,
  with $\phi_c \to 45^\circ$ as $N_{\mathrm{F}}^{\mathrm{eff}} \to \infty$."*
- **Discrepancy**: The asymptotic ratio of the two rolled gains as $N_{\mathrm{F}}^{\mathrm{eff}} \to \infty$
  at any fixed $\phi \in (0, \pi/2)$ and $\rho > 0$ is exact (`tendsto_rolledFocusing_div_rolledSteering`
  in `Rotations.lean`):
  $$\frac{G_{\mathrm{foc}}(N_{\mathrm{F}}^{\mathrm{eff}}, \phi)}{G_{\mathrm{ff}}(N_{\mathrm{F}}^{\mathrm{eff}}, \phi)}
    \;\longrightarrow\; \tan^2\phi.$$
  Consequently, the unqualified clause "$G_{\mathrm{foc}} - G_{\mathrm{ff}}$ has no zero" does not
  hold on $(0, \pi/2]$ under either variable interpretation:
  1. *Fixed $\phi \in (0, \pi/4)$, varying $N_{\mathrm{F}}^{\mathrm{eff}} > 0$*: for small
     $N_{\mathrm{F}}^{\mathrm{eff}} > 0$, focusing strictly beats steering
     (`rolledSteeringGain_lt_rolledFocusingGain_of_small`), whereas for large
     $N_{\mathrm{F}}^{\mathrm{eff}}$, $\tan^2\phi < 1$ implies steering strictly beats focusing
     (`rolledFocusingGain_lt_rolledSteeringGain_eventually`). By continuity,
     $G_{\mathrm{foc}} - G_{\mathrm{ff}}$ has a positive zero in $N_{\mathrm{F}}^{\mathrm{eff}}$.
  2. *Fixed sufficiently large $N_{\mathrm{F}}^{\mathrm{eff}}$, varying $\phi \in (0, \pi/2]$*:
     $G_{\mathrm{foc}} < G_{\mathrm{ff}}$ at $\phi = \pi/6$ while $G_{\mathrm{foc}} = 1 > G_{\mathrm{ff}}$
     at $\phi = \pi/2$, so by continuity $G_{\mathrm{foc}} - G_{\mathrm{ff}}$ has a zero in
     $\phi \in (\pi/6, \pi/2) \subset (0, \pi/2]$.
- **Verified counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2606_28454.counterexample_prop_roll_fixed_roll`: for every $\phi \in (0, \pi/4)$
    and $\rho > 0$, constructs a 3D `TiltedApertureLink` with zero elevation tilts, roll angle $\phi$,
    and projected aperture ratio $\rho$ where `rolledFocusingGain = rolledSteeringGain`.
  - `Papers.arxiv_2606_28454.counterexample_prop_roll_fixed_NFe`: for every $\rho > 0$ and every
    sufficiently large $N_{\mathrm{F}}^{\mathrm{eff}}$, constructs a 3D `TiltedApertureLink` with
    roll angle $\phi \in (0, \pi/2)$ where `rolledFocusingGain = rolledSteeringGain`.
- **Repaired theorem (`Rotations.lean`)**: `Papers.arxiv_2606_28454.proposition_roll_part_b`
  establishes strict monotonicity of `rolledFocusingGain` in $\phi \in [0, \pi/2]$, the limit
  $G_{\mathrm{foc}} \to 1$ as $\phi \to \pi/2$, the exact ratio limit $\tan^2\phi$, strict focusing
  dominance for all sufficiently large $N_{\mathrm{F}}^{\mathrm{eff}}$ when $\phi \in (\pi/4, \pi/2)$,
  global focusing dominance (and hence no zero) for all $N_{\mathrm{F}}^{\mathrm{eff}} > 0$ at
  $\phi = \pi/2$, and eventual steering dominance with a crossover zero in $N_{\mathrm{F}}^{\mathrm{eff}}$
  for every $\phi \in (0, \pi/4)$.
