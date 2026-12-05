# Let AEDs Move: Urban Mobility Enhanced Defibrillator Deployment (`arXiv:2608.23810v3`)

Lean 4 formalization of the analytical spatial Poisson deployment theory and mathematical hybrid
policy-evaluation framework of **Bahar D Viniche, Sheng Liu, and Nooshin Salari**, *"Let AEDs Move:
Urban Mobility Enhanced Defibrillator Deployment"* (`arXiv:2608.23810v3`, `math.OC`, 2026), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Let AEDs Move: Urban Mobility Enhanced Defibrillator Deployment*
- **Author(s)**: Bahar D Viniche, Sheng Liu, Nooshin Salari
- **Copyright**: Copyright © 2026 Bahar D Viniche, Sheng Liu, Nooshin Salari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23810v3 (`arXiv:2608.23810v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized analytical & policy scope**:
  1. **Section 2, Subsection 2.1 (*Why AED-on-Wheels May Help?*)**: All spatial Poisson and
     Lebesgue-integral models, closed-form mean nearest-AED distance identities under uniform
     stationary placement ($\mathbb{E}[R]_1 = \frac{1}{2}\sqrt{A/N}$) and event-proportional mobile
     placement ($\mathbb{E}[R]_2 = \frac{1}{2}\int_\Omega \sqrt{g(x)}\,dx / \sqrt{G N}$), the
     Cauchy–Schwarz ratio bound $\mathbb{E}[R]_2 / \mathbb{E}[R]_1 = \int_\Omega \sqrt{g(x)}\,dx / \sqrt{G A} \le 1$,
     exact equality and strict-improvement characterizations for uniform versus nonuniform spatial
     event intensity $g$, spatial Poisson closed-disk availability reliability
     $R_{\mathrm{mob}} = 1 - \mathbb{E}_{X \sim g/G}[\exp(-\pi r_m^2 \alpha g(X))]$, Jensen's
     inequality upper bound $R_{\mathrm{mob}} \le 1 - \exp(-\pi r_m^2 \alpha \overline{g}_*)$, and
     size-biased risk concentration $\overline{g}_* \ge G/A$.
  2. **Sections 1, 3.1 (*Policy Evaluation*), and 3.4 (*Cross-City Discussion*)**: The mathematical
     fixed-budget hybrid allocation model ($(1-\rho)N$ stationary and $\rho N$ mobile AEDs across
     hybrid ratios $\rho \in [0, 1]$), metric-space two-way bystander retrieval time versus one-way
     vehicle dispatch time, hybrid minimum response time, multi-sample ensemble mean response-time
     improvement, improved/worsened/unchanged outcome-share trichotomy, worsened-event conditions
     under reduced stationary coverage, threshold response-time reliability and closed-disk
     reachability, and rigorous geometric complementarity theorems together with a concrete
     fixed-budget planar realization on `EuclideanSpace ℝ (Fin 2)` demonstrating non-monotone mean
     improvement and a strict interior hybrid optimum.
- **Out-of-scope empirical case studies**: Sections 3.2–3.4 also report empirical numerical
  evaluations on external New York City EMS/AED/HVFHV datasets and confidential City of Toronto
  ride-hailing trajectories (summarized in empirical plot figures). Because those findings are
  empirical data analyses on external/non-public datasets rather than mathematical theorems, they
  are outside formal verification scope.

## Module Structure

All paper-specific declarations reside in `namespace Papers.arxiv_2608_23810`:

| Module | Source Section(s) | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_23810/SpatialModel.lean` | Section 2.1 (lines 149–227) | Planar `IsPoissonRandomMeasure` contact & nearest-neighbor tail integral (`1 / (2 √λ)`), size-biased `incidentMeasure`, `uniformMeanNearestDist` vs. `proportionalMeanNearestDist`, Cauchy–Schwarz deficit & uniform/nonuniform characterizations, `mobileDiskReliability`, Jensen's inequality bound, `sizeBiasedMeanIntensity` variance decomposition, and concrete two-zone planar benchmark `twoZoneIntensity_benchmark` on $[0,1]^2$. |
| `Papers/arxiv_2608_23810/HybridPolicy.lean` | Sections 1, 2, 3.1, 3.2.1, 3.3.1, 3.4 | Fixed-budget `stationaryCapacity` & `mobileCapacity`, metric-space `stationaryResponseTime`, `mobileResponseTime`, and `sInf`-based `hybridResponseTime`, ensemble `meanImprovement`, `improvedShare`/`worsenedShare`/`unchangedShare` partition of unity, `eventImprovement_lt_zero_iff`, `policyReliability`, closed-disk reachability, and `planar_hybrid_interior_optimum` on `EuclideanSpace ℝ (Fin 2)`. |
| `Papers/arxiv_2608_23810/SpatialDispatchBridge.lean` | Section 2.1 + Sections 3.1 & 3.4 | Multiplicative response-time ratio decomposition `(v_s / (2 * v_m)) * spatialConcentrationFactor Ω g` separating one-way dispatch speed advantage from spatial demand alignment, hybrid-ratio spatial budget conservation, and threshold closed-disk bridge `hybridMobileDiskReliability`. |
| `Papers/arxiv_2608_23810.lean` | Umbrella | Re-exports all three modules for `Papers.arxiv_2608_23810`. |
