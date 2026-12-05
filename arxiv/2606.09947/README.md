# Disjoint Bell Measurements Enable Near-Projective GHZ Certification

Lean 4 (`v4.36.0`) formalization of Hyunho Cha and Jungwoo Lee, *Disjoint Bell measurements enable
near-projective GHZ certification* (`arXiv:2606.09947`). Every definition, lemma, theorem,
corollary, uniform-sampling claim, and asymptotic comparison from the paper is formalized and
proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Disjoint Bell measurements enable near-projective GHZ certification*
- **Author(s)**: Hyunho Cha, Jungwoo Lee
- **Copyright**: Copyright © 2026 Hyunho Cha, Jungwoo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.09947 (`arXiv:2606.09947`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2606_09947` and are built directly on canonical
upstream carriers:

- **Quantum mechanics (`CslibFrontier` / `Cslib`)**: `Cslib.Quantum.ket`, `Cslib.Quantum.bell`,
  `Cslib.Quantum.pureState`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.POVM`,
  `Cslib.Quantum.POVM.map`, `Cslib.Quantum.POVM.prob`, `Cslib.Quantum.pauliX`,
  `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`,
  `Cslib.Quantum.signProj`, `Cslib.BitString.signVal`, and `Cslib.Probability.PMF.uniformOfFintype`.
- **Combinatorics & noncommutative products (`TauCeti`)**: `TauCeti.PerfectMatching`,
  `TauCeti.card_perfectMatching`, `Finset.noncommProd_map`, and `Finset.noncommProd_bij`.
- **Linear algebra, C*-operator norm, and analysis (`Mathlib`)**: `EuclideanSpace ℂ (Fin n → Bool)`,
  `Matrix.PosSemidef`, `Matrix.Norms.L2Operator`, `OrthonormalBasis`, `PMF`, and `Real.log`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2606_09947/Preliminaries.lean` | Section 2: pure-state fidelity, test effects, verification mixtures, second eigenvalue, spectral gap, Lemmas 1–2 |
| `Papers/arxiv_2606_09947/Matching.lean` | Sections 3.1–3.2 & 5: extended double factorials, `QuasiPerfectMatching`, counting formulas, uniform permutation sampling, Lemmas 7–8 |
| `Papers/arxiv_2606_09947/BellMatching.lean` | Sections 2.2–2.3, 3.1–3.2, 4: multi-qubit Paulis, GHZ state, Bell basis, Bell-matching POVM, PMF sampling uniformity, Lemmas 3–4 |
| `Papers/arxiv_2606_09947/SpectralGap.lean` | Section 5: GHZ basis, Lemmas 5–6, Theorem 1 (`thm:spectral-gap`), Corollary 1 (`cor:sample-complexity`) |
| `Papers/arxiv_2606_09947/Optimality.lean` | Sections 6–7: `BellMatchingStrategy`, Lemma 9 (`lem:forced-outcomes`), Theorem 2 (`thm:optimal-family`), Pauli comparison, non-vacuity witnesses |
| `Papers/arxiv_2606_09947.lean` | Package umbrella re-exporting all five submodules |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2606_09947.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (Fidelity with a pure target, L84–90) | `pureFidelity`, `pureInfidelity`, `pureFidelity_nonneg`, `pureFidelity_le_one`, `pureFidelity_eq_zero_iff`, `pureFidelity_eq_one_iff` | `Preliminaries` |
| Definition 2 (GHZ target state, L113–119) | `ghzState`, `norm_ghzState`, `pauliXAll_mulVec_ghzState`, `pauliZZ_mulVec_ghzState` | `BellMatching` |
| Definition 3 (Perfect completeness, L132–138) | `IsTestEffect`, `passProb`, `HasPerfectCompleteness`, `hasPerfectCompleteness_iff_passProb_pureState_eq_one`, `verificationMixture` | `Preliminaries` |
| Definition 4 (Second eigenvalue & spectral gap, L146–155) | `secondEigenvalue`, `spectralGap`, `spectralGap_add_secondEigenvalue` | `Preliminaries` |
| Lemma 1 (`lem:soundness-one`, L159–168) | `soundness_one_copy`, `soundness_one_copy_of_fidelity_le` | `Preliminaries` |
| Lemma 2 (`lem:many-copy`, L196–216) | `sampleComplexityBound`, `many_copy_pass_prob_le`, `many_copy_certification_bound` | `Preliminaries` |
| Section 3.1 (Bell states, L267–283) | `bellState`, `bellState_false_false`, `orthonormal_bellState`, `bellState_zz_eigen`, `bellState_xx_eigen` | `BellMatching` |
| Definition 5 (Quasi-perfect matching, L284–291) | `QuasiPerfectMatching`, `QuasiPerfectMatching.pairs`, `QuasiPerfectMatching.blocks`, `QuasiPerfectMatching.singleton`, `card_quasiPerfectMatching_even`, `card_quasiPerfectMatching_odd` | `Matching` |
| Algorithm 1 (`alg:bm-cert`, L305–353) & Section 3.2 sampling | `QuasiPerfectMatching.ofPerm`, `QuasiPerfectMatching.card_fiber_ofPerm_eq`, `uniformOfFintype_map_ofPerm`, `bellMatchingPOVM`, `bmCertAccept`, `bmCertPassEffect`, `omegaBM`, `bmSampleComplexity` | `Matching`, `BellMatching`, `SpectralGap` |
| Lemma 3 (`lem:pass-effect`, L373–379) | `bmCertPassEffect_eq_piQ` | `BellMatching` |
| Lemma 4 (`lem:perfect-completeness`, L408–415) | `piQ_mulVec_ghzState`, `hasPerfectCompleteness_omegaBM` | `BellMatching` |
| Lemma 5 (`lem:ghz-basis-eigen`, L459–468) | `ghzBasisKet`, `orthonormal_ghzBasisKet`, `ghzOrthonormalBasis`, `pauliXAll_mulVec_ghzBasisKet`, `pauliZZ_mulVec_ghzBasisKet` | `SpectralGap` |
| Lemma 6 (`lem:cut-prob`, L522–540) | `bmEigenvalue`, `omegaBM_mulVec_ghzBasisKet` | `SpectralGap` |
| Lemma 7 (`lem:even-count`, L573–586) | `evenCutProb`, `cutAvoidProb_even`, `evenCutProb_le`, `evenCutProb_two`, `isGreatest_evenCutProb` | `Matching` |
| Lemma 8 (`lem:odd-count`, L610–623) | `oddCutProb`, `cutAvoidProb_odd`, `oddCutProb_le`, `oddCutProb_one`, `oddCutProb_two`, `isGreatest_oddCutProb` | `Matching` |
| Theorem 1 (`thm:spectral-gap`, L672–689) | `betaBM`, `nuBM`, `bmCert_secondEigenvalue`, `bmCert_spectralGap`, `bmCert_spectral_gap` | `SpectralGap` |
| Corollary 1 (`cor:sample-complexity`, L697–706) | `bmCert_certified_sample_complexity` | `SpectralGap` |
| Definition 6 (`def:family`, L712–721) | `condPassEffect`, `BellMatchingStrategy`, `BellMatchingStrategy.verificationOp`, `uniformBMCertStrategy` | `Optimality` |
| Lemma 9 (`lem:forced-outcomes`, L723–729) | `bellMatchingPOVM_prob_ghzState`, `bellMatchingPOVM_prob_ghzState_even`, `bellMatchingPOVM_prob_ghzState_odd`, `bellMatchingPOVM_prob_ghzState_pos`, `acceptProb_eq_one_of_bmCertAccept`, `piQ_le_condPassEffect` | `Optimality` |
| Theorem 2 (`thm:optimal-family`, L773–784) | `betaBM_le_secondEigenvalue`, `spectralGap_le_nuBM`, `optimal_bellMatching_family` | `Optimality` |
| Section 7 (Local Pauli comparison & limits, L855–905) | `pauliSampleComplexity`, `nuBM_gt_two_thirds`, `tendsto_bm_div_pauli_sampleComplexity`, `tendsto_nuBM_atTop`, `tendsto_bm_pauli_asymptotic_ratio_atTop` | `Optimality` |
| Joint non-vacuity witnesses (`n = 4, 5`) | `witness_bmCert_even_four`, `witness_bmCert_odd_five` | `Optimality` |
