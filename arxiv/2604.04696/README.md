# GPIR: Enabling Practical Private Information Retrieval with GPUs (`arXiv:2604.04696`)

Lean 4 formalization of the algebraic, data-layout, tiling, multi-GPU sharding, and
stage-aware hybrid scheduling invariants in *GPIR: Enabling Practical Private Information
Retrieval with GPUs* (`arXiv:2604.04696`), built on canonical `Mathlib` and `CslibFrontier`
carriers and proved entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *GPIR: Enabling Practical Private Information Retrieval with GPUs*
- **Author(s)**: Hyesung Ji, Hyunah Yu, Jongmin Kim, Wonseok Choi, G. Edward Suh, Jung Ho Ahn
- **Copyright**: Copyright © 2026 Hyesung Ji, Hyunah Yu, Jongmin Kim, Wonseok Choi, G. Edward Suh, Jung Ho Ahn (`\copyrightyear{2026}`)
- **Source**: https://arxiv.org/abs/2604.04696 (`arXiv:2604.04696`); DOI: https://doi.org/10.1145/3797905.3807844
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

`arXiv:2604.04696` (ACM ICS '26) is a GPU systems architecture paper with no formal
`theorem`/`lemma` environments. This package formalizes every algebraic, algorithmic,
memory-layout, tiling, sharding, and threshold-scheduling property stated in `main.tex` under
standard Lean axioms, while excluding hardware-specific empirical CUDA C++ measurements
(NVIDIA Nsight Compute profiles, roofline measurements, and GPU QPS/latency benchmarks on
RTX 5090, RTX 4090, H100 NVL, and A100 in Sections 3, 4.2–4.3, and 7).

### Upstream Carriers Reused

- `CslibFrontier.Foundations.Algebra.Negacyclic`: `Cslib.Negacyclic`, `Cslib.negacyclicMul`,
  `Cslib.abs_negacyclicMul_le`
- `CslibFrontier.Foundations.Algebra.DFT`: `Cslib.dft`, `Cslib.cyclicConv`,
  `Cslib.dft_cyclicConv`, `Cslib.dft_dft_neg`
- `CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal`: `IsPrincipalRoot`,
  `IsPrincipalRoot.of_pow_two_pow_eq_neg_one`
- `Mathlib.Data.ZMod.QuotientRing`: `ZMod.prodEquivPi`
- `Mathlib.Data.Matrix.Mul`: `Matrix` multiplication

## Module Structure & Source Correspondence

All public declarations live in `namespace Papers.arxiv_2604_04696` and are re-exported by
`Papers/arxiv_2604_04696.lean`.

| Module | Source Location (`main.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| `RnsNtt.lean` | §2.2 (L247–250), §2.4 (L313–326), §2.5 (L353–355), §6 (L726–728) | `rnsPolyEquiv`, `negacyclicNTT_mul`, `negacyclicINTT_negacyclicNTT`, `negacyclicNTT_negacyclicINTT`, `negacyclicNTTEquiv`, `negacyclicNTTEquivTwoPow`, `rnsNTTEquiv`, `rns_storage_overhead_four_limbs`, `rns_storage_concrete_4096`, `rnsNTTEquiv_nonvacuity_witness` |
| `DigitDecomp.lean` | §2.4 (L316), §2.5 (L345–361), §4.1.2 (L506–510) | `centeredMod_cast`, `abs_centeredMod_le`, `centeredMod_odd_bounds`, `balDigits_reconstruct`, `abs_balDigits_le`, `polyDcp_reconstruct`, `abs_polyDcp_coeffs_le`, `rnsNTTDcp_reconstruct`, `gadgetMAC_phase`, `gadgetMAC_noise_bound`, `stageLevelSubsKernel_eq_opLevel`, `onionPIRv2_dcp_params` |
| `RowSel.lean` | §2.2 (L266–274), §2.3 (L298–307), §5 (L613–712) | `rowSelPoly_eq_matrixMul`, `rowSelPoly_oneHot_phase`, `rowSelPoly_oneHot_exact`, `rnsNTT_rowSelPoly_eq_rowSelGEMM`, `transposedRowSel_eq_pMajorRowSel`, `tiledGEMM_eq_mul`, `chunkedPrimeRowSel_eq_rowSelGEMM`, `tiledGlobalMemTraffic_eq`, `tiledGlobalMemTraffic_square_tile`, `gpir_vs_baseline_tile_ratios` |
| `ColTorMultiGPU.lean` | §2.2 (L255–285), §2.5 (L349), §3.2 (L467–469), §4.4 (L595–612), §6 (L713–759), §7.4–7.5 (L832, L860) | `colTor_bitSelect`, `onionPIRv2_endToEnd_correct`, `shardedColTor_eq_colTor`, `multiGPU_shardedPIR_eq_singleGPU`, `allGatherExpandQuery_eq_redundant`, `multiGPU_volume_and_capacity_identities`, `colTor_selectKernel_suffix`, `expandQuery_single_transition_boundary`, `expandQuery_boundary_mono_capL2`, `expandQuery_boundary_antitone_batch`, `hybrid_transition_gpu_witness` |

## Formalization Notes

- **Balanced digit range (`main.tex:348`)**: The paper states that balanced base-`z`
  decomposition produces digits in `[-z / 2, z / 2 + 1]`. Our `abs_balDigits_le` and
  `abs_polyDcp_coeffs_le` prove the tighter symmetric bound `|d| ≤ ⌊z / 2⌋` for all `z ≥ 2`,
  `ℓ ≥ 1`, and `0 < Q ≤ z ^ ℓ`, which lies strictly within `[-z / 2, z / 2 + 1]`.
- **Binary capacity units (`main.tex:469,756`)**: The paper writes `256 × 5 × 128 KB × 32 ≈ 5 GB`
  and `32 × 256 × 128 KB = 1 GB` using binary kibibytes (`1024` bytes) and gibibytes
  (`1024²` KiB); `multiGPU_volume_and_capacity_identities` proves the exact binary identities
  `256 * 5 * 128 * 32 = 5 * 1024 * 1024` and `32 * 256 * 128 = 1024 * 1024` in KiB.
