module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_09943.ThreeSubsetFamilies
public import Papers.arxiv_2609_09943.WeylStabilizer

/-!
# Five Families of Quantum MDS Codes and Trace-Map Comparisons

This module formalizes Section 4.1 (*Parameters of the five families of quantum MDS codes*) and
Section 4.2 (*Comparison with constructions based on trace maps*), together with families R3 and R4
of Appendix A, of Naihong Hu and Hong Ji, *"Quantum MDS codes from complements of unions of
finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard Lean axioms.

* **Five families of pure quantum MDS codes (Section 4.1)**: applying the Weyl–Heisenberg Hermitian
  stabilizer construction (`WeylStabilizer.lean`) to the five families of Hermitian self-orthogonal
  GRS codes (`TwoSubsetFamilies.lean`, `ThreeSubsetFamilies.lean`) yields pure
  `[[n, n + 2 - 2d, d]]_q` quantum MDS codes for every `2 ≤ d ≤ q - S + 1` with unified length
  `(n : ℤ) = q^2 - S q + θ`, attaining `d_* = q - S + 1 > q / 2 + 1` whenever `S ≤ (q - 1) / 2`.
* **Trace-map comparisons (Section 4.2)**: for the Fang–Wen–Fu trace–subspace (R3) and trace–norm
  (R4) quantum MDS constructions and all codes derived from them via the propagation rule, we
  establish the complement cardinality bound `q^2 - n_0 ≤ 2(q - s)(q - 1 - t)` from the trace–norm
  character formula, prove the fixed-length distance upper bounds `d ≤ q + 1 - ⌈√D⌉` and
  `d ≤ q + 1 - ⌈(1 + √(1 + 2D)) / 2⌉` (`D = q^2 - n`), and derive the unified strict-improvement
  criterion `S ≥ 2 ∧ S q - θ > 2 S (S - 1)` together with both distance-gain lower bounds.

## Main declarations

* `Papers.arxiv_2609_09943.IsAdmissibleTable1Params`,
  `Papers.arxiv_2609_09943.isAdmissibleTable1Params_def`,
  `Papers.arxiv_2609_09943.IsAdmissibleTable1Params.bounds`,
  `Papers.arxiv_2609_09943.IsAdmissibleTable1Params.cast_length_eq`,
  `Papers.arxiv_2609_09943.IsAdmissibleTable1Params.existsPureQuantumMDS`,
  `Papers.arxiv_2609_09943.exists_first_quantum_mds_family`,
  `Papers.arxiv_2609_09943.exists_second_quantum_mds_family`,
  `Papers.arxiv_2609_09943.exists_third_quantum_mds_family`,
  `Papers.arxiv_2609_09943.exists_fourth_quantum_mds_family`,
  `Papers.arxiv_2609_09943.exists_fifth_quantum_mds_family`: Table 1 admissibility and the five
  families of pure `q`-ary quantum MDS codes.
* `Papers.arxiv_2609_09943.IsFWFTraceSubspaceParams`,
  `Papers.arxiv_2609_09943.IsFWFTraceNormParams`,
  `Papers.arxiv_2609_09943.fwf_trace_norm_compl_card_le`,
  `Papers.arxiv_2609_09943.fwf_trace_subspace_dist_bound`,
  `Papers.arxiv_2609_09943.fwf_trace_norm_dist_bound`,
  `Papers.arxiv_2609_09943.general_trace_subspace_improvement`,
  `Papers.arxiv_2609_09943.general_trace_norm_improvement`,
  `Papers.arxiv_2609_09943.IsAdmissibleTable1Params.trace_comparison_improvement`: distance upper
  bounds and strict improvement over R3 and R4.

## Source correspondence

* `hu-ji-2026.tex`:
  Section 4.1 (lines 754–797), Corollary 4.2 and Table 1 ↔ `IsAdmissibleTable1Params`,
  `IsAdmissibleTable1Params.existsPureQuantumMDS`, `exists_first_quantum_mds_family`,
  `exists_second_quantum_mds_family`, `exists_third_quantum_mds_family`,
  `exists_fourth_quantum_mds_family`, `exists_fifth_quantum_mds_family`,
  `half_add_one_lt_max_dist_of_le_half`;
  Section 4.2 (lines 798–855) and Appendix A R3–R4 (lines 1231–1232, 1313),
  Proposition 4.3 ↔ `IsFWFTraceSubspaceParams`, `IsFWFTraceNormParams`,
  `fwf_trace_norm_compl_card_le`, `fwf_trace_subspace_sq_bound`, `fwf_trace_subspace_dist_bound`,
  `fwf_trace_norm_quad_bound`, `fwf_trace_norm_dist_bound`;
  Corollary 4.4 ↔
  `general_trace_subspace_improvement`, `general_trace_norm_improvement`,
  `IsAdmissibleTable1Params.trace_comparison_improvement`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09943

/-! ### 1. Parameters of the five families of quantum MDS codes (Section 4.1) -/

/-- Unified admissibility predicate for the five finite-field complement parameterizations
`(S, θ)` and code length `n = q^2 - S q + θ` (with pure quantum MDS distances
`2 ≤ d ≤ q - S + 1`):
* **First construction**: `N₀ ⊆ fqSquareUnits K q`, `N₁ ⊆ fqNonsquareUnits K q`,
  `D₀ ⊆ unitNormEven K q`, `D₁ ⊆ unitNormOdd K q`, `b = |D₀| + |D₁| ≥ 1`, `a + b ≤ q - 1`,
  `S = a + b`, `θ = -1 - a + b + 2κ`, `n = firstLengthN1`;
* **Second construction**: `C₁ ⊆ fqUnitSet K q` (`u = |C₁| ≥ 0`), `D ⊆ unitNormSet K q \ {-1}`
  (`b = |D| ≥ 1`), `u + b ≤ q - 2`, `S = u + b + 1`, `θ = (u + 1)b`, `n = secondLengthN2`;
* **Third construction**: `C ⊆ fqSet K q` (`R = |C| ≥ 1`), `N ⊆ fqUnitSet K q` (`a = |N| ≥ 1`),
  `R + a ≤ q - 1`, `S = R + a`, `θ = σ - a`, `n = thirdLengthN3`;
* **Fourth construction**: `IsAntiFrobenius q ω`, `C₁, E ⊆ fqUnitSet K q`
  (`u = |C₁| ≥ 1`, `v = |E| ≥ 1`), `D ⊆ unitNormSet K q \ {1, -1}` (`b = |D| ≥ 1`),
  `u + v + b ≤ q - 2`, `S = u + v + b + 1`, `θ = (u + 1)v + b(u + v + 1) - τ_D`,
  `n = fourthLengthN4`;
* **Fifth construction**: `IsAntiFrobenius q ω`, `C, E ⊆ fqSet K q`
  (`R = |C| ≥ 1`, `V = |E| ≥ 1`), `N ⊆ fqUnitSet K q` (`a = |N| ≥ 1`), `R + V + a ≤ q - 1`,
  `S = R + V + a`, `θ = RV + σ_+ + σ_- - τ_N - a`, `n = fifthLengthN5`. -/
def IsAdmissibleTable1Params (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (q S : ℕ) (θ : ℤ) (n : ℕ) : Prop :=
  (∃ N₀ N₁ D₀ D₁ : Finset K,
    N₀ ⊆ fqSquareUnits K q ∧ N₁ ⊆ fqNonsquareUnits K q ∧
    D₀ ⊆ unitNormEven K q ∧ D₁ ⊆ unitNormOdd K q ∧
    1 ≤ D₀.card + D₁.card ∧ (N₀.card + N₁.card) + (D₀.card + D₁.card) ≤ q - 1 ∧
    S = (N₀.card + N₁.card) + (D₀.card + D₁.card) ∧
    θ = -1 - ((N₀.card + N₁.card : ℕ) : ℤ) + ((D₀.card + D₁.card : ℕ) : ℤ) +
      2 * ((N₀.card * D₀.card + N₁.card * D₁.card : ℕ) : ℤ) ∧
    n = firstLengthN1 q N₀.card N₁.card D₀.card D₁.card) ∨
  (∃ C₁ D : Finset K,
    C₁ ⊆ fqUnitSet K q ∧ D ⊆ unitNormSet K q \ {-1} ∧
    1 ≤ D.card ∧ C₁.card + D.card ≤ q - 2 ∧
    S = C₁.card + D.card + 1 ∧
    θ = ((C₁.card + 1 : ℕ) : ℤ) * (D.card : ℤ) ∧
    n = secondLengthN2 q C₁.card D.card) ∨
  (∃ C N : Finset K,
    C ⊆ fqSet K q ∧ N ⊆ fqUnitSet K q ∧
    1 ≤ C.card ∧ 1 ≤ N.card ∧ C.card + N.card ≤ q - 1 ∧
    S = C.card + N.card ∧
    θ = (thirdIntersectionSigma K q C N : ℤ) - (N.card : ℤ) ∧
    n = thirdLengthN3 K q C N) ∨
  (∃ (ω : K) (C₁ E D : Finset K),
    IsAntiFrobenius q ω ∧ C₁ ⊆ fqUnitSet K q ∧ E ⊆ fqUnitSet K q ∧
    D ⊆ unitNormSet K q \ {1, -1} ∧
    1 ≤ C₁.card ∧ 1 ≤ E.card ∧ 1 ≤ D.card ∧ C₁.card + E.card + D.card ≤ q - 2 ∧
    S = C₁.card + E.card + D.card + 1 ∧
    θ = ((C₁.card + 1 : ℕ) : ℤ) * (E.card : ℤ) +
      (D.card : ℤ) * ((C₁.card + E.card + 1 : ℕ) : ℤ) -
      (fourthTripleIntersectionTauD q ω C₁ E D : ℤ) ∧
    n = fourthLengthN4 q ω C₁ E D) ∨
  (∃ (ω : K) (C E N : Finset K),
    IsAntiFrobenius q ω ∧ C ⊆ fqSet K q ∧ E ⊆ fqSet K q ∧ N ⊆ fqUnitSet K q ∧
    1 ≤ C.card ∧ 1 ≤ E.card ∧ 1 ≤ N.card ∧ C.card + E.card + N.card ≤ q - 1 ∧
    S = C.card + E.card + N.card ∧
    θ = (C.card : ℤ) * (E.card : ℤ) + (fifthIntersectionSigmaPlus K q C N : ℤ) +
      (fifthIntersectionSigmaMinus K q ω E N : ℤ) -
      (fifthTripleIntersectionTauN ω C E N : ℤ) - (N.card : ℤ) ∧
    n = fifthLengthN5 K q ω C E N)

/-- Defining disjunction for `IsAdmissibleTable1Params`. -/
theorem isAdmissibleTable1Params_def (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (q S : ℕ) (θ : ℤ) (n : ℕ) :
    IsAdmissibleTable1Params K q S θ n ↔
      (∃ N₀ N₁ D₀ D₁ : Finset K,
        N₀ ⊆ fqSquareUnits K q ∧ N₁ ⊆ fqNonsquareUnits K q ∧
        D₀ ⊆ unitNormEven K q ∧ D₁ ⊆ unitNormOdd K q ∧
        1 ≤ D₀.card + D₁.card ∧ (N₀.card + N₁.card) + (D₀.card + D₁.card) ≤ q - 1 ∧
        S = (N₀.card + N₁.card) + (D₀.card + D₁.card) ∧
        θ = -1 - ((N₀.card + N₁.card : ℕ) : ℤ) + ((D₀.card + D₁.card : ℕ) : ℤ) +
          2 * ((N₀.card * D₀.card + N₁.card * D₁.card : ℕ) : ℤ) ∧
        n = firstLengthN1 q N₀.card N₁.card D₀.card D₁.card) ∨
      (∃ C₁ D : Finset K,
        C₁ ⊆ fqUnitSet K q ∧ D ⊆ unitNormSet K q \ {-1} ∧
        1 ≤ D.card ∧ C₁.card + D.card ≤ q - 2 ∧
        S = C₁.card + D.card + 1 ∧
        θ = ((C₁.card + 1 : ℕ) : ℤ) * (D.card : ℤ) ∧
        n = secondLengthN2 q C₁.card D.card) ∨
      (∃ C N : Finset K,
        C ⊆ fqSet K q ∧ N ⊆ fqUnitSet K q ∧
        1 ≤ C.card ∧ 1 ≤ N.card ∧ C.card + N.card ≤ q - 1 ∧
        S = C.card + N.card ∧
        θ = (thirdIntersectionSigma K q C N : ℤ) - (N.card : ℤ) ∧
        n = thirdLengthN3 K q C N) ∨
      (∃ (ω : K) (C₁ E D : Finset K),
        IsAntiFrobenius q ω ∧ C₁ ⊆ fqUnitSet K q ∧ E ⊆ fqUnitSet K q ∧
        D ⊆ unitNormSet K q \ {1, -1} ∧
        1 ≤ C₁.card ∧ 1 ≤ E.card ∧ 1 ≤ D.card ∧ C₁.card + E.card + D.card ≤ q - 2 ∧
        S = C₁.card + E.card + D.card + 1 ∧
        θ = ((C₁.card + 1 : ℕ) : ℤ) * (E.card : ℤ) +
          (D.card : ℤ) * ((C₁.card + E.card + 1 : ℕ) : ℤ) -
          (fourthTripleIntersectionTauD q ω C₁ E D : ℤ) ∧
        n = fourthLengthN4 q ω C₁ E D) ∨
      (∃ (ω : K) (C E N : Finset K),
        IsAntiFrobenius q ω ∧ C ⊆ fqSet K q ∧ E ⊆ fqSet K q ∧ N ⊆ fqUnitSet K q ∧
        1 ≤ C.card ∧ 1 ≤ E.card ∧ 1 ≤ N.card ∧ C.card + E.card + N.card ≤ q - 1 ∧
        S = C.card + E.card + N.card ∧
        θ = (C.card : ℤ) * (E.card : ℤ) + (fifthIntersectionSigmaPlus K q C N : ℤ) +
          (fifthIntersectionSigmaMinus K q ω E N : ℤ) -
          (fifthTripleIntersectionTauN ω C E N : ℤ) - (N.card : ℤ) ∧
        n = fifthLengthN5 K q ω C E N) := Iff.rfl

section QuantumFamilies

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Every admissible parameter choice `(S, θ, n)` satisfies `1 ≤ S ≤ q - 1` and `1 ≤ n`. -/
theorem IsAdmissibleTable1Params.bounds (hK : Fintype.card K = q ^ 2) {S : ℕ} {θ : ℤ} {n : ℕ}
    (hadm : IsAdmissibleTable1Params K q S θ n) :
    1 ≤ S ∧ S ≤ q - 1 ∧ 1 ≤ n := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  rcases hadm with ⟨N₀, N₁, D₀, D₁, -, -, -, -, hb, hab, rfl, -, rfl⟩ |
    ⟨C₁, D, -, -, hb, hub, rfl, -, rfl⟩ |
    ⟨C, N, -, -, hR, ha, hRa, rfl, -, rfl⟩ |
    ⟨ω, C₁, E, D, -, -, -, -, hu, hv, hb, huvb, rfl, -, rfl⟩ |
    ⟨ω, C, E, N, -, -, -, -, hR, hV, ha, hRVa, rfl, -, rfl⟩
  · refine ⟨by omega, hab, ?_⟩
    rw [firstLengthN1_def]
    have hmul : ((N₀.card + N₁.card) + (D₀.card + D₁.card)) * (q + 1) ≤ (q - 1) * (q + 1) :=
      Nat.mul_le_mul_right (q + 1) hab
    have hsq : (q - 1) * (q + 1) = q ^ 2 - 1 := by rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
    have h1 : (N₀.card + N₁.card) * (q + 1) + (D₀.card + D₁.card) * (q - 1) +
        2 * (D₀.card + D₁.card) = ((N₀.card + N₁.card) + (D₀.card + D₁.card)) * (q + 1) := by
      zify [hq1.le]; ring
    omega
  · refine ⟨by omega, by omega, ?_⟩
    rw [secondLengthN2_def]; exact Nat.mul_pos (by omega) (by omega)
  · refine ⟨by omega, hRa, ?_⟩
    rw [thirdLengthN3_def]
    have h1 : C.card * q + N.card * (q + 1) = (C.card + N.card) * q + N.card := by ring
    have h2 : (C.card + N.card) * q ≤ (q - 1) * q := Nat.mul_le_mul_right q hRa
    have h3 : (q - 1) * q + q = q ^ 2 := by zify [hq1.le]; ring
    omega
  · refine ⟨by omega, by omega, ?_⟩
    have := q_add_card_le_fourthLengthN4 (ω := ω) hq1 huvb; omega
  · refine ⟨by omega, hRVa, ?_⟩
    have := q_sub_card_le_fifthLengthN5 (ω := ω) hq1.le hRVa; omega

/-- Every admissible parameter choice `(S, θ, n)` has length `(n : ℤ) = q^2 - S q + θ`. -/
theorem IsAdmissibleTable1Params.cast_length_eq (hK : Fintype.card K = q ^ 2)
    {S : ℕ} {θ : ℤ} {n : ℕ} (hadm : IsAdmissibleTable1Params K q S θ n) :
    (n : ℤ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  rcases hadm with ⟨N₀, N₁, D₀, D₁, -, -, -, -, -, hab, rfl, rfl, rfl⟩ |
    ⟨C₁, D, -, -, -, hub, rfl, rfl, rfl⟩ |
    ⟨C, N, -, -, -, -, hRa, rfl, rfl, rfl⟩ |
    ⟨ω, C₁, E, D, -, -, -, -, -, -, -, huvb, rfl, rfl, rfl⟩ |
    ⟨ω, C, E, N, -, -, -, -, -, -, -, hRVa, rfl, rfl, rfl⟩
  · rw [cast_firstLengthN1 hq1.le hab]; push_cast; ring
  · rw [cast_secondLengthN2 hub]; push_cast; ring
  · rw [thirdLengthN3_def]
    have h1 : C.card * q + N.card * (q + 1) = (C.card + N.card) * q + N.card := by ring
    have h2 : (C.card + N.card) * q ≤ (q - 1) * q := Nat.mul_le_mul_right q hRa
    have h3 : (q - 1) * q + q = q ^ 2 := by zify [hq1.le]; ring
    have hle : C.card * q + N.card * (q + 1) ≤ q ^ 2 + thirdIntersectionSigma K q C N := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  · rw [cast_fourthLengthN4 hq1 huvb]; push_cast; ring
  · rw [cast_fifthLengthN5 hq1.le hRVa]; push_cast; ring

private lemma existsPureQuantumMDS_of_grs (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {A : Finset K} {n d : ℕ} (hd2 : 2 ≤ d)
    {C : TauCeti.LinearCode K A}
    (hso : Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK) C)
    (hmds : TauCeti.IsMDS C)
    (hcard : A.card = n) (hdim : Module.finrank K C = d - 1) :
    ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d := by
  have h1 := existsPureQuantumMDS_of_hermitianSelfOrthogonal_isMDS hq hK hso hmds
    (by simpa [Fintype.card_coe] using hcard) hdim
  rwa [show n - 2 * (d - 1) = n + 2 - 2 * d by omega, show d - 1 + 1 = d by omega] at h1

/-- **First family of pure quantum MDS codes**: under the hypotheses of the first construction,
put `S = a + b` (`a = |N₀| + |N₁|`, `b = |D₀| + |D₁|`) and
`n = firstLengthN1 q |N₀| |N₁| |D₀| |D₁|`. For every `2 ≤ d ≤ q - S + 1`,
`ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d` holds. -/
theorem exists_first_quantum_mds_family (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {N₀ N₁ D₀ D₁ : Finset K}
    (hN₀ : N₀ ⊆ fqSquareUnits K q) (hN₁ : N₁ ⊆ fqNonsquareUnits K q)
    (hD₀ : D₀ ⊆ unitNormEven K q) (hD₁ : D₁ ⊆ unitNormOdd K q)
    (hb : 1 ≤ D₀.card + D₁.card) (hab : (N₀.card + N₁.card) + (D₀.card + D₁.card) ≤ q - 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hd : d ≤ q - ((N₀.card + N₁.card) + (D₀.card + D₁.card)) + 1) :
    ExistsPureQuantumMDS K hK
      (firstLengthN1 q N₀.card N₁.card D₀.card D₁.card)
      (firstLengthN1 q N₀.card N₁.card D₀.card D₁.card + 2 - 2 * d) d := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  obtain ⟨_, hso, hmds, hcard, hdim, -⟩ :=
    exists_first_family_hermitianSelfOrthogonal_grsCode (k := d - 1) hq hK hN₀ hN₁ hD₀ hD₁ hb hab
      (by omega) (by omega)
  exact existsPureQuantumMDS_of_grs hq hK hd2 hso hmds hcard hdim

/-- **Second family of pure quantum MDS codes**: under the hypotheses of the second construction,
put `S = |C₁| + |D| + 1` and `n = secondLengthN2 q |C₁| |D| = (q - |C₁| - 1)(q - |D|)`. For every
`2 ≤ d ≤ q - S + 1`, `ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d` holds. -/
theorem exists_second_quantum_mds_family (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C₁ D : Finset K} (hC₁ : C₁ ⊆ fqUnitSet K q) (hD : D ⊆ unitNormSet K q \ {-1})
    (hb : 1 ≤ D.card) (hub : C₁.card + D.card ≤ q - 2)
    {d : ℕ} (hd2 : 2 ≤ d) (hd : d ≤ q - (C₁.card + D.card + 1) + 1) :
    ExistsPureQuantumMDS K hK
      (secondLengthN2 q C₁.card D.card)
      (secondLengthN2 q C₁.card D.card + 2 - 2 * d) d := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  obtain ⟨_, hso, hmds, hcard, hdim, -⟩ :=
    exists_second_family_hermitianSelfOrthogonal_grsCode (k := d - 1) hq hK hC₁ hD hb hub
      (by omega) (by omega)
  exact existsPureQuantumMDS_of_grs hq hK hd2 hso hmds hcard hdim

/-- **Third family of pure quantum MDS codes**: under the hypotheses of the third construction,
put `S = |C| + |N|` and `n = thirdLengthN3 K q C N`. For every `2 ≤ d ≤ q - S + 1`,
`ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d` holds. -/
theorem exists_third_quantum_mds_family (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C N : Finset K} (hC : C ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q)
    (hR : 1 ≤ C.card) (hRa : C.card + N.card ≤ q - 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hd : d ≤ q - (C.card + N.card) + 1) :
    ExistsPureQuantumMDS K hK
      (thirdLengthN3 K q C N) (thirdLengthN3 K q C N + 2 - 2 * d) d := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  obtain ⟨_, hso, hmds, hcard, hdim, -⟩ :=
    exists_third_family_hermitianSelfOrthogonal_grsCode (k := d - 1) hq hK hC hN hR hRa
      (by omega) (by omega)
  exact existsPureQuantumMDS_of_grs hq hK hd2 hso hmds hcard hdim

/-- **Fourth family of pure quantum MDS codes**: under the hypotheses of the fourth construction,
put `S = |C₁| + |E| + |D| + 1` and `n = fourthLengthN4 q ω C₁ E D`. For every `2 ≤ d ≤ q - S + 1`,
`ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d` holds. -/
theorem exists_fourth_quantum_mds_family (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω)
    {C₁ E D : Finset K} (hC₁ : C₁ ⊆ fqUnitSet K q) (hE : E ⊆ fqUnitSet K q)
    (hD : D ⊆ unitNormSet K q \ {1, -1}) (hb : 1 ≤ D.card)
    (huvb : C₁.card + E.card + D.card ≤ q - 2)
    {d : ℕ} (hd2 : 2 ≤ d) (hd : d ≤ q - (C₁.card + E.card + D.card + 1) + 1) :
    ExistsPureQuantumMDS K hK
      (fourthLengthN4 q ω C₁ E D) (fourthLengthN4 q ω C₁ E D + 2 - 2 * d) d := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  obtain ⟨_, hso, hmds, hcard, hdim, -⟩ :=
    exists_fourth_family_hermitianSelfOrthogonal_grsCode (k := d - 1) hq hK hω hC₁ hE hD hb huvb
      (by omega) (by omega)
  exact existsPureQuantumMDS_of_grs hq hK hd2 hso hmds hcard hdim

/-- **Fifth family of pure quantum MDS codes**: under the hypotheses of the fifth construction,
put `S = |C| + |E| + |N|` and `n = fifthLengthN5 K q ω C E N`. For every `2 ≤ d ≤ q - S + 1`,
`ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d` holds. -/
theorem exists_fifth_quantum_mds_family (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω)
    {C E N : Finset K} (hC : C ⊆ fqSet K q) (hE : E ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q)
    (hR : 1 ≤ C.card) (hRVa : C.card + E.card + N.card ≤ q - 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hd : d ≤ q - (C.card + E.card + N.card) + 1) :
    ExistsPureQuantumMDS K hK
      (fifthLengthN5 K q ω C E N) (fifthLengthN5 K q ω C E N + 2 - 2 * d) d := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  obtain ⟨_, hso, hmds, hcard, hdim, -⟩ :=
    exists_fifth_family_hermitianSelfOrthogonal_grsCode (k := d - 1) hq hK hω hC hE hN hR hRVa
      (by omega) (by omega)
  exact existsPureQuantumMDS_of_grs hq hK hd2 hso hmds hcard hdim

/-- **Unified five-family quantum MDS construction**: for any admissible parameter choice
`IsAdmissibleTable1Params K q S θ n` over `K` (`|K| = q ^ 2`, `q` odd), we have
`(n : ℤ) = q^2 - S q + θ` and, for every integer `2 ≤ d ≤ q - S + 1`, there exists a pure
`[[n, n + 2 - 2d, d]]_q` quantum MDS code (`ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d`). -/
theorem IsAdmissibleTable1Params.existsPureQuantumMDS (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {S : ℕ} {θ : ℤ} {n : ℕ} (hadm : IsAdmissibleTable1Params K q S θ n) :
    (n : ℤ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ ∧
      ∀ d : ℕ, 2 ≤ d → d ≤ q - S + 1 → ExistsPureQuantumMDS K hK n (n + 2 - 2 * d) d := by
  refine ⟨hadm.cast_length_eq hK, fun d hd2 hd_ub ↦ ?_⟩
  rcases hadm with ⟨N₀, N₁, D₀, D₁, hN₀, hN₁, hD₀, hD₁, hb, hab, rfl, -, rfl⟩ |
    ⟨C₁, D, hC₁, hD, hb, hub, rfl, -, rfl⟩ |
    ⟨C, N, hC, hN, hR, -, hRa, rfl, -, rfl⟩ |
    ⟨ω, C₁, E, D, hω, hC₁, hE, hD, -, -, hb, huvb, rfl, -, rfl⟩ |
    ⟨ω, C, E, N, hω, hC, hE, hN, hR, -, -, hRVa, rfl, -, rfl⟩
  · exact exists_first_quantum_mds_family hq hK hN₀ hN₁ hD₀ hD₁ hb hab hd2 hd_ub
  · exact exists_second_quantum_mds_family hq hK hC₁ hD hb hub hd2 hd_ub
  · exact exists_third_quantum_mds_family hq hK hC hN hR hRa hd2 hd_ub
  · exact exists_fourth_quantum_mds_family hq hK hω hC₁ hE hD hb huvb hd2 hd_ub
  · exact exists_fifth_quantum_mds_family hq hK hω hC hE hN hR hRVa hd2 hd_ub

omit [Field K] [Fintype K] [DecidableEq K] in
/-- When `q` is odd and `S ≤ (q - 1) / 2`, the upper distance endpoint `d_* = q - S + 1` satisfies
`(q : ℝ) / 2 + 1 < q - S + 1`. -/
theorem half_add_one_lt_max_dist_of_le_half (hq : Odd q) {S : ℕ} (hS : S ≤ (q - 1) / 2) :
    (q : ℝ) / 2 + 1 < ((q - S + 1 : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ := hq
  have hSk : S ≤ k := by omega
  have hcast : ((2 * k + 1 - S + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 - (S : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast, Nat.cast_add, Nat.cast_mul]
  have hSk' : (S : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
  linarith

end QuantumFamilies

/-! ### 2. Comparison with constructions based on trace maps (Section 4.2) -/

/-- Parameter predicate for quantum MDS codes of length `n` and minimum distance `d` obtainable
(directly or via the propagation rule) from the Fang–Wen–Fu trace–subspace construction
(original length `(s + t) * q - s * t` and original distance `2 ≤ d₀ ≤ min s t + 1`). -/
def IsFWFTraceSubspaceParams (q n d : ℕ) : Prop :=
  ∃ s t d₀ ℓ : ℕ, 1 ≤ s ∧ s ≤ q ∧ 1 ≤ t ∧ t ≤ q ∧ 2 ≤ d₀ ∧ d₀ ≤ min s t + 1 ∧
    ℓ ≤ d₀ - 2 ∧ (s + t) * q - s * t = n + ℓ ∧ d₀ = d + ℓ

/-- Defining equation for `IsFWFTraceSubspaceParams`. -/
theorem isFWFTraceSubspaceParams_def (q n d : ℕ) :
    IsFWFTraceSubspaceParams q n d ↔
      ∃ s t d₀ ℓ : ℕ, 1 ≤ s ∧ s ≤ q ∧ 1 ≤ t ∧ t ≤ q ∧ 2 ≤ d₀ ∧ d₀ ≤ min s t + 1 ∧
        ℓ ≤ d₀ - 2 ∧ (s + t) * q - s * t = n + ℓ ∧ d₀ = d + ℓ :=
  Iff.rfl

/-- Parameter predicate for quantum MDS codes of length `n` and minimum distance `d` obtainable
(directly or via the propagation rule) from the Fang–Wen–Fu trace–norm construction over `K`
(`|K| = q ^ 2`): given `C ⊆ fqSet K q` (`1 ≤ |C| ≤ q - 1`) and `N ⊆ fqUnitSet K q`
(`1 ≤ |N| ≤ q - 1`), the two locator sets `A₁ = ⋃_{c ∈ C} L_c` and
`A₂ = {0} ∪ ⋃_{ν ∈ N} 𝒰_ν` have union size `n₀ = 1 + |C| q + |N| (q + 1) - |A₁ ∩ A₂|` and original
minimum distance `2 ≤ d₀ ≤ min |C| |N| + 1`. -/
def IsFWFTraceNormParams (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q n d : ℕ) : Prop :=
  ∃ (C N : Finset K) (d₀ ℓ : ℕ),
    C ⊆ fqSet K q ∧ N ⊆ fqUnitSet K q ∧
    1 ≤ C.card ∧ C.card ≤ q - 1 ∧ 1 ≤ N.card ∧ N.card ≤ q - 1 ∧
    2 ≤ d₀ ∧ d₀ ≤ min C.card N.card + 1 ∧ ℓ ≤ d₀ - 2 ∧
    1 + C.card * q + N.card * (q + 1) -
      ((C.biUnion (traceFiberL K q)) ∩ (insert 0 (N.biUnion (normFiberU K q)))).card = n + ℓ ∧
    d₀ = d + ℓ

/-- Defining equation for `IsFWFTraceNormParams`. -/
theorem isFWFTraceNormParams_def (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (q n d : ℕ) :
    IsFWFTraceNormParams K q n d ↔
      ∃ (C N : Finset K) (d₀ ℓ : ℕ),
        C ⊆ fqSet K q ∧ N ⊆ fqUnitSet K q ∧
        1 ≤ C.card ∧ C.card ≤ q - 1 ∧ 1 ≤ N.card ∧ N.card ≤ q - 1 ∧
        2 ≤ d₀ ∧ d₀ ≤ min C.card N.card + 1 ∧ ℓ ≤ d₀ - 2 ∧
        1 + C.card * q + N.card * (q + 1) -
          ((C.biUnion (traceFiberL K q)) ∩ (insert 0 (N.biUnion (normFiberU K q)))).card =
            n + ℓ ∧
        d₀ = d + ℓ :=
  Iff.rfl

section TraceComparisons

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Complement cardinality bound for the Fang–Wen–Fu trace–norm locator set: for `C ⊆ fqSet K q`
and `N ⊆ fqUnitSet K q`, the complement of `(⋃_{c ∈ C} L_c) ∪ ({0} ∪ ⋃_{ν ∈ N} 𝒰_ν)` in `K` has
cardinality `q^2 - (1 + |C| q + |N| (q + 1) - |A₁ ∩ A₂|) ≤ 2 (q - |C|) (q - 1 - |N|)`. -/
theorem fwf_trace_norm_compl_card_le (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C N : Finset K} (hC : C ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q) :
    q ^ 2 - (1 + C.card * q + N.card * (q + 1) -
      ((C.biUnion (traceFiberL K q)) ∩ (insert 0 (N.biUnion (normFiberU K q)))).card) ≤
      2 * (q - C.card) * (q - 1 - N.card) := by
  let A₁ := C.biUnion (traceFiberL K q)
  let A₂ := insert (0 : K) (N.biUnion (normFiberU K q))
  have h0N : (0 : K) ∉ N.biUnion (normFiberU K q) := by
    rw [Finset.mem_biUnion]; rintro ⟨ν, -, h0⟩; exact zero_notMem_normFiberU ν h0
  have hcard_A₁ : A₁.card = C.card * q := card_biUnion_traceFiberL hq hK hC
  have hcard_A₂ : A₂.card = 1 + N.card * (q + 1) := by
    rw [Finset.card_insert_of_notMem h0N, card_biUnion_normFiberU hK hN, add_comm]
  have hunion : (A₁ ∪ A₂).card = 1 + C.card * q + N.card * (q + 1) - (A₁ ∩ A₂).card := by
    have := Finset.card_union_add_card_inter A₁ A₂; omega
  have hsdiff : (Finset.univ \ (A₁ ∪ A₂)).card = q ^ 2 - (A₁ ∪ A₂).card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A₁ ∪ A₂))
    rw [Finset.card_univ, hK] at this; omega
  rw [← hunion, ← hsdiff]
  let C' := fqSet K q \ C
  let N' := fqUnitSet K q \ N
  have hsub : Finset.univ \ (A₁ ∪ A₂) ⊆
      C'.biUnion fun c ↦ N'.biUnion fun ν ↦ traceFiberL K q c ∩ normFiberU K q ν := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    obtain ⟨-, hx₁, hx₂⟩ := hx
    have hx0 : x ≠ 0 := fun h0 ↦ hx₂ (h0 ▸ Finset.mem_insert_self _ _)
    have hc_mem : traceQ q x ∈ C' := Finset.mem_sdiff.mpr
      ⟨traceQ_mem_fqSet hK x,
        fun hc ↦ hx₁ (Finset.mem_biUnion.mpr ⟨_, hc, mem_traceFiberL.mpr rfl⟩)⟩
    have hν_unit : x ^ (q + 1) ∈ fqUnitSet K q :=
      mem_fqUnitSet.mpr
        ⟨pow_ne_zero (q + 1) hx0, mem_fqSet.mp (normQ_def q x ▸ normQ_mem_fqSet hK x)⟩
    have hν_mem : x ^ (q + 1) ∈ N' := Finset.mem_sdiff.mpr ⟨hν_unit, fun hν ↦ hx₂
      (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_, hν, mem_normFiberU.mpr ⟨hx0, rfl⟩⟩))⟩
    exact Finset.mem_biUnion.mpr ⟨traceQ q x, hc_mem, Finset.mem_biUnion.mpr
      ⟨x ^ (q + 1), hν_mem, Finset.mem_inter.mpr
        ⟨mem_traceFiberL.mpr rfl, mem_normFiberU.mpr ⟨hx0, rfl⟩⟩⟩⟩
  have hfib_le : ∀ c ∈ C', ∀ ν ∈ N', (traceFiberL K q c ∩ normFiberU K q ν).card ≤ 2 := by
    intro c hc ν hν
    have hchar := card_traceFiberL_inter_normFiberU hq hK (Finset.sdiff_subset hc)
      (Finset.sdiff_subset hν)
    have hqc : -1 ≤ quadCharQ K q (c ^ 2 - 4 * ν) := by rw [quadCharQ_def]; split_ifs <;> omega
    omega
  have hcard_C' : C'.card = q - C.card := by
    rw [Finset.card_sdiff_of_subset hC, card_fqSet hK]
  have hcard_N' : N'.card = q - 1 - N.card := by
    rw [Finset.card_sdiff_of_subset hN, card_fqUnitSet hK]
  calc (Finset.univ \ (A₁ ∪ A₂)).card
      ≤ (C'.biUnion fun c ↦ N'.biUnion fun ν ↦ traceFiberL K q c ∩ normFiberU K q ν).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C', (N'.biUnion fun ν ↦ traceFiberL K q c ∩ normFiberU K q ν).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C', (N'.card * 2) := Finset.sum_le_sum fun c hc ↦
        Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun ν hν ↦ hfib_le c hc ν hν).trans (by simp))
    _ = 2 * (q - C.card) * (q - 1 - N.card) := by
        rw [Finset.sum_const, smul_eq_mul, hcard_C', hcard_N']; ring

/-- Every code satisfying `IsFWFTraceSubspaceParams q n d` has positive length `1 ≤ n`. -/
theorem IsFWFTraceSubspaceParams.one_le_length {n d : ℕ} (h : IsFWFTraceSubspaceParams q n d) :
    1 ≤ n := by
  obtain ⟨s, t, d₀, ℓ, hs1, hsq, ht1, htq, _, hd₀_min, hℓ, hn₀, _⟩ := h
  have hd₀_s : d₀ ≤ s + 1 := hd₀_min.trans (Nat.add_le_add_right (min_le_left s t) 1)
  have hst_le : s * t ≤ (s + t) * q :=
    (Nat.mul_le_mul_left s htq).trans (Nat.mul_le_mul_right q (Nat.le_add_right s t))
  have hge : s ≤ (s + t) * q - s * t := by zify [hst_le, hsq, htq]; nlinarith
  omega

/-- Every code satisfying `IsFWFTraceNormParams K q n d` over `K` (`|K| = q ^ 2`, `q` odd) has
positive length `1 ≤ n`. -/
theorem IsFWFTraceNormParams.one_le_length (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {n d : ℕ} (h : IsFWFTraceNormParams K q n d) :
    1 ≤ n := by
  obtain ⟨C, N, d₀, ℓ, hC, hN, hC1, _, _, _, _, hd₀_min, hℓ, hn₀, _⟩ := h
  let A₁ := C.biUnion (traceFiberL K q)
  let A₂ := insert (0 : K) (N.biUnion (normFiberU K q))
  have h0N : (0 : K) ∉ N.biUnion (normFiberU K q) := by
    rw [Finset.mem_biUnion]; rintro ⟨ν, -, h0⟩; exact zero_notMem_normFiberU ν h0
  have hcard_A₁ : A₁.card = C.card * q := card_biUnion_traceFiberL hq hK hC
  have hcard_A₂ : A₂.card = 1 + N.card * (q + 1) := by
    rw [Finset.card_insert_of_notMem h0N, card_biUnion_normFiberU hK hN, add_comm]
  have hunion : (A₁ ∪ A₂).card = 1 + C.card * q + N.card * (q + 1) - (A₁ ∩ A₂).card := by
    have := Finset.card_union_add_card_inter A₁ A₂; omega
  have hsub : A₁.card ≤ (A₁ ∪ A₂).card := Finset.card_le_card Finset.subset_union_left
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hCq : C.card ≤ C.card * q := Nat.le_mul_of_pos_right C.card (by omega)
  have hd₀_C : d₀ ≤ C.card + 1 := hd₀_min.trans (Nat.add_le_add_right (min_le_left _ _) 1)
  dsimp only [A₁, A₂] at hcard_A₁ hsub hunion
  omega

private lemma fwf_trace_subspace_sq_bound_aux {n d : ℕ} (h : IsFWFTraceSubspaceParams q n d) :
    q ^ 2 - n ≤ (q + 1 - d) ^ 2 ∧ d ≤ q + 1 := by
  obtain ⟨s, t, d₀, ℓ, -, hsq, -, htq, hd₀2, hd₀_min, hℓ, hn₀, hd₀⟩ := h
  have hd₀_s : d₀ ≤ s + 1 := hd₀_min.trans (Nat.add_le_add_right (min_le_left s t) 1)
  have hd₀_t : d₀ ≤ t + 1 := hd₀_min.trans (Nat.add_le_add_right (min_le_right s t) 1)
  let m : ℕ := q + 1 - d₀
  have hprod : (q - s) * (q - t) ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hst_le : s * t ≤ (s + t) * q :=
    (Nat.mul_le_mul_left s htq).trans (Nat.mul_le_mul_right q (Nat.le_add_right s t))
  have hcompl_add : (n + ℓ) + (q - s) * (q - t) = q ^ 2 := by
    zify [hsq, htq, hst_le] at hn₀ ⊢; nlinarith
  have hmℓ : q + 1 - d = m + ℓ := by omega
  have hsq_add : m ^ 2 + ℓ ≤ (m + ℓ) ^ 2 := by
    calc m ^ 2 + ℓ ≤ m ^ 2 + 2 * m * ℓ + ℓ * ℓ := by nlinarith
      _ = (m + ℓ) ^ 2 := by ring
  refine ⟨?_, by omega⟩
  calc q ^ 2 - n ≤ (q ^ 2 - (n + ℓ)) + ℓ := by omega
    _ = (q - s) * (q - t) + ℓ := by omega
    _ ≤ m ^ 2 + ℓ := Nat.add_le_add_right hprod ℓ
    _ ≤ (m + ℓ) ^ 2 := hsq_add
    _ = (q + 1 - d) ^ 2 := by rw [hmℓ]

/-- Every code of length `n` and minimum distance `d` satisfying `IsFWFTraceSubspaceParams q n d`
satisfies `q ^ 2 - n ≤ (q + 1 - d) ^ 2`. -/
theorem fwf_trace_subspace_sq_bound {n d : ℕ} (h : IsFWFTraceSubspaceParams q n d) :
    q ^ 2 - n ≤ (q + 1 - d) ^ 2 :=
  (fwf_trace_subspace_sq_bound_aux h).1

/-- Upper bound on the minimum distance of any quantum MDS code of length `n < q ^ 2` obtained
from the Fang–Wen–Fu trace–subspace construction (directly or via the propagation rule):
`d ≤ q + 1 - ⌈√(q^2 - n)⌉`. -/
theorem fwf_trace_subspace_dist_bound {n d : ℕ} (hn : n < q ^ 2)
    (h : IsFWFTraceSubspaceParams q n d) :
    (d : ℤ) ≤ (q : ℤ) + 1 - ⌈Real.sqrt ((q : ℝ) ^ 2 - (n : ℝ))⌉ := by
  obtain ⟨hsq, hd_le⟩ := fwf_trace_subspace_sq_bound_aux h
  have hreal : (q : ℝ) ^ 2 - (n : ℝ) ≤ ((q + 1 - d : ℕ) : ℝ) ^ 2 := by
    have hsub : ((q ^ 2 - n : ℕ) : ℝ) = (q : ℝ) ^ 2 - (n : ℝ) := by
      rw [Nat.cast_sub hn.le, Nat.cast_pow]
    rw [← hsub]; exact_mod_cast hsq
  have hsqrt : Real.sqrt ((q : ℝ) ^ 2 - (n : ℝ)) ≤ ((q + 1 - d : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt hreal).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have hcast : ((q + 1 - d : ℕ) : ℝ) = (((q : ℤ) + 1 - (d : ℤ) : ℤ) : ℝ) := by
    rw [Nat.cast_sub hd_le]; push_cast; ring
  rw [hcast] at hsqrt
  have hceil : ⌈Real.sqrt ((q : ℝ) ^ 2 - (n : ℝ))⌉ ≤ (q : ℤ) + 1 - (d : ℤ) :=
    Int.ceil_le.mpr hsqrt
  omega

private lemma fwf_trace_norm_quad_bound_aux (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {n d : ℕ} (h : IsFWFTraceNormParams K q n d) :
    q ^ 2 - n ≤ 2 * (q + 1 - d) * (q - d) ∧ d ≤ q := by
  obtain ⟨C, N, d₀, ℓ, hC, hN, -, hsq, -, htq, hd₀2, hd₀_min, hℓ, hn₀, hd₀⟩ := h
  have hcompl := fwf_trace_norm_compl_card_le hq hK hC hN
  have hd₀_s : d₀ ≤ C.card + 1 :=
    hd₀_min.trans (Nat.add_le_add_right (min_le_left C.card N.card) 1)
  have hd₀_t : d₀ ≤ N.card + 1 :=
    hd₀_min.trans (Nat.add_le_add_right (min_le_right C.card N.card) 1)
  let m : ℕ := q + 1 - d₀
  have hm1 : 1 ≤ m := by omega
  have hprod : 2 * (q - C.card) * (q - 1 - N.card) ≤ 2 * m * (m - 1) := by
    calc 2 * (q - C.card) * (q - 1 - N.card) = 2 * ((q - C.card) * (q - 1 - N.card)) := by ring
      _ ≤ 2 * (m * (m - 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
      _ = 2 * m * (m - 1) := by ring
  have hquad_add : 2 * m * (m - 1) + ℓ ≤ 2 * (m + ℓ) * (m + ℓ - 1) := by
    have hmℓ1 : 1 ≤ m + ℓ := by omega
    zify [hm1, hmℓ1]; nlinarith
  have hmℓ : q + 1 - d = m + ℓ := by omega
  have hmℓ' : q - d = m + ℓ - 1 := by omega
  have hsub_le : q ^ 2 - n ≤ (q ^ 2 - (n + ℓ)) + ℓ := by omega
  rw [← hn₀] at hsub_le
  refine ⟨?_, by omega⟩
  calc q ^ 2 - n ≤ _ := hsub_le
    _ ≤ 2 * (q - C.card) * (q - 1 - N.card) + ℓ := Nat.add_le_add_right hcompl ℓ
    _ ≤ 2 * m * (m - 1) + ℓ := Nat.add_le_add_right hprod ℓ
    _ ≤ 2 * (m + ℓ) * (m + ℓ - 1) := hquad_add
    _ = 2 * (q + 1 - d) * (q - d) := by rw [hmℓ, hmℓ']

/-- Every code of length `n` and minimum distance `d` satisfying `IsFWFTraceNormParams K q n d`
satisfies `q ^ 2 - n ≤ 2 * (q + 1 - d) * (q - d)`. -/
theorem fwf_trace_norm_quad_bound (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {n d : ℕ} (h : IsFWFTraceNormParams K q n d) :
    q ^ 2 - n ≤ 2 * (q + 1 - d) * (q - d) :=
  (fwf_trace_norm_quad_bound_aux hq hK h).1

/-- Upper bound on the minimum distance of any quantum MDS code of length `n < q ^ 2` obtained
from the Fang–Wen–Fu trace–norm construction (directly or via the propagation rule):
`d ≤ q + 1 - ⌈(1 + √(1 + 2(q^2 - n))) / 2⌉`. -/
theorem fwf_trace_norm_dist_bound (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {n d : ℕ} (hn : n < q ^ 2) (h : IsFWFTraceNormParams K q n d) :
    (d : ℤ) ≤ (q : ℤ) + 1 - ⌈(1 + Real.sqrt (1 + 2 * ((q : ℝ) ^ 2 - (n : ℝ)))) / 2⌉ := by
  obtain ⟨hquad, hd_le⟩ := fwf_trace_norm_quad_bound_aux hq hK h
  let M : ℕ := q + 1 - d
  have hM1 : 1 ≤ M := by omega
  have h2M1 : 1 ≤ 2 * M := by omega
  rw [show q + 1 - d = M from rfl, show q - d = M - 1 by omega] at hquad
  have hsq_nat : 1 + 2 * (q ^ 2 - n) ≤ (2 * M - 1) ^ 2 := by
    zify [hM1, h2M1] at hquad ⊢; nlinarith
  have hreal : 1 + 2 * ((q : ℝ) ^ 2 - (n : ℝ)) ≤ ((2 * M - 1 : ℕ) : ℝ) ^ 2 := by
    have hsub : ((q ^ 2 - n : ℕ) : ℝ) = (q : ℝ) ^ 2 - (n : ℝ) := by
      rw [Nat.cast_sub hn.le, Nat.cast_pow]
    rw [← hsub]; exact_mod_cast hsq_nat
  have hsqrt : Real.sqrt (1 + 2 * ((q : ℝ) ^ 2 - (n : ℝ))) ≤ ((2 * M - 1 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt hreal).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have h2M : ((2 * M - 1 : ℕ) : ℝ) = 2 * (((q : ℤ) + 1 - (d : ℤ) : ℤ) : ℝ) - 1 := by
    rw [Nat.cast_sub h2M1, Nat.cast_mul]; dsimp only [M]
    rw [Nat.cast_sub (by omega : d ≤ q + 1)]; push_cast; ring
  rw [h2M] at hsqrt
  have hceil : ⌈(1 + Real.sqrt (1 + 2 * ((q : ℝ) ^ 2 - (n : ℝ)))) / 2⌉ ≤
      (q : ℤ) + 1 - (d : ℤ) :=
    Int.ceil_le.mpr (by linarith)
  omega

/-- Sufficient condition for strict minimum-distance improvement over the Fang–Wen–Fu
trace–subspace construction: if `2 ≤ S ≤ q`, `2 S (S - 1) < S q - θ`, and `n = q^2 - S q + θ`,
every trace–subspace code of length `n` and distance `d` satisfies `d < q - S + 1` with gain at
least `⌈√(S q - θ)⌉ - S`. -/
theorem general_trace_subspace_improvement {S : ℕ} {θ : ℤ}
    (hS : 2 ≤ S) (hSq : S ≤ q)
    (himp : 2 * (S : ℤ) * ((S : ℤ) - 1) < (S : ℤ) * (q : ℤ) - θ)
    {n d : ℕ} (hn : (n : ℤ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ)
    (h : IsFWFTraceSubspaceParams q n d) :
    d < q - S + 1 ∧
      ⌈Real.sqrt (((S : ℤ) * (q : ℤ) - θ : ℤ) : ℝ)⌉ - (S : ℤ) ≤
        ((q - S + 1 : ℕ) : ℤ) - (d : ℤ) := by
  have hS_sq : (S : ℤ) ^ 2 < (S : ℤ) * (q : ℤ) - θ := by nlinarith
  have hn_lt : n < q ^ 2 := by
    have : (n : ℤ) < ((q ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨hsq_bound, -⟩ := fwf_trace_subspace_sq_bound_aux h
  have hdist_bound := fwf_trace_subspace_dist_bound hn_lt h
  have hD_eq : ((q ^ 2 - n : ℕ) : ℤ) = (S : ℤ) * (q : ℤ) - θ := by
    rw [Nat.cast_sub hn_lt.le, Nat.cast_pow]; linarith
  have hd_lt : d < q - S + 1 := by
    have h1 : (S : ℤ) ^ 2 < (((q + 1 - d : ℕ) ^ 2 : ℕ) : ℤ) :=
      (by rwa [hD_eq] : (S : ℤ) ^ 2 < ((q ^ 2 - n : ℕ) : ℤ)).trans_le
        (by exact_mod_cast hsq_bound)
    have h2 : S ^ 2 < (q + 1 - d) ^ 2 := by exact_mod_cast h1
    have h3 : S < q + 1 - d := by nlinarith
    omega
  refine ⟨hd_lt, ?_⟩
  have hD_real : (q : ℝ) ^ 2 - (n : ℝ) = (((S : ℤ) * (q : ℤ) - θ : ℤ) : ℝ) := by
    have : ((q : ℤ) ^ 2 - (n : ℤ) : ℤ) = (S : ℤ) * (q : ℤ) - θ := by linarith
    exact_mod_cast this
  rw [hD_real] at hdist_bound
  omega

/-- Sufficient condition for strict minimum-distance improvement over the Fang–Wen–Fu
trace–norm construction: if `2 ≤ S ≤ q`, `2 S (S - 1) < S q - θ`, and `n = q^2 - S q + θ`, every
trace–norm code of length `n` and distance `d` satisfies `d < q - S + 1` with gain at least
`⌈(1 + √(1 + 2(S q - θ))) / 2⌉ - S`. -/
theorem general_trace_norm_improvement (hq : Odd q) (hK : Fintype.card K = q ^ 2) {S : ℕ} {θ : ℤ}
    (hS : 2 ≤ S) (hSq : S ≤ q)
    (himp : 2 * (S : ℤ) * ((S : ℤ) - 1) < (S : ℤ) * (q : ℤ) - θ)
    {n d : ℕ} (hn : (n : ℤ) = (q : ℤ) ^ 2 - (S : ℤ) * (q : ℤ) + θ)
    (h : IsFWFTraceNormParams K q n d) :
    d < q - S + 1 ∧
      ⌈(1 + Real.sqrt (1 + 2 * (((S : ℤ) * (q : ℤ) - θ : ℤ) : ℝ))) / 2⌉ - (S : ℤ) ≤
        ((q - S + 1 : ℕ) : ℤ) - (d : ℤ) := by
  have hn_lt : n < q ^ 2 := by
    have : (n : ℤ) < ((q ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
    exact_mod_cast this
  have hD_eq : ((q ^ 2 - n : ℕ) : ℤ) = (S : ℤ) * (q : ℤ) - θ := by
    rw [Nat.cast_sub hn_lt.le, Nat.cast_pow]; linarith
  obtain ⟨hquad_bound, -⟩ := fwf_trace_norm_quad_bound_aux hq hK h
  have hdist_bound := fwf_trace_norm_dist_bound hq hK hn_lt h
  have hd_lt : d < q - S + 1 := by
    have h1 : 2 * (S : ℤ) * ((S : ℤ) - 1) < ((2 * (q + 1 - d) * (q - d) : ℕ) : ℤ) :=
      (by rwa [hD_eq] : 2 * (S : ℤ) * ((S : ℤ) - 1) < ((q ^ 2 - n : ℕ) : ℤ)).trans_le
        (by exact_mod_cast hquad_bound)
    have h2 : 2 * S * (S - 1) < 2 * (q + 1 - d) * (q - d) := by
      have hS1 : 1 ≤ S := by omega
      zify [hS1]; exact h1
    have h3 : S < q + 1 - d := by
      by_contra! hle
      have hmul : 2 * (q + 1 - d) * (q - d) ≤ 2 * S * (S - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hle) (by omega)
      omega
    omega
  refine ⟨hd_lt, ?_⟩
  have hD_real : (q : ℝ) ^ 2 - (n : ℝ) = (((S : ℤ) * (q : ℤ) - θ : ℤ) : ℝ) := by
    have : ((q : ℤ) ^ 2 - (n : ℤ) : ℤ) = (S : ℤ) * (q : ℤ) - θ := by linarith
    exact_mod_cast this
  rw [hD_real] at hdist_bound
  omega

/-- **Unified trace-construction comparison**: for any admissible complement parameter choice
`hadm : IsAdmissibleTable1Params K q S θ n` with `2 ≤ S` and `2 S (S - 1) < S q - θ`, a pure
`[[n, n + 2 - 2(q - S + 1), q - S + 1]]_q` quantum MDS code exists at length `n = q^2 - S q + θ`,
and its minimum distance `d_* = q - S + 1` strictly exceeds the minimum distance of every code of
length `n` obtained from the Fang–Wen–Fu trace–subspace or trace–norm constructions (directly or
via propagation) with the two explicit ceiling lower bounds on the distance gain. -/
theorem IsAdmissibleTable1Params.trace_comparison_improvement
    (hq : Odd q) (hK : Fintype.card K = q ^ 2) {S : ℕ} {θ : ℤ} {n : ℕ}
    (hadm : IsAdmissibleTable1Params K q S θ n) (hS : 2 ≤ S)
    (himp : 2 * (S : ℤ) * ((S : ℤ) - 1) < (S : ℤ) * (q : ℤ) - θ) :
    ExistsPureQuantumMDS K hK n (n + 2 - 2 * (q - S + 1)) (q - S + 1) ∧
    (∀ d : ℕ, IsFWFTraceSubspaceParams q n d →
      d < q - S + 1 ∧
        ⌈Real.sqrt (((S : ℤ) * (q : ℤ) - θ : ℤ) : ℝ)⌉ - (S : ℤ) ≤
          ((q - S + 1 : ℕ) : ℤ) - (d : ℤ)) ∧
    (∀ d : ℕ, IsFWFTraceNormParams K q n d →
      d < q - S + 1 ∧
        ⌈(1 + Real.sqrt (1 + 2 * (((S : ℤ) * (q : ℤ) - θ : ℤ) : ℝ))) / 2⌉ - (S : ℤ) ≤
          ((q - S + 1 : ℕ) : ℤ) - (d : ℤ)) := by
  obtain ⟨_, hSq1, _⟩ := hadm.bounds hK
  obtain ⟨hlen, hex⟩ := hadm.existsPureQuantumMDS hq hK
  refine ⟨hex (q - S + 1) (by omega) le_rfl,
    fun d hd ↦ general_trace_subspace_improvement hS (by omega) himp hlen hd,
    fun d hd ↦ general_trace_norm_improvement hq hK hS (by omega) himp hlen hd⟩

end TraceComparisons

end Papers.arxiv_2609_09943
