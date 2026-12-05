module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyavrat Deshpande, Gargi Lather,
   "Spectral properties of the resistance Laplacian with applications to data clustering and
   anomaly detection", arXiv:2609.04768, https://arxiv.org/abs/2609.04768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04768.Defs

/-!
# Canonical Decomposition of the Resistance Laplacian and Deviation Operator Identities

Formalizes the canonical decomposition of the resistance Laplacian `𝓡` into its intrinsic
Moore–Penrose Laplacian component `2 L⁺`, isotropic average-centrality projection `2 n d̄ P`,
and resistance-deviation component `n T`, together with the compression identity `T = P Δ P`,
transmission-regularity characterizations, the quadratic form of `T`, and the restriction of `𝓡`
to `1⊥`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04768.resistanceTransmission_eq`,
  `Papers.arxiv_2609_04768.avgResistanceTransmission_eq`,
  `Papers.arxiv_2609_04768.resistanceTransmission_sub_avg`:
  identities `t_i = n d_i + tr(L⁺)`, `t̄ = 2 tr(L⁺)`, and `t_i - t̄ = n δ_i`.
- `Papers.arxiv_2609_04768.resistanceMatrix_eq_decomp`:
  `R = D J + J D - 2 L⁺`.
- `Papers.arxiv_2609_04768.resistanceLaplacian_eq_expanded`:
  `𝓡 = 2 L⁺ + n D + tr(L⁺) I - D J - J D`.
- `Papers.arxiv_2609_04768.resistanceDeviationOp_eq_proj_conj`,
  `Papers.arxiv_2609_04768.resistanceDeviationOp_eq_zero_iff_deviation_eq_zero`,
  `Papers.arxiv_2609_04768.resistanceDeviationOp_eq_zero_iff_transmissionRegular`:
  compression identity `T = P Δ P` and equivalences `T = 0 ↔ Δ = 0 ↔` transmission regularity.
- `Papers.arxiv_2609_04768.resistanceLaplacian_canonical_decomposition`:
  canonical decomposition `𝓡 = 2 L⁺ + 2 n d̄ P + n T`.
- `Papers.arxiv_2609_04768.dotProduct_resistanceDeviationOp_mulVec`,
  `Papers.arxiv_2609_04768.dotProduct_resistanceDeviationOp_mulVec_of_mem_oneOrthogonal`:
  explicit quadratic-form formula for `xᵀ T x` on `ℝ^V` and on `1⊥`.
- `Papers.arxiv_2609_04768.resistanceLaplacianRestrict_eq`:
  restriction `𝓡|_{1⊥} = 2 n d̄ I_{1⊥} + 2 L⁺|_{1⊥} + n (P Δ P)|_{1⊥}`.

## Source correspondence

`29aug.tex` (`arXiv:2609.04768v1`), Section 2.1 (lines 254–493
and lines 1031–1081, including `canonical decomposition` at line 480) and Section 2.2
(`thm:restriction` at lines 1101–1125).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04768

open Matrix SimpleGraph ElectricalNetwork

section Decomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Matrix decomposition of the resistance matrix.** On a connected graph `G`,
`R = D * J + J * D - 2 • L⁺`. -/
theorem resistanceMatrix_eq_decomp {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    resistanceMatrix G =
      resistanceDiagonal G * allOnesMatrix V +
        allOnesMatrix V * resistanceDiagonal G -
        (2 : ℝ) • (G.lapMatrix ℝ).pinv := by
  ext i j
  rw [resistanceMatrix_apply, effectiveResistance_eq_pinv_entry hG i j,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    resistanceDiagonal_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp [resistanceCentrality_apply]

/-- **Transmission identity**: on a connected graph `G`,
`t_i = |V| * d_i + tr(L⁺)`. -/
theorem resistanceTransmission_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (i : V) :
    resistanceTransmission G i =
      (Fintype.card V : ℝ) * resistanceCentrality G i + (G.lapMatrix ℝ).pinv.trace := by
  have h1 := congrFun (resistanceMatrix_mulVec_one G).symm i
  rw [resistanceMatrix_eq_decomp hG, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, lapMatrix_pinv_mulVec_one, smul_zero, sub_zero,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
  have hJ1 : allOnesMatrix V *ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) • (1 : V → ℝ) := by
    ext k; simp
  rw [hJ1, Matrix.mulVec_smul, resistanceDiagonal_mulVec_one] at h1
  rw [h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, allOnesMatrix_mulVec, sum_resistanceCentrality]

/-- **Average resistance transmission identity**: on a connected graph `G`,
`t̄ = 2 * tr(L⁺)`. -/
theorem avgResistanceTransmission_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    avgResistanceTransmission G = 2 * (G.lapMatrix ℝ).pinv.trace := by
  have : Nonempty V := hG.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgResistanceTransmission_def]
  simp_rw [resistanceTransmission_eq hG]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_resistanceCentrality, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]
  ring

/-- **Transmission-deviation identity**: on a connected graph `G`,
`t_i - t̄ = |V| * δ_i`. -/
theorem resistanceTransmission_sub_avg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (i : V) :
    resistanceTransmission G i - avgResistanceTransmission G =
      (Fintype.card V : ℝ) * resistanceDeviation G i := by
  have : Nonempty V := hG.nonempty
  rw [resistanceTransmission_eq hG i, avgResistanceTransmission_eq hG, resistanceDeviation_apply,
    mul_sub, card_mul_avgResistanceCentrality]
  ring

/-- Diagonal matrix of row sums of `R`: on a connected graph `G`,
`diag(R *ᵥ 1) = |V| • D + tr(L⁺) • 1`. -/
theorem diagonal_resistanceMatrix_mulVec_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    Matrix.diagonal (resistanceMatrix G *ᵥ (1 : V → ℝ)) =
      (Fintype.card V : ℝ) • resistanceDiagonal G +
        (G.lapMatrix ℝ).pinv.trace • (1 : Matrix V V ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [resistanceTransmission_eq hG i]
  · simp [hij]

/-- **Expanded matrix formula for the resistance Laplacian.** On a connected graph `G`,
`𝓡 = 2 • L⁺ + |V| • D + tr(L⁺) • 1 - D * J - J * D`. -/
theorem resistanceLaplacian_eq_expanded {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    resistanceLaplacian G =
      (2 : ℝ) • (G.lapMatrix ℝ).pinv +
        (Fintype.card V : ℝ) • resistanceDiagonal G +
        (G.lapMatrix ℝ).pinv.trace • (1 : Matrix V V ℝ) -
        resistanceDiagonal G * allOnesMatrix V -
        allOnesMatrix V * resistanceDiagonal G := by
  rw [resistanceLaplacian_def, diagonal_resistanceMatrix_mulVec_one hG,
    resistanceMatrix_eq_decomp hG]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `J * Δ * J = 0` since `Δ` is diagonal and trace-free. -/
@[simp, grind =]
theorem allOnes_mul_resistanceDeviationMatrix_mul_allOnes [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    allOnesMatrix V * resistanceDeviationMatrix G * allOnesMatrix V = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : V, (allOnesMatrix V * resistanceDeviationMatrix G) i k =
      resistanceDeviation G k := fun k ↦ by
    rw [resistanceDeviationMatrix_eq_diagonal, Matrix.mul_diagonal, allOnesMatrix_apply, one_mul]
  simp_rw [h1, allOnesMatrix_apply, mul_one]
  exact sum_resistanceDeviation G

/-- Expansion of `resistanceDeviationOp G` in terms of `Δ` and `J`:
`T = Δ - |V|⁻¹ • (Δ * J + J * Δ)`. -/
theorem resistanceDeviationOp_eq_sub_inv_card
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDeviationOp G =
      resistanceDeviationMatrix G -
        (Fintype.card V : ℝ)⁻¹ •
          (resistanceDeviationMatrix G * allOnesMatrix V +
            allOnesMatrix V * resistanceDeviationMatrix G) := by
  rw [resistanceDeviationOp_def, centeringProj_eq_one_sub_inv_card_smul_allOnes]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- **Compression identity `T = P * Δ * P`.** On any nonempty vertex set, the resistance
deviation operator equals `Matrix.centeringProj V * resistanceDeviationMatrix G *
Matrix.centeringProj V`. -/
theorem resistanceDeviationOp_eq_proj_conj [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDeviationOp G =
      Matrix.centeringProj V * resistanceDeviationMatrix G * Matrix.centeringProj V := by
  calc resistanceDeviationOp G
      = resistanceDeviationMatrix G -
          (Fintype.card V : ℝ)⁻¹ •
            (resistanceDeviationMatrix G * allOnesMatrix V +
              allOnesMatrix V * resistanceDeviationMatrix G) :=
        resistanceDeviationOp_eq_sub_inv_card G
    _ = ((1 : Matrix V V ℝ) - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) *
          resistanceDeviationMatrix G *
          ((1 : Matrix V V ℝ) - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
          Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
          allOnes_mul_resistanceDeviationMatrix_mul_allOnes, smul_zero, sub_zero]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = Matrix.centeringProj V * resistanceDeviationMatrix G * Matrix.centeringProj V := by
        rw [centeringProj_eq_one_sub_inv_card_smul_allOnes]

/-- `T *ᵥ 1 = 0`: the resistance deviation operator annihilates the all-ones vector. -/
@[simp, grind =]
theorem resistanceDeviationOp_mulVec_one [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    resistanceDeviationOp G *ᵥ (1 : V → ℝ) = 0 := by
  rw [resistanceDeviationOp_eq_proj_conj, ← Matrix.mulVec_mulVec,
    Matrix.centeringProj_mulVec_one, Matrix.mulVec_zero]

/-- Every vector in the image of `resistanceDeviationOp G` lies in `oneOrthogonal V`. -/
theorem resistanceDeviationOp_mulVec_mem_oneOrthogonal [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    resistanceDeviationOp G *ᵥ x ∈ oneOrthogonal V := by
  rw [resistanceDeviationOp_eq_proj_conj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact centeringProj_mulVec_mem_oneOrthogonal _

/-- Action of `T` on a vector `x ∈ oneOrthogonal V`:
`T *ᵥ x = P *ᵥ (Δ *ᵥ x) = Δ *ᵥ x - (|V|⁻¹ * (δ ⬝ᵥ x)) • 1`. -/
theorem resistanceDeviationOp_mulVec_of_mem_oneOrthogonal [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ∈ oneOrthogonal V) :
    resistanceDeviationOp G *ᵥ x =
      Matrix.centeringProj V *ᵥ (resistanceDeviationMatrix G *ᵥ x) := by
  rw [resistanceDeviationOp_eq_proj_conj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, (centeringProj_mulVec_eq_self_iff (V := V)).mpr hx]

/-- Coordinatewise action of `T` on `x ∈ oneOrthogonal V`:
`(T *ᵥ x) j = δ_j * x_j - |V|⁻¹ * ∑ k, δ_k * x_k`. -/
theorem resistanceDeviationOp_mulVec_apply_of_mem_oneOrthogonal [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ∈ oneOrthogonal V) (j : V) :
    (resistanceDeviationOp G *ᵥ x) j =
      resistanceDeviation G j * x j -
        (Fintype.card V : ℝ)⁻¹ * ∑ k : V, resistanceDeviation G k * x k := by
  rw [resistanceDeviationOp_mulVec_of_mem_oneOrthogonal G hx, Matrix.centeringProj_mulVec_apply]
  simp

/-- Diagonal entries of `T`: `T_{ii} = (1 - 2 / |V|) * δ_i`. -/
theorem resistanceDeviationOp_apply_self
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    resistanceDeviationOp G i i = (1 - 2 / (Fintype.card V : ℝ)) * resistanceDeviation G i := by
  rw [resistanceDeviationOp_eq_sub_inv_card, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, resistanceDeviationMatrix_apply_self,
    resistanceDeviationMatrix_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [allOnesMatrix_apply, mul_one, one_mul, smul_eq_mul]
  ring

/-- The resistance deviation operator is trace-free: `tr(T) = 0`. -/
@[simp, grind =]
theorem trace_resistanceDeviationOp [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (resistanceDeviationOp G).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, resistanceDeviationOp_apply_self,
    ← Finset.mul_sum, sum_resistanceDeviation, mul_zero]

/-- Every connected graph on at most two vertices has vanishing resistance deviation matrix
`Δ = 0`. -/
theorem resistanceDeviationMatrix_eq_zero_of_card_le_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : Fintype.card V ≤ 2) :
    resistanceDeviationMatrix G = 0 := by
  have : Nonempty V := hG.nonempty
  have hconst : ∀ i j : V, resistanceCentrality G i = resistanceCentrality G j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hcard2 : Fintype.card V = 2 := by
        have hgt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
        omega
      have huniv : (Finset.univ : Finset V) = {i, j} := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        rw [Finset.card_univ, hcard2, Finset.card_pair hij]
      have hrow_i : ∑ k : V, (G.lapMatrix ℝ).pinv i k = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun (lapMatrix_pinv_mulVec_one G) i
      have hrow_j : ∑ k : V, (G.lapMatrix ℝ).pinv j k = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun (lapMatrix_pinv_mulVec_one G) j
      rw [huniv, Finset.sum_pair hij] at hrow_i hrow_j
      have hsym : (G.lapMatrix ℝ).pinv i j = (G.lapMatrix ℝ).pinv j i :=
        congrFun (congrFun (isSymm_lapMatrix_pinv G).eq j) i
      rw [resistanceCentrality_apply, resistanceCentrality_apply]
      linarith
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : avgResistanceCentrality G = resistanceCentrality G v₀ := by
    rw [avgResistanceCentrality_def, ← sum_resistanceCentrality]
    have hsum : ∑ k : V, resistanceCentrality G k =
        (Fintype.card V : ℝ) * resistanceCentrality G v₀ := by
      simp_rw [hconst _ v₀]
      simp
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [resistanceDeviationMatrix_eq_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [resistanceDeviation_apply, havg, hconst a v₀]
  · simp [hab]

/-- On a connected graph, `T = 0` if and only if `Δ = 0`. -/
theorem resistanceDeviationOp_eq_zero_iff_deviation_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    resistanceDeviationOp G = 0 ↔ resistanceDeviationMatrix G = 0 := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun hT ↦ ?_, fun hΔ ↦ by rw [resistanceDeviationOp_eq_proj_conj, hΔ,
    Matrix.mul_zero, Matrix.zero_mul]⟩
  by_cases hle : Fintype.card V ≤ 2
  · exact resistanceDeviationMatrix_eq_zero_of_card_le_two hG hle
  · push Not at hle
    have hfac : 1 - 2 / (Fintype.card V : ℝ) ≠ 0 := by
      have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hle
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
      intro h0
      have h2 : (2 : ℝ) = (Fintype.card V : ℝ) := by
        have hdiv : 2 / (Fintype.card V : ℝ) = 1 := by linarith
        exact (div_eq_one_iff_eq hn_pos.ne').mp hdiv
      linarith
    rw [resistanceDeviationMatrix_eq_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hii := congrFun (congrFun hT i) i
      rw [resistanceDeviationOp_apply_self, Matrix.zero_apply] at hii
      have hδ0 : resistanceDeviation G i = 0 := (mul_eq_zero.mp hii).resolve_left hfac
      simp [hδ0]
    · simp [hij]

/-- On a connected graph, `Δ = 0` if and only if `G` is resistance-transmission regular. -/
theorem resistanceDeviationMatrix_eq_zero_iff_transmissionRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    resistanceDeviationMatrix G = 0 ↔ IsResistanceTransmissionRegular G := by
  have : Nonempty V := hG.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isResistanceTransmissionRegular_iff]
  refine ⟨fun hΔ i j ↦ ?_, fun hreg ↦ ?_⟩
  · have hδ : ∀ k : V, resistanceDeviation G k = 0 := fun k ↦ by
      simpa using congrFun (congrFun hΔ k) k
    have hi := resistanceTransmission_sub_avg hG i
    have hj := resistanceTransmission_sub_avg hG j
    rw [hδ i, mul_zero] at hi
    rw [hδ j, mul_zero] at hj
    linarith
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have havg : avgResistanceTransmission G = resistanceTransmission G v₀ := by
      rw [avgResistanceTransmission_def]
      have hsum : ∑ k : V, resistanceTransmission G k =
          (Fintype.card V : ℝ) * resistanceTransmission G v₀ := by
        simp_rw [hreg _ v₀]
        simp
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    rw [resistanceDeviationMatrix_eq_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hi := resistanceTransmission_sub_avg hG i
      rw [havg, hreg i v₀, sub_self] at hi
      have hδ0 : resistanceDeviation G i = 0 := (mul_eq_zero.mp hi.symm).resolve_left hn
      simp [hδ0]
    · simp [hij]

/-- On a connected graph, `T = 0` if and only if `G` is resistance-transmission regular. -/
theorem resistanceDeviationOp_eq_zero_iff_transmissionRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    resistanceDeviationOp G = 0 ↔ IsResistanceTransmissionRegular G :=
  (resistanceDeviationOp_eq_zero_iff_deviation_eq_zero hG).trans
    (resistanceDeviationMatrix_eq_zero_iff_transmissionRegular hG)

/-- **Canonical decomposition of the resistance Laplacian.**
For every connected graph `G`,
`𝓡 = 2 • L⁺ + (2 * |V| * d̄) • P + |V| • T`. -/
theorem resistanceLaplacian_canonical_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    resistanceLaplacian G =
      (2 : ℝ) • (G.lapMatrix ℝ).pinv +
        (2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) • Matrix.centeringProj V +
        (Fintype.card V : ℝ) • resistanceDeviationOp G := by
  have : Nonempty V := hG.nonempty
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD : resistanceDiagonal G =
      resistanceDeviationMatrix G + avgResistanceCentrality G • (1 : Matrix V V ℝ) := by
    rw [resistanceDeviationMatrix_def, sub_add_cancel]
  rw [resistanceLaplacian_eq_expanded hG, ← card_mul_avgResistanceCentrality G,
    hD, centeringProj_eq_one_sub_inv_card_smul_allOnes, resistanceDeviationOp_eq_sub_inv_card]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_eq_mul]
  field_simp [hn]
  ring

/-- **Quadratic form of the resistance deviation operator.** For every `x : V → ℝ`,
`x ⬝ᵥ (T *ᵥ x) = ∑ i, δ_i * x_i ^ 2 - (2 / |V|) * (∑ i, δ_i * x_i) * (∑ i, x_i)`. -/
theorem dotProduct_resistanceDeviationOp_mulVec
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (resistanceDeviationOp G *ᵥ x) =
      (∑ i : V, resistanceDeviation G i * x i ^ 2) -
        (2 / (Fintype.card V : ℝ)) *
          (∑ i : V, resistanceDeviation G i * x i) * (∑ i : V, x i) := by
  rw [resistanceDeviationOp_eq_sub_inv_card, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
  have hdiag : x ⬝ᵥ (resistanceDeviationMatrix G *ᵥ x) =
      ∑ i : V, resistanceDeviation G i * x i ^ 2 := by
    simp only [dotProduct, resistanceDeviationMatrix_mulVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : x ⬝ᵥ ((resistanceDeviationMatrix G * allOnesMatrix V) *ᵥ x) =
      (∑ i : V, resistanceDeviation G i * x i) * (∑ j : V, x j) := by
    rw [← Matrix.mulVec_mulVec]
    have hJx : allOnesMatrix V *ᵥ x = (∑ j : V, x j) • (1 : V → ℝ) := by
      ext k; simp
    rw [hJx, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, resistanceDeviationMatrix_mulVec_apply, Pi.one_apply, mul_one]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : x ⬝ᵥ ((allOnesMatrix V * resistanceDeviationMatrix G) *ᵥ x) =
      (∑ i : V, resistanceDeviation G i * x i) * (∑ j : V, x j) := by
    rw [← Matrix.mulVec_mulVec]
    have hJΔx : allOnesMatrix V *ᵥ (resistanceDeviationMatrix G *ᵥ x) =
        (∑ i : V, resistanceDeviation G i * x i) • (1 : V → ℝ) := by
      ext k; simp
    rw [hJΔx, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Pi.one_apply, mul_one]
  rw [hdiag, h1, h2]
  ring

/-- **Quadratic form of `T` on `1⊥`**: when `x ∈ oneOrthogonal V`,
`x ⬝ᵥ (T *ᵥ x) = ∑ i, δ_i * x_i ^ 2`. -/
theorem dotProduct_resistanceDeviationOp_mulVec_of_mem_oneOrthogonal
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ∈ oneOrthogonal V) :
    x ⬝ᵥ (resistanceDeviationOp G *ᵥ x) = ∑ i : V, resistanceDeviation G i * x i ^ 2 := by
  rw [dotProduct_resistanceDeviationOp_mulVec, mem_oneOrthogonal_iff.mp hx, mul_zero, sub_zero]

end Decomposition

/-! ### Restriction of the Resistance Laplacian to `1⊥` -/

section Restriction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restriction of `(G.lapMatrix ℝ).pinv` to the invariant subspace `oneOrthogonal V`. -/
noncomputable def lapMatrixPinvRestrict (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℝ (oneOrthogonal V) :=
  (G.lapMatrix ℝ).pinv.mulVecLin.restrict fun x _ ↦ lapMatrix_pinv_mulVec_mem_oneOrthogonal G x

@[simp, grind =]
theorem lapMatrixPinvRestrict_coe_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : oneOrthogonal V) :
    (lapMatrixPinvRestrict G w : V → ℝ) = (G.lapMatrix ℝ).pinv *ᵥ (w : V → ℝ) := by rfl

/-- Restriction of `Matrix.centeringProj V * resistanceDeviationMatrix G *
Matrix.centeringProj V` (`T`) to the invariant subspace `oneOrthogonal V`. -/
noncomputable def projDeviationRestrict (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℝ (oneOrthogonal V) :=
  (Matrix.centeringProj V * resistanceDeviationMatrix G *
    Matrix.centeringProj V).mulVecLin.restrict fun x _ ↦ by
    rw [Matrix.mulVecLin_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact centeringProj_mulVec_mem_oneOrthogonal _

@[simp, grind =]
theorem projDeviationRestrict_coe_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : oneOrthogonal V) :
    (projDeviationRestrict G w : V → ℝ) =
      (Matrix.centeringProj V * resistanceDeviationMatrix G *
        Matrix.centeringProj V) *ᵥ (w : V → ℝ) := by rfl

/-- On a nonempty vertex set, `projDeviationRestrict G` coincides with restricting
`resistanceDeviationOp G` to `oneOrthogonal V`. -/
theorem projDeviationRestrict_eq_op [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : oneOrthogonal V) :
    (projDeviationRestrict G w : V → ℝ) = resistanceDeviationOp G *ᵥ (w : V → ℝ) := by
  rw [projDeviationRestrict_coe_apply, ← resistanceDeviationOp_eq_proj_conj]

/-- Restriction of `resistanceLaplacian G` (`𝓡`) to the invariant subspace `oneOrthogonal V`. -/
noncomputable def resistanceLaplacianRestrict (G : SimpleGraph V) :
    Module.End ℝ (oneOrthogonal V) :=
  (resistanceLaplacian G).mulVecLin.restrict fun x _ ↦
    resistanceLaplacian_mulVec_mem_oneOrthogonal G x

@[simp, grind =]
theorem resistanceLaplacianRestrict_coe_apply (G : SimpleGraph V) (w : oneOrthogonal V) :
    (resistanceLaplacianRestrict G w : V → ℝ) = resistanceLaplacian G *ᵥ (w : V → ℝ) := by rfl

/-- **Restriction of the resistance Laplacian to `1⊥`.**
On a connected graph `G`,
`𝓡|_{1⊥} = (2 * |V| * d̄) • I_{1⊥} + 2 • L⁺|_{1⊥} + |V| • (P Δ P)|_{1⊥}`. -/
theorem resistanceLaplacianRestrict_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    resistanceLaplacianRestrict G =
      (2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) • LinearMap.id +
        (2 : ℝ) • lapMatrixPinvRestrict G +
        (Fintype.card V : ℝ) • projDeviationRestrict G := by
  have : Nonempty V := hG.nonempty
  ext w i
  change (resistanceLaplacian G *ᵥ (w : V → ℝ)) i =
    ((2 * (Fintype.card V : ℝ) * avgResistanceCentrality G) • (w : V → ℝ) +
      (2 : ℝ) • ((G.lapMatrix ℝ).pinv *ᵥ (w : V → ℝ)) +
      (Fintype.card V : ℝ) •
        ((Matrix.centeringProj V * resistanceDeviationMatrix G *
          Matrix.centeringProj V) *ᵥ (w : V → ℝ))) i
  rw [resistanceLaplacian_canonical_decomposition hG, resistanceDeviationOp_eq_proj_conj,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, (centeringProj_mulVec_eq_self_iff (V := V)).mpr w.2]
  simp only [Pi.add_apply]
  ring

/-- Quadratic form of `𝓡` on `oneOrthogonal V`: for `w ∈ 1⊥` on a connected graph `G`,
`w ⬝ᵥ (𝓡 *ᵥ w) = 2 * |V| * d̄ * (w ⬝ᵥ w) + 2 * (w ⬝ᵥ (L⁺ *ᵥ w)) + |V| * (w ⬝ᵥ (Δ *ᵥ w))`. -/
theorem dotProduct_resistanceLaplacian_mulVec_of_mem_oneOrthogonal {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} (hw : w ∈ oneOrthogonal V) :
    w ⬝ᵥ (resistanceLaplacian G *ᵥ w) =
      2 * (Fintype.card V : ℝ) * avgResistanceCentrality G * (w ⬝ᵥ w) +
        2 * (w ⬝ᵥ ((G.lapMatrix ℝ).pinv *ᵥ w)) +
        (Fintype.card V : ℝ) * (w ⬝ᵥ (resistanceDeviationMatrix G *ᵥ w)) := by
  have : Nonempty V := hG.nonempty
  rw [resistanceLaplacian_canonical_decomposition hG, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    (centeringProj_mulVec_eq_self_iff (V := V)).mpr hw,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_resistanceDeviationOp_mulVec_of_mem_oneOrthogonal G hw]
  have hΔw : w ⬝ᵥ (resistanceDeviationMatrix G *ᵥ w) =
      ∑ i : V, resistanceDeviation G i * w i ^ 2 := by
    simp only [dotProduct, resistanceDeviationMatrix_mulVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hΔw]
  ring

end Restriction

end Papers.arxiv_2609_04768
