module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Juan Vidal Alegría, Bruno
   Clerckx, "Can Reciprocal RIS Perform as Non-Reciprocal RIS?", arXiv:2610.30896 (v1),
   https://arxiv.org/abs/2610.30896. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30896.OptimalityConditions

/-!
# Precoding Optimality Conditions and Strict Performance Separation

This module formalizes Sections IV and V of Matteo Nerini, Juan Vidal Alegría, and Bruno Clerckx,
*"Can Reciprocal RIS Perform as Non-Reciprocal RIS?"* (`arXiv:2610.30896v1`), including:

1. **Linear precoding, Definition 2, Theorem 2, and Corollary 2 (Section IV)**:
   - The $K \times K$ stream round-trip channel
     $\mathbf{F}^T \mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T \mathbf{F}$
     (`streamRoundTripChannel`, Figure 1(c)).
   - **Definition 2 (, `\eqref{eq:perf-F}`)**: Optimality of a
     $(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in \mathcal{U} \times \mathcal{F}$ pair
     (`IsOptimalNonReciprocalPrecoding`), performance equivalence in the presence of precoding
     (`ReciprocalPerformsAsNonReciprocalPrecoding`), equivalence with the supremum formulation
     `maxNonReciprocalPrecodingMetric`, and attainment for continuous metrics on compact nonempty
     precoder sets (`exists_isOptimalNonReciprocalPrecoding_of_continuous`).
   - **Theorem 2**: Reciprocal RIS performs as non-reciprocal RIS in the
     presence of precoding if and only if there exists an optimal pair
     $(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in \mathcal{U} \times \mathcal{F}$ for which
     $\mathbf{F}^{\star T} \mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T \mathbf{F}^\star$ is
     symmetric (`reciprocalPerformsAsNonReciprocalPrecoding_iff`), together with the receiver
     combiner dual (`reciprocalPerformsAsNonReciprocalCombiner_iff`) and non-degenerate witnesses
     showing that stream-level round-trip symmetry is strictly weaker than antenna-level round-trip
     symmetry (`streamRoundTripChannel_isSymm_of_roundTripChannel_isSymm`,
     `exists_streamRoundTrip_isSymm_not_roundTrip_isSymm`,
     `exists_ris_streamRoundTrip_isSymm_not_roundTrip_isSymm`).
   - **Corollary 2**: If single-stream transmission ($K = 1$, or an optimal
     precoder $\mathbf{F}^\star$ of rank at most $1$ in a general $K$-stream system) is optimal with
     non-reciprocal RIS, then reciprocal RIS performs as non-reciprocal RIS
     (`reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream`,
     `reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream_of_continuous`,
     `reciprocalPerformsAsNonReciprocalPrecoding_of_rank_le_one`,
     `reciprocalPerformsAsNonReciprocalCombiner_of_single_stream`).
2. **Strict performance gap when round-trip reciprocity must be broken (Section V)**:
   - Concrete intended-domain non-vacuity and separation theorems showing that for $M = N_T = 2$
     (both without precoding and with $K = 2$ streams), there exist continuous performance metrics
     and a full-rank channel for which every optimal non-reciprocal RIS breaks the symmetry of the
     round-trip channel and reciprocal RIS cannot achieve the optimal non-reciprocal performance
     (`exists_continuous_not_reciprocalPerformsAsNonReciprocal`,
     `exists_continuous_not_reciprocalPerformsAsNonReciprocalPrecoding`).

## Main declarations

- `Papers.arxiv_2610_30896.streamRoundTripChannel`
- `Papers.arxiv_2610_30896.IsOptimalNonReciprocalPrecoding`
- `Papers.arxiv_2610_30896.ReciprocalPerformsAsNonReciprocalPrecoding`
- `Papers.arxiv_2610_30896.maxNonReciprocalPrecodingMetric`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocalPrecoding_iff`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocalCombiner_iff`
- `Papers.arxiv_2610_30896.exists_ris_streamRoundTrip_isSymm_not_roundTrip_isSymm`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocalPrecoding_of_rank_le_one`
- `Papers.arxiv_2610_30896.exists_continuous_not_reciprocalPerformsAsNonReciprocal`
- `Papers.arxiv_2610_30896.exists_continuous_not_reciprocalPerformsAsNonReciprocalPrecoding`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.30896v1`), Sections IV–V:
- (c): `streamRoundTripChannel`, `streamRoundTripChannel_def`,
  `streamRoundTripChannel_eq_transpose_mul_roundTripChannel_mul`.
-  & : `IsOptimalNonReciprocalPrecoding`,
  `ReciprocalPerformsAsNonReciprocalPrecoding`, `maxNonReciprocalPrecodingMetric`,
  `reciprocalPerformsAsNonReciprocalPrecoding_iff_exists_eq_max`,
  `exists_isOptimalNonReciprocalPrecoding_of_continuous`.
- : `reciprocalPerformsAsNonReciprocalPrecoding_iff`,
  `streamRoundTripChannel_isSymm_of_roundTripChannel_isSymm`,
  `exists_streamRoundTrip_isSymm_not_roundTrip_isSymm`,
  `exists_ris_streamRoundTrip_isSymm_not_roundTrip_isSymm`,
  `reciprocalPerformsAsNonReciprocalCombiner_iff`.
- : `isSymm_fin_one`,
  `reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream`,
  `reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream_of_continuous`,
  `reciprocalPerformsAsNonReciprocalPrecoding_of_rank_le_one`,
  `reciprocalPerformsAsNonReciprocalCombiner_of_single_stream`.
- Section V (full-duplex / multi-stream strict performance gap):
  `exists_continuous_not_reciprocalPerformsAsNonReciprocal`,
  `exists_continuous_not_reciprocalPerformsAsNonReciprocalPrecoding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_30896

open scoped Matrix

/-! ### Section 1: Linear Precoding, Definition 2, Theorem 2, and Corollary 2 (Section IV) -/

section Precoding

variable {M N_R N_T K : ℕ}

/-- The $K \times K$ round-trip channel matrix
$\mathbf{F}^T \mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T \mathbf{F}$ seen by the $K$ transmitted
data streams under linear precoder $\mathbf{F} \in \mathbb{C}^{N_T \times K}$ (Figure 1(c)). -/
def streamRoundTripChannel (F : Matrix (Fin N_T) (Fin K) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Fᵀ * H_Tᵀ * Θ * H_T * F

/-- Unfolded definition of `streamRoundTripChannel`. -/
theorem streamRoundTripChannel_def (F : Matrix (Fin N_T) (Fin K) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    streamRoundTripChannel F Θ H_T = Fᵀ * H_Tᵀ * Θ * H_T * F := by
  rfl

/-- Relation between the stream round-trip channel and the antenna round-trip channel:
$\mathbf{F}^T \mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T \mathbf{F} =
\mathbf{F}^T (\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T) \mathbf{F}$. -/
theorem streamRoundTripChannel_eq_transpose_mul_roundTripChannel_mul
    (F : Matrix (Fin N_T) (Fin K) ℂ) (Θ : Matrix (Fin M) (Fin M) ℂ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    streamRoundTripChannel F Θ H_T = Fᵀ * roundTripChannel Θ H_T * F := by
  simp only [streamRoundTripChannel_def, roundTripChannel_def, Matrix.mul_assoc]

/-- Optimality of a non-reciprocal RIS and precoder pair
$(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in \mathcal{U} \times \mathcal{F}$ for metric
$g(\mathbf{F}, \mathbf{\Theta} \mathbf{H}_T \mathbf{F})$ (Section IV, lines 380–394). -/
def IsOptimalNonReciprocalPrecoding
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (Θ_star : Matrix (Fin M) (Fin M) ℂ) (F_star : Matrix (Fin N_T) (Fin K) ℂ) : Prop :=
  Θ_star ∈ nonReciprocalRIS M ∧ F_star ∈ F_set ∧
    ∀ Θ ∈ nonReciprocalRIS M, ∀ F ∈ F_set, g F (Θ * H_T * F) ≤ g F_star (Θ_star * H_T * F_star)

/-- Unfolded definition of `IsOptimalNonReciprocalPrecoding`. -/
@[simp, grind =]
theorem isOptimalNonReciprocalPrecoding_iff
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (Θ_star : Matrix (Fin M) (Fin M) ℂ) (F_star : Matrix (Fin N_T) (Fin K) ℂ) :
    IsOptimalNonReciprocalPrecoding g F_set H_T Θ_star F_star ↔
      Θ_star ∈ nonReciprocalRIS M ∧ F_star ∈ F_set ∧
        ∀ Θ ∈ nonReciprocalRIS M, ∀ F ∈ F_set,
          g F (Θ * H_T * F) ≤ g F_star (Θ_star * H_T * F_star) :=
  Iff.rfl

/-- **Definition 2 (, `\eqref{eq:perf-F}`)**: Reciprocal RIS performs as
non-reciprocal RIS in the presence of precoding when there exists a pair
$(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in \mathcal{S} \times \mathcal{F}$ achieving the maximum
of $g(\mathbf{F}, \mathbf{\Theta} \mathbf{H}_T \mathbf{F})$ over
$(\mathbf{\Theta}, \mathbf{F}) \in \mathcal{U} \times \mathcal{F}$. -/
def ReciprocalPerformsAsNonReciprocalPrecoding
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ) : Prop :=
  ∃ Θ_star ∈ reciprocalRIS M, ∃ F_star ∈ F_set,
    ∀ Θ ∈ nonReciprocalRIS M, ∀ F ∈ F_set, g F (Θ * H_T * F) ≤ g F_star (Θ_star * H_T * F_star)

/-- Unfolded definition of `ReciprocalPerformsAsNonReciprocalPrecoding`. -/
@[simp, grind =]
theorem reciprocalPerformsAsNonReciprocalPrecoding_iff_def
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T ↔
      ∃ Θ_star ∈ reciprocalRIS M, ∃ F_star ∈ F_set,
        ∀ Θ ∈ nonReciprocalRIS M, ∀ F ∈ F_set,
          g F (Θ * H_T * F) ≤ g F_star (Θ_star * H_T * F_star) :=
  Iff.rfl

/-- The supremum $\sup_{(\mathbf{\Theta}, \mathbf{F}) \in \mathcal{U} \times \mathcal{F}}
g(\mathbf{F}, \mathbf{\Theta} \mathbf{H}_T \mathbf{F})$ of the performance metric in the presence of
precoding (`\eqref{eq:perf-F}`). -/
noncomputable def maxNonReciprocalPrecodingMetric
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ) : ℝ :=
  sSup ((fun p : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin N_T) (Fin K) ℂ ↦
    g p.2 (p.1 * H_T * p.2)) '' (nonReciprocalRIS M ×ˢ F_set))

/-- Unfolded definition of `maxNonReciprocalPrecodingMetric`. -/
theorem maxNonReciprocalPrecodingMetric_def
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    maxNonReciprocalPrecodingMetric g F_set H_T =
      sSup ((fun p : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin N_T) (Fin K) ℂ ↦
        g p.2 (p.1 * H_T * p.2)) '' (nonReciprocalRIS M ×ˢ F_set)) := by
  rfl

/-- Any optimal pair $(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in \mathcal{U} \times \mathcal{F}$
attains `maxNonReciprocalPrecodingMetric g F_set H_T`. -/
theorem IsOptimalNonReciprocalPrecoding.metric_eq_maxNonReciprocalPrecodingMetric
    {g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ}
    {F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)} {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    {Θ_star : Matrix (Fin M) (Fin M) ℂ} {F_star : Matrix (Fin N_T) (Fin K) ℂ}
    (h : IsOptimalNonReciprocalPrecoding g F_set H_T Θ_star F_star) :
    g F_star (Θ_star * H_T * F_star) = maxNonReciprocalPrecodingMetric g F_set H_T := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨(Θ_star, F_star), ⟨h.1, h.2.1⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨Θ, F⟩, ⟨hΘ, hF⟩, rfl⟩
  exact h.2.2 Θ hΘ F hF

/-- Under the standing assumption (line 381) that the maximum of
$g(\mathbf{F}, \mathbf{\Theta} \mathbf{H}_T \mathbf{F})$ over $\mathcal{U} \times \mathcal{F}$ is
attained, `ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T` is equivalent to the verbatim
equation $\exists (\mathbf{\Theta}^\star, \mathbf{F}^\star) \in \mathcal{S} \times \mathcal{F},\;
g(\mathbf{F}^\star, \mathbf{\Theta}^\star \mathbf{H}_T \mathbf{F}^\star) =
\max_{\mathbf{\Theta} \in \mathcal{U}, \mathbf{F} \in \mathcal{F}}
g(\mathbf{F}, \mathbf{\Theta} \mathbf{H}_T \mathbf{F})$ of Definition 2 (`\eqref{eq:perf-F}`). -/
theorem reciprocalPerformsAsNonReciprocalPrecoding_iff_exists_eq_max
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (h_att : ∃ Θ_U F_U, IsOptimalNonReciprocalPrecoding g F_set H_T Θ_U F_U) :
    ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T ↔
      ∃ Θ_star ∈ reciprocalRIS M, ∃ F_star ∈ F_set,
        g F_star (Θ_star * H_T * F_star) = maxNonReciprocalPrecodingMetric g F_set H_T := by
  obtain ⟨Θ_U, F_U, hU⟩ := h_att
  have hmax := hU.metric_eq_maxNonReciprocalPrecodingMetric
  constructor
  · rintro ⟨Θ_S, hΘ_S, F_S, hF_S, hle⟩
    refine ⟨Θ_S, hΘ_S, F_S, hF_S, ?_⟩
    have h1 : g F_S (Θ_S * H_T * F_S) ≤ g F_U (Θ_U * H_T * F_U) :=
      hU.2.2 Θ_S (reciprocalRIS_subset_nonReciprocalRIS hΘ_S) F_S hF_S
    have h2 : g F_U (Θ_U * H_T * F_U) ≤ g F_S (Θ_S * H_T * F_S) := hle Θ_U hU.1 F_U hU.2.1
    linarith
  · rintro ⟨Θ_S, hΘ_S, F_S, hF_S, heq⟩
    refine ⟨Θ_S, hΘ_S, F_S, hF_S, fun Θ hΘ F hF ↦ ?_⟩
    rw [heq, ← hmax]
    exact hU.2.2 Θ hΘ F hF

/-- Whenever $g$ is jointly continuous and the feasible precoder set $\mathcal{F}$ is compact and
nonempty, the maximum of $g(\mathbf{F}, \mathbf{\Theta} \mathbf{H}_T \mathbf{F})$ over
$\mathcal{U} \times \mathcal{F}$ is attained (verifying the paper's remark on line 381). -/
theorem exists_isOptimalNonReciprocalPrecoding_of_continuous
    {g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ}
    (hg : Continuous fun p : Matrix (Fin N_T) (Fin K) ℂ × Matrix (Fin M) (Fin K) ℂ ↦ g p.1 p.2)
    {F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)} (hF_compact : IsCompact F_set)
    (hF_ne : F_set.Nonempty) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    ∃ Θ_star F_star, IsOptimalNonReciprocalPrecoding g F_set H_T Θ_star F_star := by
  have hcont : Continuous fun p : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin N_T) (Fin K) ℂ ↦
      g p.2 (p.1 * H_T * p.2) :=
    hg.comp (continuous_snd.prodMk
      ((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd))
  have hK : IsCompact (nonReciprocalRIS M ×ˢ F_set) :=
    isCompact_nonReciprocalRIS.prod hF_compact
  have hne : (nonReciprocalRIS M ×ˢ F_set).Nonempty :=
    nonReciprocalRIS_nonempty.prod hF_ne
  obtain ⟨⟨Θ_star, F_star⟩, ⟨hΘ_mem, hF_mem⟩, hmax⟩ :=
    hK.exists_isMaxOn hne hcont.continuousOn
  refine ⟨Θ_star, F_star, hΘ_mem, hF_mem, fun Θ hΘ F hF ↦ ?_⟩
  exact hmax (a := (Θ, F)) ⟨hΘ, hF⟩

/-- **Theorem 2**: Reciprocal RIS performs as non-reciprocal RIS in the
presence of precoding if and only if there exists an optimal pair of non-reciprocal RIS
$\mathbf{\Theta}^\star \in \mathcal{U}$ and precoder $\mathbf{F}^\star \in \mathcal{F}$ for which
the stream round-trip channel
$\mathbf{F}^{\star T} \mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T \mathbf{F}^\star$ is
symmetric. -/
theorem reciprocalPerformsAsNonReciprocalPrecoding_iff
    (g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ)
    (F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T ↔
      ∃ Θ_star F_star,
        IsOptimalNonReciprocalPrecoding g F_set H_T Θ_star F_star ∧
          (F_starᵀ * H_Tᵀ * Θ_star * H_T * F_star).IsSymm := by
  constructor
  · rintro ⟨Θ_star, hΘ_S, F_star, hF_S, hopt⟩
    refine ⟨Θ_star, F_star, ⟨reciprocalRIS_subset_nonReciprocalRIS hΘ_S, hF_S, hopt⟩, ?_⟩
    have h : F_starᵀ * H_Tᵀ * Θ_star * H_T * F_star =
        (H_T * F_star)ᵀ * Θ_star * (H_T * F_star) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h]
    exact isSymm_transpose_mul_mul_of_isSymm (isSymm_of_mem_reciprocalRIS hΘ_S) (H_T * F_star)
  · rintro ⟨Θ_U, F_star, ⟨hΘ_U, hF_star, hopt⟩, hsymm⟩
    let X : Matrix (Fin M) (Fin K) ℂ := H_T * F_star
    let Y : Matrix (Fin M) (Fin K) ℂ := Θ_U * X
    have hgram : Xᴴ * X = Yᴴ * Y :=
      (exists_mem_nonReciprocalRIS_mul_eq_iff X Y).mp ⟨Θ_U, hΘ_U, rfl⟩
    have hsymm' : (Xᵀ * Y).IsSymm := by
      dsimp only [X, Y]
      have h : (H_T * F_star)ᵀ * (Θ_U * (H_T * F_star)) =
          F_starᵀ * H_Tᵀ * Θ_U * H_T * F_star := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rwa [h]
    obtain ⟨Θ_S, hΘ_S, hmul_eq⟩ :=
      (exists_mem_reciprocalRIS_mul_eq_iff X Y).mpr ⟨hgram, hsymm'⟩
    have hmul_eq' : Θ_S * H_T * F_star = Θ_U * H_T * F_star := by
      simpa only [X, Y, Matrix.mul_assoc] using hmul_eq
    refine ⟨Θ_S, hΘ_S, F_star, hF_star, fun Θ hΘ F hF ↦ ?_⟩
    rw [hmul_eq']
    exact hopt Θ hΘ F hF

/-- Whenever the antenna round-trip channel $\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ is
symmetric, the stream round-trip channel
$\mathbf{F}^T \mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T \mathbf{F}$ is also symmetric (Section IV,
line 417). -/
theorem streamRoundTripChannel_isSymm_of_roundTripChannel_isSymm
    (F : Matrix (Fin N_T) (Fin K) ℂ) {Θ : Matrix (Fin M) (Fin M) ℂ}
    {H_T : Matrix (Fin M) (Fin N_T) ℂ} (h : (H_Tᵀ * Θ * H_T).IsSymm) :
    (Fᵀ * H_Tᵀ * Θ * H_T * F).IsSymm := by
  have heq : Fᵀ * H_Tᵀ * Θ * H_T * F = Fᵀ * (H_Tᵀ * Θ * H_T) * F := by
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact isSymm_transpose_mul_mul_of_isSymm h F

/-- Non-degenerate matrix witness that the condition in Theorem 2 is strictly weaker than that in
Theorem 1 (Section IV, line 417): there exist a non-symmetric matrix $\mathbf{M} \in
\mathbb{C}^{2 \times 2}$ and a nonzero precoder $\mathbf{F} \in \mathbb{C}^{2 \times 2}$ such that
$\mathbf{F}^T \mathbf{M} \mathbf{F}$ is nonzero and symmetric while $\mathbf{M}$ is not
symmetric. -/
theorem exists_streamRoundTrip_isSymm_not_roundTrip_isSymm :
    ∃ (M_mat F : Matrix (Fin 2) (Fin 2) ℂ),
      F ≠ 0 ∧ Fᵀ * M_mat * F ≠ 0 ∧ (Fᵀ * M_mat * F).IsSymm ∧ ¬M_mat.IsSymm := by
  let M_mat : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let F : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hF_ne : F ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F] at h00
  have hprod : Fᵀ * M_mat * F = F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M_mat, F, Matrix.mul_apply]
  refine ⟨M_mat, F, hF_ne, ?_, ?_, ?_⟩
  · rwa [hprod]
  · rw [hprod]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  · intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [M_mat] at h01

/-- Non-degenerate RIS-level witness (Section IV, line 417): for a $3$-element RIS with a full-rank
channel $\mathbf{H}_T \in \mathbb{C}^{3 \times 3}$, there exist a unitary scattering matrix
$\mathbf{\Theta} \in \mathcal{U}$ and a nonzero precoder $\mathbf{F} \in \mathbb{C}^{3 \times 2}$
such that the stream round-trip channel
$\mathbf{F}^T \mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T \mathbf{F}$ is nonzero and symmetric
while the antenna round-trip channel $\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ is not
symmetric. -/
theorem exists_ris_streamRoundTrip_isSymm_not_roundTrip_isSymm :
    ∃ (Θ : Matrix (Fin 3) (Fin 3) ℂ) (H_T : Matrix (Fin 3) (Fin 3) ℂ)
      (F : Matrix (Fin 3) (Fin 2) ℂ),
      Θ ∈ nonReciprocalRIS 3 ∧ H_T.rank = 3 ∧ F ≠ 0 ∧
      streamRoundTripChannel F Θ H_T ≠ 0 ∧
      (streamRoundTripChannel F Θ H_T).IsSymm ∧
      ¬(roundTripChannel Θ H_T).IsSymm := by
  let Θ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 2 then 1
      else if i = 2 ∧ j = 1 then -1
      else 0
  let H_T : Matrix (Fin 3) (Fin 3) ℂ := 1
  let F : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hΘ_mem : Θ ∈ nonReciprocalRIS 3 := by
    rw [mem_nonReciprocalRIS_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Θ, Matrix.mul_apply]
  have hrank : H_T.rank = 3 := by simp [H_T]
  have hF_ne : F ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [F] at h00
  have hstream : streamRoundTripChannel F Θ H_T =
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0) := by
    rw [streamRoundTripChannel_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Θ, H_T, Matrix.mul_apply]
  refine ⟨Θ, H_T, F, hΘ_mem, hrank, hF_ne, ?_, ?_, ?_⟩
  · rw [hstream]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · rw [hstream]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro h
    rw [roundTripChannel_def] at h
    have h12 := congrFun (congrFun h.eq 1) 2
    simp [Θ, H_T] at h12
    norm_num at h12

/-! #### Receiver Combiner Dual of Theorem 2 (Section IV, lines 419–420) -/

/-- Optimality of a non-reciprocal RIS and receiver combiner pair
$(\mathbf{\Theta}^\star, \mathbf{G}^\star) \in \mathcal{U} \times \mathcal{G}$ for a combiner metric
$g_{\mathrm{rx}}(\mathbf{G}, \mathbf{G} \mathbf{H}_R \mathbf{\Theta})$. -/
def IsOptimalNonReciprocalCombiner
    (g_rx : Matrix (Fin K) (Fin N_R) ℂ → Matrix (Fin K) (Fin M) ℂ → ℝ)
    (G_set : Set (Matrix (Fin K) (Fin N_R) ℂ)) (H_R : Matrix (Fin N_R) (Fin M) ℂ)
    (Θ_star : Matrix (Fin M) (Fin M) ℂ) (G_star : Matrix (Fin K) (Fin N_R) ℂ) : Prop :=
  Θ_star ∈ nonReciprocalRIS M ∧ G_star ∈ G_set ∧
    ∀ Θ ∈ nonReciprocalRIS M, ∀ G ∈ G_set,
      g_rx G (G * H_R * Θ) ≤ g_rx G_star (G_star * H_R * Θ_star)

/-- Unfolded definition of `IsOptimalNonReciprocalCombiner`. -/
@[simp, grind =]
theorem isOptimalNonReciprocalCombiner_iff
    (g_rx : Matrix (Fin K) (Fin N_R) ℂ → Matrix (Fin K) (Fin M) ℂ → ℝ)
    (G_set : Set (Matrix (Fin K) (Fin N_R) ℂ)) (H_R : Matrix (Fin N_R) (Fin M) ℂ)
    (Θ_star : Matrix (Fin M) (Fin M) ℂ) (G_star : Matrix (Fin K) (Fin N_R) ℂ) :
    IsOptimalNonReciprocalCombiner g_rx G_set H_R Θ_star G_star ↔
      Θ_star ∈ nonReciprocalRIS M ∧ G_star ∈ G_set ∧
        ∀ Θ ∈ nonReciprocalRIS M, ∀ G ∈ G_set,
          g_rx G (G * H_R * Θ) ≤ g_rx G_star (G_star * H_R * Θ_star) :=
  Iff.rfl

/-- Reciprocal RIS performs as non-reciprocal RIS in the presence of a receiver combiner
$\mathbf{G} \in \mathcal{G} \subseteq \mathbb{C}^{K \times N_R}$ when there exists a pair
$(\mathbf{\Theta}^\star, \mathbf{G}^\star) \in \mathcal{S} \times \mathcal{G}$ maximizing
$g_{\mathrm{rx}}(\mathbf{G}, \mathbf{G} \mathbf{H}_R \mathbf{\Theta})$ over
$\mathcal{U} \times \mathcal{G}$. -/
def ReciprocalPerformsAsNonReciprocalCombiner
    (g_rx : Matrix (Fin K) (Fin N_R) ℂ → Matrix (Fin K) (Fin M) ℂ → ℝ)
    (G_set : Set (Matrix (Fin K) (Fin N_R) ℂ)) (H_R : Matrix (Fin N_R) (Fin M) ℂ) : Prop :=
  ∃ Θ_star ∈ reciprocalRIS M, ∃ G_star ∈ G_set,
    ∀ Θ ∈ nonReciprocalRIS M, ∀ G ∈ G_set,
      g_rx G (G * H_R * Θ) ≤ g_rx G_star (G_star * H_R * Θ_star)

/-- Unfolded definition of `ReciprocalPerformsAsNonReciprocalCombiner`. -/
@[simp, grind =]
theorem reciprocalPerformsAsNonReciprocalCombiner_iff_def
    (g_rx : Matrix (Fin K) (Fin N_R) ℂ → Matrix (Fin K) (Fin M) ℂ → ℝ)
    (G_set : Set (Matrix (Fin K) (Fin N_R) ℂ)) (H_R : Matrix (Fin N_R) (Fin M) ℂ) :
    ReciprocalPerformsAsNonReciprocalCombiner g_rx G_set H_R ↔
      ∃ Θ_star ∈ reciprocalRIS M, ∃ G_star ∈ G_set,
        ∀ Θ ∈ nonReciprocalRIS M, ∀ G ∈ G_set,
          g_rx G (G * H_R * Θ) ≤ g_rx G_star (G_star * H_R * Θ_star) :=
  Iff.rfl

/-- Receiver combiner dual of Theorem 2 (Section IV, lines 419–420): with a receiver combiner
$\mathbf{G}^\star \in \mathbb{C}^{K \times N_R}$, reciprocal RIS performs as non-reciprocal RIS if
and only if there exists an optimal pair $(\mathbf{\Theta}^\star, \mathbf{G}^\star) \in
\mathcal{U} \times \mathcal{G}$ for which
$\mathbf{G}^\star \mathbf{H}_R \mathbf{\Theta}^\star \mathbf{H}_R^T \mathbf{G}^{\star T}$ is
symmetric. -/
theorem reciprocalPerformsAsNonReciprocalCombiner_iff
    (g_rx : Matrix (Fin K) (Fin N_R) ℂ → Matrix (Fin K) (Fin M) ℂ → ℝ)
    (G_set : Set (Matrix (Fin K) (Fin N_R) ℂ)) (H_R : Matrix (Fin N_R) (Fin M) ℂ) :
    ReciprocalPerformsAsNonReciprocalCombiner g_rx G_set H_R ↔
      ∃ Θ_star G_star,
        IsOptimalNonReciprocalCombiner g_rx G_set H_R Θ_star G_star ∧
          (G_star * H_R * Θ_star * H_Rᵀ * G_starᵀ).IsSymm := by
  let g : Matrix (Fin N_R) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ :=
    fun F Y ↦ g_rx Fᵀ Yᵀ
  let F_set : Set (Matrix (Fin N_R) (Fin K) ℂ) := {F | Fᵀ ∈ G_set}
  have hrel : ReciprocalPerformsAsNonReciprocalCombiner g_rx G_set H_R ↔
      ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_Rᵀ := by
    constructor
    · rintro ⟨Θ_star, hΘ_S, G_star, hG_S, hopt⟩
      refine ⟨Θ_starᵀ, transpose_mem_reciprocalRIS_iff.mpr hΘ_S, G_starᵀ, ?_, fun Θ hΘ F hF ↦ ?_⟩
      · simpa [F_set] using hG_S
      · simpa [g, Matrix.transpose_mul, Matrix.mul_assoc] using
          hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ) Fᵀ hF
    · rintro ⟨Θ_star, hΘ_S, F_star, hF_S, hopt⟩
      refine ⟨Θ_starᵀ, transpose_mem_reciprocalRIS_iff.mpr hΘ_S, F_starᵀ, hF_S,
        fun Θ hΘ G hG ↦ ?_⟩
      simpa [g, Matrix.transpose_mul, Matrix.mul_assoc] using
        hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ) Gᵀ (by simpa [F_set] using hG)
  rw [hrel, reciprocalPerformsAsNonReciprocalPrecoding_iff]
  constructor
  · rintro ⟨Θ_star, F_star, ⟨hΘ_U, hF_S, hopt⟩, hsymm⟩
    refine ⟨Θ_starᵀ, F_starᵀ,
      ⟨transpose_mem_nonReciprocalRIS_iff.mpr hΘ_U, hF_S, fun Θ hΘ G hG ↦ ?_⟩, ?_⟩
    · simpa [g, Matrix.transpose_mul, Matrix.mul_assoc] using
        hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ) Gᵀ (by simpa [F_set] using hG)
    · rw [Matrix.IsSymm] at hsymm ⊢
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hsymm.symm
  · rintro ⟨Θ_star, G_star, ⟨hΘ_U, hG_S, hopt⟩, hsymm⟩
    refine ⟨Θ_starᵀ, G_starᵀ,
      ⟨transpose_mem_nonReciprocalRIS_iff.mpr hΘ_U, by simpa [F_set] using hG_S,
        fun Θ hΘ F hF ↦ ?_⟩, ?_⟩
    · simpa [g, Matrix.transpose_mul, Matrix.mul_assoc] using
        hopt Θᵀ (transpose_mem_nonReciprocalRIS_iff.mpr hΘ) Fᵀ hF
    · rw [Matrix.IsSymm] at hsymm ⊢
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hsymm.symm

/-! #### Single-Stream Transmission and Corollary 2 -/

/-- Every $1 \times 1$ matrix is symmetric, since
$\mathbf{F}^{\star T} \mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T \mathbf{F}^\star$ is a
scalar for $K = 1$ (proof of Corollary 2, line 428). -/
theorem isSymm_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) : A.IsSymm := by
  ext i j
  fin_cases i; fin_cases j
  rfl

/-- **Corollary 2**: If single-stream transmission ($K = 1$) is optimal with
non-reciprocal RIS (i.e., an optimal pair $(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in
\mathcal{U} \times \mathcal{F}$ exists for $K = 1$), then reciprocal RIS performs as non-reciprocal
RIS in the presence of precoding. -/
theorem reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream
    {g : Matrix (Fin N_T) (Fin 1) ℂ → Matrix (Fin M) (Fin 1) ℂ → ℝ}
    {F_set : Set (Matrix (Fin N_T) (Fin 1) ℂ)} {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_att : ∃ Θ_star F_star, IsOptimalNonReciprocalPrecoding g F_set H_T Θ_star F_star) :
    ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T := by
  rw [reciprocalPerformsAsNonReciprocalPrecoding_iff]
  obtain ⟨Θ_star, F_star, hopt⟩ := h_att
  exact ⟨Θ_star, F_star, hopt, isSymm_fin_one _⟩

/-- **Corollary 2 for continuous metrics on compact precoder sets**: For
single-stream transmission ($K = 1$), whenever $g$ is jointly continuous and the feasible precoder
set $\mathcal{F} \subseteq \mathbb{C}^{N_T \times 1}$ is compact and nonempty, reciprocal RIS
performs as non-reciprocal RIS in the presence of precoding. -/
theorem reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream_of_continuous
    {g : Matrix (Fin N_T) (Fin 1) ℂ → Matrix (Fin M) (Fin 1) ℂ → ℝ}
    (hg : Continuous fun p : Matrix (Fin N_T) (Fin 1) ℂ × Matrix (Fin M) (Fin 1) ℂ ↦ g p.1 p.2)
    {F_set : Set (Matrix (Fin N_T) (Fin 1) ℂ)} (hF_compact : IsCompact F_set)
    (hF_ne : F_set.Nonempty) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T :=
  reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream
    (exists_isOptimalNonReciprocalPrecoding_of_continuous hg hF_compact hF_ne H_T)

/-- **Corollary 2 (general $K$-stream rank-one optimal precoder form, ,
lines 425 and 431–434)**: In a general $K$-stream system ($\mathcal{F} \subseteq
\mathbb{C}^{N_T \times K}$), if single-stream transmission is optimal with non-reciprocal RIS in the
sense that there exists an optimal pair $(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in
\mathcal{U} \times \mathcal{F}$ with $\mathrm{rank}(\mathbf{F}^\star) \le 1$, then reciprocal RIS
performs as non-reciprocal RIS. -/
theorem reciprocalPerformsAsNonReciprocalPrecoding_of_rank_le_one
    {g : Matrix (Fin N_T) (Fin K) ℂ → Matrix (Fin M) (Fin K) ℂ → ℝ}
    {F_set : Set (Matrix (Fin N_T) (Fin K) ℂ)} {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    (h_single : ∃ Θ_star F_star,
      IsOptimalNonReciprocalPrecoding g F_set H_T Θ_star F_star ∧ F_star.rank ≤ 1) :
    ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T := by
  rw [reciprocalPerformsAsNonReciprocalPrecoding_iff]
  obtain ⟨Θ_star, F_star, hopt, hrank⟩ := h_single
  have hHF_rank : (H_T * F_star).rank ≤ 1 := (Matrix.rank_mul_le_right H_T F_star).trans hrank
  have hsymm : (F_starᵀ * H_Tᵀ * Θ_star * H_T * F_star).IsSymm := by
    have heq : F_starᵀ * H_Tᵀ * Θ_star * H_T * F_star =
        (H_T * F_star)ᵀ * Θ_star * (H_T * F_star) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [heq]
    exact roundTripChannel_isSymm_of_rank_le_one hHF_rank Θ_star
  exact ⟨Θ_star, F_star, hopt, hsymm⟩

/-- Receiver combiner single-stream specialization ($K = 1$): if an optimal non-reciprocal RIS and
single-stream combiner pair $(\mathbf{\Theta}^\star, \mathbf{G}^\star)$ exists, then reciprocal
RIS performs as non-reciprocal RIS. -/
theorem reciprocalPerformsAsNonReciprocalCombiner_of_single_stream
    {g_rx : Matrix (Fin 1) (Fin N_R) ℂ → Matrix (Fin 1) (Fin M) ℂ → ℝ}
    {G_set : Set (Matrix (Fin 1) (Fin N_R) ℂ)} {H_R : Matrix (Fin N_R) (Fin M) ℂ}
    (h_att : ∃ Θ_star G_star, IsOptimalNonReciprocalCombiner g_rx G_set H_R Θ_star G_star) :
    ReciprocalPerformsAsNonReciprocalCombiner g_rx G_set H_R := by
  rw [reciprocalPerformsAsNonReciprocalCombiner_iff]
  obtain ⟨Θ_star, G_star, hopt⟩ := h_att
  exact ⟨Θ_star, G_star, hopt, isSymm_fin_one _⟩

end Precoding

/-! ### Section 2: Strict Performance Gap When Round-Trip Reciprocity Is Broken (Section V) -/

section StrictPerformanceGap

/-- Intended-domain non-vacuity and separation theorem (Section V, lines 446–450): for a two-element
RIS ($M = 2$) and two transmitting antennas ($N_T = 2$), there exist a full-rank channel
$\mathbf{H}_T \in \mathbb{C}^{2 \times 2}$ and a continuous performance metric
$f : \mathbb{C}^{2 \times 2} \to \mathbb{R}$ (modeling directional reflection where antenna $0$
must reflect to index $1$ with weight $+1$ and antenna $1$ to index $0$ with opposite sign $-1$)
such that:
1. The maximum of $f(\mathbf{\Theta} \mathbf{H}_T)$ over non-reciprocal RIS $\mathcal{U}$ is
   attained (`∃ Θ_star, IsOptimalNonReciprocal f H_T Θ_star`),
2. Every optimal non-reciprocal RIS breaks the symmetry of the round-trip channel
   $\mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T$, and
3. Reciprocal RIS cannot perform as non-reciprocal RIS
   (`¬ReciprocalPerformsAsNonReciprocal f H_T`). -/
theorem exists_continuous_not_reciprocalPerformsAsNonReciprocal :
    ∃ (f : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (H_T : Matrix (Fin 2) (Fin 2) ℂ),
      Continuous f ∧
      H_T.rank = 2 ∧
      (∃ Θ_star, IsOptimalNonReciprocal f H_T Θ_star) ∧
      ¬ReciprocalPerformsAsNonReciprocal f H_T := by
  let H_T : Matrix (Fin 2) (Fin 2) ℂ := 1
  let f : Matrix (Fin 2) (Fin 2) ℂ → ℝ := fun Y ↦ (Y 0 1).re - (Y 1 0).re
  have hf_cont : Continuous f := by
    refine Continuous.sub ?_ ?_
    · exact Complex.continuous_re.comp ((continuous_apply 1).comp (continuous_apply 0))
    · exact Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_apply 1))
  have hrank : H_T.rank = 2 := by
    simp [H_T]
  let Θ₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hΘ₀_mem : Θ₀ ∈ nonReciprocalRIS 2 := by
    rw [mem_nonReciprocalRIS_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Θ₀, Matrix.mul_apply]
  have hf_Θ₀ : f (Θ₀ * H_T) = 2 := by
    simp [f, Θ₀, H_T]
    norm_num
  have h_opt : IsOptimalNonReciprocal f H_T Θ₀ := by
    rw [isOptimalNonReciprocal_iff]
    refine ⟨hΘ₀_mem, fun Θ hΘ ↦ ?_⟩
    rw [hf_Θ₀]
    have h01 : (Θ 0 1).re ≤ ‖Θ 0 1‖ := Complex.re_le_norm (Θ 0 1)
    have h10 : -(Θ 1 0).re ≤ ‖Θ 1 0‖ := by
      have := Complex.abs_re_le_norm (Θ 1 0)
      exact (neg_le_abs _).trans this
    have hb01 : ‖Θ 0 1‖ ≤ 1 := norm_entry_le_one_of_mem_nonReciprocalRIS hΘ 0 1
    have hb10 : ‖Θ 1 0‖ ≤ 1 := norm_entry_le_one_of_mem_nonReciprocalRIS hΘ 1 0
    simp only [f, H_T, Matrix.mul_one]
    linarith
  have hnot_rec : ¬ReciprocalPerformsAsNonReciprocal f H_T := by
    rw [reciprocalPerformsAsNonReciprocal_iff_def]
    rintro ⟨Θ_S, hΘ_S, hle⟩
    have hge : 2 ≤ f (Θ_S * H_T) := by
      rw [← hf_Θ₀]
      exact hle Θ₀ hΘ₀_mem
    have hsymm : Θ_S 1 0 = Θ_S 0 1 :=
      congrFun (congrFun (isSymm_of_mem_reciprocalRIS hΘ_S).eq 0) 1
    have hf_S : f (Θ_S * H_T) = 0 := by
      simp [f, H_T, hsymm]
    linarith
  exact ⟨f, H_T, hf_cont, hrank, ⟨Θ₀, h_opt⟩, hnot_rec⟩

/-- Multi-stream ($K = 2$) strict separation witness in the precoding setting (Sections IV–V):
there exist a jointly continuous metric $g$, a compact nonempty feasible precoder set
$\mathcal{F} \subseteq \mathbb{C}^{2 \times 2}$, and a full-rank channel
$\mathbf{H}_T \in \mathbb{C}^{2 \times 2}$ such that an optimal non-reciprocal RIS and precoder
pair exists, yet reciprocal RIS cannot perform as non-reciprocal RIS in the presence of
precoding. -/
theorem exists_continuous_not_reciprocalPerformsAsNonReciprocalPrecoding :
    ∃ (g : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℝ)
      (F_set : Set (Matrix (Fin 2) (Fin 2) ℂ)) (H_T : Matrix (Fin 2) (Fin 2) ℂ),
      (Continuous fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ g p.1 p.2) ∧
      IsCompact F_set ∧ F_set.Nonempty ∧ H_T.rank = 2 ∧
      (∃ Θ_star F_star, IsOptimalNonReciprocalPrecoding g F_set H_T Θ_star F_star) ∧
      ¬ReciprocalPerformsAsNonReciprocalPrecoding g F_set H_T := by
  obtain ⟨f, H_T, hf_cont, hrank, ⟨Θ₀, hΘ₀_opt⟩, hnot_rec⟩ :=
    exists_continuous_not_reciprocalPerformsAsNonReciprocal
  obtain ⟨hΘ₀_mem, hΘ₀_max⟩ := (isOptimalNonReciprocal_iff _ _ _).mp hΘ₀_opt
  let g : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℝ := fun _ Y ↦ f Y
  let F_set : Set (Matrix (Fin 2) (Fin 2) ℂ) := {1}
  refine ⟨g, F_set, H_T, hf_cont.comp continuous_snd, isCompact_singleton,
    Set.singleton_nonempty 1, hrank, ?_, ?_⟩
  · refine ⟨Θ₀, 1, hΘ₀_mem, rfl, fun Θ hΘ F hF ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hF]
    simpa [g] using hΘ₀_max Θ hΘ
  · rintro ⟨Θ_S, hΘ_S, F_S, hF_S, hopt⟩
    rw [Set.mem_singleton_iff.mp hF_S] at hopt
    refine hnot_rec ((reciprocalPerformsAsNonReciprocal_iff_def _ _).mpr
      ⟨Θ_S, hΘ_S, fun Θ hΘ ↦ ?_⟩)
    simpa [g] using hopt Θ hΘ 1 rfl

end StrictPerformanceGap

end Papers.arxiv_2610_30896
