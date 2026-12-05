module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2609_23004.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Projections, Propagation, Quasi-Locality, and Roe / Quasi-Local Algebras

This module formalizes orthogonal projections $P_U$ and $P_u$, rank bounds, propagation, local
compactness, $(\varepsilon, R)$-quasi-locality, Lemma 2.5 (`lem:composition of quasi-lcoal`), the
Roe algebra $C^*(X; \mathcal{H}_0)$, and the quasi-local algebra $C^*_q(X; \mathcal{H}_0)$ from
Jiawen Zhang and Jingming Zhu, *Quantitative decomposition and approximation for quasi-local
operators* (`arXiv:2609.23004`).

## Main definitions and results

* `Papers.arxiv_2609_23004.subspaceProj`, `Papers.arxiv_2609_23004.rankOneProj`:
  orthogonal projections $P_U$ and $P_u$ on $\ell^2(X; \mathcal{H}_0)$.
* `Papers.arxiv_2609_23004.HasRankLE`, `Papers.arxiv_2609_23004.HasRank`,
  `Papers.arxiv_2609_23004.HasLocalRankAtMostOne`: finite-rank and local-rank predicates.
* `Papers.arxiv_2609_23004.HasPropagationLE`, `Papers.arxiv_2609_23004.HasFinitePropagation`,
  `Papers.arxiv_2609_23004.IsLocallyCompact`: finite propagation and local compactness.
* `Papers.arxiv_2609_23004.IsQuasiLocalAt`, `Papers.arxiv_2609_23004.IsQuasiLocal`,
  `Papers.arxiv_2609_23004.isQuasiLocalAt_comp`: $(\varepsilon, R)$-quasi-locality,
  quasi-locality, and Lemma 2.5 (`lem:composition of quasi-lcoal`).
* `Papers.arxiv_2609_23004.roeAlgebra`, `Papers.arxiv_2609_23004.quasiLocalAlgebra`,
  `Papers.arxiv_2609_23004.roeAlgebra_subset_quasiLocalAlgebra`: $C^*(X; \mathcal{H}_0)
  \subseteq C^*_q(X; \mathcal{H}_0)$.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Orthogonal Projections $P_U$ and $P_u$ -/

section Projections

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [CompleteSpace H₀]

/-- The orthogonal projection $P_U \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ onto a subspace
$U \subseteq \ell^2(X; \mathcal{H}_0)$ (`Quantitative_decomposition.tex`, line 221). -/
noncomputable abbrev subspaceProj (U : Submodule ℂ (Ell2 X H₀)) [U.HasOrthogonalProjection] :
    Ell2 X H₀ →L[ℂ] Ell2 X H₀ :=
  U.starProjection

/-- The rank-one orthogonal projection $P_u \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ onto
$\mathbb{C} u$ (`Quantitative_decomposition.tex`, line 282). -/
noncomputable def rankOneProj (u : Ell2 X H₀) : Ell2 X H₀ →L[ℂ] Ell2 X H₀ :=
  (ℂ ∙ u).starProjection

omit [CompleteSpace H₀] in
lemma rankOneProj_def (u : Ell2 X H₀) :
    rankOneProj u = (ℂ ∙ u).starProjection := by rfl

omit [CompleteSpace H₀] in
theorem rankOneProj_apply (u v : Ell2 X H₀) :
    rankOneProj u v = (⟪u, v⟫_ℂ / ((‖u‖ ^ 2 : ℝ) : ℂ)) • u :=
  Submodule.starProjection_singleton (𝕜 := ℂ) (v := u) v

omit [CompleteSpace H₀] in
theorem rankOneProj_apply_of_norm_eq_one {u : Ell2 X H₀} (hu : ‖u‖ = 1) (v : Ell2 X H₀) :
    rankOneProj u v = ⟪u, v⟫_ℂ • u := by
  rw [rankOneProj_apply, hu, one_pow, Complex.ofReal_one, div_one]

omit [CompleteSpace H₀] in
@[simp]
theorem rankOneProj_self (u : Ell2 X H₀) :
    rankOneProj u u = u :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self u)

omit [CompleteSpace H₀] in
theorem norm_rankOneProj_le (u : Ell2 X H₀) :
    ‖rankOneProj u‖ ≤ 1 :=
  Submodule.starProjection_norm_le (ℂ ∙ u)

@[simp]
theorem adjoint_rankOneProj (u : Ell2 X H₀) :
    (rankOneProj u).adjoint = rankOneProj u := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  simp only [rankOneProj_apply, inner_smul_left, inner_smul_right]
  rw [map_div₀, inner_conj_symm, Complex.conj_ofReal]
  ring

@[simp]
theorem star_rankOneProj (u : Ell2 X H₀) :
    star (rankOneProj u) = rankOneProj u :=
  adjoint_rankOneProj u

omit [CompleteSpace H₀] in
/-- For a unit vector $u \in \ell^2(X; \mathcal{H}_0)$ and subsets $A, B \subseteq X$,
$\|\chi_A P_u \chi_B\| = \|u_A\| \cdot \|u_B\|$ (`Quantitative_decomposition.tex`, line 290). -/
theorem norm_indicatorProj_comp_rankOneProj_comp_indicatorProj {u : Ell2 X H₀} (hu : ‖u‖ = 1)
    (A B : Set X) :
    ‖(indicatorProj A).comp ((rankOneProj u).comp (indicatorProj B))‖ =
      ‖indicatorProj A u‖ * ‖indicatorProj B u‖ := by
  let T := (indicatorProj A).comp ((rankOneProj u).comp (indicatorProj B))
  have hT : ∀ v : Ell2 X H₀, T v = ⟪indicatorProj B u, v⟫_ℂ • indicatorProj A u := fun v ↦ by
    dsimp [T]
    rw [rankOneProj_apply_of_norm_eq_one hu, inner_indicatorProj_left, map_smul]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound T
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ ?_
    rw [hT v, norm_smul]
    calc
      ‖⟪indicatorProj B u, v⟫_ℂ‖ * ‖indicatorProj A u‖
          ≤ (‖indicatorProj B u‖ * ‖v‖) * ‖indicatorProj A u‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖indicatorProj A u‖ * ‖indicatorProj B u‖ * ‖v‖ := by ring
  · by_cases hB : ‖indicatorProj B u‖ = 0
    · simp [hB]
    · have hle := T.le_opNorm (indicatorProj B u)
      rw [hT (indicatorProj B u), inner_self_eq_norm_sq_to_K, norm_smul] at hle
      have hnorm : ‖((‖indicatorProj B u‖ : ℂ) ^ 2)‖ = ‖indicatorProj B u‖ ^ 2 := by
        simp [sq]
      change ‖((‖indicatorProj B u‖ : ℂ) ^ 2)‖ * ‖indicatorProj A u‖ ≤
        ‖T‖ * ‖indicatorProj B u‖ at hle
      rw [hnorm] at hle
      have hpos : 0 < ‖indicatorProj B u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB)
      nlinarith

omit [CompleteSpace H₀] in
/-- For a unit vector $u \in \ell^2(X; \mathcal{H}_0)$ and $A \subseteq X$,
$\|\chi_A P_u\| = \|u_A\|$. -/
theorem norm_indicatorProj_comp_rankOneProj {u : Ell2 X H₀} (hu : ‖u‖ = 1) (A : Set X) :
    ‖(indicatorProj A).comp (rankOneProj u)‖ = ‖indicatorProj A u‖ := by
  have h := norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu A Set.univ
  simpa [hu] using h

end Projections

/-! ## Rank and Local Compactness -/

section RankAndCompact

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

/-- An operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ has **rank at most $M$** if its range
is finite-dimensional of dimension at most $M$ (`Quantitative_decomposition.tex`, line 176). -/
def HasRankLE (M : ℕ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  FiniteDimensional ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ∧
    Module.finrank ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ≤ M

lemma hasRankLE_def (M : ℕ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasRankLE M T =
      (FiniteDimensional ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ∧
        Module.finrank ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ≤ M) := by rfl

@[simp]
theorem hasRankLE_iff (M : ℕ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasRankLE M T ↔
      FiniteDimensional ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ∧
        Module.finrank ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ≤ M := by rfl

/-- An operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ has **rank $M$** if its range is
finite-dimensional of dimension exactly $M$ (`Quantitative_decomposition.tex`, line 176). -/
def HasRank (M : ℕ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  FiniteDimensional ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ∧
    Module.finrank ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) = M

lemma hasRank_def (M : ℕ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasRank M T =
      (FiniteDimensional ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ∧
        Module.finrank ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) = M) := by rfl

@[simp]
theorem hasRank_iff (M : ℕ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasRank M T ↔
      FiniteDimensional ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) ∧
        Module.finrank ℂ (LinearMap.range (T : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) = M := by rfl

theorem HasRank.hasRankLE {M : ℕ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hT : HasRank M T) :
    HasRankLE M T :=
  ⟨hT.1, hT.2.le⟩

theorem hasRankLE_zero :
    HasRankLE 0 (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) := by
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    infer_instance
  · rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]

theorem hasRankLE_one_comp_rankOneProj
    (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) (u : Ell2 X H₀) :
    HasRankLE 1 (T.comp (rankOneProj u)) := by
  have hle : LinearMap.range ((T.comp (rankOneProj u) : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
      Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀) ≤ ℂ ∙ T u := by
    rintro _ ⟨v, rfl⟩
    change T (rankOneProj u v) ∈ ℂ ∙ T u
    rw [rankOneProj_apply, map_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hfg : (ℂ ∙ T u).FG := Submodule.fg_span_singleton (T u)
  have : FiniteDimensional ℂ (ℂ ∙ T u) := Module.Finite.iff_fg.mpr hfg
  have : FiniteDimensional ℂ (LinearMap.range ((T.comp (rankOneProj u) :
      Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Ell2 X H₀ →ₗ[ℂ] Ell2 X H₀)) :=
    Submodule.finiteDimensional_of_le hle
  refine ⟨inferInstance, (Submodule.finrank_mono hle).trans ?_⟩
  by_cases hTu : T u = 0
  · rw [hTu, Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton hTu]

/-- An operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ is **locally compact** if $T_{x, y}$
is a compact operator on $\mathcal{H}_0$ for each $x, y \in X$
(`Quantitative_decomposition.tex`, line 163). -/
def IsLocallyCompact (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  ∀ x y : X, IsCompactOperator (matrixEntry T x y)

lemma isLocallyCompact_def (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    IsLocallyCompact T = (∀ x y : X, IsCompactOperator (matrixEntry T x y)) := by rfl

@[simp]
theorem isLocallyCompact_iff (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    IsLocallyCompact T ↔ ∀ x y : X, IsCompactOperator (matrixEntry T x y) := by rfl

theorem isLocallyCompact_zero :
    IsLocallyCompact (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) := fun x y ↦ by
  rw [matrixEntry_zero]
  exact isCompactOperator_zero

theorem IsLocallyCompact.add {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsLocallyCompact T) (hS : IsLocallyCompact S) :
    IsLocallyCompact (T + S) := fun x y ↦ by
  rw [matrixEntry_add]
  exact (hT x y).add (hS x y)

theorem IsLocallyCompact.smul (c : ℂ) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsLocallyCompact T) : IsLocallyCompact (c • T) := fun x y ↦ by
  rw [matrixEntry_smul]
  exact (hT x y).smul c

theorem IsLocallyCompact.sum {ι : Type*} (s : Finset ι)
    (T : ι → Ell2 X H₀ →L[ℂ] Ell2 X H₀) (hT : ∀ i ∈ s, IsLocallyCompact (T i)) :
    IsLocallyCompact (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocallyCompact_zero (X := X) (H₀ := H₀)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))

/-- An operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ has **rank locally at most one** if
$\mathrm{rank}(T_{x, y}) \le 1$ for each $x, y \in X$ (`Quantitative_decomposition.tex`, line 499).
-/
def HasLocalRankAtMostOne (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  ∀ x y : X,
    FiniteDimensional ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) ∧
      Module.finrank ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) ≤ 1

lemma hasLocalRankAtMostOne_def (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasLocalRankAtMostOne T =
      (∀ x y : X,
        FiniteDimensional ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) ∧
          Module.finrank ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) ≤ 1) := by rfl

@[simp]
theorem hasLocalRankAtMostOne_iff (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasLocalRankAtMostOne T ↔
      ∀ x y : X,
        FiniteDimensional ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) ∧
          Module.finrank ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) ≤ 1 := by rfl

theorem hasLocalRankAtMostOne_zero :
    HasLocalRankAtMostOne (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) := fun x y ↦ by
  rw [matrixEntry_zero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  exact ⟨inferInstance, by simp⟩

theorem HasLocalRankAtMostOne.smul (c : ℂ) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasLocalRankAtMostOne T) : HasLocalRankAtMostOne (c • T) := fun x y ↦ by
  rw [matrixEntry_smul]
  have hle : LinearMap.range ((c • matrixEntry T x y : H₀ →L[ℂ] H₀) : H₀ →ₗ[ℂ] H₀) ≤
      LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀) := by
    rintro _ ⟨v, rfl⟩
    change c • matrixEntry T x y v ∈ LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)
    exact Submodule.smul_mem _ c ⟨v, rfl⟩
  have := (hT x y).1
  have : FiniteDimensional ℂ
      (LinearMap.range ((c • matrixEntry T x y : H₀ →L[ℂ] H₀) : H₀ →ₗ[ℂ] H₀)) :=
    Submodule.finiteDimensional_of_le hle
  exact ⟨inferInstance, (Submodule.finrank_mono hle).trans (hT x y).2⟩

theorem HasLocalRankAtMostOne.isLocallyCompact {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasLocalRankAtMostOne T) : IsLocallyCompact T := fun x y ↦ by
  have : FiniteDimensional ℂ (LinearMap.range (matrixEntry T x y : H₀ →ₗ[ℂ] H₀)) := (hT x y).1
  exact LinearMap.HasFiniteRange.isCompactOperator
    (LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp inferInstance))

/-- Every operator on $\ell^2(X; \mathbb{C})$ has rank locally at most one. -/
theorem hasLocalRankAtMostOne_complex (T : Ell2 X ℂ →L[ℂ] Ell2 X ℂ) :
    HasLocalRankAtMostOne T := fun _ _ ↦
  ⟨inferInstance, (Submodule.finrank_le _).trans_eq (Module.finrank_self ℂ)⟩

end RankAndCompact

/-! ## Propagation, Quasi-Locality, and Roe / Quasi-Local Algebras -/

section MetricOperators

variable {X : Type u} [PseudoMetricSpace X] {H₀ : Type v} [NormedAddCommGroup H₀]
  [InnerProductSpace ℂ H₀]

/-- An operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ has **propagation at most $R$**
($\mathrm{prop}(T) \le R$) if $R \ge 0$ and $T_{x, y} = 0$ whenever $d(x, y) > R$
(`Quantitative_decomposition.tex`, line 163). -/
def HasPropagationLE (R : ℝ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  0 ≤ R ∧ ∀ x y : X, R < dist x y → matrixEntry T x y = 0

lemma hasPropagationLE_def (R : ℝ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasPropagationLE R T =
      (0 ≤ R ∧ ∀ x y : X, R < dist x y → matrixEntry T x y = 0) := by rfl

@[simp]
theorem hasPropagationLE_iff (R : ℝ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasPropagationLE R T ↔
      0 ≤ R ∧ ∀ x y : X, R < dist x y → matrixEntry T x y = 0 := by rfl

theorem HasPropagationLE.mono {R₁ R₂ : ℝ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasPropagationLE R₁ T) (hR : R₁ ≤ R₂) : HasPropagationLE R₂ T :=
  ⟨hT.1.trans hR, fun x y hxy ↦ hT.2 x y (lt_of_le_of_lt hR hxy)⟩

theorem hasPropagationLE_zero (R : ℝ) (hR : 0 ≤ R) :
    HasPropagationLE R (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :=
  ⟨hR, fun x y _ ↦ matrixEntry_zero x y⟩

theorem HasPropagationLE.add {R : ℝ} {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasPropagationLE R T) (hS : HasPropagationLE R S) :
    HasPropagationLE R (T + S) :=
  ⟨hT.1, fun x y hxy ↦ by rw [matrixEntry_add, hT.2 x y hxy, hS.2 x y hxy, add_zero]⟩

theorem HasPropagationLE.smul {R : ℝ} (c : ℂ) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasPropagationLE R T) : HasPropagationLE R (c • T) :=
  ⟨hT.1, fun x y hxy ↦ by rw [matrixEntry_smul, hT.2 x y hxy, smul_zero]⟩

/-- An operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ has **finite propagation** if
$\mathrm{prop}(T) \le R$ for some $R \ge 0$ (`Quantitative_decomposition.tex`, line 163). -/
def HasFinitePropagation (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  ∃ R : ℝ, HasPropagationLE R T

lemma hasFinitePropagation_def (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasFinitePropagation T = (∃ R : ℝ, HasPropagationLE R T) := by rfl

@[simp]
theorem hasFinitePropagation_iff (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    HasFinitePropagation T ↔ ∃ R : ℝ, HasPropagationLE R T := by rfl

theorem HasPropagationLE.hasFinitePropagation {R : ℝ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasPropagationLE R T) : HasFinitePropagation T :=
  ⟨R, hT⟩

theorem hasFinitePropagation_zero :
    HasFinitePropagation (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :=
  ⟨0, hasPropagationLE_zero 0 le_rfl⟩

theorem HasFinitePropagation.add {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasFinitePropagation T) (hS : HasFinitePropagation S) :
    HasFinitePropagation (T + S) := by
  rcases hT with ⟨R₁, hR₁⟩
  rcases hS with ⟨R₂, hR₂⟩
  exact ⟨max R₁ R₂, (hR₁.mono (le_max_left _ _)).add (hR₂.mono (le_max_right _ _))⟩

theorem HasFinitePropagation.sum {ι : Type*} (s : Finset ι)
    (T : ι → Ell2 X H₀ →L[ℂ] Ell2 X H₀) (hT : ∀ i ∈ s, HasFinitePropagation (T i)) :
    HasFinitePropagation (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFinitePropagation_zero (X := X) (H₀ := H₀)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hT i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))

/-- Given $\varepsilon, R > 0$, an operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ is
**$(\varepsilon, R)$-quasi-local** if for any $A, B \subseteq X$ with $d(A, B) > R$,
$\|\chi_A T \chi_B\| < \varepsilon$ (`Quantitative_decomposition.tex`, line 165). -/
def IsQuasiLocalAt (ε R : ℝ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  ∀ A B : Set X, SetSeparatedGt R A B →
    ‖(indicatorProj A).comp (T.comp (indicatorProj B))‖ < ε

lemma isQuasiLocalAt_def (ε R : ℝ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    IsQuasiLocalAt ε R T =
      (∀ A B : Set X, SetSeparatedGt R A B →
        ‖(indicatorProj A).comp (T.comp (indicatorProj B))‖ < ε) := by rfl

@[simp]
theorem isQuasiLocalAt_iff (ε R : ℝ) (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    IsQuasiLocalAt ε R T ↔
      ∀ A B : Set X, SetSeparatedGt R A B →
        ‖(indicatorProj A).comp (T.comp (indicatorProj B))‖ < ε := by rfl

theorem IsQuasiLocalAt.mono {ε₁ ε₂ R₁ R₂ : ℝ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε₁ R₁ T) (hε : ε₁ ≤ ε₂) (hR : R₁ ≤ R₂) :
    IsQuasiLocalAt ε₂ R₂ T := fun A B hAB ↦
  (hT A B (hAB.of_le hR)).trans_le hε

theorem isQuasiLocalAt_of_norm_lt {ε : ℝ} (R : ℝ) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : ‖T‖ < ε) : IsQuasiLocalAt ε R T := fun A B _ ↦ by
  calc
    ‖(indicatorProj A).comp (T.comp (indicatorProj B))‖
        ≤ ‖(indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ *
          (‖T‖ * ‖(indicatorProj B : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖T‖ * 1) :=
      mul_le_mul (norm_indicatorProj_le A)
        (mul_le_mul_of_nonneg_left (norm_indicatorProj_le B) (norm_nonneg T))
        (mul_nonneg (norm_nonneg T) (norm_nonneg _)) zero_le_one
    _ = ‖T‖ := by ring
    _ < ε := hT

theorem isQuasiLocalAt_zero {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    IsQuasiLocalAt ε R (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :=
  isQuasiLocalAt_of_norm_lt R (by simpa)

theorem IsQuasiLocalAt.add {ε₁ ε₂ R : ℝ} {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε₁ R T) (hS : IsQuasiLocalAt ε₂ R S) :
    IsQuasiLocalAt (ε₁ + ε₂) R (T + S) := fun A B hAB ↦ by
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  exact (norm_add_le _ _).trans_lt (add_lt_add (hT A B hAB) (hS A B hAB))

theorem IsQuasiLocalAt.sub {ε₁ ε₂ R : ℝ} {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε₁ R T) (hS : IsQuasiLocalAt ε₂ R S) :
    IsQuasiLocalAt (ε₁ + ε₂) R (T - S) := fun A B hAB ↦ by
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  exact (norm_sub_le _ _).trans_lt (add_lt_add (hT A B hAB) (hS A B hAB))

theorem IsQuasiLocalAt.star_op [CompleteSpace H₀] {ε R : ℝ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε R T) : IsQuasiLocalAt ε R (star T) := fun A B hAB ↦ by
  have heq : (indicatorProj A).comp ((star T).comp (indicatorProj B)) =
      star ((indicatorProj B).comp (T.comp (indicatorProj A))) := by
    change indicatorProj A * (star T * indicatorProj B) =
      star (indicatorProj B * (T * indicatorProj A))
    rw [star_mul, star_mul, star_indicatorProj, star_indicatorProj, mul_assoc]
  rw [heq, norm_star]
  exact hT B A hAB.symm

theorem IsQuasiLocalAt.indicatorProj_comp {ε R : ℝ} {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε R T) (Y : Set X) :
    IsQuasiLocalAt ε R ((indicatorProj Y).comp T) := fun A B hAB ↦ by
  have heq : (indicatorProj A).comp (((indicatorProj Y).comp T).comp (indicatorProj B)) =
      (indicatorProj (A ∩ Y)).comp (T.comp (indicatorProj B)) := by
    ext f x
    classical
    by_cases hxA : x ∈ A <;> by_cases hxY : x ∈ Y <;> simp [hxA, hxY]
  rw [heq]
  exact hT (A ∩ Y) B (hAB.mono_left Set.inter_subset_left)

/-- **Lemma 2.5** (`lem:composition of quasi-lcoal`, `Quantitative_decomposition.tex`, lines
372–383): If $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ is $(\varepsilon_1, R_1)$-quasi-local
with $\|T\| \le C_1$ and $S \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ is
$(\varepsilon_2, R_2)$-quasi-local with $\|S\| \le C_2$ (where $C_1 > 0$ or $C_2 > 0$), then $T S$
is $(C_1 \varepsilon_2 + C_2 \varepsilon_1, R_1 + R_2)$-quasi-local. -/
theorem isQuasiLocalAt_comp_of_norm_le {ε₁ ε₂ R₁ R₂ C₁ C₂ : ℝ}
    {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε₁ R₁ T) (hS : IsQuasiLocalAt ε₂ R₂ S)
    (hC₁ : ‖T‖ ≤ C₁) (hC₂ : ‖S‖ ≤ C₂) (hpos : 0 < C₁ ∨ 0 < C₂) :
    IsQuasiLocalAt (C₁ * ε₂ + C₂ * ε₁) (R₁ + R₂) (T.comp S) := by
  intro A B hAB
  let N := rNeighbourhood R₁ A
  have hId : indicatorProj N + indicatorProj Nᶜ = ContinuousLinearMap.id ℂ (Ell2 X H₀) :=
    indicatorProj_add_compl N
  have hdecomp : (indicatorProj A).comp ((T.comp S).comp (indicatorProj B)) =
      ((indicatorProj A).comp T).comp ((indicatorProj N).comp (S.comp (indicatorProj B))) +
      ((indicatorProj A).comp (T.comp (indicatorProj Nᶜ))).comp (S.comp (indicatorProj B)) := by
    calc
      (indicatorProj A).comp ((T.comp S).comp (indicatorProj B))
          = ((indicatorProj A).comp T).comp
              ((ContinuousLinearMap.id ℂ (Ell2 X H₀)).comp (S.comp (indicatorProj B))) := by
        ext v x; rfl
      _ = ((indicatorProj A).comp T).comp
            (((indicatorProj N + indicatorProj Nᶜ)).comp (S.comp (indicatorProj B))) := by
        rw [hId]
      _ = ((indicatorProj A).comp T).comp ((indicatorProj N).comp (S.comp (indicatorProj B))) +
          ((indicatorProj A).comp (T.comp (indicatorProj Nᶜ))).comp
            (S.comp (indicatorProj B)) := by
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
        congr 1
  rw [hdecomp]
  have hNB : SetSeparatedGt R₂ N B := setSeparatedGt_rNeighbourhood_left hAB
  have hANc : SetSeparatedGt R₁ A Nᶜ := setSeparatedGt_compl_rNeighbourhood R₁ A
  have hltS : ‖(indicatorProj N).comp (S.comp (indicatorProj B))‖ < ε₂ := hS N B hNB
  have hltT : ‖(indicatorProj A).comp (T.comp (indicatorProj Nᶜ))‖ < ε₁ := hT A Nᶜ hANc
  have hnormAT : ‖(indicatorProj A).comp T‖ ≤ C₁ := by
    calc
      ‖(indicatorProj A).comp T‖ ≤ ‖(indicatorProj A : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ * ‖T‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * C₁ := mul_le_mul (norm_indicatorProj_le A) hC₁ (norm_nonneg T) zero_le_one
      _ = C₁ := one_mul C₁
  have hnormSB : ‖S.comp (indicatorProj B)‖ ≤ C₂ := by
    calc
      ‖S.comp (indicatorProj B)‖ ≤ ‖S‖ * ‖(indicatorProj B : Ell2 X H₀ →L[ℂ] Ell2 X H₀)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₂ * 1 := mul_le_mul hC₂ (norm_indicatorProj_le B) (norm_nonneg _)
        ((norm_nonneg S).trans hC₂)
      _ = C₂ := mul_one C₂
  have h1 : ‖((indicatorProj A).comp T).comp ((indicatorProj N).comp (S.comp (indicatorProj B)))‖ ≤
      C₁ * ‖(indicatorProj N).comp (S.comp (indicatorProj B))‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hnormAT (norm_nonneg _))
  have h2 : ‖((indicatorProj A).comp (T.comp (indicatorProj Nᶜ))).comp
      (S.comp (indicatorProj B))‖ ≤
      ‖(indicatorProj A).comp (T.comp (indicatorProj Nᶜ))‖ * C₂ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hnormSB (norm_nonneg _))
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg T).trans hC₁
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg S).trans hC₂
  rcases hpos with hC₁_pos | hC₂_pos
  · have h1' : C₁ * ‖(indicatorProj N).comp (S.comp (indicatorProj B))‖ < C₁ * ε₂ :=
      mul_lt_mul_of_pos_left hltS hC₁_pos
    have h2' : ‖(indicatorProj A).comp (T.comp (indicatorProj Nᶜ))‖ * C₂ ≤ ε₁ * C₂ :=
      mul_le_mul_of_nonneg_right hltT.le hC₂_nn
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have h1' : C₁ * ‖(indicatorProj N).comp (S.comp (indicatorProj B))‖ ≤ C₁ * ε₂ :=
      mul_le_mul_of_nonneg_left hltS.le hC₁_nn
    have h2' : ‖(indicatorProj A).comp (T.comp (indicatorProj Nᶜ))‖ * C₂ < ε₁ * C₂ :=
      mul_lt_mul_of_pos_right hltT hC₂_pos
    exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Lemma 2.5** (`lem:composition of quasi-lcoal`, `Quantitative_decomposition.tex`, lines
372–374): If $T$ is $(\varepsilon_1, R_1)$-quasi-local and $S$ is $(\varepsilon_2, R_2)$-quasi-local
(with $T \ne 0$ or $S \ne 0$), then $T S$ is
$(\|T\| \varepsilon_2 + \|S\| \varepsilon_1, R_1 + R_2)$-quasi-local. -/
theorem isQuasiLocalAt_comp {ε₁ ε₂ R₁ R₂ : ℝ} {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε₁ R₁ T) (hS : IsQuasiLocalAt ε₂ R₂ S) (hne : T ≠ 0 ∨ S ≠ 0) :
    IsQuasiLocalAt (‖T‖ * ε₂ + ‖S‖ * ε₁) (R₁ + R₂) (T.comp S) :=
  isQuasiLocalAt_comp_of_norm_le hT hS le_rfl le_rfl
    (hne.imp norm_pos_iff.mpr norm_pos_iff.mpr)

/-- Contraction specialization of **Lemma 2.5**: if $\|T\| \le 1$ is
$(\varepsilon_1, R_1)$-quasi-local and $\|S\| \le 1$ is $(\varepsilon_2, R_2)$-quasi-local, then
$T S$ is $(\varepsilon_1 + \varepsilon_2, R_1 + R_2)$-quasi-local. -/
theorem isQuasiLocalAt_comp_contraction {ε₁ ε₂ R₁ R₂ : ℝ}
    {T S : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : IsQuasiLocalAt ε₁ R₁ T) (hS : IsQuasiLocalAt ε₂ R₂ S)
    (hT1 : ‖T‖ ≤ 1) (hS1 : ‖S‖ ≤ 1) :
    IsQuasiLocalAt (ε₁ + ε₂) (R₁ + R₂) (T.comp S) := by
  have h := isQuasiLocalAt_comp_of_norm_le hT hS hT1 hS1 (Or.inl zero_lt_one)
  simpa [add_comm] using h

/-- An operator $T \in \mathfrak{B}(\ell^2(X; \mathcal{H}_0))$ is **quasi-local** if for every
$\varepsilon > 0$ there exists $R > 0$ such that $T$ is $(\varepsilon, R)$-quasi-local
(`Quantitative_decomposition.tex`, line 165). -/
def IsQuasiLocal (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), IsQuasiLocalAt ε R T

lemma isQuasiLocal_def (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    IsQuasiLocal T = (∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), IsQuasiLocalAt ε R T) := by rfl

@[simp]
theorem isQuasiLocal_iff (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    IsQuasiLocal T ↔ ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), IsQuasiLocalAt ε R T := by rfl

theorem isQuasiLocal_zero :
    IsQuasiLocal (0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) := fun _ hε ↦
  ⟨1, zero_lt_one, isQuasiLocalAt_zero hε 1⟩

theorem IsQuasiLocal.smul (c : ℂ) {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hT : IsQuasiLocal T) :
    IsQuasiLocal (c • T) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc; simpa using isQuasiLocal_zero (X := X) (H₀ := H₀) ε hε
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨R, hR, hTR⟩ := hT (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨R, hR, fun A B hAB ↦ ?_⟩
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, norm_smul]
    exact (mul_lt_mul_of_pos_left (hTR A B hAB) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

/-- Every finite-propagation operator is quasi-local. -/
theorem HasPropagationLE.isQuasiLocalAt {R ε : ℝ} (hε : 0 < ε)
    {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀} (hT : HasPropagationLE R T) :
    IsQuasiLocalAt ε R T := by
  intro A B hAB
  have hzero : (indicatorProj A).comp (T.comp (indicatorProj B)) = 0 := by
    ext f x
    classical
    by_cases hx : x ∈ A
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        indicatorProj_apply_of_mem _ hx]
      have h0 : ((0 : Ell2 X H₀ →L[ℂ] Ell2 X H₀) f) x = 0 := rfl
      rw [h0, ← coordEval_apply]
      have hhas : HasSum (fun y : X ↦ deltaTensor y (indicatorProj B f y))
          (indicatorProj B f) :=
        hasSum_deltaTensor (indicatorProj B f)
      have hmap : HasSum (fun y : X ↦ (coordEval x).comp T (deltaTensor y (indicatorProj B f y)))
          ((coordEval x).comp T (indicatorProj B f)) :=
        hhas.map ((coordEval x).comp T).toLinearMap ((coordEval x).comp T).continuous
      have hterm : ∀ y : X, (coordEval x).comp T (deltaTensor y (indicatorProj B f y)) = 0 := by
        intro y
        by_cases hy : y ∈ B
        · have hdist : R < dist x y := hAB.lt hx hy
          have hme : matrixEntry T x y = 0 := hT.2 x y hdist
          rw [ContinuousLinearMap.comp_apply, coordEval_apply, ← matrixEntry_apply, hme,
            zero_apply]
        · rw [indicatorProj_apply_of_notMem f hy, map_zero, map_zero]
      simp_rw [hterm] at hmap
      exact hmap.unique hasSum_zero
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        indicatorProj_apply_of_notMem _ hx]
      rfl
  simpa [hzero] using hε

theorem HasFinitePropagation.isQuasiLocal {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀}
    (hT : HasFinitePropagation T) : IsQuasiLocal T := by
  rcases hT with ⟨R, hR⟩
  intro ε hε
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), ?_⟩
  exact (hR.mono (le_max_left R 1)).isQuasiLocalAt hε

end MetricOperators

section Algebras

/-- The **Roe algebra** $C^*(X; \mathcal{H}_0)$ is the norm closure of all finite-propagation and
locally compact operators on $\ell^2(X; \mathcal{H}_0)$ (`Quantitative_decomposition.tex`, line
167). -/
noncomputable def roeAlgebra (X : Type u) (H₀ : Type v) [PseudoMetricSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] : Set (Ell2 X H₀ →L[ℂ] Ell2 X H₀) :=
  closure {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀ | HasFinitePropagation T ∧ IsLocallyCompact T}

lemma roeAlgebra_def (X : Type u) (H₀ : Type v) [PseudoMetricSpace X] [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] :
    roeAlgebra X H₀ =
      closure {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀ | HasFinitePropagation T ∧ IsLocallyCompact T} :=
  by rfl

/-- The **quasi-local algebra** $C^*_q(X; \mathcal{H}_0)$ is the set of all quasi-local and locally
compact operators on $\ell^2(X; \mathcal{H}_0)$ (`Quantitative_decomposition.tex`, line 167). -/
def quasiLocalAlgebra (X : Type u) (H₀ : Type v) [PseudoMetricSpace X] [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] : Set (Ell2 X H₀ →L[ℂ] Ell2 X H₀) :=
  {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀ | IsQuasiLocal T ∧ IsLocallyCompact T}

lemma quasiLocalAlgebra_def (X : Type u) (H₀ : Type v) [PseudoMetricSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] :
    quasiLocalAlgebra X H₀ =
      {T : Ell2 X H₀ →L[ℂ] Ell2 X H₀ | IsQuasiLocal T ∧ IsLocallyCompact T} := by rfl

variable {X : Type u} [PseudoMetricSpace X] {H₀ : Type v} [NormedAddCommGroup H₀]
  [InnerProductSpace ℂ H₀]

@[simp]
theorem mem_roeAlgebra_iff (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    T ∈ roeAlgebra X H₀ ↔
      T ∈ closure {S : Ell2 X H₀ →L[ℂ] Ell2 X H₀ |
        HasFinitePropagation S ∧ IsLocallyCompact S} := by rfl

@[simp]
theorem mem_quasiLocalAlgebra_iff (T : Ell2 X H₀ →L[ℂ] Ell2 X H₀) :
    T ∈ quasiLocalAlgebra X H₀ ↔ IsQuasiLocal T ∧ IsLocallyCompact T := by rfl

/-- The quasi-local algebra $C^*_q(X; \mathcal{H}_0)$ is norm-closed in
$\mathfrak{B}(\ell^2(X; \mathcal{H}_0))$. -/
theorem isClosed_quasiLocalAlgebra [CompleteSpace H₀] :
    IsClosed (quasiLocalAlgebra X H₀) := by
  rw [← closure_subset_iff_isClosed]
  intro T hT
  rw [Metric.mem_closure_iff] at hT
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨S, hS, hTS⟩ := hT (ε / 2) (half_pos hε)
    obtain ⟨R, hR, hSR⟩ := hS.1 (ε / 2) (half_pos hε)
    refine ⟨R, hR, fun A B hAB ↦ ?_⟩
    have hsub : (indicatorProj A).comp (T.comp (indicatorProj B)) =
        (indicatorProj A).comp ((T - S).comp (indicatorProj B)) +
          (indicatorProj A).comp (S.comp (indicatorProj B)) := by
      ext f x; simp
    rw [hsub]
    have h1 : ‖(indicatorProj A).comp ((T - S).comp (indicatorProj B))‖ < ε / 2 := by
      have hnorm : ‖T - S‖ < ε / 2 := by simpa [dist_eq_norm] using hTS
      exact isQuasiLocalAt_of_norm_lt R hnorm A B hAB
    have h2 : ‖(indicatorProj A).comp (S.comp (indicatorProj B))‖ < ε / 2 := hSR A B hAB
    exact (norm_add_le _ _).trans_lt (by linarith)
  · intro x y
    have hcl : IsClosed {K : H₀ →L[ℂ] H₀ | IsCompactOperator K} :=
      isClosed_setOfPred_isCompactOperator
    rw [← closure_subset_iff_isClosed] at hcl
    refine hcl ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨S, hS, hTS⟩ := hT ε hε
    refine ⟨matrixEntry S x y, hS.2 x y, ?_⟩
    rw [dist_eq_norm, ← matrixEntry_sub]
    exact (norm_matrixEntry_le (T - S) x y).trans_lt (by simpa [dist_eq_norm] using hTS)

/-- The Roe algebra is contained in the quasi-local algebra:
$C^*(X; \mathcal{H}_0) \subseteq C^*_q(X; \mathcal{H}_0)$
(`Quantitative_decomposition.tex`, line 589). -/
theorem roeAlgebra_subset_quasiLocalAlgebra [CompleteSpace H₀] :
    roeAlgebra X H₀ ⊆ quasiLocalAlgebra X H₀ :=
  closure_minimal (fun _ ⟨hfp, hlc⟩ ↦ ⟨hfp.isQuasiLocal, hlc⟩) isClosed_quasiLocalAlgebra

end Algebras

end Papers.arxiv_2609_23004
