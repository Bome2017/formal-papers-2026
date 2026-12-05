module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "A note on the distribution of
   Neumann eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2603.16135,
   https://arxiv.org/abs/2603.16135. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16135.Defs
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Kroeger
public import PaperLib.Analysis.Spectral.NeumannSpectrum.PayneWeinberger
public import PaperLib.Analysis.Spectral.NeumannSpectrum.ConvexMonotonicity

/-!
# Geometric and Spectral Preliminaries for Neumann Eigenvalues (`arXiv:2603.16135`)

Formalizes the geometric and spectral preliminaries from Kei Funano's *A note on the distribution
of Neumann eigenvalues of the Laplacian on a Euclidean convex domain* (`arXiv:2603.16135`), built
on `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))` and `TauCeti.PDE.neumannEigenvalue` under
standard Lean axioms together with the allowlisted external megatheorem
`Spectral.funano_convex_domain_monotonicity`:

* Basic spectral ordering and compactness properties on bounded Lipschitz and bounded convex
  Euclidean domains (`0 = μ_0(Ω) < μ_1(Ω) ≤ μ_2(Ω) ≤ ⋯ → ∞`).
* Hatcher's John-ellipsoid orthotope sandwich in open-box, closed-box, and rescaled-orthotope
  forms (`orthotope_axes_sandwich`, `orthotope_closure_axes_sandwich`,
  `exists_orthotope_scale_sandwich`).
* Funano's convex domain monotonicity inequality in explicit `(92)^2`, quotient, and existential
  universal-constant forms (`neumannEigenvalue_domain_monotonicity`,
  `neumannEigenvalue_domain_monotonicity_div_le`,
  `exists_const_neumannEigenvalue_domain_monotonicity`).
* The Payne–Weinberger diameter lower bound (`payne_weinberger_inequality`).
* Kröger's volume upper bound on bounded Lipschitz and convex domains, together with its
  dimension-uniform constant bound (`kroeger_upper_bound`, `kroeger_upper_bound_of_convex`,
  `exists_const_kroeger_upper_bound`).
* Buser's finite-partition lower bound on bounded Lipschitz partitions and convex partitions
  (`buser_partition_lower_bound`, `buser_convexPartition_lower_bound`,
  `buser_convexPartition_payne_weinberger`).

## Main declarations

* `Papers.arxiv_2603_16135.orthotope_axes_sandwich`
* `Papers.arxiv_2603_16135.orthotope_closure_axes_sandwich`
* `Papers.arxiv_2603_16135.exists_orthotope_scale_sandwich`
* `Papers.arxiv_2603_16135.neumannEigenvalue_domain_monotonicity`
* `Papers.arxiv_2603_16135.exists_const_neumannEigenvalue_domain_monotonicity`
* `Papers.arxiv_2603_16135.payne_weinberger_inequality`
* `Papers.arxiv_2603_16135.kroeger_upper_bound`
* `Papers.arxiv_2603_16135.kroeger_upper_bound_of_convex`
* `Papers.arxiv_2603_16135.exists_const_kroeger_upper_bound`
* `Papers.arxiv_2603_16135.buser_partition_lower_bound`
* `Papers.arxiv_2603_16135.buser_convexPartition_lower_bound`
* `Papers.arxiv_2603_16135.buser_convexPartition_payne_weinberger`

## Source correspondence

* `main.tex`, Section 1 (lines 125–128): basic Neumann eigenvalue
  ordering (`IsBoundedDomain.neumannEigenvalue_zero`,
  `IsBoundedLipschitzDomain.monotone_neumannEigenvalue`,
  `IsBoundedLipschitzDomain.tendsto_neumannEigenvalue_atTop`,
  `IsBoundedConvexDomain.neumannEigenvalue_one_pos`).
* `main.tex`, Section 2, `\label{Hacher lem}` (lines 154–158) and
  Section 3 (lines 210–213): `orthotope_axes_sandwich`, `orthotope_closure_axes_sandwich`,
  `exists_orthotope_scale_sandwich`.
* `main.tex`, Section 2, `\label{domain monotonicity}`
  (lines 162–167): `neumannEigenvalue_domain_monotonicity`,
  `neumannEigenvalue_domain_monotonicity_div_le`,
  `exists_const_neumannEigenvalue_domain_monotonicity`.
* `main.tex`, Section 2, `\label{Diamthm}` (lines 170–171):
  `payne_weinberger_inequality`.
* `main.tex`, Section 2, `\label{Kr ineq2}` (lines 175–179):
  `kroeger_upper_bound`, `kroeger_upper_bound_of_convex`, `exists_const_kroeger_upper_bound`.
* `main.tex`, Section 2, `\label{Buserthm}` (lines 181–188) and
  Section 3 (lines 218–221): `buser_partition_lower_bound`, `buser_convexPartition_lower_bound`,
  `buser_convexPartition_payne_weinberger`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_16135

open MeasureTheory Metric Set TopologicalSpace Bornology

/-! ### Basic Spectral Properties on Bounded Lipschitz and Convex Domains -/

/-- Every bounded Lipschitz domain in `ℝ^n` (`1 ≤ n`) has compact Sobolev embedding
`W^{1,2}(Ω) ↪ L^2(Ω)`. -/
theorem IsBoundedLipschitzDomain.isCompactOperator_valueL {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    IsCompactOperator
      (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hdom, hlip⟩
  rcases isBoundedDomain_iff.mp hdom with ⟨_, _, hb⟩
  exact Spectral.isCompactOperator_valueL_of_isLipschitzDomain hn hlip hb

/-- Every bounded convex domain in `ℝ^n` (`1 ≤ n`) has compact Sobolev embedding
`W^{1,2}(Ω) ↪ L^2(Ω)`. -/
theorem IsBoundedConvexDomain.isCompactOperator_valueL {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    IsCompactOperator
      (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := Ω) (p := 2)) :=
  (hΩ.isBoundedLipschitzDomain hn).isCompactOperator_valueL hn

/-- On any bounded domain `Ω` in `ℝ^n`, the zeroth variational Neumann eigenvalue vanishes:
`μ_0(Ω) = 0`. -/
theorem IsBoundedDomain.neumannEigenvalue_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedDomain Ω) :
    TauCeti.PDE.neumannEigenvalue Ω 0 = 0 := by
  rcases isBoundedDomain_iff.mp hΩ with ⟨hne, _, hb⟩
  exact TauCeti.PDE.neumannEigenvalue_zero_eq_zero hne hb.measure_lt_top

/-- On any bounded convex domain `Ω` in `ℝ^n`, the zeroth variational Neumann eigenvalue vanishes:
`μ_0(Ω) = 0`. -/
theorem IsBoundedConvexDomain.neumannEigenvalue_zero {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    TauCeti.PDE.neumannEigenvalue Ω 0 = 0 :=
  hΩ.isBoundedDomain.neumannEigenvalue_zero

/-- On any bounded Lipschitz domain `Ω` in `ℝ^n` (`1 ≤ n`), the sequence of variational Neumann
eigenvalues `k ↦ μ_k(Ω)` is nondecreasing. -/
theorem IsBoundedLipschitzDomain.monotone_neumannEigenvalue {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    Monotone (TauCeti.PDE.neumannEigenvalue Ω) := by
  have hK := hΩ.isCompactOperator_valueL hn
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hdom, _⟩
  rcases isBoundedDomain_iff.mp hdom with ⟨hne, _, _⟩
  exact TauCeti.PDE.monotone_neumannEigenvalue hn hne hK

/-- On any bounded convex domain `Ω` in `ℝ^n` (`1 ≤ n`), the sequence of variational Neumann
eigenvalues `k ↦ μ_k(Ω)` is nondecreasing. -/
theorem IsBoundedConvexDomain.monotone_neumannEigenvalue {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    Monotone (TauCeti.PDE.neumannEigenvalue Ω) :=
  (hΩ.isBoundedLipschitzDomain hn).monotone_neumannEigenvalue hn

/-- On any bounded Lipschitz domain `Ω` in `ℝ^n` (`1 ≤ n`), the variational Neumann eigenvalues
diverge to infinity: `μ_k(Ω) → ∞` as `k → ∞`. -/
theorem IsBoundedLipschitzDomain.tendsto_neumannEigenvalue_atTop {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    Filter.Tendsto (TauCeti.PDE.neumannEigenvalue Ω) Filter.atTop Filter.atTop := by
  have hK := hΩ.isCompactOperator_valueL hn
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hdom, _⟩
  rcases isBoundedDomain_iff.mp hdom with ⟨hne, _, _⟩
  exact TauCeti.PDE.tendsto_neumannEigenvalue_atTop hn hne hK

/-- On any bounded convex domain `Ω` in `ℝ^n` (`1 ≤ n`), the variational Neumann eigenvalues
diverge to infinity: `μ_k(Ω) → ∞` as `k → ∞`. -/
theorem IsBoundedConvexDomain.tendsto_neumannEigenvalue_atTop {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    Filter.Tendsto (TauCeti.PDE.neumannEigenvalue Ω) Filter.atTop Filter.atTop :=
  (hΩ.isBoundedLipschitzDomain hn).tendsto_neumannEigenvalue_atTop hn

/-- Every bounded domain `Ω` in `ℝ^n` (`1 ≤ n`) has strictly positive Euclidean diameter. -/
theorem IsBoundedDomain.diam_pos {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedDomain Ω) :
    0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases isBoundedDomain_iff.mp hΩ with ⟨hne, _, hb⟩
  exact Spectral.diam_pos_of_nonempty_isBounded hn hne hb

/-- Every bounded convex domain `Ω` in `ℝ^n` (`1 ≤ n`) has strictly positive Euclidean diameter. -/
theorem IsBoundedConvexDomain.diam_pos {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    0 < Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  hΩ.isBoundedDomain.diam_pos hn

/-- Every bounded domain `Ω` in `ℝ^n` has strictly positive finite Lebesgue volume. -/
theorem IsBoundedDomain.volume_real_pos {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedDomain Ω) :
    0 < MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases isBoundedDomain_iff.mp hΩ with ⟨hne, _, hb⟩
  exact ENNReal.toReal_pos (Ω.isOpen.measure_pos MeasureTheory.volume hne).ne' hb.measure_lt_top.ne

/-- Every bounded convex domain `Ω` in `ℝ^n` has strictly positive finite Lebesgue volume. -/
theorem IsBoundedConvexDomain.volume_real_pos {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    0 < MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  hΩ.isBoundedDomain.volume_real_pos

/-! ### Hatcher's Orthotope Sandwich -/

/-- Hatcher's orthotope sandwich for bounded convex domains (open-box form): for any bounded
convex domain `Ω` in `ℝ^n` (`1 ≤ n`), after a Euclidean affine isometry `e`, there exist positive
semi-axes `a : Fin n → ℝ` such that `∏ (-a_i / √n, a_i / √n) ⊆ e(Ω) ⊆ ∏ (-a_i n, a_i n)`. -/
theorem orthotope_axes_sandwich {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧
        Convex.orthotopeOpen (fun i ↦ a i / Real.sqrt n) ≤ TauCeti.PDE.mapOpen e Ω ∧
        TauCeti.PDE.mapOpen e Ω ≤ Convex.orthotopeOpen (fun i ↦ a i * (n : ℝ)) := by
  rcases isBoundedConvexDomain_iff.mp hΩ with ⟨hne, hconv, hb⟩
  exact Convex.exists_affineIsometryEquiv_orthotopeOpen_sandwich hn hne hconv hb

/-- Hatcher's orthotope sandwich for bounded convex domains (closed-box closure form): for any
bounded convex domain `Ω` in `ℝ^n` (`1 ≤ n`), after a Euclidean affine isometry `e`, there exist
positive semi-axes `a : Fin n → ℝ` such that
`∏ [-a_i / √n, a_i / √n] ⊆ closure (e(Ω)) ⊆ ∏ [-a_i n, a_i n]`. -/
theorem orthotope_closure_axes_sandwich {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧
        Convex.orthotopeClosed (fun i ↦ a i / Real.sqrt n) ⊆
          closure (TauCeti.PDE.mapOpen e Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        closure (TauCeti.PDE.mapOpen e Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
          Convex.orthotopeClosed (fun i ↦ a i * (n : ℝ)) := by
  obtain ⟨e, a, ha, hinner, houter⟩ := orthotope_axes_sandwich hn hΩ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ha_div : ∀ i, 0 < a i / Real.sqrt n := fun i ↦ div_pos (ha i) hsqrt_pos
  refine ⟨e, a, ha, ?_, ?_⟩
  · rw [← Convex.closure_orthotopeOpen ha_div]
    exact closure_mono hinner
  · exact (Convex.isClosed_orthotopeClosed _).closure_subset_iff.mpr
      (Set.Subset.trans houter (Convex.coe_orthotopeOpen_subset_orthotopeClosed _))

/-- Rescaled-orthotope sandwich for bounded convex domains: for any bounded convex domain `Ω` in
`ℝ^n` (`1 ≤ n`), there exist a Euclidean affine isometry `e` and an open orthotope `R` such that
`(1 / √n) • R ≤ mapOpen e Ω ≤ n • R`. -/
theorem exists_orthotope_scale_sandwich {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
      (R : Opens (EuclideanSpace ℝ (Fin n))),
      IsOrthotope R ∧
        TauCeti.PDE.scaleOpen (1 / Real.sqrt n)
          (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) R ≤
          TauCeti.PDE.mapOpen e Ω ∧
        TauCeti.PDE.mapOpen e Ω ≤ TauCeti.PDE.scaleOpen (n : ℝ) (Nat.cast_pos.mpr hn) R := by
  obtain ⟨e, a, ha, hinner, houter⟩ := orthotope_axes_sandwich hn hΩ
  refine ⟨e, Convex.orthotopeOpen a, isOrthotope_orthotopeOpen ha, ?_, ?_⟩
  · rw [Convex.scaleOpen_orthotopeOpen]
    have hfun : (fun i ↦ 1 / Real.sqrt n * a i) = (fun i ↦ a i / Real.sqrt n) := by
      funext i
      ring
    rwa [hfun]
  · rw [Convex.scaleOpen_orthotopeOpen]
    have hfun : (fun i ↦ (n : ℝ) * a i) = (fun i ↦ a i * (n : ℝ)) := by
      funext i
      ring
    rwa [hfun]

/-! ### Funano's Convex Domain Monotonicity Inequality -/

/-- Funano's convex domain monotonicity inequality with explicit constant `(92)^2`: for any two
bounded convex domains `Ω ≤ Ω'` in `ℝ^n` (`1 ≤ n`) and every eigenvalue index `k : ℕ`,
`μ_k(Ω') ≤ 92^2 n^2 μ_k(Ω)`. -/
theorem neumannEigenvalue_domain_monotonicity {n : ℕ} (hn : 1 ≤ n)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΩ' : IsBoundedConvexDomain Ω')
    (hsub : Ω ≤ Ω') (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω' k ≤
      (92 : ℝ) ^ 2 * (n : ℝ) ^ 2 * TauCeti.PDE.neumannEigenvalue Ω k := by
  rcases isBoundedConvexDomain_iff.mp hΩ with ⟨hne, hconv, _⟩
  rcases isBoundedConvexDomain_iff.mp hΩ' with ⟨_, hconv', hb'⟩
  exact PaperLib.Spectral.funano_convex_domain_monotonicity hn hne hconv hconv' hb' hsub k

/-- Quotient form of Funano's convex domain monotonicity inequality: for bounded convex domains
`Ω ≤ Ω'` in `ℝ^n` (`1 ≤ n`) and every `k : ℕ`, `μ_k(Ω') / (92 n)^2 ≤ μ_k(Ω)`. -/
theorem neumannEigenvalue_domain_monotonicity_div_le {n : ℕ} (hn : 1 ≤ n)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΩ' : IsBoundedConvexDomain Ω')
    (hsub : Ω ≤ Ω') (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω' k / (92 * (n : ℝ)) ^ 2 ≤
      TauCeti.PDE.neumannEigenvalue Ω k := by
  rcases isBoundedConvexDomain_iff.mp hΩ with ⟨hne, hconv, _⟩
  rcases isBoundedConvexDomain_iff.mp hΩ' with ⟨_, hconv', hb'⟩
  exact PaperLib.Spectral.funano_convex_domain_monotonicity_div_le hn hne hconv hconv' hb' hsub k

/-- Universal-constant form of Funano's convex domain monotonicity inequality: there exists a
universal constant `c > 0` such that `μ_k(Ω') ≤ c n^2 μ_k(Ω)` for all dimensions `n ≥ 1`, all
bounded convex domains `Ω ≤ Ω'` in `ℝ^n`, and all `k : ℕ`. -/
theorem exists_const_neumannEigenvalue_domain_monotonicity :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))},
          IsBoundedConvexDomain Ω →
          IsBoundedConvexDomain Ω' →
          Ω ≤ Ω' →
          ∀ k : ℕ,
            TauCeti.PDE.neumannEigenvalue Ω' k ≤
              c * (n : ℝ) ^ 2 * TauCeti.PDE.neumannEigenvalue Ω k := by
  refine ⟨(92 : ℝ) ^ 2, by positivity, ?_⟩
  intro n hn Ω Ω' hΩ hΩ' hsub k
  exact neumannEigenvalue_domain_monotonicity hn hΩ hΩ' hsub k

/-! ### Payne–Weinberger Diameter Lower Bound -/

/-- The Payne–Weinberger inequality: for every bounded convex domain `Ω` in `ℝ^n` (`1 ≤ n`),
`π^2 / (diam Ω)^2 ≤ μ_1(Ω)`. -/
theorem payne_weinberger_inequality {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    Real.pi ^ 2 / Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤
      TauCeti.PDE.neumannEigenvalue Ω 1 := by
  rcases isBoundedConvexDomain_iff.mp hΩ with ⟨hne, hconv, hb⟩
  exact Spectral.payne_weinberger_neumannEigenvalue_one_ge hn hne hconv hb

/-- On every bounded convex domain `Ω` in `ℝ^n` (`1 ≤ n`), the first nontrivial variational
Neumann eigenvalue `μ_1(Ω)` is strictly positive. -/
theorem IsBoundedConvexDomain.neumannEigenvalue_one_pos {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) :
    0 < TauCeti.PDE.neumannEigenvalue Ω 1 := by
  rcases isBoundedConvexDomain_iff.mp hΩ with ⟨hne, hconv, hb⟩
  exact Spectral.neumannEigenvalue_one_pos_of_convex hn hne hconv hb

/-! ### Kröger's Volume Upper Bound -/

/-- Kröger's upper bound for variational Neumann eigenvalues on bounded Lipschitz domains: for
`1 ≤ n`, every bounded Lipschitz domain `Ω` in `ℝ^n`, and every `k : ℕ`,
`μ_k(Ω) ≤ (2π)^2 ((n + 2) / 2)^{2/n} (k / (ω_n vol Ω))^{2/n}`. -/
theorem kroeger_upper_bound {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω k ≤
      (2 * Real.pi) ^ 2 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
        ((k : ℝ) / (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
          ((2 : ℝ) / (n : ℝ)) := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hdom, hlip⟩
  rcases isBoundedDomain_iff.mp hdom with ⟨hne, _, hb⟩
  exact Spectral.kroeger_neumannEigenvalue_le_of_isLipschitzDomain hn hne hlip hb k

/-- Specialization of Kröger's upper bound to bounded convex domains in `ℝ^n` (`1 ≤ n`). -/
theorem kroeger_upper_bound_of_convex {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω) (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω k ≤
      (2 * Real.pi) ^ 2 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
        ((k : ℝ) / (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
          ((2 : ℝ) / (n : ℝ)) :=
  kroeger_upper_bound hn (hΩ.isBoundedLipschitzDomain hn) k

private lemma add_two_le_two_mul_two_pow (n : ℕ) : n + 2 ≤ 2 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hpow : 1 ≤ 2 * 2 ^ m := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
    calc
      m + 1 + 2 = (m + 2) + 1 := by omega
      _ ≤ 2 * 2 ^ m + 2 * 2 ^ m := Nat.add_le_add ih hpow
      _ = 2 * 2 ^ (m + 1) := by ring

private lemma kroeger_dim_factor_le {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) ≤ 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbase_le : ((n : ℝ) + 2) / 2 ≤ (2 : ℝ) ^ n := by
    have hnat : ((n + 2 : ℕ) : ℝ) ≤ ((2 * 2 ^ n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (add_two_le_two_mul_two_pow n)
    push_cast at hnat
    linarith
  have hrpow : (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) ≤
      ((2 : ℝ) ^ n) ^ ((2 : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hbase_le (by positivity)
  have hpow_eq : ((2 : ℝ) ^ n) ^ ((2 : ℝ) / (n : ℝ)) = 4 := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity)]
    have hexp : (n : ℝ) * ((2 : ℝ) / (n : ℝ)) = 2 := by
      field_simp [hn_pos.ne']
    rw [hexp]
    norm_num
  exact hrpow.trans_eq hpow_eq

/-- Universal-constant form of Kröger's upper bound: there exists a dimension-independent constant
`C > 0` such that `μ_k(Ω) ≤ C (k / (ω_n vol Ω))^{2/n}` for all `n ≥ 1`, all bounded Lipschitz
domains `Ω` in `ℝ^n`, and all `k : ℕ`. -/
theorem exists_const_kroeger_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))},
          IsBoundedLipschitzDomain Ω →
          ∀ k : ℕ,
            TauCeti.PDE.neumannEigenvalue Ω k ≤
              C * ((k : ℝ) /
                (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
                  MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
                ((2 : ℝ) / (n : ℝ)) := by
  refine ⟨(2 * Real.pi) ^ 2 * 4, by positivity, ?_⟩
  intro n hn Ω hΩ k
  have hk_bound := kroeger_upper_bound hn hΩ k
  have hfac := kroeger_dim_factor_le hn
  have hrpow_nonneg :
      0 ≤ ((k : ℝ) /
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
        ((2 : ℝ) / (n : ℝ)) := by
    apply Real.rpow_nonneg
    positivity
  have hstep :
      (2 * Real.pi) ^ 2 * (((n : ℝ) + 2) / 2) ^ ((2 : ℝ) / (n : ℝ)) *
          ((k : ℝ) /
            (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
              MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
            ((2 : ℝ) / (n : ℝ)) ≤
        (2 * Real.pi) ^ 2 * 4 *
          ((k : ℝ) /
            (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
              MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^
            ((2 : ℝ) / (n : ℝ)) := by
    gcongr
  exact hk_bound.trans hstep

/-! ### Buser's Partition Lower Bound -/

/-- Every finite domain partition `IsDomainPartition Ω Ωi` has at least one piece (`1 ≤ m`). -/
theorem IsDomainPartition.card_pos {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))}
    (hpart : IsDomainPartition Ω Ωi) : 1 ≤ m := by
  rcases isDomainPartition_iff.mp hpart with ⟨hM, _⟩
  rw [Spectral.isMeasurePartition_iff] at hM
  exact hM.1

/-- Every finite convex partition `IsConvexPartition Ω Ωi` has at least one piece (`1 ≤ m`). -/
theorem IsConvexPartition.card_pos {n m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))}
    (hpart : IsConvexPartition Ω Ωi) : 1 ≤ m :=
  hpart.isDomainPartition.card_pos

/-- Buser's partition lower bound on bounded Lipschitz domains: if `Ω` (`1 ≤ n`) is a bounded
Lipschitz domain partitioned by `k` (`1 ≤ k`) connected open subdomains `Ω_0, …, Ω_{k - 1}` each
having Lipschitz boundary, then `min_i μ_1(Ω_i) ≤ μ_k(Ω)`. -/
theorem buser_partition_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω)
    {Ωi : Fin k → Opens (EuclideanSpace ℝ (Fin n))} (hpart : IsDomainPartition Ω Ωi)
    (hlip_i : ∀ i,
      (Ωi i : Set (EuclideanSpace ℝ (Fin n))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin (n - 1)))) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun i ↦ TauCeti.PDE.neumannEigenvalue (Ωi i) 1) ≤
      TauCeti.PDE.neumannEigenvalue Ω k := by
  have hK := hΩ.isCompactOperator_valueL hn
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hdom, _⟩
  rcases isBoundedDomain_iff.mp hdom with ⟨hne, _, hb⟩
  rcases isDomainPartition_iff.mp hpart with ⟨hM, _⟩
  have hM_unp := (Spectral.isMeasurePartition_iff Ω Ωi).mp hM
  have hKi : ∀ i, IsCompactOperator
      (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := Ωi i) (p := 2)) :=
    fun i ↦ Spectral.isCompactOperator_valueL_of_isLipschitzDomain hn (hlip_i i)
      (hb.subset (hM_unp.2.2.1 i))
  exact Spectral.buser_finsetInf_le_neumannEigenvalue hn (le_refl k) hne hb.measure_lt_top
    hK hM hKi

/-- Buser's partition lower bound for convex partitions: if `Ω` (`1 ≤ n`) is a bounded convex
domain and `{Ω_i}_{i = 0}^{m - 1}` is a convex partition of `Ω` with `m ≤ l`, then
`min_i μ_1(Ω_i) ≤ μ_l(Ω)`. -/
theorem buser_convexPartition_lower_bound {n m l : ℕ} (hn : 1 ≤ n) (hml : m ≤ l)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω)
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))} (hpart : IsConvexPartition Ω Ωi) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpart.card_pos⟩⟩)
      (fun i ↦ TauCeti.PDE.neumannEigenvalue (Ωi i) 1) ≤
      TauCeti.PDE.neumannEigenvalue Ω l := by
  have hK := hΩ.isCompactOperator_valueL hn
  rcases isBoundedConvexDomain_iff.mp hΩ with ⟨hne, _, hb⟩
  have hKi : ∀ i, IsCompactOperator
      (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := Ωi i) (p := 2)) :=
    fun i ↦ (hpart.part_isBoundedConvexDomain hb i).isCompactOperator_valueL hn
  rcases isConvexPartition_iff.mp hpart with ⟨hM, _⟩
  exact Spectral.buser_finsetInf_le_neumannEigenvalue hn hml hne hb.measure_lt_top hK hM hKi

/-- Combined Buser and Payne–Weinberger lower bound for convex partitions: if `{Ω_i}_{i = 0}^{m-1}`
is a convex partition of a bounded convex domain `Ω` in `ℝ^n` (`1 ≤ n`) with `m ≤ l` and every
piece satisfies `diam Ω_i ≤ D`, then `π^2 / D^2 ≤ μ_l(Ω)`. -/
theorem buser_convexPartition_payne_weinberger {n m l : ℕ} (hn : 1 ≤ n) (hml : m ≤ l)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedConvexDomain Ω)
    {Ωi : Fin m → Opens (EuclideanSpace ℝ (Fin n))} (hpart : IsConvexPartition Ω Ωi)
    {D : ℝ} (hdiam : ∀ i, Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ≤ D) :
    Real.pi ^ 2 / D ^ 2 ≤ TauCeti.PDE.neumannEigenvalue Ω l := by
  rcases isBoundedConvexDomain_iff.mp hΩ with ⟨_, _, hb⟩
  refine le_trans ?_ (buser_convexPartition_lower_bound hn hml hΩ hpart)
  rw [Finset.le_inf'_iff]
  intro i _
  have hΩi : IsBoundedConvexDomain (Ωi i) := hpart.part_isBoundedConvexDomain hb i
  have hd_pos : 0 < Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) := hΩi.diam_pos hn
  have hd_sq : Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ hd_pos.le (hdiam i) 2
  have hdiv : Real.pi ^ 2 / D ^ 2 ≤
      Real.pi ^ 2 / Metric.diam (Ωi i : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hd_pos 2) hd_sq
  exact hdiv.trans (payne_weinberger_inequality hn hΩi)

end Papers.arxiv_2603_16135

end
