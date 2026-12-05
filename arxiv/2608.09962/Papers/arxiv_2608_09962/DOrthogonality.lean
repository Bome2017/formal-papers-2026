module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Singh, "Fixed-Lowering
   $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence
   Locality", arXiv:2608.09962, https://arxiv.org/abs/2608.09962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09962.RecurrenceFiltration
import Mathlib.Algebra.Polynomial.Sequence

/-!
# Stencil--Bandwidth Filtration, Generalized Favard Theorem, and $d$-Orthogonality

This module formalizes Section 5.3 of Kyle Singh, *Fixed-lowering $\mathfrak{sl}_2$-triples for
Laurent-shift operators: exact stencil endpoints and recurrence locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».IsDOrthogonalWrt` and
  `Papers.«arxiv-2608.09962».IsRegularDOrthogonal`: regular $d$-orthogonality of a monic
  polynomial sequence with respect to a vector of $d$ linear functionals
  (`eq:d-orthogonality-definition`).
* `Papers.«arxiv-2608.09962».HasDRecurrence`: monic $(d + 2)$-term recurrence relation with
  regularity condition $\beta_{n,d} \ne 0$ for $n \ge d$ (`eq:d-favard`).
* `Papers.«arxiv-2608.09962».minimalShearSubmodule`,
  `Papers.«arxiv-2608.09962».firstShearSubmodule`, and
  `Papers.«arxiv-2608.09962».finiteBandShearSubmodule`: the nested shear subspaces inside
  $\mathbb{K}[S, S^{-1}]$, paired with `Papers.«arxiv-2608.09962».stencilLayerSet`,
  `Papers.«arxiv-2608.09962».finiteLayerUnionSet`, and
  `Papers.«arxiv-2608.09962».fixedLoweringTripleSet` (`cor:d-orthogonal`).
* `Papers.«arxiv-2608.09962».degreeBandOp`: the finite-order degree-side difference operator
  $B_g$ (`eq:Bg`).

## Main statements

* `Papers.«arxiv-2608.09962».stencil_bandwidth_filtration_tfae`,
  `Papers.«arxiv-2608.09962».inStencilLayer_sdiff_iff_exactLowerBandwidth`, and
  `Papers.«arxiv-2608.09962».inStencilLayer_zero_bandwidth_iff` (`thm:filtration`,
  `eq:exact-strata`).
* `Papers.«arxiv-2608.09962».generalized_favard_forward`,
  `Papers.«arxiv-2608.09962».generalized_favard_backward`, and
  `Papers.«arxiv-2608.09962».generalized_favard_iff`: Maroni's generalized Favard theorem for
  $d \ge 1$ (`eq:d-orthogonality-definition`, `eq:d-favard`).
* `Papers.«arxiv-2608.09962».nested_loci_strict_chain`,
  `Papers.«arxiv-2608.09962».nested_loci_correspondence`,
  `Papers.«arxiv-2608.09962».regular_dOrthogonal_of_bounds`,
  `Papers.«arxiv-2608.09962».inStencilLayer_sdiff_iff_isRegularDOrthogonal`, and
  `Papers.«arxiv-2608.09962».isRegularDOrthogonal_deltaAppell_iff` (`cor:d-orthogonal`).
* `Papers.«arxiv-2608.09962».degreeBandOp_eigenPoly_eval` and
  `Papers.«arxiv-2608.09962».simultaneous_spectral_equations` (`eq:Bg`).
* `Papers.«arxiv-2608.09962».complement_of_layers_iff_infinite_bandwidth` and
  `Papers.«arxiv-2608.09962».complement_of_layers_iff_twoSided` (`rem:asymmetry`).

## Source correspondence

* `thm:filtration`, `eq:exact-strata`, `eq:d-orthogonality-definition`, `eq:d-favard`,
  `cor:d-orthogonal`, `eq:Bg`, `rem:asymmetry` in `main-3.tex`
  (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial
open scoped LieRing PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

section StencilBandwidthFiltration

private lemma coeff_laurentT [DecidableEq ℤ] {K : Type*} [CommRing K] (j k : ℤ) :
    (LaurentPolynomial.T j : K[T;T⁻¹]).coeff k = if j = k then 1 else 0 := by
  change (Finsupp.single j (1 : K)) k = _; rw [Finsupp.single_apply]

/-- Membership in the $\mathbb{K}$-span of $\{S^j : j \in S\}$ holds if and only if all nonzero
Laurent coefficients have exponents in $S$. -/
lemma mem_span_laurentT_iff {K : Type*} [CommRing K] (S : Set ℤ) (g : K[T;T⁻¹]) :
    g ∈ Submodule.span K ((fun j : ℤ ↦ (LaurentPolynomial.T j : K[T;T⁻¹])) '' S) ↔
      ∀ j : ℤ, g.coeff j ≠ 0 → j ∈ S := by
  classical
  refine ⟨fun hg ↦ ?_, fun hsupp ↦ ?_⟩
  · induction hg using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨j, hj, rfl⟩ := hmem
      intro k hk; rw [coeff_laurentT] at hk
      split_ifs at hk with hjk
      · subst hjk; exact hj
      · exact False.elim (hk rfl)
    | zero => intro j hj; simp at hj
    | add x y _ _ hx hy =>
      intro j hj
      rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at hj
      by_cases hx0 : x.coeff j = 0
      · rw [hx0, zero_add] at hj; exact hy j hj
      · exact hx j hx0
    | smul c x _ hx =>
      intro j hj
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hj
      exact hx j (right_ne_zero_of_mul hj)
  · have hg_eq : g = ∑ j ∈ g.coeff.support, g.coeff j • (LaurentPolynomial.T j : K[T;T⁻¹]) := by
      ext k; rw [laurent_coeff_finset_sum]
      simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        coeff_laurentT, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq' g.coeff.support k (fun j ↦ g.coeff j)]
      split_ifs with hk
      · rfl
      · exact Finsupp.notMem_support_iff.mp hk
    rw [hg_eq]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, hsupp j (Finsupp.mem_support_iff.mp hj), rfl⟩)

/-- Membership in $\mathrm{span}_{\mathbb{K}}\{S^j : a \le j \le b\}$. -/
lemma mem_span_laurentT_Icc_iff {K : Type*} [CommRing K] (a b : ℤ) (g : K[T;T⁻¹]) :
    g ∈ Submodule.span K
        ((fun j : ℤ ↦ (LaurentPolynomial.T j : K[T;T⁻¹])) '' Set.Icc a b) ↔
      ∀ j : ℤ, g.coeff j ≠ 0 → a ≤ j ∧ j ≤ b :=
  mem_span_laurentT_iff (Set.Icc a b) g

/-- In the minimal layer $\mathcal{L}_0$ where $g(S) = c S^{-1}$, the eigenpolynomials are the
translated falling factorials $p_n(x) = (x + c)^{\underline{n}}$ (`cor:minimal-layer`,
`thm:filtration`). -/
theorem eigenPoly_minimalLayer {K : Type*} [Field K] [CharZero K] (c : K) (n : ℕ) :
    eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) n =
      (descPochhammer K n).comp (Polynomial.X + Polynomial.C c) := by
  induction n with
  | zero => simp [eigenPoly_zero]
  | succ n ih =>
    rw [← evalPolyHom_opY_eigenPoly, ih, opX_add_minimal_shear, map_mul, mul_apply_eq_comp,
      evalPolyHom_polyC, evalPolyHom_shiftS, polyShift_def]
    simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, Polynomial.comp_assoc,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp]
    congr 2; rw [sub_eq_add_neg, add_right_comm]

/-- Equivalence between membership in the stencil layer $\mathcal{L}_m$, membership of $g(S)$ in
$\mathrm{span}_{\mathbb{K}}\{S^{-1}, 1, \dots, S^{m-1}\}$, and uniform lower recurrence bandwidth
at most $m$ (`thm:filtration`). -/
theorem stencil_bandwidth_filtration_tfae {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (g : K[T;T⁻¹]) (lam : K) :
    List.TFAE [
      inStencilLayer m (normalH g lam) (normalE g lam),
      g ∈ Submodule.span K
        ((fun j : ℤ ↦ (LaurentPolynomial.T j : K[T;T⁻¹])) '' Set.Icc (-1 : ℤ) ((m : ℤ) - 1)),
      ∀ j : ℤ, g.coeff j ≠ 0 → -1 ≤ j ∧ j ≤ (m : ℤ) - 1,
      exactLowerBandwidth (eigenPoly g) ≤ (m : ℕ∞),
      HasLowerBandwidthBound (eigenPoly g) m
    ] := by
  tfae_have 1 ↔ 3 := by
    rw [inStencilLayer_iff]
    refine ⟨fun ⟨g', lam', hH, _, hg'⟩ ↦ ?_, fun hg ↦ ⟨g, lam, rfl, rfl, hg⟩⟩
    obtain ⟨hg_eq, _⟩ := normalH_injective hH; rwa [hg_eq]
  tfae_have 2 ↔ 3 := mem_span_laurentT_Icc_iff (-1) ((m : ℤ) - 1) g
  tfae_have 4 ↔ 5 := exactLowerBandwidth_le_iff
  tfae_have 3 ↔ 4 := by
    refine ⟨fun hg ↦ ?_, fun hbw ↦ ?_⟩
    · by_cases hg0 : g = 0
      · subst hg0; rw [exactLowerBandwidth_eigenPoly_zero]; exact zero_le
      · obtain ⟨p, q, hsupp, hp, hq⟩ := exists_laurent_support_bounds hg0
        have hp_mem := hg p hp; have hq_mem := hg q hq
        obtain ⟨_, hcase_b, hcase_c⟩ := exactLowerBandwidth_eigenPoly_cases hsupp hp hq
        by_cases hq1 : q = -1
        · rw [(hcase_b ⟨hp_mem.1, hq1⟩).1]; exact zero_le
        · have hpq : p ≤ q := (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hp))).2
          rw [(hcase_c ⟨hp_mem.1, by omega⟩).1, Nat.cast_le]; omega
    · have hfin : exactLowerBandwidth (eigenPoly g) < ⊤ :=
        lt_of_le_of_lt hbw (ENat.natCast_lt_top m)
      have hneg := (exactLowerBandwidth_eigenPoly_lt_top_iff g).mp hfin
      intro j hj
      refine ⟨by by_contra hlt; exact hj (hneg j (by omega)), ?_⟩
      by_cases hg0 : g = 0
      · subst hg0; simp at hj
      · obtain ⟨p, q, hsupp, hp, hq⟩ := exists_laurent_support_bounds hg0
        have hp_ge : -1 ≤ p := by by_contra hlt; exact hp (hneg p (by omega))
        have hij := Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hj))
        by_cases hq1 : q = -1
        · omega
        · have hbw_eq :=
            (exactLowerBandwidth_eigenPoly_cases hsupp hp hq).2.2 ⟨hp_ge, by omega⟩ |>.1
          rw [hbw_eq, Nat.cast_le] at hbw; omega
  tfae_finish

private lemma inStencilLayer_iff_coeff {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (g : K[T;T⁻¹]) (lam : K) :
    inStencilLayer m (normalH g lam) (normalE g lam) ↔
      ∀ j : ℤ, g.coeff j ≠ 0 → -1 ≤ j ∧ j ≤ (m : ℤ) - 1 :=
  (stencil_bandwidth_filtration_tfae m g lam).out 1 3

private lemma inStencilLayer_iff_exactLowerBandwidth_le {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (g : K[T;T⁻¹]) (lam : K) :
    inStencilLayer m (normalH g lam) (normalE g lam) ↔
      exactLowerBandwidth (eigenPoly g) ≤ (m : ℕ∞) :=
  (stencil_bandwidth_filtration_tfae m g lam).out 1 4

/-- Exact-stratum correspondence $(E, H, F) \in \mathcal{L}_m \setminus \mathcal{L}_{m-1} \iff$
exact lower bandwidth $m$, for every $m \ge 1$ (`thm:filtration`, `eq:exact-strata`). -/
theorem inStencilLayer_sdiff_iff_exactLowerBandwidth {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) (g : K[T;T⁻¹]) (lam : K) :
    (inStencilLayer m (normalH g lam) (normalE g lam) ∧
      ¬ inStencilLayer (m - 1) (normalH g lam) (normalE g lam)) ↔
      exactLowerBandwidth (eigenPoly g) = (m : ℕ∞) := by
  rw [inStencilLayer_iff_exactLowerBandwidth_le m g lam,
    inStencilLayer_iff_exactLowerBandwidth_le (m - 1) g lam]
  refine ⟨fun ⟨hle, hnlt⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hfin : exactLowerBandwidth (eigenPoly g) < ⊤ :=
      lt_of_le_of_lt hle (ENat.natCast_lt_top m)
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hr, Nat.cast_le] at hle hnlt
    rw [← hr]; exact congrArg ((↑) : ℕ → ℕ∞) (by omega)
  · rw [heq, Nat.cast_le, Nat.cast_le]; exact ⟨le_rfl, by omega⟩

/-- General-operator form of the exact-stratum correspondence (`eq:exact-strata`). -/
theorem inStencilLayer_sdiff_exists_iff {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) (H E : LaurentShiftAlg K) :
    (inStencilLayer m H E ∧ ¬ inStencilLayer (m - 1) H E) ↔
      ∃ (g : K[T;T⁻¹]) (lam : K),
        H = normalH g lam ∧ E = normalE g lam ∧
        exactLowerBandwidth (eigenPoly g) = (m : ℕ∞) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hm_in, hm1_not⟩
    obtain ⟨g, lam, rfl, rfl, _⟩ := (inStencilLayer_iff m H E).mp hm_in
    exact ⟨g, lam, rfl, rfl,
      (inStencilLayer_sdiff_iff_exactLowerBandwidth hm g lam).mp ⟨hm_in, hm1_not⟩⟩
  · rintro ⟨g, lam, rfl, rfl, hbw⟩
    exact (inStencilLayer_sdiff_iff_exactLowerBandwidth hm g lam).mpr hbw

/-- Minimal stencil layer $\mathcal{L}_0$: translated falling-factorial systems with exact
lower bandwidth $0$ (`thm:filtration`). -/
theorem inStencilLayer_zero_bandwidth_iff {K : Type*} [Field K] [CharZero K]
    (g : K[T;T⁻¹]) (lam : K) :
    inStencilLayer 0 (normalH g lam) (normalE g lam) ↔
      (∃ c : K, g = LaurentPolynomial.C c * LaurentPolynomial.T (-1) ∧
        ∀ n : ℕ, eigenPoly g n = (descPochhammer K n).comp (Polynomial.X + Polynomial.C c)) ∧
      exactLowerBandwidth (eigenPoly g) = 0 := by
  have hle := inStencilLayer_iff_exactLowerBandwidth_le 0 g lam
  refine ⟨fun h0 ↦ ?_, fun ⟨_, hbw⟩ ↦ hle.mpr (le_of_eq hbw)⟩
  obtain ⟨c, lam', hH, _⟩ := (inStencilLayer_zero_iff (normalH g lam) (normalE g lam)).mp h0
  obtain ⟨rfl, _⟩ := normalH_injective hH
  exact ⟨⟨c, rfl, eigenPoly_minimalLayer c⟩, le_antisymm (hle.mp h0) zero_le⟩

end StencilBandwidthFiltration

section DOrthogonalityAndFavard

/-- $d$-orthogonality with regularity of a polynomial sequence $\{p_n\}_{n \ge 0}$ with respect
to a $d$-tuple of linear functionals $\mathbf{u} = (u_0, \dots, u_{d-1})$ on $\mathbb{K}[x]$
(`eq:d-orthogonality-definition`). -/
def IsDOrthogonalWrt {K : Type*} [CommRing K] (p : ℕ → K[X]) (d : ℕ)
    (u : Fin d → (K[X] →ₗ[K] K)) : Prop :=
  ∀ j : Fin d,
    (∀ m n : ℕ, n * d + (j : ℕ) < m → u j (p m * p n) = 0) ∧
    (∀ n : ℕ, u j (p n * p (n * d + (j : ℕ))) ≠ 0)

lemma isDOrthogonalWrt_iff {K : Type*} [CommRing K] (p : ℕ → K[X]) (d : ℕ)
    (u : Fin d → (K[X] →ₗ[K] K)) :
    IsDOrthogonalWrt p d u ↔
      ∀ j : Fin d,
        (∀ m n : ℕ, n * d + (j : ℕ) < m → u j (p m * p n) = 0) ∧
        (∀ n : ℕ, u j (p n * p (n * d + (j : ℕ))) ≠ 0) :=
  Iff.rfl

/-- Existence of a $d$-tuple of linear functionals making $\{p_n\}_{n \ge 0}$ a regular
$d$-orthogonal polynomial sequence ($d \ge 1$, `eq:d-orthogonality-definition`). -/
def IsRegularDOrthogonal {K : Type*} [CommRing K] (p : ℕ → K[X]) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ u : Fin d → (K[X] →ₗ[K] K), IsDOrthogonalWrt p d u

lemma isRegularDOrthogonal_iff {K : Type*} [CommRing K] (p : ℕ → K[X]) (d : ℕ) :
    IsRegularDOrthogonal p d ↔
      1 ≤ d ∧ ∃ u : Fin d → (K[X] →ₗ[K] K), IsDOrthogonalWrt p d u :=
  Iff.rfl

/-- Monic $(d + 2)$-term recurrence relation with nonvanishing deepest coefficient
$\beta_{n,d} \ne 0$ for $n \ge d$ (`eq:d-favard`). -/
def HasDRecurrence {K : Type*} [CommRing K] (p : ℕ → K[X]) (d : ℕ) : Prop :=
  ∃ β : ℕ → Fin (d + 1) → K,
    (∀ n : ℕ, d ≤ n → β n ⟨d, Nat.lt_succ_self d⟩ ≠ 0) ∧
    ∀ n : ℕ, Polynomial.X * p n = p (n + 1) +
      ∑ k : Fin (d + 1), if (k : ℕ) ≤ n then β n k • p (n - (k : ℕ)) else 0

lemma hasDRecurrence_iff {K : Type*} [CommRing K] (p : ℕ → K[X]) (d : ℕ) :
    HasDRecurrence p d ↔
      ∃ β : ℕ → Fin (d + 1) → K,
        (∀ n : ℕ, d ≤ n → β n ⟨d, Nat.lt_succ_self d⟩ ≠ 0) ∧
        ∀ n : ℕ, Polynomial.X * p n = p (n + 1) +
          ∑ k : Fin (d + 1), if (k : ℕ) ≤ n then β n k • p (n - (k : ℕ)) else 0 :=
  Iff.rfl

private def polySeq {K : Type*} [Field K] (p : ℕ → K[X])
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n) :
    Polynomial.Sequence K where
  elems' := p
  degree_eq' n := by rw [Polynomial.degree_eq_natDegree (hmon n).ne_zero, hdeg n]

private def polySeqBasis {K : Type*} [Field K] (p : ℕ → K[X])
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n) :
    Module.Basis ℕ K K[X] :=
  (polySeq p hmon hdeg).basis fun n ↦ by
    change IsUnit (p n).leadingCoeff; rw [(hmon n).leadingCoeff]; exact isUnit_one

private lemma polySeqBasis_apply {K : Type*} [Field K] (p : ℕ → K[X])
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n) (n : ℕ) :
    polySeqBasis p hmon hdeg n = p n :=
  (polySeq p hmon hdeg).basis_eq_self _ n

private lemma polySeqBasis_coord_apply {K : Type*} [Field K] (p : ℕ → K[X])
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n) (m n : ℕ) :
    (polySeqBasis p hmon hdeg).coord m (p n) = if n = m then 1 else 0 := by
  rw [← polySeqBasis_apply p hmon hdeg n, Module.Basis.coord_apply, Module.Basis.repr_self_apply]

private lemma polySeqBasis_sum_range_of_degree_lt {K : Type*} [Field K] (p : ℕ → K[X])
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    {N : ℕ} {v : K[X]} (hv : v.degree < (N : WithBot ℕ)) :
    v = ∑ m ∈ Finset.range N, (polySeqBasis p hmon hdeg).repr v m • p m := by
  classical
  let b := polySeqBasis p hmon hdeg
  have hmem : v ∈ Polynomial.degreeLT K N := Polynomial.mem_degreeLT.mpr hv
  rw [← (polySeq p hmon hdeg).span_degreeLT (m := N) (fun i _ ↦ by
    change IsUnit (p i).leadingCoeff; rw [(hmon i).leadingCoeff]; exact isUnit_one),
    Finsupp.mem_span_image_iff_linearCombination] at hmem
  obtain ⟨l, hl_supp, hl_eq⟩ := hmem
  have hrepr : b.repr v = l := by
    rw [← hl_eq]
    have hcoe : (⇑(polySeq p hmon hdeg) : ℕ → K[X]) = ⇑b :=
      funext fun i ↦ (polySeqBasis_apply p hmon hdeg i).symm
    rw [hcoe]; exact Module.Basis.repr_linearCombination _ l
  have hrep := b.linearCombination_repr v
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
  have hsub : (b.repr v).support ⊆ Finset.range N := fun m hm ↦ by
    rw [Finset.mem_range]
    exact Set.mem_Iio.mp ((Finsupp.mem_supported K l).mp hl_supp (by rwa [← hrepr]))
  nth_rw 1 [← hrep]
  refine (Finset.sum_subset hsub fun m _ hm ↦ ?_).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  · rw [Finsupp.notMem_support_iff.mp hm, zero_smul]
  · rw [polySeqBasis_apply]

private lemma X_mul_sub_succ_degree_lt {K : Type*} [Field K] {p : ℕ → K[X]}
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n) (n : ℕ) :
    (Polynomial.X * p n - p (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have hxmon : (Polynomial.X * p n).Monic := Polynomial.monic_X.mul (hmon n)
  have hxdeg : (Polynomial.X * p n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hxmon.ne_zero, Polynomial.natDegree_X_mul (hmon n).ne_zero,
      hdeg n]
  have hsdeg : (p (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (hmon (n + 1)).ne_zero, hdeg (n + 1)]
  have hlt := Polynomial.degree_sub_lt_left (hxdeg.trans hsdeg.symm) hxmon.ne_zero
    (by rw [hxmon.leadingCoeff, (hmon (n + 1)).leadingCoeff])
  rwa [hxdeg] at hlt

/-- Forward direction of Maroni's generalized Favard theorem (`eq:d-orthogonality-definition`,
`eq:d-favard`): every regular $d$-orthogonal monic polynomial sequence satisfies a $(d + 2)$-term
recurrence with $\beta_{n,d} \ne 0$ for all $n \ge d$. -/
theorem generalized_favard_forward {K : Type*} [Field K] {p : ℕ → K[X]} {d : ℕ}
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (hreg : IsRegularDOrthogonal p d) :
    HasDRecurrence p d := by
  obtain ⟨hd, u, hu⟩ := hreg
  let b := polySeqBasis p hmon hdeg
  let α : ℕ → ℕ → K := fun n m ↦ b.repr (Polynomial.X * p n - p (n + 1)) m
  have hXpq : ∀ n : ℕ,
      Polynomial.X * p n = p (n + 1) + ∑ m ∈ Finset.range (n + 1), α n m • p m := fun n ↦
    eq_add_of_sub_eq'
      (polySeqBasis_sum_range_of_degree_lt p hmon hdeg (X_mul_sub_succ_degree_lt hmon hdeg n))
  have hlhs_extract : ∀ (n m q : ℕ) (j : Fin d), q * d + (j : ℕ) = m → m ≤ n →
      (∀ i < m, α n i = 0) →
      u j ((Polynomial.X * p n) * p q) = α n m * u j (p q * p m) := by
    intro n m q j hm_eq hmn hlt0
    rw [hXpq n, add_mul, map_add, Finset.sum_mul, map_sum,
      (hu j).1 (n + 1) q (by rw [hm_eq]; omega), zero_add, Finset.sum_eq_single m]
    · rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (p m) (p q)]
    · intro i hi hne; rw [Finset.mem_range] at hi; rw [smul_mul_assoc, map_smul, smul_eq_mul]
      rcases lt_or_gt_of_ne hne with him | hmi
      · rw [hlt0 i him, zero_mul]
      · rw [(hu j).1 i q (by rw [hm_eq]; exact hmi), mul_zero]
    · intro hm_not; exact False.elim (hm_not (Finset.mem_range.mpr (by omega)))
  have hrhs_sum0 : ∀ (n q : ℕ) (j : Fin d), q * d + (j : ℕ) < n →
      ∑ r ∈ Finset.range (q + 1), u j (p n * (α q r • p r)) = 0 := fun n q j hlt ↦
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr; rw [mul_smul_comm, map_smul, smul_eq_mul]
      have hr_lt : r * d + (j : ℕ) < n :=
        lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _) hlt
      rw [(hu j).1 n r hr_lt, mul_zero]
  have hvanish : ∀ (n m : ℕ), m + d < n → α n m = 0 := by
    intro n m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hlt
      let q : ℕ := m / d; let j : Fin d := ⟨m % d, Nat.mod_lt m hd⟩
      have hm_eq : q * d + (j : ℕ) = m := by
        simpa [q, j, Nat.mul_comm] using Nat.div_add_mod m d
      have hcomm : u j ((Polynomial.X * p n) * p q) = u j (p n * (Polynomial.X * p q)) := by
        ring_nf
      have hlhs := hlhs_extract n m q j hm_eq (by omega) (fun i him ↦ ih i him (by omega))
      have hrhs : u j (p n * (Polynomial.X * p q)) = 0 := by
        rw [hXpq q, mul_add, map_add, Finset.mul_sum, map_sum,
          (hu j).1 n (q + 1) (by rw [Nat.add_mul, one_mul, Nat.add_right_comm, hm_eq]; exact hlt),
          hrhs_sum0 n q j (by rw [hm_eq]; omega), add_zero]
      rw [hlhs, hrhs] at hcomm
      exact (mul_eq_zero.mp hcomm).resolve_right (by simpa [hm_eq] using (hu j).2 q)
  let β : ℕ → Fin (d + 1) → K := fun n k ↦
    if (k : ℕ) ≤ n then α n (n - (k : ℕ)) else 0
  refine ⟨β, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · let m : ℕ := n - d; let q : ℕ := m / d; let j : Fin d := ⟨m % d, Nat.mod_lt m hd⟩
    have hm_eq : q * d + (j : ℕ) = m := by
      simpa [q, j, Nat.mul_comm] using Nat.div_add_mod m d
    have hcomm : u j ((Polynomial.X * p n) * p q) = u j (p n * (Polynomial.X * p q)) := by
      ring_nf
    have hlhs := hlhs_extract n m q j hm_eq (Nat.sub_le n d)
      (fun i him ↦ hvanish n i (by dsimp only [m] at him; omega))
    have hn_eq : n = (q + 1) * d + (j : ℕ) := by
      rw [Nat.add_mul, one_mul, Nat.add_right_comm, hm_eq]; exact (Nat.sub_add_cancel hn).symm
    have hrhs : u j (p n * (Polynomial.X * p q)) =
        u j (p (q + 1) * p ((q + 1) * d + (j : ℕ))) := by
      rw [hXpq q, mul_add, map_add, Finset.mul_sum, map_sum,
        hrhs_sum0 n q j (by rw [hm_eq]; dsimp only [m]; omega), add_zero,
        mul_comm (p n) (p (q + 1)), ← hn_eq]
    rw [hlhs, hrhs] at hcomm
    rw [show β n ⟨d, Nat.lt_succ_self d⟩ = α n m from ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    intro h0; rw [h0, zero_mul] at hcomm; exact (hu j).2 (q + 1) hcomm.symm
  · rw [hXpq n]; congr 1
    have hfin : (∑ k : Fin (d + 1), if (k : ℕ) ≤ n then β n k • p (n - (k : ℕ)) else 0) =
        ∑ k ∈ Finset.range (d + 1), if k ≤ n then α n (n - k) • p (n - k) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [β]; split_ifs <;> rfl
    rw [hfin, ← Finset.sum_filter]
    have hbij :
        (∑ k ∈ (Finset.range (d + 1)).filter (· ≤ n), α n (n - k) • p (n - k)) =
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ n - m ≤ d), α n m • p m := by
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
      · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨n - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro k _; rfl
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    split_ifs with hle
    · rfl
    · rw [hvanish n m (by omega), zero_smul]

/-- Backward direction of Maroni's generalized Favard theorem (`eq:d-orthogonality-definition`,
`eq:d-favard`): for $d \ge 1$, any monic polynomial sequence satisfying a $(d + 2)$-term recurrence
with $\beta_{n,d} \ne 0$ ($n \ge d$) is regular $d$-orthogonal with respect to the coordinate
functionals $u_j = p_j^*$ ($0 \le j \le d - 1$). -/
theorem generalized_favard_backward {K : Type*} [Field K] {p : ℕ → K[X]} {d : ℕ}
    (hd : 1 ≤ d) (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (hrec : HasDRecurrence p d) :
    IsRegularDOrthogonal p d := by
  obtain ⟨β, hβ_ne, hβ_eq⟩ := hrec
  let b := polySeqBasis p hmon hdeg
  let u : Fin d → (K[X] →ₗ[K] K) := fun j ↦ b.coord (j : ℕ)
  have hu_pow : ∀ (j : Fin d) (k : ℕ),
      (∀ m : ℕ, k * d + (j : ℕ) < m → u j (Polynomial.X ^ k * p m) = 0) ∧
      u j (Polynomial.X ^ k * p (k * d + (j : ℕ))) ≠ 0 := by
    intro j k
    induction k with
    | zero =>
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rw [pow_zero, one_mul]; change b.coord (j : ℕ) (p m) = 0
        rw [polySeqBasis_coord_apply, ite_eq_right_iff]; intro heq; omega
      · rw [pow_zero, one_mul, zero_mul, zero_add]; change b.coord (j : ℕ) (p (j : ℕ)) ≠ 0
        rw [polySeqBasis_coord_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact one_ne_zero
    | succ k ih =>
      have hexp_u : ∀ m : ℕ,
          u j (Polynomial.X ^ (k + 1) * p m) =
            u j (Polynomial.X ^ k * p (m + 1)) +
              ∑ r : Fin (d + 1),
                if (r : ℕ) ≤ m then β m r * u j (Polynomial.X ^ k * p (m - (r : ℕ))) else 0 := by
        intro m
        rw [pow_succ, mul_assoc, hβ_eq m, mul_add, map_add, Finset.mul_sum, map_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs
        · rw [mul_smul_comm, map_smul, smul_eq_mul]
        · rw [mul_zero, map_zero]
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · rw [hexp_u m]
        have h1 : u j (Polynomial.X ^ k * p (m + 1)) = 0 :=
          ih.1 (m + 1) (by rw [Nat.add_mul, one_mul] at hm; omega)
        have h2 : ∑ r : Fin (d + 1),
            (if (r : ℕ) ≤ m then β m r * u j (Polynomial.X ^ k * p (m - (r : ℕ))) else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          split_ifs with hr
          · have hr_le : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.isLt
            rw [ih.1 (m - (r : ℕ)) (by rw [Nat.add_mul, one_mul] at hm; omega), mul_zero]
          · rfl
        rw [h1, h2, add_zero]
      · let m : ℕ := (k + 1) * d + (j : ℕ)
        have hm_ge : d ≤ m := by dsimp only [m]; rw [Nat.add_mul, one_mul]; omega
        rw [hexp_u m]
        have h1 : u j (Polynomial.X ^ k * p (m + 1)) = 0 :=
          ih.1 (m + 1) (by dsimp only [m]; rw [Nat.add_mul, one_mul]; omega)
        let rd : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
        have h2 : ∑ r : Fin (d + 1),
            (if (r : ℕ) ≤ m then β m r * u j (Polynomial.X ^ k * p (m - (r : ℕ))) else 0) =
            β m rd * u j (Polynomial.X ^ k * p (k * d + (j : ℕ))) := by
          rw [Finset.sum_eq_single rd]
          · have hsub : m - (rd : ℕ) = k * d + (j : ℕ) := by
              dsimp only [m, rd]; rw [Nat.add_mul, one_mul]; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_ge h, hsub]
          · intro r _ hne
            have hr_lt : (r : ℕ) < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt)
              (fun heq ↦ hne (Fin.ext heq))
            have hrm : (r : ℕ) ≤ m := le_trans (le_of_lt hr_lt) hm_ge
            have hlt : k * d + (j : ℕ) < m - (r : ℕ) := by
              dsimp only [m]; rw [Nat.add_mul, one_mul]; omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hrm h, ih.1 (m - (r : ℕ)) hlt, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ rd))
        rw [h1, zero_add, h2]; exact mul_ne_zero (hβ_ne m hm_ge) ih.2
  have hpn_exp : ∀ n : ℕ, p n = ∑ i ∈ Finset.range (n + 1), (p n).coeff i • Polynomial.X ^ i := by
    intro n; conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (p n), hdeg n]
    exact Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul' _ _
  refine ⟨hd, u, fun j ↦ ⟨fun m n hm ↦ ?_, fun n ↦ ?_⟩⟩
  · rw [mul_comm, hpn_exp n, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [smul_mul_assoc, map_smul, smul_eq_mul]
    have hlt : i * d + (j : ℕ) < m :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _) hm
    rw [(hu_pow j i).1 m hlt, mul_zero]
  · rw [hpn_exp n, Finset.sum_mul, map_sum, Finset.sum_eq_single n]
    · have hlead : (p n).coeff n = 1 := by
        have h := (hmon n).coeff_natDegree; rwa [hdeg n] at h
      rw [smul_mul_assoc, map_smul, smul_eq_mul, hlead, one_mul]; exact (hu_pow j n).2
    · intro i hi hne; rw [Finset.mem_range] at hi; rw [smul_mul_assoc, map_smul, smul_eq_mul]
      have hlt : i * d + (j : ℕ) < n * d + (j : ℕ) :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) hd) _
      rw [(hu_pow j i).1 (n * d + (j : ℕ)) hlt, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- Maroni's generalized Favard theorem (`eq:d-orthogonality-definition`, `eq:d-favard`) for any
$d \ge 1$ and any monic degree-graded polynomial sequence $\{p_n\}_{n \ge 0}$. -/
theorem generalized_favard_iff {K : Type*} [Field K] {p : ℕ → K[X]} {d : ℕ}
    (hd : 1 ≤ d) (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n) :
    IsRegularDOrthogonal p d ↔ HasDRecurrence p d :=
  ⟨generalized_favard_forward hmon hdeg, generalized_favard_backward hd hmon hdeg⟩

/-- Any monic polynomial sequence satisfying `HasDRecurrence p d` has exact lower bandwidth
equal to $d$. -/
lemma hasDRecurrence_exactLowerBandwidth_eq {K : Type*} [Field K] {p : ℕ → K[X]} {d : ℕ}
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (hrec : HasDRecurrence p d) :
    exactLowerBandwidth p = (d : ℕ∞) := by
  obtain ⟨β, hβ_ne, hβ_eq⟩ := hrec
  rw [exactLowerBandwidth_eq_iff]
  refine ⟨fun n ↦ ?_, fun r hlt hr ↦ ?_⟩
  · rw [hβ_eq n]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨n + 1, ⟨le_rfl, by omega⟩, rfl⟩)
      (Submodule.sum_mem _ fun k _ ↦ ?_)
    split_ifs with hk
    · have hkd : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n - (k : ℕ), ⟨by omega, by omega⟩, rfl⟩)
    · exact Submodule.zero_mem _
  · let b := polySeqBasis p hmon hdeg
    have hcoord0 : ∀ m : ℕ, b.coord 0 (p m) = if m = 0 then 1 else 0 :=
      polySeqBasis_coord_apply p hmon hdeg 0
    have hcoord0_span : ∀ v ∈ Submodule.span K (p '' {m : ℕ | m ≤ d + 1 ∧ d ≤ m + r}),
        b.coord 0 v = 0 := fun v hv ↦ by
      induction hv using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨m, ⟨_, hm2⟩, rfl⟩ := hm
        rw [hcoord0, ite_eq_right_iff]; intro hm0; omega
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
    have hzero := hcoord0_span (Polynomial.X * p d) (hr d)
    rw [hβ_eq d, map_add, map_sum] at hzero
    have hsucc0 : b.coord 0 (p (d + 1)) = 0 := by rw [hcoord0, ite_eq_right_iff.mpr (by omega)]
    let kd : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    have hsum0 : ∑ k : Fin (d + 1),
        b.coord 0 (if (k : ℕ) ≤ d then β d k • p (d - (k : ℕ)) else 0) = β d kd := by
      rw [Finset.sum_eq_single kd]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self, map_smul, hcoord0,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul, mul_one]
      · intro k _ hne
        have hk_lt : (k : ℕ) < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
          (fun heq ↦ hne (Fin.ext heq))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hk_lt) h, map_smul, hcoord0,
          ite_eq_right_iff.mpr (by omega), smul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ kd))
    rw [hsucc0, zero_add, hsum0] at hzero
    exact hβ_ne d le_rfl hzero

end DOrthogonalityAndFavard

section NestedLociAndRegularLocus

/-- The 1-dimensional minimal shear space $\mathbb{K} S^{-1} \subset R$ (`cor:d-orthogonal`). -/
def minimalShearSubmodule (K : Type*) [CommRing K] : Submodule K K[T;T⁻¹] :=
  Submodule.span K {(LaurentPolynomial.T (-1) : K[T;T⁻¹])}

/-- The 2-dimensional first-layer shear space $\mathrm{span}_{\mathbb{K}}\{S^{-1}, 1\} \subset R$
(`cor:d-orthogonal`). -/
def firstShearSubmodule (K : Type*) [CommRing K] : Submodule K K[T;T⁻¹] :=
  Submodule.span K
    ((fun j : ℤ ↦ (LaurentPolynomial.T j : K[T;T⁻¹])) '' Set.Icc (-1 : ℤ) 0)

/-- The finite-band shear space $S^{-1}\mathbb{K}[S] \subset R$ (`cor:d-orthogonal`). -/
def finiteBandShearSubmodule (K : Type*) [CommRing K] : Submodule K K[T;T⁻¹] :=
  Submodule.span K
    ((fun j : ℤ ↦ (LaurentPolynomial.T j : K[T;T⁻¹])) '' Set.Ici (-1 : ℤ))

/-- Membership in $\mathbb{K} S^{-1}$ (`minimalShearSubmodule`). -/
lemma mem_minimalShearSubmodule_iff {K : Type*} [CommRing K] (g : K[T;T⁻¹]) :
    g ∈ minimalShearSubmodule K ↔ ∀ j : ℤ, g.coeff j ≠ 0 → j = -1 := by
  have hsing : ({(LaurentPolynomial.T (-1) : K[T;T⁻¹])} : Set K[T;T⁻¹]) =
      (fun j : ℤ ↦ (LaurentPolynomial.T j : K[T;T⁻¹])) '' {-1} := by ext x; simp
  rw [minimalShearSubmodule, hsing, mem_span_laurentT_iff]
  simp only [Set.mem_singleton_iff]

/-- Explicit form $g(S) = c S^{-1}$ for `minimalShearSubmodule`. -/
lemma mem_minimalShearSubmodule_iff_exists {K : Type*} [CommRing K] (g : K[T;T⁻¹]) :
    g ∈ minimalShearSubmodule K ↔
      ∃ c : K, g = LaurentPolynomial.C c * LaurentPolynomial.T (-1) := by
  rw [mem_minimalShearSubmodule_iff]
  refine ⟨fun hg ↦ ⟨g.coeff (-1), ?_⟩, ?_⟩
  · ext j; rw [← LaurentPolynomial.single_eq_C_mul_T]
    change g.coeff j = (Finsupp.single (-1 : ℤ) (g.coeff (-1))) j
    rw [Finsupp.single_apply]
    split_ifs with hj
    · subst hj; rfl
    · by_contra hne; exact hj (hg j hne).symm
  · rintro ⟨c, rfl⟩ j hj
    rw [← LaurentPolynomial.single_eq_C_mul_T] at hj
    change (Finsupp.single (-1 : ℤ) c) j ≠ 0 at hj
    rw [Finsupp.single_apply] at hj
    split_ifs at hj with heq
    · exact heq.symm
    · exact False.elim (hj rfl)

/-- Membership in $\mathrm{span}_{\mathbb{K}}\{S^{-1}, 1\}$ (`firstShearSubmodule`). -/
lemma mem_firstShearSubmodule_iff {K : Type*} [CommRing K] (g : K[T;T⁻¹]) :
    g ∈ firstShearSubmodule K ↔ ∀ j : ℤ, g.coeff j ≠ 0 → -1 ≤ j ∧ j ≤ 0 :=
  mem_span_laurentT_Icc_iff (-1) 0 g

/-- Membership in $S^{-1}\mathbb{K}[S]$ (`finiteBandShearSubmodule`). -/
lemma mem_finiteBandShearSubmodule_iff {K : Type*} [CommRing K] (g : K[T;T⁻¹]) :
    g ∈ finiteBandShearSubmodule K ↔ ∀ j : ℤ, j < -1 → g.coeff j = 0 := by
  rw [finiteBandShearSubmodule, mem_span_laurentT_iff]
  simp only [Set.mem_Ici]
  refine ⟨fun h j hj ↦ by_contra fun hc ↦ by have := h j hc; omega,
    fun h j hc ↦ by_contra fun hlt ↦ hc (h j (not_le.mp hlt))⟩

/-- The $m$th one-sided stencil layer $\mathcal{L}_m$ as a set of operator pairs $(H, E)$. -/
def stencilLayerSet (K : Type*) [Field K] (m : ℕ) :
    Set (LaurentShiftAlg K × LaurentShiftAlg K) :=
  {p | inStencilLayer m p.1 p.2}

/-- The union $\bigcup_{m \ge 0} \mathcal{L}_m$ of all one-sided stencil layers. -/
def finiteLayerUnionSet (K : Type*) [Field K] :
    Set (LaurentShiftAlg K × LaurentShiftAlg K) :=
  ⋃ m : ℕ, stencilLayerSet K m

/-- The full locus of all fixed-lowering $\mathfrak{sl}_2$-triples $(H, E, 1 - S)$. -/
def fixedLoweringTripleSet (K : Type*) [CommRing K] :
    Set (LaurentShiftAlg K × LaurentShiftAlg K) :=
  {p | IsSl2Triple p.1 p.2 (opF : LaurentShiftAlg K)}

/-- Strict nested chain of shear subspaces $\mathbb{K}S^{-1} \subset \mathrm{span}\{S^{-1}, 1\}
\subset S^{-1}\mathbb{K}[S] \subset \mathbb{K}[S, S^{-1}]$ and matching operator loci
(`cor:d-orthogonal`). -/
theorem nested_loci_strict_chain (K : Type*) [Field K] [CharZero K] :
    (minimalShearSubmodule K < firstShearSubmodule K ∧
      firstShearSubmodule K < finiteBandShearSubmodule K ∧
      finiteBandShearSubmodule K < (⊤ : Submodule K K[T;T⁻¹])) ∧
    (stencilLayerSet K 0 ⊂ stencilLayerSet K 1 ∧
      stencilLayerSet K 1 ⊂ finiteLayerUnionSet K ∧
      finiteLayerUnionSet K ⊂ fixedLoweringTripleSet K) := by
  have hsub01 : minimalShearSubmodule K ≤ firstShearSubmodule K := fun g hg ↦
    (mem_firstShearSubmodule_iff g).mpr fun j hj ↦ by
      have := (mem_minimalShearSubmodule_iff g).mp hg j hj; omega
  have hsub1f : firstShearSubmodule K ≤ finiteBandShearSubmodule K := fun g hg ↦
    (mem_finiteBandShearSubmodule_iff g).mpr fun j hj ↦ by
      by_contra hne; have := (mem_firstShearSubmodule_iff g).mp hg j hne; omega
  have hw1_in : (1 : K[T;T⁻¹]) ∈ firstShearSubmodule K := by
    rw [mem_firstShearSubmodule_iff, ← LaurentPolynomial.T_zero]
    intro j hj; rw [coeff_laurentT] at hj
    split_ifs at hj with heq <;> first | omega | exact False.elim (hj rfl)
  have hw1_not : (1 : K[T;T⁻¹]) ∉ minimalShearSubmodule K := fun hmem ↦ by
    have := (mem_minimalShearSubmodule_iff (1 : K[T;T⁻¹])).mp hmem 0 (by simp); omega
  have hw2_in : (LaurentPolynomial.T 1 : K[T;T⁻¹]) ∈ finiteBandShearSubmodule K := by
    rw [mem_finiteBandShearSubmodule_iff]; intro j hj
    rw [coeff_laurentT]; split_ifs with heq <;> first | omega | rfl
  have hw2_not : (LaurentPolynomial.T 1 : K[T;T⁻¹]) ∉ firstShearSubmodule K := fun hmem ↦ by
    have := (mem_firstShearSubmodule_iff (LaurentPolynomial.T 1 : K[T;T⁻¹])).mp hmem 1 (by simp)
    omega
  have hw3_not : (LaurentPolynomial.T (-2) : K[T;T⁻¹]) ∉ finiteBandShearSubmodule K := fun h ↦ by
    have h0 := (mem_finiteBandShearSubmodule_iff (LaurentPolynomial.T (-2) : K[T;T⁻¹])).mp
      h (-2) (by omega)
    simp at h0
  have hlayer_sub01 : stencilLayerSet K 0 ⊆ stencilLayerSet K 1 := by
    rintro ⟨H, E⟩ h0
    obtain ⟨g, lam, rfl, rfl, hg⟩ := (inStencilLayer_iff 0 H E).mp h0
    exact (inStencilLayer_iff 1 _ _).mpr ⟨g, lam, rfl, rfl, fun j hj ↦ by
      have := hg j hj; omega⟩
  have hlayer_sub1f : stencilLayerSet K 1 ⊆ finiteLayerUnionSet K := fun _ h1 ↦
    Set.mem_iUnion.mpr ⟨1, h1⟩
  have hlayer_subfa : finiteLayerUnionSet K ⊆ fixedLoweringTripleSet K := by
    rintro ⟨H, E⟩ hf; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hf
    exact ((inStencilLayer_def m H E).mp hm).1
  have hT1_in : (normalH (LaurentPolynomial.T 1 : K[T;T⁻¹]) (0 : K),
      normalE (LaurentPolynomial.T 1 : K[T;T⁻¹]) (0 : K)) ∈ stencilLayerSet K 2 :=
    (inStencilLayer_iff 2 _ _).mpr ⟨LaurentPolynomial.T 1, 0, rfl, rfl, fun j hj ↦ by
      rw [coeff_laurentT] at hj
      split_ifs at hj with heq <;> first | omega | exact False.elim (hj rfl)⟩
  have hT1_not : (normalH (LaurentPolynomial.T 1 : K[T;T⁻¹]) (0 : K),
      normalE (LaurentPolynomial.T 1 : K[T;T⁻¹]) (0 : K)) ∉ stencilLayerSet K 1 := fun h1 ↦
    hw2_not ((mem_firstShearSubmodule_iff _).mpr
      ((inStencilLayer_iff_coeff 1 (LaurentPolynomial.T 1) (0 : K)).mp h1))
  have hTm2_in : (normalH (LaurentPolynomial.T (-2) : K[T;T⁻¹]) (0 : K),
      normalE (LaurentPolynomial.T (-2) : K[T;T⁻¹]) (0 : K)) ∈ fixedLoweringTripleSet K := by
    rw [fixedLoweringTripleSet, Set.mem_ofPred_eq, isSl2Triple_fixedLowering_iff]
    exact ⟨(LaurentPolynomial.T (-2), 0), ⟨rfl, rfl⟩, fun p' ⟨h1, _⟩ ↦ by
      obtain ⟨hg, hl⟩ := normalH_injective h1; exact Prod.ext hg.symm hl.symm⟩
  have hTm2_not : (normalH (LaurentPolynomial.T (-2) : K[T;T⁻¹]) (0 : K),
      normalE (LaurentPolynomial.T (-2) : K[T;T⁻¹]) (0 : K)) ∉ finiteLayerUnionSet K := by
    intro hf; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hf
    have := (inStencilLayer_iff_coeff m (LaurentPolynomial.T (-2)) (0 : K)).mp hm (-2) (by simp)
    omega
  refine ⟨⟨lt_of_le_of_ne hsub01 fun h ↦ hw1_not (h ▸ hw1_in),
      lt_of_le_of_ne hsub1f fun h ↦ hw2_not (h ▸ hw2_in),
      lt_of_le_of_ne le_top fun h ↦ hw3_not (h.symm ▸ Submodule.mem_top)⟩,
    ⟨⟨hlayer_sub01, fun hsub ↦ hw1_not ?_⟩,
      ⟨hlayer_sub1f, fun hsub ↦ hT1_not (hsub (Set.mem_iUnion.mpr ⟨2, hT1_in⟩))⟩,
      ⟨hlayer_subfa, fun hsub ↦ hTm2_not (hsub hTm2_in)⟩⟩⟩
  have h1 : (normalH (1 : K[T;T⁻¹]) (0 : K), normalE (1 : K[T;T⁻¹]) (0 : K)) ∈
      stencilLayerSet K 1 :=
    (inStencilLayer_iff 1 _ _).mpr ⟨1, 0, rfl, rfl, (mem_firstShearSubmodule_iff _).mp hw1_in⟩
  exact (mem_minimalShearSubmodule_iff _).mpr fun j hj ↦ by
    have := (inStencilLayer_iff_coeff 0 (1 : K[T;T⁻¹]) (0 : K)).mp (hsub h1) j hj
    rw [← LaurentPolynomial.T_zero, coeff_laurentT] at hj
    split_ifs at hj <;> omega

/-- Exact correspondence `(i)`--`(iv)` between the four nested shear spaces and the four
degree-side/operator regimes (`cor:d-orthogonal`). -/
theorem nested_loci_correspondence {K : Type*} [Field K] [CharZero K]
    (g : K[T;T⁻¹]) (lam : K) :
    ((normalH g lam, normalE g lam) ∈ fixedLoweringTripleSet K ↔
        g ∈ (⊤ : Submodule K K[T;T⁻¹])) ∧
      (g ∈ finiteBandShearSubmodule K ↔
        (normalH g lam, normalE g lam) ∈ finiteLayerUnionSet K ∧
        exactLowerBandwidth (eigenPoly g) < ⊤) ∧
      (g ∈ firstShearSubmodule K ↔
        (normalH g lam, normalE g lam) ∈ stencilLayerSet K 1 ∧
        HasLowerBandwidthBound (eigenPoly g) 1 ∧
        ∀ n : ℕ, Polynomial.X * eigenPoly g n =
          eigenPoly g (n + 1) + ((n : K) - degreeRecurrenceCoeff g 0) • eigenPoly g n -
            (if 1 ≤ n then
              (degreeRecurrenceCoeff g 1 * (n : K)) • eigenPoly g (n - 1) else 0)) ∧
      (g ∈ minimalShearSubmodule K ↔
        (normalH g lam, normalE g lam) ∈ stencilLayerSet K 0 ∧
        exactLowerBandwidth (eigenPoly g) = 0 ∧
        (∃ c : K, ∀ n : ℕ, eigenPoly g n =
          (descPochhammer K n).comp (Polynomial.X + Polynomial.C c)) ∧
        ∀ n : ℕ, Polynomial.X * eigenPoly g n =
          eigenPoly g (n + 1) + ((n : K) - g.coeff (-1)) • eigenPoly g n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
    rw [fixedLoweringTripleSet, Set.mem_ofPred_eq, isSl2Triple_fixedLowering_iff]
    exact ⟨(g, lam), ⟨rfl, rfl⟩, fun p' ⟨h1, _⟩ ↦ by
      obtain ⟨hg, hl⟩ := normalH_injective h1; exact Prod.ext hg.symm hl.symm⟩
  · rw [mem_finiteBandShearSubmodule_iff]
    refine ⟨fun hg ↦ ⟨?_, (exactLowerBandwidth_eigenPoly_lt_top_iff g).mpr hg⟩,
      fun ⟨_, hfin⟩ ↦ (exactLowerBandwidth_eigenPoly_lt_top_iff g).mp hfin⟩
    have hfin := (exactLowerBandwidth_eigenPoly_lt_top_iff g).mpr hg
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    exact Set.mem_iUnion.mpr ⟨r, (inStencilLayer_iff_exactLowerBandwidth_le r g lam).mpr
      (le_of_eq hr.symm)⟩
  · rw [mem_firstShearSubmodule_iff]
    have h31 : (∀ j : ℤ, g.coeff j ≠ 0 → -1 ≤ j ∧ j ≤ 0) ↔
        inStencilLayer 1 (normalH g lam) (normalE g lam) := by
      simpa using (inStencilLayer_iff_coeff 1 g lam).symm
    have h35 : (∀ j : ℤ, g.coeff j ≠ 0 → -1 ≤ j ∧ j ≤ 0) ↔
        HasLowerBandwidthBound (eigenPoly g) 1 := by
      simpa using (stencil_bandwidth_filtration_tfae 1 g lam).out 3 5
    refine ⟨fun hg ↦ ⟨h31.mp hg, h35.mp hg, fun n ↦ ?_⟩, fun ⟨hlayer, _, _⟩ ↦ h31.mpr hlayer⟩
    have hzero : ∀ k : ℕ, 1 < k → degreeRecurrenceCoeff g k = 0 :=
      (hasLowerBandwidthBound_eigenPoly_iff g 1).mp (h35.mp hg)
    rw [eigenPoly_mul_X g n]; congr 1
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]; symm; rw [Finset.sum_eq_single 1]
      · simp
      · intro k hk _; rw [Finset.mem_Icc] at hk; rw [hzero k (by omega), zero_mul, zero_smul]
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      exact Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
  · rw [mem_minimalShearSubmodule_iff_exists]
    refine ⟨?_, fun ⟨hlayer, _, _, _⟩ ↦
      ((inStencilLayer_zero_bandwidth_iff g lam).mp hlayer).1.imp fun c hc ↦ hc.1⟩
    rintro ⟨c, rfl⟩
    have hlayer : (normalH (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam,
        normalE (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) lam) ∈ stencilLayerSet K 0 :=
      (inStencilLayer_zero_iff _ _).mpr ⟨c, lam, rfl, rfl⟩
    have hbw0 := ((inStencilLayer_zero_bandwidth_iff _ lam).mp hlayer).2
    refine ⟨hlayer, hbw0, ⟨c, eigenPoly_minimalLayer c⟩, fun n ↦ ?_⟩
    have hzero : ∀ k : ℕ, 0 < k →
        degreeRecurrenceCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) k = 0 :=
      (hasLowerBandwidthBound_eigenPoly_iff _ 0).mp (exactLowerBandwidth_eq_zero_iff.mp hbw0)
    have hseries :
        degreeRecurrenceSeries (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) =
          PowerSeries.C c := by
      rw [degreeRecurrenceSeries_def, mul_comm, mul_assoc, ← LaurentPolynomial.T_add,
        neg_add_cancel, LaurentPolynomial.T_zero, mul_one,
        LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
      rfl
    have hh0 : degreeRecurrenceCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) 0 =
        (LaurentPolynomial.C c * LaurentPolynomial.T (-1)).coeff (-1) := by
      rw [degreeRecurrenceCoeff_apply, hseries, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_C, ← LaurentPolynomial.single_eq_C_mul_T]
      change _ = (Finsupp.single (-1 : ℤ) c) (-1); simp
    rw [eigenPoly_mul_X, hh0]
    have hsum0 : ∑ k ∈ Finset.Icc 1 n,
        (degreeRecurrenceCoeff (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) k *
          (n.descFactorial k : K)) •
          eigenPoly (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) (n - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [hzero k (by omega), zero_mul, zero_smul]
    rw [hsum0, sub_zero]

/-- If $g(S) = \sum_{j=-1}^{q} c_j S^j$ with $q \ge 0$ and $c_q \ne 0$, then its eigenbasis
$\{p_n\}$ is a regular $(q + 1)$-orthogonal polynomial sequence (`cor:d-orthogonal`). -/
theorem regular_dOrthogonal_of_bounds {K : Type*} [Field K] [CharZero K]
    {g : K[T;T⁻¹]} {q : ℤ} (hsupp : g.coeff.support ⊆ Finset.Icc (-1) q)
    (hq0 : 0 ≤ q) (hq : g.coeff q ≠ 0) :
    IsRegularDOrthogonal (eigenPoly g) (q + 1).toNat := by
  have hg0 : g ≠ 0 := fun h ↦ hq (by simp [h])
  obtain ⟨p, q', hsupp', hp', hq'⟩ := exists_laurent_support_bounds hg0
  have hp_ge : -1 ≤ p := (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hp'))).1
  have hq_le : q' ≤ q := (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hq'))).2
  have hq_ge : q ≤ q' := (Finset.mem_Icc.mp (hsupp' (Finsupp.mem_support_iff.mpr hq))).2
  have hq_eq : q' = q := le_antisymm hq_le hq_ge
  subst q'
  obtain ⟨hbw_eq, hcases⟩ :=
    (exactLowerBandwidth_eigenPoly_cases hsupp' hp' hq').2.2 ⟨hp_ge, hq0⟩
  let d : ℕ := (q + 1).toNat
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have hhk_zero : ∀ k : ℕ, d < k → degreeRecurrenceCoeff g k = 0 :=
    (hasLowerBandwidthBound_eigenPoly_iff g d).mp
      (exactLowerBandwidth_le_iff.mp (le_of_eq hbw_eq))
  refine generalized_favard_backward hd (eigenPoly_monic g) (eigenPoly_natDegree g) ?_
  let β : ℕ → Fin (d + 1) → K := fun n k ↦
    if (k : ℕ) = 0 then (n : K) - degreeRecurrenceCoeff g 0
    else -(degreeRecurrenceCoeff g k * (n.descFactorial k : K))
  refine ⟨β, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · have hnd := (hcases n hn).2
    have hβd : β n ⟨d, Nat.lt_succ_self d⟩ =
        -(degreeRecurrenceCoeff g d * (n.descFactorial d : K)) := by
      dsimp only [β]; rw [ite_eq_right_iff.mpr (by omega)]
    rw [hβd, hnd.1]; exact hnd.2
  · rw [eigenPoly_mul_X g n, sub_eq_add_neg, add_assoc]
    congr 1
    have hrange :
        (∑ k : Fin (d + 1), if (k : ℕ) ≤ n then β n k • eigenPoly g (n - (k : ℕ)) else 0) =
        ((n : K) - degreeRecurrenceCoeff g 0) • eigenPoly g n +
          ∑ k ∈ Finset.Icc 1 d,
            if k ≤ n then -((degreeRecurrenceCoeff g k * (n.descFactorial k : K)) •
              eigenPoly g (n - k)) else 0 := by
      dsimp only [β]
      rw [Fin.sum_univ_eq_sum_range (f := fun k ↦
        if k ≤ n then (if k = 0 then (n : K) - degreeRecurrenceCoeff g 0
          else -(degreeRecurrenceCoeff g k * (n.descFactorial k : K))) •
            eigenPoly g (n - k) else 0),
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ d))]
      have hsdiff : (Finset.range (d + 1)).erase 0 = Finset.Icc 1 d := by
        ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hsdiff]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      split_ifs with hkn hk0
      · omega
      · exact neg_smul _ _
      · rfl
    rw [hrange]; congr 1; symm
    have hsub : (Finset.Icc 1 d).filter (· ≤ n) ⊆ Finset.Icc 1 n := fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
    calc (∑ k ∈ Finset.Icc 1 d,
            if k ≤ n then -((degreeRecurrenceCoeff g k * (n.descFactorial k : K)) •
              eigenPoly g (n - k)) else 0)
        = ∑ k ∈ (Finset.Icc 1 d).filter (· ≤ n),
            -((degreeRecurrenceCoeff g k * (n.descFactorial k : K)) • eigenPoly g (n - k)) := by
            rw [← Finset.sum_filter]
      _ = ∑ k ∈ Finset.Icc 1 n,
            -((degreeRecurrenceCoeff g k * (n.descFactorial k : K)) • eigenPoly g (n - k)) := by
            refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
            rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
            have hgt : d < k := by by_contra hle; exact hnot ⟨hk.1, not_lt.mp hle⟩ hk.2
            rw [hhk_zero k hgt, zero_mul, zero_smul, neg_zero]
      _ = -(∑ k ∈ Finset.Icc 1 n,
            (degreeRecurrenceCoeff g k * (n.descFactorial k : K)) • eigenPoly g (n - k)) := by
            rw [Finset.sum_neg_distrib]

/-- For every $d \ge 1$, the eigenbasis $\{p_n\}$ is regular $d$-orthogonal if and only if
$(H, E, 1 - S) \in \mathcal{L}_d \setminus \mathcal{L}_{d-1}$ (`cor:d-orthogonal`). -/
theorem inStencilLayer_sdiff_iff_isRegularDOrthogonal {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) (g : K[T;T⁻¹]) (lam : K) :
    (inStencilLayer d (normalH g lam) (normalE g lam) ∧
      ¬ inStencilLayer (d - 1) (normalH g lam) (normalE g lam)) ↔
      IsRegularDOrthogonal (eigenPoly g) d := by
  refine ⟨?_, fun hreg ↦ ?_⟩
  · rintro ⟨hd_in, hd1_not⟩
    have hsupp_all := (inStencilLayer_iff_coeff d g lam).mp hd_in
    have hnot_all := (inStencilLayer_iff_coeff (d - 1) g lam).not.mp hd1_not
    push Not at hnot_all
    obtain ⟨j₀, hj₀_ne, hj₀_bad⟩ := hnot_all
    have hj₀_bounds := hsupp_all j₀ hj₀_ne
    have hj₀_eq : j₀ = (d : ℤ) - 1 := by omega
    subst hj₀_eq
    have hsupp : g.coeff.support ⊆ Finset.Icc (-1) ((d : ℤ) - 1) := fun j hj ↦
      Finset.mem_Icc.mpr (hsupp_all j (Finsupp.mem_support_iff.mp hj))
    have hreg := regular_dOrthogonal_of_bounds hsupp (by omega) hj₀_ne
    have hd_toNat : ((d : ℤ) - 1 + 1).toNat = d := by omega
    rwa [hd_toNat] at hreg
  · have hrec := generalized_favard_forward (eigenPoly_monic g) (eigenPoly_natDegree g) hreg
    exact (inStencilLayer_sdiff_iff_exactLowerBandwidth hd g lam).mpr
      (hasDRecurrence_exactLowerBandwidth_eq (eigenPoly_monic g) (eigenPoly_natDegree g) hrec)

private lemma evalPolyHom_opD_pow_seq {K : Type*} [CommRing K] {p : ℕ → K[X]}
    (h0 : evalPolyHom (opD : LaurentShiftAlg K) (p 0) = 0)
    (hlower : ∀ n : ℕ, evalPolyHom (opD : LaurentShiftAlg K) (p (n + 1)) = ((n + 1 : K)) • p n) :
    ∀ {k n : ℕ}, k ≤ n →
      ((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) (p n) = (n.descFactorial k : K) • p (n - k)
  | 0, n, _ => by simp
  | k + 1, n, hkn => by
    have hstep : ∀ m : ℕ, evalPolyHom (opD : LaurentShiftAlg K) (p m) = (m : K) • p (m - 1) := by
      intro m; cases m with
      | zero => simpa using h0
      | succ m => rw [Nat.add_sub_cancel, Nat.cast_succ]; exact hlower m
    rw [pow_succ', mul_apply_eq_comp, evalPolyHom_opD_pow_seq h0 hlower (Nat.le_of_succ_le hkn),
      map_smul, hstep, smul_smul, Nat.sub_sub, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]

private lemma laurentToSeriesD_toLaurent_eq {K : Type*} [CommRing K] (f : K[X]) :
    laurentToSeriesD (Polynomial.toLaurent f) =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (f.comp (Polynomial.X + 1)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.add_comp, map_add, hp, hq]
  | monomial k a =>
    rw [Polynomial.toLaurent_C_mul_T, LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def,
      map_smul, Polynomial.monomial_comp, Polynomial.C_eq_algebraMap, ← Algebra.smul_def,
      map_smul]
    congr 1
    have hTn : (LaurentPolynomial.T (k : ℤ) : K[T;T⁻¹]) = (LaurentPolynomial.T 1) ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, LaurentPolynomial.T_add, pow_succ, ih]
    rw [hTn, map_pow, laurentToSeriesD_T_one, map_pow, map_add, Polynomial.aeval_X, map_one,
      add_comm]

private lemma deltaAppell_recurrence_series {K : Type*} [Field K] [CharZero K]
    {p : ℕ → K[X]} (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (hlower : ∀ n : ℕ, evalPolyHom (opD : LaurentShiftAlg K) (p (n + 1)) = ((n + 1 : K)) • p n)
    {A : PowerSeries K} (hA0 : PowerSeries.constantCoeff A = 1)
    (hA_egf : egfOfSeq p = PowerSeries.map Polynomial.C A * descFactorialEGF K) :
    let h : PowerSeries K := (1 + PowerSeries.X) * PowerSeries.logDeriv A
    ∀ n : ℕ, Polynomial.X * p n - p (n + 1) =
      ((n : K) - PowerSeries.coeff 0 h) • p n -
        ∑ k ∈ Finset.Icc 1 n, (PowerSeries.coeff k h * (n.descFactorial k : K)) • p (n - k) := by
  intro h n
  have hA_action : ∀ m : ℕ, evalSeriesDHom A (descPochhammer K m) = p m := fun m ↦ by
    have hcoeff := congrArg (PowerSeries.coeff m)
      ((liftLinear_evalSeriesDHom_descFactorialEGF A).trans hA_egf.symm)
    rw [PowerSeries.coeff_liftLinear, coeff_descFactorialEGF, coeff_egfOfSeq, map_smul] at hcoeff
    exact smul_right_injective K[X]
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hcoeff
  have hBA : PowerSeries.logDeriv A * A = d⁄dX A := by
    rw [PowerSeries.logDeriv_eq_derivative_mul_inv A hA0, mul_assoc,
      PowerSeries.inv_mul_cancel A (by rw [hA0]; exact one_ne_zero), mul_one]
  have hYp : ∀ m : ℕ,
      evalPolyHom (opX : LaurentShiftAlg K) (p m) +
        evalSeriesDHom (PowerSeries.logDeriv A) (p m) = p (m + 1) := fun m ↦ by
    have hcomm := evalSeriesDHom_comm_opX A (descPochhammer K m)
    rw [evalPolyHom_opX_descPochhammer, hA_action (m + 1), hA_action m, ← hBA, map_mul,
      mul_apply_eq_comp, hA_action m] at hcomm
    exact hcomm.symm
  have hp0_d : evalPolyHom (opD : LaurentShiftAlg K) (p 0) = 0 := by
    have hp0 : p 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)
    rw [hp0, show (1 : K[X]) = Polynomial.C 1 from Polynomial.C_1.symm, evalPolyHom_opD_C]
  have hx_alg : (polyC Polynomial.X : LaurentShiftAlg K) = opX * (opD + 1) := by
    rw [opX_def, opD_def, polyX_def]
    calc polyC Polynomial.X
        = polyC Polynomial.X * (shiftS (-1) * shiftS 1) := by simp
      _ = (polyC Polynomial.X * shiftS (-1)) * (shiftS 1 - 1 + 1) := by
            rw [sub_add_cancel, mul_assoc]
  have h1 := congrArg (fun T : LaurentShiftAlg K ↦ evalPolyHom T (p n)) hx_alg
  rw [evalPolyHom_polyC, map_mul, mul_apply_eq_comp, map_add, map_one, LinearMap.add_apply,
    one_apply_eq_self] at h1
  have hB_shift : evalSeriesDHom h (p n) =
      evalSeriesDHom (PowerSeries.logDeriv A)
        (evalPolyHom (opD : LaurentShiftAlg K) (p n) + p n) := by
    have hopD1 : evalSeriesDHom (1 + PowerSeries.X : PowerSeries K) (p n) =
        evalPolyHom (opD : LaurentShiftAlg K) (p n) + p n := by
      rw [map_add, map_one, LinearMap.add_apply, one_apply_eq_self, evalSeriesDHom_apply, hdeg n]
      rcases n with _ | m
      · rw [hp0_d, zero_add, zero_add, Finset.range_one, Finset.sum_singleton,
          PowerSeries.coeff_zero_X, zero_smul, add_zero]
      · rw [Finset.sum_eq_single 1]
        · simp [add_comm]
        · intro k _ hk; simp [PowerSeries.coeff_X, hk]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    dsimp only [h]; rw [mul_comm, map_mul, mul_apply_eq_comp, hopD1]
  have hx_p : Polynomial.X * p n = p (n + 1) + (n : K) • p n - evalSeriesDHom h (p n) := by
    rw [h1, hB_shift]
    cases n with
    | zero =>
      rw [hp0_d, zero_add, Nat.cast_zero, zero_smul, add_zero]
      exact eq_sub_of_add_eq (hYp 0)
    | succ m =>
      rw [hlower m, map_add, map_smul, map_add, map_smul, Nat.cast_succ]
      have hsum : ((m : K) + 1) • (evalPolyHom opX (p m) +
            evalSeriesDHom (PowerSeries.logDeriv A) (p m)) +
          (evalPolyHom opX (p (m + 1)) +
            evalSeriesDHom (PowerSeries.logDeriv A) (p (m + 1))) =
          ((m : K) + 1) • p (m + 1) + p (m + 1 + 1) := by rw [hYp m, hYp (m + 1)]
      rw [smul_add] at hsum
      exact eq_sub_of_add_eq (by linear_combination hsum)
  have hh : evalSeriesDHom h (p n) = PowerSeries.coeff 0 h • p n +
      ∑ k ∈ Finset.Icc 1 n, (PowerSeries.coeff k h * (n.descFactorial k : K)) • p (n - k) := by
    rw [evalSeriesDHom_apply, hdeg n,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    have hsdiff : (Finset.range (n + 1)).erase 0 = Finset.Icc 1 n := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsdiff, pow_zero, one_apply_eq_self]
    refine congrArg (PowerSeries.coeff 0 h • p n + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rw [evalPolyHom_opD_pow_seq hp0_d hlower hk.2, smul_smul]
  rw [hx_p, hh, sub_smul]; abel

/-- For every $d \ge 1$, the exact one-sided layer $\mathcal{L}_d \setminus \mathcal{L}_{d-1}$
is the regular $d$-orthogonal $\Delta$-Appell locus (`cor:d-orthogonal`). -/
theorem isRegularDOrthogonal_deltaAppell_iff {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) {p : ℕ → K[X]}
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (hlower : ∀ n : ℕ, evalPolyHom (opD : LaurentShiftAlg K) (p (n + 1)) =
      ((n + 1 : K)) • p n) :
    IsRegularDOrthogonal p d ↔
      ∃ g : K[T;T⁻¹],
        (∀ lam : K, inStencilLayer d (normalH g lam) (normalE g lam) ∧
          ¬ inStencilLayer (d - 1) (normalH g lam) (normalE g lam)) ∧
        ∀ n : ℕ, p n = eigenPoly g n := by
  refine ⟨fun hreg ↦ ?_, fun ⟨g, hg_layer, hp_eq⟩ ↦ ?_⟩
  · obtain ⟨A, ⟨hA0, hA_egf⟩, _⟩ := exists_unique_deltaAppell_series hmon hdeg hlower
    let h : PowerSeries K := (1 + PowerSeries.X) * PowerSeries.logDeriv A
    have hx_rec := deltaAppell_recurrence_series hmon hdeg hlower hA0 hA_egf
    obtain ⟨β, hβ_ne, hβ_eq⟩ := generalized_favard_forward hmon hdeg hreg
    let b := polySeqBasis p hmon hdeg
    have hcoord0 : ∀ m : ℕ, b.coord 0 (p m) = if m = 0 then 1 else 0 :=
      polySeqBasis_coord_apply p hmon hdeg 0
    have hcoeff_h : ∀ n : ℕ, 1 ≤ n →
        b.coord 0 (Polynomial.X * p n - p (n + 1)) =
          -(PowerSeries.coeff n h * (n.factorial : K)) := fun n hn ↦ by
      rw [hx_rec n, map_sub, map_smul, hcoord0, ite_eq_right_iff.mpr (by omega), smul_zero,
        zero_sub, map_sum, Finset.sum_eq_single n]
      · rw [map_smul, Nat.sub_self, hcoord0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          smul_eq_mul, mul_one, Nat.descFactorial_self]
      · intro k hk hne; rw [Finset.mem_Icc] at hk
        rw [map_smul, hcoord0, ite_eq_right_iff.mpr (by omega), smul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
    have hh_zero : ∀ k : ℕ, d < k → PowerSeries.coeff k h = 0 := fun k hk ↦ by
      have hβ0 : b.coord 0 (Polynomial.X * p k - p (k + 1)) = 0 := by
        rw [sub_eq_iff_eq_add'.mpr (hβ_eq k), map_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs with hr
        · rw [map_smul, hcoord0, ite_eq_right_iff.mpr (by have := r.isLt; omega), smul_zero]
        · exact map_zero _
      have h0 := (hcoeff_h k (by omega)).symm.trans hβ0
      rw [neg_eq_zero, mul_eq_zero] at h0
      exact h0.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hh_d_ne : PowerSeries.coeff d h ≠ 0 := by
      have hβd : b.coord 0 (Polynomial.X * p d - p (d + 1)) = β d ⟨d, Nat.lt_succ_self d⟩ := by
        rw [sub_eq_iff_eq_add'.mpr (hβ_eq d), map_sum, Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_self, map_smul, hcoord0,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul, mul_one]
        · intro k _ hne
          have hk_lt : (k : ℕ) < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
            (fun heq ↦ hne (Fin.ext heq))
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hk_lt) h, map_smul, hcoord0,
            ite_eq_right_iff.mpr (by omega), smul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      intro h0
      have hd_eq := (hcoeff_h d hd).symm.trans hβd
      rw [h0, zero_mul, neg_zero] at hd_eq; exact hβ_ne d le_rfl hd_eq.symm
    let hpoly : K[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (PowerSeries.coeff k h)
    have hh_eq_poly : h = Polynomial.aeval (PowerSeries.X : PowerSeries K) hpoly := by
      ext k; rw [map_sum, map_sum]
      simp_rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq (Finset.range (d + 1)) k (fun i ↦ PowerSeries.coeff i h)]
      split_ifs with hk
      · rfl
      · rw [Finset.mem_range, not_lt] at hk; exact hh_zero k hk
    have hhpoly_deg : hpoly.natDegree = d := by
      refine le_antisymm (le_trans (Polynomial.natDegree_sum_le _ _) ?_)
        (Polynomial.le_natDegree_of_ne_zero ?_)
      · rw [Finset.fold_max_le]; refine ⟨Nat.zero_le d, fun k hk ↦ ?_⟩
        rw [Finset.mem_range] at hk; exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
      · rw [poly_coeff_finset_sum]
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
          Finset.sum_ite_eq' (Finset.range (d + 1)) d,
          Finset.mem_range.mpr (Nat.lt_succ_self d), ↓reduceIte]
        exact hh_d_ne
    let f : K[X] := hpoly.comp (Polynomial.X - 1)
    have hf_deg : f.natDegree = d := by
      dsimp only [f]; rw [Polynomial.natDegree_comp, ← Polynomial.C_1,
        Polynomial.natDegree_X_sub_C (1 : K), mul_one, hhpoly_deg]
    have hf_coeff_d : f.coeff d ≠ 0 := by
      rw [← hf_deg, ← Polynomial.leadingCoeff]; dsimp only [f]
      rw [Polynomial.leadingCoeff_comp (by rw [← Polynomial.C_1,
          Polynomial.natDegree_X_sub_C (1 : K)]; exact one_ne_zero),
        ← Polynomial.C_1, Polynomial.leadingCoeff_X_sub_C (1 : K), one_pow, mul_one,
        Polynomial.leadingCoeff, hhpoly_deg, poly_coeff_finset_sum]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq' (Finset.range (d + 1)) d,
        Finset.mem_range.mpr (Nat.lt_succ_self d), ↓reduceIte]
      exact hh_d_ne
    let g : K[T;T⁻¹] := LaurentPolynomial.T (-1) * Polynomial.toLaurent f
    have hg_log : PowerSeries.logDeriv A = laurentToSeriesD g := by
      have hmul : (1 + PowerSeries.X) * laurentToSeriesD g =
          (1 + PowerSeries.X) * PowerSeries.logDeriv A := by
        have hT1 : (LaurentPolynomial.T (1 : ℤ) : K[T;T⁻¹]) * g = Polynomial.toLaurent f := by
          dsimp only [g]; rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
            LaurentPolynomial.T_zero, one_mul]
        calc (1 + PowerSeries.X) * laurentToSeriesD g
            = laurentToSeriesD (LaurentPolynomial.T (1 : ℤ)) * laurentToSeriesD g := by
                rw [laurentToSeriesD_T_one]
          _ = laurentToSeriesD (LaurentPolynomial.T (1 : ℤ) * g) := (map_mul _ _ _).symm
          _ = Polynomial.aeval (PowerSeries.X : PowerSeries K) (f.comp (Polynomial.X + 1)) := by
                rw [hT1, laurentToSeriesD_toLaurent_eq]
          _ = h := by
                dsimp only [f]; rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
                  Polynomial.one_comp, add_sub_cancel_right, Polynomial.comp_X, hh_eq_poly]
          _ = (1 + PowerSeries.X) * PowerSeries.logDeriv A := rfl
      have hinv := congrArg (laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹]) * ·) hmul
      rw [← mul_assoc, ← mul_assoc, ← laurentToSeriesD_T_one, ← map_mul,
        ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one,
        one_mul, one_mul] at hinv
      exact hinv.symm
    obtain ⟨g', ⟨hg'_log, _, hg'_eig⟩, _⟩ :=
      recover_shear_from_deltaAppell hA0 hA_egf ⟨g, hg_log⟩
    obtain rfl : g' = g := laurentToSeriesD_injective (hg'_log.trans hg_log)
    have hp_eq : ∀ n : ℕ, p n = eigenPoly g n := fun n ↦
      eigenPoly_unique_monic_eigenvec g 0 n (hmon n) (hdeg n) ((hg'_eig 0).2 n)
    have hg_coeff : ∀ k : ℕ, g.coeff ((k : ℤ) - 1) = f.coeff k := fun k ↦ by
      dsimp only [g]
      rw [coeff_T_mul, show (k : ℤ) - 1 - (-1 : ℤ) = (k : ℤ) by ring,
        LaurentPolynomial.coeff_toLaurent]
      exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ k
    have hg_supp : g.coeff.support ⊆ Finset.Icc (-1) ((d : ℤ) - 1) := fun j hj ↦ by
      have hj_ne := Finsupp.mem_support_iff.mp hj
      have hj_ge : -1 ≤ j := by
        by_contra hlt; dsimp only [g] at hj_ne
        rw [coeff_T_mul, LaurentPolynomial.coeff_toLaurent] at hj_ne
        exact hj_ne (by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨k, hk⟩; change (k : ℤ) = j - (-1 : ℤ) at hk; omega)
      lift j + 1 to ℕ using (by omega) with k hk
      have hjk : j = (k : ℤ) - 1 := by omega
      rw [hjk, hg_coeff] at hj_ne
      refine Finset.mem_Icc.mpr ⟨hj_ge, ?_⟩
      by_contra hgt
      exact hj_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hf_deg]; omega))
    have hg_top : g.coeff ((d : ℤ) - 1) ≠ 0 := by rw [hg_coeff]; exact hf_coeff_d
    refine ⟨g, fun lam ↦ ⟨(inStencilLayer_iff_coeff d g lam).mpr fun j hj ↦
        Finset.mem_Icc.mp (hg_supp (Finsupp.mem_support_iff.mpr hj)),
      fun hprev ↦ ?_⟩, hp_eq⟩
    have := (inStencilLayer_iff_coeff (d - 1) g lam).mp hprev ((d : ℤ) - 1) hg_top
    omega
  · rw [show p = eigenPoly g from funext hp_eq]
    exact (inStencilLayer_sdiff_iff_isRegularDOrthogonal hd g 0).mp (hg_layer 0)

end NestedLociAndRegularLocus

section DegreeBandOperatorAndAsymmetry

/-- The finite-order degree-side difference operator $B_g$ acting on a sequence
$u = \{u_n\}_{n \ge 0}$ with bandwidth $r$ (`eq:Bg`). -/
@[expose] def degreeBandOp {K : Type*} [CommRing K] (g : K[T;T⁻¹]) (r : ℕ)
    (u : ℕ → K) (n : ℕ) : K :=
  u (n + 1) + ((n : K) - degreeRecurrenceCoeff g 0) * u n -
    ∑ k ∈ Finset.Icc 1 r,
      if k ≤ n then degreeRecurrenceCoeff g k * (n.descFactorial k : K) * u (n - k) else 0

lemma degreeBandOp_apply {K : Type*} [CommRing K] (g : K[T;T⁻¹]) (r : ℕ)
    (u : ℕ → K) (n : ℕ) :
    degreeBandOp g r u n =
      u (n + 1) + ((n : K) - degreeRecurrenceCoeff g 0) * u n -
        ∑ k ∈ Finset.Icc 1 r,
          if k ≤ n then degreeRecurrenceCoeff g k * (n.descFactorial k : K) * u (n - k) else 0 :=
  rfl

/-- Degree-side spectral equation $B_g(p_\bullet(x)) = x p_\bullet(x)$ in the finite-band
regime (`eq:Bg`). -/
theorem degreeBandOp_eigenPoly_eval {K : Type*} [Field K] [CharZero K]
    {g : K[T;T⁻¹]} {r : ℕ} (hbw : exactLowerBandwidth (eigenPoly g) ≤ (r : ℕ∞))
    (x : K) (n : ℕ) :
    degreeBandOp g r (fun m ↦ (eigenPoly g m).eval x) n = x * (eigenPoly g n).eval x := by
  have hzero : ∀ k : ℕ, r < k → degreeRecurrenceCoeff g k = 0 :=
    (hasLowerBandwidthBound_eigenPoly_iff g r).mp (exactLowerBandwidth_le_iff.mp hbw)
  have hpoly : Polynomial.X * eigenPoly g n =
      eigenPoly g (n + 1) + ((n : K) - degreeRecurrenceCoeff g 0) • eigenPoly g n -
        ∑ k ∈ Finset.Icc 1 r,
          if k ≤ n then (degreeRecurrenceCoeff g k * (n.descFactorial k : K)) •
            eigenPoly g (n - k) else 0 := by
    rw [eigenPoly_mul_X g n]; congr 1
    conv_rhs => rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_).symm
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨hk.1.1, hk.2⟩
    · rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
      have hgt : r < k := by by_contra hle; exact hnot ⟨hk.1, not_lt.mp hle⟩ hk.2
      rw [hzero k hgt, zero_mul, zero_smul]
  have hev := congrArg (fun q : K[X] ↦ q.eval x) hpoly
  change (Polynomial.X * eigenPoly g n).eval x =
    (Polynomial.evalRingHom x) (eigenPoly g (n + 1) +
      ((n : K) - degreeRecurrenceCoeff g 0) • eigenPoly g n -
      ∑ k ∈ Finset.Icc 1 r,
        if k ≤ n then (degreeRecurrenceCoeff g k * (n.descFactorial k : K)) •
          eigenPoly g (n - k) else 0) at hev
  rw [Polynomial.eval_mul, Polynomial.eval_X, map_sub, map_add, map_sum] at hev
  rw [hev, degreeBandOp_apply]
  congr 1
  · congr 1; simp [Polynomial.coe_evalRingHom, smul_eq_mul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [Polynomial.coe_evalRingHom, smul_eq_mul, mul_assoc]

/-- Simultaneous finite-order spectral equations $B_g(p_\bullet(x)) = x p_\bullet(x)$ and
$H p_n(x) = (2n - \lambda) p_n(x)$ in the lattice and degree variables (`eq:Bg`). -/
theorem simultaneous_spectral_equations {K : Type*} [Field K] [CharZero K]
    {g : K[T;T⁻¹]} (lam : K) {r : ℕ} (hbw : exactLowerBandwidth (eigenPoly g) = (r : ℕ∞))
    (x : K) (n : ℕ) :
    degreeBandOp g r (fun m ↦ (eigenPoly g m).eval x) n = x * (eigenPoly g n).eval x ∧
      (evalPolyHom (normalH g lam) (eigenPoly g n)).eval x =
        (2 * (n : K) - lam) * (eigenPoly g n).eval x := by
  refine ⟨degreeBandOp_eigenPoly_eval (le_of_eq hbw) x n, ?_⟩
  rw [evalPolyHom_normalH_eigenPoly g lam n, Polynomial.eval_smul, smul_eq_mul]

/-- The complement $\mathcal{A}_{\mathrm{fixed}} \setminus \bigcup_{m \ge 0} \mathcal{L}_m$
consists precisely of the triples whose eigenbasis has infinite lower bandwidth
(`rem:asymmetry`). -/
theorem complement_of_layers_iff_infinite_bandwidth {K : Type*} [Field K] [CharZero K]
    (g : K[T;T⁻¹]) (lam : K) :
    (∀ m : ℕ, ¬ inStencilLayer m (normalH g lam) (normalE g lam)) ↔
      exactLowerBandwidth (eigenPoly g) = ⊤ := by
  have hlayer : ∀ m : ℕ, inStencilLayer m (normalH g lam) (normalE g lam) ↔
      exactLowerBandwidth (eigenPoly g) ≤ (m : ℕ∞) := fun m ↦
    inStencilLayer_iff_exactLowerBandwidth_le m g lam
  simp_rw [hlayer]
  refine ⟨fun hall ↦ ?_, fun htop m hle ↦ ?_⟩
  · by_contra hne
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hne
    exact hall r (le_of_eq hr.symm)
  · rw [htop] at hle; exact absurd hle (not_le.mpr (ENat.natCast_lt_top m))

/-- Characterization of the complement $\mathcal{A}_{\mathrm{fixed}} \setminus \bigcup_m
\mathcal{L}_m$ as the two-sided Laurent support region where $g$ has a power $S^j$ with
$j < -1$ (`rem:asymmetry`). -/
theorem complement_of_layers_iff_twoSided {K : Type*} [Field K] [CharZero K]
    (g : K[T;T⁻¹]) (lam : K) :
    (∀ m : ℕ, ¬ inStencilLayer m (normalH g lam) (normalE g lam)) ↔
      ∃ j : ℤ, j < -1 ∧ g.coeff j ≠ 0 := by
  rw [complement_of_layers_iff_infinite_bandwidth, ← not_ne_iff, ← lt_top_iff_ne_top,
    exactLowerBandwidth_eigenPoly_lt_top_iff]
  push Not; rfl

end DegreeBandOperatorAndAsymmetry

end Papers.arxiv_2608_09962
