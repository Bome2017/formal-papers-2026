module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.GoodLocus
public import Papers.arxiv_2610_21181.OkaWeilClassical
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Monomial Charts, Chart Theorem, and Rational Polyhedral Oka--Weil Theorem

Formalization of Section 3 and Theorem A of
Duong Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`):

* monomial maps $\pi = (g_1, \dots, g_N) : \mathbb{C}^n \to \mathbb{C}^N$ and pullback identities
  `\eqref{eq:pullback}` (`monomialMap`, `algHull_eq_preimage_polynomialHull`,
  `algRationalHull_eq_preimage_rationalHull`);
* Lemma 3.1 (`\label{lem:chartlemma}`, `exists_point_eval_eq_of_algHom_monomial_ne_zero`);
* Lemma 3.2 (`\label{lem:nopieces}`, `eq_empty_of_polynomialHull_eq_union`,
  `eq_empty_of_rationalHull_eq_union`);
* Theorem 3.3 (`\label{thm:chart}` — Chart theorem, `IsFGMonomialAlgebra`, `chart_theorem_poly`,
  `chart_theorem_rat`) including the corona certificate (`\eqref{eq:certificate}`);
* Gordan's lemma (`fg_polyCone_of_isRationalPolyhedralCone`), Theorem 3.4, and
  Theorem A: `IsRationalPolyhedralCone`, `rational_polyhedral_oka_weil_poly`,
  `rational_polyhedral_oka_weil_rat`;
* Example 3.5 (`\label{ex:cusp}`, `cuspAlgebra`, `cuspDisc`, `not_approx_coord_on_cuspDisc`) and
  Example 3.6 (`\label{ex:threefaces}`, `threeFacesCone`, `threeFacesBidiscSet`,
  `threeFacesTwoPointSet`).

## Main declarations

* `Papers.arxiv_2610_21181.monomialMap`, `Papers.arxiv_2610_21181.IsFGMonomialAlgebra`,
  `Papers.arxiv_2610_21181.algHull_eq_preimage_polynomialHull`,
  `Papers.arxiv_2610_21181.algRationalHull_eq_preimage_rationalHull`: monomial chart maps and
  hull pullback identities `\eqref{eq:pullback}`.
* `Papers.arxiv_2610_21181.exists_point_eval_eq_of_algHom_monomial_ne_zero`: character
  localization on good monomial charts.
* `Papers.arxiv_2610_21181.eq_empty_of_polynomialHull_eq_union`,
  `Papers.arxiv_2610_21181.eq_empty_of_rationalHull_eq_union`: Shilov-type connectedness of
  polynomial and rational hulls.
* `Papers.arxiv_2610_21181.chart_theorem_poly`, `Papers.arxiv_2610_21181.chart_theorem_rat`:
  polynomial and rational Chart theorem with corona certificate
  `\eqref{eq:certificate}`.
* `Papers.arxiv_2610_21181.IsRationalPolyhedralCone`,
  `Papers.arxiv_2610_21181.fg_polyCone_of_isRationalPolyhedralCone`,
  `Papers.arxiv_2610_21181.rational_polyhedral_oka_weil_poly`,
  `Papers.arxiv_2610_21181.rational_polyhedral_oka_weil_rat`: Gordan's lemma and rational
  polyhedral Oka--Weil theorems.

## Source correspondence

* Section 3 (`\label{sec:chart}`, `\eqref{eq:pullback}`, `\eqref{eq:certificate}`) and
  Section 1: `monomialMap`, `IsFGMonomialAlgebra`,
  `algHull_eq_preimage_polynomialHull`, `algRationalHull_eq_preimage_rationalHull`,
  `exists_point_eval_eq_of_algHom_monomial_ne_zero`, `eq_empty_of_polynomialHull_eq_union`,
  `eq_empty_of_rationalHull_eq_union`, `chart_theorem_poly`, `chart_theorem_rat`,
  `IsRationalPolyhedralCone`, `fg_polyCone_of_isRationalPolyhedralCone`,
  `rational_polyhedral_oka_weil_poly`, `rational_polyhedral_oka_weil_rat`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Finset Metric MvPolynomial Set Topology

namespace Papers.arxiv_2610_21181

/-! ### Monomial Chart Maps and Pullback Identities (`\eqref{eq:pullback}`) -/

section MonomialPullback

variable {n N : ℕ}

/-- The polynomial monomial map `π = (g₁, …, g_N) : ℂⁿ → ℂᴺ` associated to an `N`-tuple of
multi-indices `g : Fin N → (Fin n →₀ ℕ)`. -/
noncomputable def monomialMap (g : Fin N → (Fin n →₀ ℕ)) (z : Fin n → ℂ) : Fin N → ℂ :=
  fun i ↦ eval z (monomial (g i) (1 : ℂ))

@[simp]
theorem monomialMap_apply (g : Fin N → (Fin n →₀ ℕ)) (z : Fin n → ℂ) (i : Fin N) :
    monomialMap g z i = eval z (monomial (g i) (1 : ℂ)) := rfl

/-- The monomial map `monomialMap g : ℂⁿ → ℂᴺ` is continuous. -/
theorem continuous_monomialMap (g : Fin N → (Fin n →₀ ℕ)) : Continuous (monomialMap g) :=
  continuous_pi fun i ↦ continuous_eval (monomial (g i) (1 : ℂ))

/-- A unital subalgebra `ℬ ⊆ ℂ[z₁,…,zₙ]` is a *finitely generated monomial algebra* if it is
generated as a `ℂ`-subalgebra by finitely many monomials `z^{g_i}`. -/
def IsFGMonomialAlgebra (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∃ (N : ℕ) (g : Fin N → (Fin n →₀ ℕ)),
    B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ))

/-- Every finitely generated monomial algebra is a monomial algebra. -/
theorem isMonomialAlgebra_of_isFGMonomialAlgebra
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB : IsFGMonomialAlgebra B) :
    IsMonomialAlgebra B := by
  obtain ⟨N, g, rfl⟩ := hB
  refine ⟨AddSubmonoid.closure (Set.range g), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨g i, AddSubmonoid.subset_closure ⟨i, rfl⟩, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨α, hα, rfl⟩
    induction hα using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Algebra.subset_adjoin ⟨i, rfl⟩
    | zero => dsimp only; rw [monomial_zero']; exact Subalgebra.one_mem _
    | add x y _ _ ihx ihy =>
      dsimp only
      rw [show monomial (x + y) (1 : ℂ) = monomial x 1 * monomial y 1 by
        rw [monomial_mul_monomial, mul_one]]
      exact Subalgebra.mul_mem _ ihx ihy

/-- Evaluating a pullback along `z ↦ (z^{g_i})` equals evaluating at `monomialMap g z`. -/
theorem eval_aeval_monomial_eq_eval_monomialMap (g : Fin N → (Fin n →₀ ℕ))
    (Q : MvPolynomial (Fin N) ℂ) (z : Fin n → ℂ) :
    eval z (MvPolynomial.aeval (fun i : Fin N ↦ monomial (g i) (1 : ℂ)) Q) =
      eval (monomialMap g z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih, monomialMap_apply]

/-- Elements of `ℂ[z^{g₁}, …, z^{g_N}]` are precisely pullbacks of polynomials in `N` variables. -/
theorem mem_adjoin_range_monomial_iff (g : Fin N → (Fin n →₀ ℕ))
    {b : MvPolynomial (Fin n) ℂ} :
    b ∈ Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)) ↔
      ∃ Q : MvPolynomial (Fin N) ℂ,
        MvPolynomial.aeval (fun i : Fin N ↦ monomial (g i) (1 : ℂ)) Q = b := by
  constructor
  · intro hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨X i, aeval_X _ i⟩
    | algebraMap c => exact ⟨C c, aeval_C _ c⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨Qx, rfl⟩ := ihx; obtain ⟨Qy, rfl⟩ := ihy; exact ⟨Qx + Qy, map_add _ _ _⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨Qx, rfl⟩ := ihx; obtain ⟨Qy, rfl⟩ := ihy; exact ⟨Qx * Qy, map_mul _ _ _⟩
  · rintro ⟨Q, rfl⟩
    induction Q using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact Subalgebra.algebraMap_mem _ c
    | add p q ihp ihq => rw [map_add]; exact Subalgebra.add_mem _ ihp ihq
    | mul_X p i ih =>
      rw [map_mul, aeval_X]; exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- **Pullback identity for `ℬ`-polynomial hulls (`\eqref{eq:pullback}`)**:
`\widehat{K}^{\mathcal{B}} = \pi^{-1}(\widehat{\pi(K)})` when `ℬ = ℂ[z^{g₁}, …, z^{g_N}]`. -/
theorem algHull_eq_preimage_polynomialHull {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (K : Set (Fin n → ℂ)) :
    algHull B K = monomialMap g ⁻¹' TauCeti.polynomialHull (monomialMap g '' K) := by
  subst hg; ext z
  simp only [mem_algHull_iff, Set.mem_preimage, TauCeti.mem_polynomialHull_iff, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun hz Q c hc ↦ ?_, fun hz b hb c hc ↦ ?_⟩
  · simpa only [eval_aeval_monomial_eq_eval_monomialMap] using hz _
      ((mem_adjoin_range_monomial_iff g).mpr ⟨Q, rfl⟩) c
      fun w hw ↦ by rw [eval_aeval_monomial_eq_eval_monomialMap]; exact hc w hw
  · obtain ⟨Q, rfl⟩ := (mem_adjoin_range_monomial_iff g).mp hb
    rw [eval_aeval_monomial_eq_eval_monomialMap]; refine hz Q c fun w hw ↦ ?_
    simpa only [eval_aeval_monomial_eq_eval_monomialMap] using hc w hw

/-- **Pullback identity for `ℬ`-rational hulls (`\eqref{eq:pullback}`)**:
`\mathcal{R}_{\mathcal{B}}(K) = \pi^{-1}(\mathcal{R}(\pi(K)))` when
`ℬ = ℂ[z^{g₁}, …, z^{g_N}]`. -/
theorem algRationalHull_eq_preimage_rationalHull {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (K : Set (Fin n → ℂ)) :
    algRationalHull B K = monomialMap g ⁻¹' rationalHull (monomialMap g '' K) := by
  subst hg; ext z
  change z ∈ algRationalHull _ K ↔
    monomialMap g z ∈ algRationalHull ⊤ (monomialMap g '' K)
  simp only [mem_algRationalHull_iff, Set.mem_image, exists_exists_and_eq_and,
    Algebra.mem_top, forall_true_left]
  refine ⟨fun hz Q ↦ ?_, fun hz b hb ↦ ?_⟩
  · obtain ⟨w, hw, hwQ⟩ := hz _ ((mem_adjoin_range_monomial_iff g).mpr ⟨Q, rfl⟩)
    exact ⟨w, hw, by simpa only [eval_aeval_monomial_eq_eval_monomialMap] using hwQ⟩
  · obtain ⟨Q, rfl⟩ := (mem_adjoin_range_monomial_iff g).mp hb; obtain ⟨w, hw, hwQ⟩ := hz Q
    exact ⟨w, hw, by simpa only [eval_aeval_monomial_eq_eval_monomialMap] using hwQ⟩

end MonomialPullback

/-! ### Lemma 3.1: Character Localization on Good Charts -/

section ChartLemma

variable {n : ℕ}

private lemma monomial_mul_pow_eq_prod_single (α β : Fin n →₀ ℕ) :
    monomial α (1 : ℂ) * (monomial β (1 : ℂ)) ^ (∑ j : Fin n, α j) =
      ∏ j : Fin n, (monomial (β + Finsupp.single j 1) (1 : ℂ)) ^ (α j) := by
  rw [show monomial α (1 : ℂ) * (monomial β (1 : ℂ)) ^ (∑ j : Fin n, α j) =
      monomial (α + (∑ j : Fin n, α j) • β) (1 : ℂ) by
    rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one],
    show (∏ j : Fin n, (monomial (β + Finsupp.single j 1) (1 : ℂ)) ^ (α j)) =
      monomial (∑ j : Fin n, α j • (β + Finsupp.single j 1)) (1 : ℂ) by
    simp only [monomial_pow, one_pow]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, mul_one]]
  congr 2; ext i
  have hsum : ((∑ j : Fin n, α j • (β + Finsupp.single j 1) : Fin n →₀ ℕ) i) =
      ∑ j : Fin n, α j * (β i + Finsupp.single j 1 i) := by
    simp only [Finset.sum_apply', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hsum, Finsupp.single_apply,
    mul_add, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ i]
  simp [add_comm]

/-- **Lemma 3.1**: Let `ℬ` be a monomial algebra, `φ : ℬ →ₐ[ℂ] ℂ` a
unital `ℂ`-algebra homomorphism, and `β ∈ G(ℬ)` with `φ(z^β) ≠ 0`. Setting
`z_j = φ(z^{β + e_j}) / φ(z^β)`, we have `z^β ≠ 0` and `φ(b) = b(z)` for every `b ∈ ℬ`. -/
theorem exists_point_eval_eq_of_algHom_monomial_ne_zero
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB : IsMonomialAlgebra B)
    (φ : B →ₐ[ℂ] ℂ) {β : Fin n →₀ ℕ} (hβ_good : β ∈ goodExponents B)
    (hφβ : φ ⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ_good).1⟩ ≠ 0) :
    let z : Fin n → ℂ := fun j ↦
      φ ⟨monomial (β + Finsupp.single j 1) (1 : ℂ), (mem_goodExponents_iff.mp hβ_good).2 j⟩ /
        φ ⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ_good).1⟩
    eval z (monomial β (1 : ℂ)) ≠ 0 ∧ ∀ (b : MvPolynomial (Fin n) ℂ) (hb : b ∈ B),
      φ ⟨b, hb⟩ = eval z b := by
  intro z; set u₀ : ℂ := φ ⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ_good).1⟩
  have hz_mul (j : Fin n) :
      φ ⟨monomial (β + Finsupp.single j 1) (1 : ℂ),
        (mem_goodExponents_iff.mp hβ_good).2 j⟩ = z j * u₀ := by
    dsimp [z, u₀]; exact (div_mul_cancel₀ _ hφβ).symm
  have hmon (α : Fin n →₀ ℕ) (hα : monomial α (1 : ℂ) ∈ B) :
      φ ⟨monomial α (1 : ℂ), hα⟩ = eval z (monomial α (1 : ℂ)) := by
    let d : ℕ := ∑ j : Fin n, α j
    have hφ_id := congr_arg φ
      (Subtype.ext (by simpa [d] using monomial_mul_pow_eq_prod_single α β) :
        (⟨monomial α (1 : ℂ), hα⟩ : B) *
          (⟨monomial β (1 : ℂ), (mem_goodExponents_iff.mp hβ_good).1⟩ : B) ^ d =
          ∏ j : Fin n, (⟨monomial (β + Finsupp.single j 1) (1 : ℂ),
            (mem_goodExponents_iff.mp hβ_good).2 j⟩ : B) ^ (α j))
    simp only [map_mul, map_pow, map_prod, hz_mul, mul_pow, Finset.prod_mul_distrib] at hφ_id
    change φ ⟨monomial α (1 : ℂ), hα⟩ * u₀ ^ d =
      (∏ j : Fin n, z j ^ (α j)) * ∏ j : Fin n, u₀ ^ (α j) at hφ_id
    rw [Finset.prod_pow_eq_pow_sum,
      show (∏ j : Fin n, z j ^ (α j)) = eval z (monomial α (1 : ℂ)) by
        rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]] at hφ_id
    exact mul_right_cancel₀ (pow_ne_zero d hφβ) hφ_id
  refine ⟨by rw [← hmon β (mem_goodExponents_iff.mp hβ_good).1]; exact hφβ, fun b hb ↦ ?_⟩
  obtain ⟨M, hM⟩ := hB
  have hb' : b ∈ Algebra.adjoin ℂ ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : ℂ)) '' (M : Set _)) := by
    rwa [← hM]
  induction hb' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨α, _, rfl⟩ := hx; exact hmon α hb
  | algebraMap c =>
    rw [show (⟨algebraMap ℂ (MvPolynomial (Fin n) ℂ) c, hb⟩ : B) = algebraMap ℂ B c from rfl,
      AlgHom.commutes, algebraMap_eq, eval_C]; rfl
  | add x y _ _ ihx ihy =>
    rw [show (⟨x + y, hb⟩ : B) = ⟨x, hM ▸ ‹_›⟩ + ⟨y, hM ▸ ‹_›⟩ from rfl,
      map_add, map_add, ihx (hM ▸ ‹_›), ihy (hM ▸ ‹_›)]
  | mul x y _ _ ihx ihy =>
    rw [show (⟨x * y, hb⟩ : B) = ⟨x, hM ▸ ‹_›⟩ * ⟨y, hM ▸ ‹_›⟩ from rfl,
      map_mul, map_mul, ihx (hM ▸ ‹_›), ihy (hM ▸ ‹_›)]

end ChartLemma

/-! ### Lemma 3.2: Shilov-Type Connectedness of Polynomial and Rational Hulls -/

section NoPieces

variable {N : ℕ}

/-- The polynomial hull of a compact set `L ⊂ ℂᴺ` is compact. -/
theorem isCompact_polynomialHull {L : Set (Fin N → ℂ)} (hL : IsCompact L) :
    IsCompact (TauCeti.polynomialHull L) := by
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  exact (isCompact_closedBall (0 : Fin N → ℂ) R).of_isClosed_subset
    (TauCeti.isClosed_polynomialHull L) ((TauCeti.polynomialHull_mono hR).trans
      (TauCeti.isPolynomiallyConvex_iff.mp (TauCeti.isPolynomiallyConvex_closedBall 0 R)))

/-- The rational hull `rationalHull L` is rationally convex. -/
theorem isRationallyConvex_rationalHull (L : Set (Fin N → ℂ)) :
    IsRationallyConvex (rationalHull L) := algRationalHull_algRationalHull ⊤ L

/-- The rational hull of a compact set `L ⊂ ℂᴺ` is compact. -/
theorem isCompact_rationalHull {L : Set (Fin N → ℂ)} (hL : IsCompact L) :
    IsCompact (rationalHull L) := by
  refine (isCompact_polynomialHull hL).of_isClosed_subset (isClosed_algRationalHull ⊤ hL) ?_
  rw [← algHull_top_eq_polynomialHull]; exact algRationalHull_subset_algHull ⊤ L

private lemma differentiableOn_indicator_of_disjoint_open {VL VE : Set (Fin N → ℂ)}
    (hVL : IsOpen VL) (hVE : IsOpen VE) (hdisj : Disjoint VL VE) :
    DifferentiableOn ℂ (fun w : Fin N → ℂ ↦ by classical exact if w ∈ VE then (1 : ℂ) else 0)
      (VL ∪ VE) := by
  classical
  rintro w (hwL | hwE)
  · exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hVL.mem_nhds hwL) fun u hu ↦
        ite_eq_right_iff.mpr fun huE ↦
          absurd huE (Set.disjoint_left.mp hdisj hu))).differentiableWithinAt
  · exact ((differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hVE.mem_nhds hwE) fun u hu ↦
        ite_eq_left_iff.mpr fun huE ↦ absurd hu huE)).differentiableWithinAt

private lemma one_le_norm_sub_one_add_norm (z : ℂ) : (1 : ℝ) ≤ ‖z - 1‖ + ‖z‖ := by
  calc (1 : ℝ) = ‖(1 - z) + z‖ := by ring_nf; exact norm_one.symm
    _ ≤ ‖1 - z‖ + ‖z‖ := norm_add_le _ _
    _ = ‖z - 1‖ + ‖z‖ := by rw [norm_sub_rev]

/-- **Lemma 3.2 (`\label{lem:nopieces}`, polynomial hull)**: If `L, E ⊂ ℂᴺ` are disjoint compact
sets with `\widehat{L} = L ∪ E`, then `E = \varnothing`. -/
theorem eq_empty_of_polynomialHull_eq_union {L E : Set (Fin N → ℂ)}
    (hL : IsCompact L) (hE : IsCompact E) (hdisj : Disjoint L E)
    (hun : TauCeti.polynomialHull L = L ∪ E) : E = ∅ := by
  classical
  by_contra hEne; obtain ⟨y, hyE⟩ := nonempty_iff_ne_empty.mpr hEne
  obtain ⟨VL, VE, hVL, hVE, hLVL, hEVE, hdisjV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hL hE hdisj
  obtain ⟨G, hG⟩ := oka_weil_polynomial (hun ▸ hL.union hE)
    (TauCeti.isPolynomiallyConvex_polynomialHull L) (hVL.union hVE)
    (hun ▸ union_subset_union hLVL hEVE)
    (differentiableOn_indicator_of_disjoint_open hVL hVE hdisjV) (by norm_num : (0 : ℝ) < 1 / 4)
  have hGL : ∀ x ∈ L, ‖eval x G‖ ≤ 1 / 4 := fun x hxL ↦ by
    have hlt := hG x (TauCeti.subset_polynomialHull L hxL)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Set.disjoint_left.mp hdisjV (hLVL hxL)),
      sub_zero] at hlt; exact hlt.le
  have hyH : y ∈ TauCeti.polynomialHull L := hun.symm ▸ (Or.inr hyE : y ∈ L ∪ E)
  have hy_le := TauCeti.mem_polynomialHull_iff.mp hyH G (1 / 4) hGL
  have hy_lt : ‖eval y G - 1‖ < 1 / 4 := by
    have hlt := hG y hyH; rwa [ite_eq_left_iff.mpr fun h ↦ absurd (hEVE hyE) h] at hlt
  linarith [one_le_norm_sub_one_add_norm (eval y G)]

/-- **Lemma 3.2 (`\label{lem:nopieces}`, rational hull)**: If `L, E ⊂ ℂᴺ` are disjoint compact
sets with `\mathcal{R}(L) = L ∪ E`, then `E = \varnothing`. -/
theorem eq_empty_of_rationalHull_eq_union {L E : Set (Fin N → ℂ)}
    (hL : IsCompact L) (hE : IsCompact E) (hdisj : Disjoint L E)
    (hun : rationalHull L = L ∪ E) : E = ∅ := by
  classical
  by_contra hEne; obtain ⟨y, hyE⟩ := nonempty_iff_ne_empty.mpr hEne
  obtain ⟨VL, VE, hVL, hVE, hLVL, hEVE, hdisjV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hL hE hdisj
  obtain ⟨P, Q, hQ_ne, hPQ⟩ := oka_weil_rational (hun ▸ hL.union hE)
    (isRationallyConvex_rationalHull L) (hVL.union hVE) (hun ▸ union_subset_union hLVL hEVE)
    (differentiableOn_indicator_of_disjoint_open hVL hVE hdisjV) (by norm_num : (0 : ℝ) < 1 / 4)
  have hyX : y ∈ rationalHull L := hun.symm ▸ (Or.inr hyE : y ∈ L ∪ E)
  let c : ℂ := eval y P / eval y Q
  have hc_lt : ‖c - 1‖ < 1 / 4 := by
    have hlt := hPQ y hyX; rwa [ite_eq_left_iff.mpr fun h ↦ absurd (hEVE hyE) h] at hlt
  let R_poly : MvPolynomial (Fin N) ℂ := P - C c * Q
  have hRy : eval y R_poly = 0 := by
    simp only [R_poly, c, map_sub, map_mul, eval_C]
    rw [div_mul_cancel₀ _ (hQ_ne y hyX), sub_self]
  obtain ⟨x, hxL, hxR⟩ := hyX R_poly trivial
  have hxc : eval x P / eval x Q = c := by
    rw [div_eq_iff (hQ_ne x (subset_algRationalHull ⊤ L hxL))]
    exact sub_eq_zero.mp (by simpa [R_poly] using hxR.trans hRy)
  have hx_lt : ‖c‖ < 1 / 4 := by
    have hlt := hPQ x (subset_algRationalHull ⊤ L hxL)
    rwa [hxc, ite_eq_right_iff.mpr fun h ↦ absurd h (Set.disjoint_left.mp hdisjV (hLVL hxL)),
      sub_zero] at hlt
  linarith [one_le_norm_sub_one_add_norm c]

end NoPieces

/-! ### Theorem 3.3: The Chart Theorem -/

section ChartTheorem

variable {n : ℕ}

private lemma eval_eq_zero_of_aeval_eq {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)}
    {K : Set (Fin n → ℂ)} {w : Fin N → ℂ}
    (hw : w ∈ TauCeti.polynomialHull (monomialMap g '' K))
    {Q : MvPolynomial (Fin N) ℂ}
    (hQ : MvPolynomial.aeval (fun i : Fin N ↦ monomial (g i) (1 : ℂ)) Q = 0) :
    eval w Q = 0 := by
  refine norm_le_zero_iff.mp (TauCeti.mem_polynomialHull_iff.mp hw Q 0 ?_)
  rintro _ ⟨z, _, rfl⟩; rw [← eval_aeval_monomial_eq_eval_monomialMap, hQ, map_zero, norm_zero]

private noncomputable def chooseLift {N : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (b : B) : MvPolynomial (Fin N) ℂ :=
  Classical.choose ((mem_adjoin_range_monomial_iff g).mp (by rw [← hg]; exact b.2))

private lemma chooseLift_spec {N : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (b : B) :
    MvPolynomial.aeval (fun i : Fin N ↦ monomial (g i) (1 : ℂ)) (chooseLift hg b) = b.1 :=
  Classical.choose_spec ((mem_adjoin_range_monomial_iff g).mp (by rw [← hg]; exact b.2))

private lemma evalFromHull_sub_eq_zero {N : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    {K : Set (Fin n → ℂ)} {w : Fin N → ℂ}
    (hw : w ∈ TauCeti.polynomialHull (monomialMap g '' K)) (b : B) (Q : MvPolynomial (Fin N) ℂ)
    (hQ : MvPolynomial.aeval (fun i : Fin N ↦ monomial (g i) (1 : ℂ)) Q = b.1) :
    eval w (chooseLift hg b) = eval w Q := by
  refine sub_eq_zero.mp ?_; rw [← map_sub]
  exact eval_eq_zero_of_aeval_eq hw (Q := chooseLift hg b - Q)
    (by rw [map_sub, chooseLift_spec hg b, hQ, sub_self])

private noncomputable def evalFromHullAlgHom {N : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    {K : Set (Fin n → ℂ)} {w : Fin N → ℂ}
    (hw : w ∈ TauCeti.polynomialHull (monomialMap g '' K)) : B →ₐ[ℂ] ℂ where
  toFun b := eval w (chooseLift hg b)
  map_one' := by rw [← map_one (eval w)]; exact evalFromHull_sub_eq_zero hg hw 1 1 (map_one _)
  map_mul' b₁ b₂ := by
    rw [← map_mul (eval w)]
    exact evalFromHull_sub_eq_zero hg hw (b₁ * b₂) (chooseLift hg b₁ * chooseLift hg b₂)
      (by rw [map_mul, chooseLift_spec hg b₁, chooseLift_spec hg b₂]; rfl)
  map_zero' := eval_eq_zero_of_aeval_eq hw (Q := chooseLift hg 0) (chooseLift_spec hg 0)
  map_add' b₁ b₂ := by
    rw [← map_add (eval w)]
    exact evalFromHull_sub_eq_zero hg hw (b₁ + b₂) (chooseLift hg b₁ + chooseLift hg b₂)
      (by rw [map_add, chooseLift_spec hg b₁, chooseLift_spec hg b₂]; rfl)
  commutes' c := by
    rw [evalFromHull_sub_eq_zero hg hw (algebraMap ℂ B c) (C c) (aeval_C _ c), eval_C]
    rfl

private lemma evalFromHullAlgHom_apply {N : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    {K : Set (Fin n → ℂ)} {w : Fin N → ℂ}
    (hw : w ∈ TauCeti.polynomialHull (monomialMap g '' K)) (b : B) :
    evalFromHullAlgHom hg hw b = eval w (chooseLift hg b) :=
  rfl

private lemma evalFromHullAlgHom_norm_le {N : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    {K : Set (Fin n → ℂ)} {w : Fin N → ℂ}
    (hw : w ∈ TauCeti.polynomialHull (monomialMap g '' K))
    {b : MvPolynomial (Fin n) ℂ} (hb : b ∈ B) {c : ℝ} (hc : ∀ z ∈ K, ‖eval z b‖ ≤ c) :
    ‖evalFromHullAlgHom hg hw ⟨b, hb⟩‖ ≤ c := by
  obtain ⟨Q, hQ⟩ := (mem_adjoin_range_monomial_iff g).mp (by rw [← hg]; exact hb)
  rw [evalFromHullAlgHom_apply, evalFromHull_sub_eq_zero hg hw ⟨b, hb⟩ Q hQ]
  refine TauCeti.mem_polynomialHull_iff.mp hw Q c ?_
  rintro _ ⟨z, hz, rfl⟩; rw [← eval_aeval_monomial_eq_eval_monomialMap, hQ]; exact hc z hz

private noncomputable def evalFromRatHullAlgHom {N : ℕ}
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    {K : Set (Fin n → ℂ)} {w : Fin N → ℂ}
    (hw : w ∈ rationalHull (monomialMap g '' K)) : B →ₐ[ℂ] ℂ :=
  evalFromHullAlgHom hg ((algRationalHull_subset_algHull ⊤ _).trans
    (algHull_top_eq_polynomialHull _).le hw)

private lemma evalFromRatHullAlgHom_mem_image {N : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    {K : Set (Fin n → ℂ)} {w : Fin N → ℂ}
    (hw : w ∈ rationalHull (monomialMap g '' K))
    {b : MvPolynomial (Fin n) ℂ} (hb : b ∈ B) :
    evalFromRatHullAlgHom hg hw ⟨b, hb⟩ ∈ (fun z ↦ eval z b) '' K := by
  obtain ⟨Q, hQ⟩ := (mem_adjoin_range_monomial_iff g).mp (by rw [← hg]; exact hb)
  dsimp only [evalFromRatHullAlgHom]
  rw [evalFromHullAlgHom_apply, evalFromHull_sub_eq_zero hg
    ((algRationalHull_subset_algHull ⊤ _).trans (algHull_top_eq_polynomialHull _).le hw)
    ⟨b, hb⟩ Q hQ]
  obtain ⟨_, ⟨z, hz, rfl⟩, hzQ⟩ := hw Q trivial
  exact ⟨z, hz, by dsimp only at hzQ ⊢; rw [← hQ, eval_aeval_monomial_eq_eval_monomialMap, hzQ]⟩

private lemma adjoin_addCases_eq {N r : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    {β : Fin r → (Fin n →₀ ℕ)} (hβ : ∀ k : Fin r, monomial (β k) (1 : ℂ) ∈ B) :
    B = Algebra.adjoin ℂ
      (Set.range fun idx : Fin (N + r) ↦ monomial (Fin.addCases g β idx) (1 : ℂ)) := by
  refine le_antisymm ?_ ?_
  · rw [hg]; refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨Fin.castAdd r i, by simp⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨idx, rfl⟩; induction idx using Fin.addCases with
    | left i => rw [hg]; exact Algebra.subset_adjoin ⟨i, by simp⟩
    | right k => simpa using hβ k

private lemma eval_enlarged_eq_algHom {N r : ℕ} {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (φ : B →ₐ[ℂ] ℂ) {g : Fin N → (Fin n →₀ ℕ)} {β : Fin r → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (hβ : ∀ k : Fin r, monomial (β k) (1 : ℂ) ∈ B) {w : Fin N → ℂ}
    (hw_gen : ∀ i : Fin N, w i = φ ⟨monomial (g i) (1 : ℂ),
      by rw [hg]; exact (mem_adjoin_range_monomial_iff g).mpr ⟨X i, aeval_X _ i⟩⟩)
    (Q' : MvPolynomial (Fin (N + r)) ℂ) :
    eval (Fin.addCases w fun k ↦ φ ⟨monomial (β k) (1 : ℂ), hβ k⟩) Q' =
      φ ⟨MvPolynomial.aeval (fun idx ↦ monomial (Fin.addCases g β idx) (1 : ℂ)) Q',
        by rw [adjoin_addCases_eq hg hβ]
           exact (mem_adjoin_range_monomial_iff _).mpr ⟨Q', rfl⟩⟩ := by
  let g' : Fin (N + r) → (Fin n →₀ ℕ) := Fin.addCases g β
  let w' : Fin (N + r) → ℂ := Fin.addCases w fun k ↦ φ ⟨monomial (β k) (1 : ℂ), hβ k⟩
  have hg' := adjoin_addCases_eq hg hβ
  have hmem (P : MvPolynomial (Fin (N + r)) ℂ) :
      MvPolynomial.aeval (fun idx ↦ monomial (g' idx) (1 : ℂ)) P ∈ B := by
    rw [hg']; exact (mem_adjoin_range_monomial_iff g').mpr ⟨P, rfl⟩
  change eval w' Q' = φ ⟨MvPolynomial.aeval (fun idx ↦ monomial (g' idx) (1 : ℂ)) Q', hmem Q'⟩
  induction Q' using MvPolynomial.induction_on with
  | C a =>
    have hc_eq : (⟨MvPolynomial.aeval (fun idx ↦ monomial (g' idx) (1 : ℂ)) (C a),
        hmem (C a)⟩ : B) = algebraMap ℂ B a := by
      ext; simp
    rw [eval_C, hc_eq, AlgHom.commutes]
    rfl
  | add p q ihp ihq =>
    have hadd_eq : (⟨MvPolynomial.aeval (fun idx ↦ monomial (g' idx) (1 : ℂ)) (p + q),
        hmem (p + q)⟩ : B) =
        ⟨MvPolynomial.aeval (fun idx ↦ monomial (g' idx) (1 : ℂ)) p, hmem p⟩ +
        ⟨MvPolynomial.aeval (fun idx ↦ monomial (g' idx) (1 : ℂ)) q, hmem q⟩ := by
      ext; simp [map_add]
    rw [map_add, hadd_eq, map_add, ihp, ihq]
  | mul_X p idx ih =>
    have hgen : monomial (g' idx) (1 : ℂ) ∈ B := by
      rw [hg']; exact Algebra.subset_adjoin ⟨idx, rfl⟩
    have hmul_eq : (⟨MvPolynomial.aeval (fun idx' ↦ monomial (g' idx') (1 : ℂ)) (p * X idx),
        hmem (p * X idx)⟩ : B) =
        ⟨MvPolynomial.aeval (fun idx' ↦ monomial (g' idx') (1 : ℂ)) p, hmem p⟩ *
        ⟨monomial (g' idx) (1 : ℂ), hgen⟩ := by
      ext; simp [map_mul, aeval_X]
    rw [map_mul, eval_X, hmul_eq, map_mul, ih]
    congr 1
    induction idx using Fin.addCases with
    | left i => simp only [w', Fin.addCases_left, g']; exact hw_gen i
    | right k => simp [w', g']

private lemma isCompact_inter_coord_zero {N r : ℕ} {H : Set (Fin (N + r) → ℂ)}
    (hH : IsCompact H) : IsCompact {u ∈ H | ∀ k : Fin r, u (Fin.natAdd N k) = 0} := by
  refine hH.of_isClosed_subset ?_ (fun _ hu ↦ hu.1)
  have heq : {u ∈ H | ∀ k : Fin r, u (Fin.natAdd N k) = 0} =
      H ∩ ⋂ k : Fin r, {u : Fin (N + r) → ℂ | u (Fin.natAdd N k) = 0} := by ext u; simp
  rw [heq]; exact hH.isClosed.inter
    (isClosed_iInter fun k ↦ isClosed_eq (continuous_apply _) continuous_const)

private lemma disjoint_monomialMap_enlarged {N r : ℕ} {g : Fin N → (Fin n →₀ ℕ)}
    {β : Fin r → (Fin n →₀ ℕ)} {K : Set (Fin n → ℂ)}
    (hcov : K ⊆ ⋃ k : Fin r, {z | eval z (monomial (β k) (1 : ℂ)) ≠ 0})
    (H : Set (Fin (N + r) → ℂ)) :
    Disjoint (monomialMap (Fin.addCases g β) '' K)
      {u ∈ H | ∀ k : Fin r, u (Fin.natAdd N k) = 0} := by
  rw [Set.disjoint_left]; rintro _ ⟨z, hzK, rfl⟩ ⟨_, hu0⟩
  rcases mem_iUnion.mp (hcov hzK) with ⟨k, hk⟩; exact hk (by simpa using hu0 k)

private lemma exists_fin_goodExponents_cover {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hsub : K ⊆ goodLocus B) :
    ∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)),
      (∀ k, β k ∈ goodExponents B) ∧
      K ⊆ ⋃ k : Fin r, {z | eval z (monomial (β k) (1 : ℂ)) ≠ 0} := by
  obtain ⟨F, hF_good, hF_cov⟩ := exists_finset_goodExponents_cover hK hsub
  refine ⟨F.card, fun k ↦ (F.equivFin.symm k).1, fun k ↦ hF_good _ (F.equivFin.symm k).2, ?_⟩
  intro z hz; rcases mem_iUnion₂.mp (hF_cov hz) with ⟨α, hαF, hαz⟩
  exact mem_iUnion.mpr ⟨F.equivFin ⟨α, hαF⟩, by simpa using hαz⟩

private lemma exists_preimage_of_enlarged_hull
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB : IsFGMonomialAlgebra B)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    {N r : ℕ} {g : Fin N → (Fin n →₀ ℕ)} {β : Fin r → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (hβ_good : ∀ k, β k ∈ goodExponents B)
    (hcov : K ⊆ ⋃ k : Fin r, {z | eval z (monomial (β k) (1 : ℂ)) ≠ 0})
    (H : Set (Fin (N + r) → ℂ) → Set (Fin (N + r) → ℂ))
    (hH_sub : ∀ L, L ⊆ H L) (hH_cpt : ∀ L, IsCompact L → IsCompact (H L))
    (hH_nopieces : ∀ L E : Set (Fin (N + r) → ℂ),
      IsCompact L → IsCompact E → Disjoint L E → H L = L ∪ E → E = ∅)
    (hH_eval : ∀ u ∈ H (monomialMap (Fin.addCases g β) '' K),
      ∃ φ_u : B →ₐ[ℂ] ℂ,
        (∀ idx : Fin (N + r), φ_u ⟨monomial (Fin.addCases g β idx) (1 : ℂ),
          by rw [adjoin_addCases_eq hg fun k ↦ (mem_goodExponents_iff.mp (hβ_good k)).1]
             exact Algebra.subset_adjoin ⟨idx, rfl⟩⟩ = u idx) ∧
        (∀ z : Fin n → ℂ, (∀ b (hb : b ∈ B), φ_u ⟨b, hb⟩ = eval z b) → z ∈ K))
    {w : Fin N → ℂ} {w' : Fin (N + r) → ℂ}
    (hw'_left : ∀ i : Fin N, w' (Fin.castAdd r i) = w i)
    (hw'_hull : w' ∈ H (monomialMap (Fin.addCases g β) '' K)) :
    w ∈ monomialMap g '' K := by
  let g' : Fin (N + r) → (Fin n →₀ ℕ) := Fin.addCases g β
  let L' := monomialMap g' '' K; let E' := {u ∈ H L' | ∀ k : Fin r, u (Fin.natAdd N k) = 0}
  have hg' := adjoin_addCases_eq hg fun k ↦ (mem_goodExponents_iff.mp (hβ_good k)).1
  have hmem_idx (idx : Fin (N + r)) : monomial (g' idx) (1 : ℂ) ∈ B := by
    rw [hg']; exact Algebra.subset_adjoin ⟨idx, rfl⟩
  have hun : H L' = L' ∪ E' := by
    refine le_antisymm (fun u hu ↦ ?_) (union_subset (hH_sub L') fun _ hu ↦ hu.1)
    by_cases hall : ∀ k : Fin r, u (Fin.natAdd N k) = 0
    · exact Or.inr ⟨hu, hall⟩
    · push Not at hall; obtain ⟨k, hk⟩ := hall; obtain ⟨φ_u, hφ_idx, hφ_K⟩ := hH_eval u hu
      have hφ_ne : φ_u ⟨monomial (β k) (1 : ℂ),
          (mem_goodExponents_iff.mp (hβ_good k)).1⟩ ≠ 0 := by
        have hsub : (⟨monomial (g' (Fin.natAdd N k)) (1 : ℂ), hmem_idx (Fin.natAdd N k)⟩ : B) =
            ⟨monomial (β k) (1 : ℂ), (mem_goodExponents_iff.mp (hβ_good k)).1⟩ := by
          ext; simp [g']
        rw [← hsub, hφ_idx (Fin.natAdd N k)]
        exact hk
      obtain ⟨_, hφ_eval⟩ := exists_point_eval_eq_of_algHom_monomial_ne_zero
        (isMonomialAlgebra_of_isFGMonomialAlgebra hB) φ_u (hβ_good k) hφ_ne
      set z : Fin n → ℂ := fun j ↦
        φ_u ⟨monomial (β k + Finsupp.single j 1) (1 : ℂ),
          (mem_goodExponents_iff.mp (hβ_good k)).2 j⟩ /
          φ_u ⟨monomial (β k) (1 : ℂ), (mem_goodExponents_iff.mp (hβ_good k)).1⟩
      refine Or.inl ⟨z, hφ_K z hφ_eval, ?_⟩; ext idx; simp only [monomialMap_apply]
      rw [← hφ_eval (monomial (g' idx) 1) (hmem_idx idx), hφ_idx idx]
  have hmem : w' ∈ L' ∪ E' := hun ▸ hw'_hull
  have hL'_cpt : IsCompact L' := hK.image (continuous_monomialMap g')
  rw [hH_nopieces L' E' hL'_cpt (isCompact_inter_coord_zero (hH_cpt L' hL'_cpt))
    (disjoint_monomialMap_enlarged hcov _) hun, Set.union_empty] at hmem
  obtain ⟨z, hzK, hzw'⟩ := hmem; refine ⟨z, hzK, ?_⟩; ext i
  simpa only [monomialMap_apply, g', Fin.addCases_left, hw'_left i] using
    congr_fun hzw' (Fin.castAdd r i)

private lemma isPolynomiallyConvex_monomialMap_image_of_goodLocus
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB : IsFGMonomialAlgebra B)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hsub : K ⊆ goodLocus B)
    (hconv : IsAlgConvex B K) {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ))) :
    TauCeti.IsPolynomiallyConvex (monomialMap g '' K) := by
  rw [TauCeti.isPolynomiallyConvex_iff]; intro w hw
  obtain ⟨r, β, hβ_good, hcov⟩ := exists_fin_goodExponents_cover hK hsub
  have hg' := adjoin_addCases_eq hg fun k ↦ (mem_goodExponents_iff.mp (hβ_good k)).1
  let φ_w := evalFromHullAlgHom hg hw
  let w' : Fin (N + r) → ℂ := Fin.addCases w fun k ↦
    φ_w ⟨monomial (β k) (1 : ℂ), (mem_goodExponents_iff.mp (hβ_good k)).1⟩
  have hw'_hull : w' ∈ TauCeti.polynomialHull (monomialMap (Fin.addCases g β) '' K) := by
    rw [TauCeti.mem_polynomialHull_iff]; intro Q' c hc; dsimp only [w']
    rw [eval_enlarged_eq_algHom φ_w hg (fun k ↦ (mem_goodExponents_iff.mp (hβ_good k)).1)
      (fun i ↦ ((evalFromHull_sub_eq_zero hg hw _ (X i) (aeval_X _ i)).trans (eval_X i)).symm) Q']
    refine evalFromHullAlgHom_norm_le hg hw _ fun z hz ↦ ?_
    rw [eval_aeval_monomial_eq_eval_monomialMap]; exact hc _ ⟨z, hz, rfl⟩
  exact exists_preimage_of_enlarged_hull hB hK hg hβ_good hcov TauCeti.polynomialHull
    TauCeti.subset_polynomialHull (fun _ ↦ isCompact_polynomialHull)
    (fun _ _ ↦ eq_empty_of_polynomialHull_eq_union)
    (fun u hu ↦ ⟨evalFromHullAlgHom hg' hu, fun idx ↦ (evalFromHull_sub_eq_zero hg' hu
        ⟨_, by rw [hg']; exact Algebra.subset_adjoin ⟨idx, rfl⟩⟩ (X idx) (aeval_X _ idx)).trans
        (eval_X idx),
      fun z hz ↦ by rw [← hconv]; intro b hb c hc; rw [← hz b hb]
                    exact evalFromHullAlgHom_norm_le hg' hu hb hc⟩)
    (fun i ↦ by simp [w', Fin.addCases_left]) hw'_hull

private lemma isRationallyConvex_monomialMap_image_of_goodLocus
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB : IsFGMonomialAlgebra B)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hsub : K ⊆ goodLocus B)
    (hrat : algRationalHull B K = K) {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ))) :
    IsRationallyConvex (monomialMap g '' K) := by
  refine (subset_algRationalHull ⊤ _).antisymm' fun w hw ↦ ?_
  obtain ⟨r, β, hβ_good, hcov⟩ := exists_fin_goodExponents_cover hK hsub
  let g' : Fin (N + r) → (Fin n →₀ ℕ) := Fin.addCases g β
  have hg' := adjoin_addCases_eq hg fun k ↦ (mem_goodExponents_iff.mp (hβ_good k)).1
  let φ_w := evalFromRatHullAlgHom hg hw
  let w' : Fin (N + r) → ℂ := Fin.addCases w fun k ↦
    φ_w ⟨monomial (β k) (1 : ℂ), (mem_goodExponents_iff.mp (hβ_good k)).1⟩
  have hw'_hull : w' ∈ rationalHull (monomialMap g' '' K) := by
    intro Q' _; dsimp only [w', g']
    rw [eval_enlarged_eq_algHom φ_w hg (fun k ↦ (mem_goodExponents_iff.mp (hβ_good k)).1)
      (fun i ↦ by
        dsimp only [φ_w, evalFromRatHullAlgHom]
        symm
        rw [evalFromHullAlgHom_apply, evalFromHull_sub_eq_zero hg
          ((algRationalHull_subset_algHull ⊤ _).trans (algHull_top_eq_polynomialHull _).le hw)
          _ (X i) (aeval_X _ i), eval_X]) Q']
    have hQ'B : MvPolynomial.aeval (fun idx ↦ monomial (g' idx) (1 : ℂ)) Q' ∈ B := by
      rw [hg']; exact (mem_adjoin_range_monomial_iff g').mpr ⟨Q', rfl⟩
    obtain ⟨z, hz, hzQ'⟩ := evalFromRatHullAlgHom_mem_image hg hw hQ'B
    refine ⟨monomialMap g' z, ⟨z, hz, rfl⟩, ?_⟩
    dsimp only at hzQ' ⊢
    rw [← eval_aeval_monomial_eq_eval_monomialMap g' Q' z, hzQ']
  exact exists_preimage_of_enlarged_hull hB hK hg hβ_good hcov rationalHull
    (subset_algRationalHull ⊤) (fun _ ↦ isCompact_rationalHull)
    (fun _ _ ↦ eq_empty_of_rationalHull_eq_union)
    (fun u hu ↦ ⟨evalFromRatHullAlgHom hg' hu, fun idx ↦ by
        dsimp only [evalFromRatHullAlgHom]
        rw [evalFromHullAlgHom_apply, evalFromHull_sub_eq_zero hg'
          ((algRationalHull_subset_algHull ⊤ _).trans (algHull_top_eq_polynomialHull _).le hu)
          ⟨_, by rw [hg']; exact Algebra.subset_adjoin ⟨idx, rfl⟩⟩ (X idx) (aeval_X _ idx),
          eval_X],
      fun z hz ↦ by rw [← hrat]; intro b hb; rw [← hz b hb]
                    exact evalFromRatHullAlgHom_mem_image hg' hu hb⟩)
    (fun i ↦ by simp [w', Fin.addCases_left]) hw'_hull

private lemma subalgebra_finset_sum_apply {K : Set (Fin n → ℂ)} {A : Subalgebra ℂ C(K, ℂ)}
    {ι : Type*} (s : Finset ι) (f : ι → A) (z : K) :
    (∑ k ∈ s, f k : A).1 z = ∑ k ∈ s, (f k).1 z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Subalgebra.coe_add, ContinuousMap.add_apply, ih,
      Finset.sum_insert ha]

private lemma eval_w_eq_algHom_aeval {K : Set (Fin n → ℂ)} {A : Subalgebra ℂ C(K, ℂ)}
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB_sub : ∀ b ∈ B, restrictPoly K b ∈ A)
    {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (ψ_hom : A →ₐ[ℂ] ℂ) (Q : MvPolynomial (Fin N) ℂ) :
    eval (fun i : Fin N ↦ ψ_hom ⟨restrictPoly K (monomial (g i) 1),
        hB_sub _ (by rw [hg]; exact Algebra.subset_adjoin ⟨i, rfl⟩)⟩) Q =
      ψ_hom ⟨restrictPoly K (MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) Q),
        hB_sub _ (hg ▸ (mem_adjoin_range_monomial_iff g).mpr ⟨Q, rfl⟩)⟩ := by
  have hmem (P : MvPolynomial (Fin N) ℂ) :
      restrictPoly K (MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) P) ∈ A :=
    hB_sub _ (hg ▸ (mem_adjoin_range_monomial_iff g).mpr ⟨P, rfl⟩)
  change eval _ Q = ψ_hom ⟨_, hmem Q⟩
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [show (⟨restrictPoly K (MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) (C c)),
        hmem (C c)⟩ : A) = algebraMap ℂ A c by ext z; simp,
      AlgHom.commutes, eval_C]; rfl
  | add p q ihp ihq =>
    rw [show (⟨_, hmem (p + q)⟩ : A) = ⟨_, hmem p⟩ + ⟨_, hmem q⟩ by ext z; simp [map_add],
      map_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    have hgen : monomial (g i) (1 : ℂ) ∈ B := by rw [hg]; exact Algebra.subset_adjoin ⟨i, rfl⟩
    rw [show (⟨_, hmem (p * X i)⟩ : A) = ⟨_, hmem p⟩ * ⟨restrictPoly K (monomial (g i) 1),
        hB_sub _ hgen⟩ by ext z; simp [map_mul, aeval_X], map_mul, map_mul, eval_X, ih]

/-- If `K ⊆ goodLocus B` and every character of a closed subalgebra `A ⊆ C(K, ℂ)` containing
`B|_K` is evaluation at a point of `K`, then good monomials generate `1` in `A` and every
polynomial restricts into `A`. -/
theorem exists_good_sum_and_poly_mem {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    [CompactSpace K] {A : Subalgebra ℂ C(K, ℂ)} [CompleteSpace A]
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB_sub : ∀ b ∈ B, restrictPoly K b ∈ A)
    (hsub : K ⊆ goodLocus B)
    (hchar : ∀ ψ : WeakDual.characterSpace ℂ A, ∃ z, ∃ hz : z ∈ K, ∀ f : A, ψ f = f.1 ⟨z, hz⟩) :
    ∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (hβ_mem : ∀ k, monomial (β k) (1 : ℂ) ∈ B)
      (h : Fin r → A),
      (∀ k, β k ∈ goodExponents B) ∧
      (∑ k, (⟨restrictPoly K (monomial (β k) (1 : ℂ)), hB_sub _ (hβ_mem k)⟩ : A) * h k = 1) ∧
      ∀ P : MvPolynomial (Fin n) ℂ, restrictPoly K P ∈ A := by
  obtain ⟨r, β, hβ_good, hcov⟩ := exists_fin_goodExponents_cover hK hsub
  let f_alg : Fin r → A := fun k ↦
    ⟨restrictPoly K (monomial (β k) (1 : ℂ)), hB_sub _ (mem_goodExponents_iff.mp (hβ_good k)).1⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin r → A, ∑ k, f_alg k * h k = 1 :=
    exists_sum_mul_eq_one_of_forall_characterSpace_ne_zero fun ψ ↦ by
      obtain ⟨z, hzK, hψz⟩ := hchar ψ; rcases mem_iUnion.mp (hcov hzK) with ⟨k, hk⟩
      exact ⟨k, by rw [hψz (f_alg k)]; exact hk⟩
  have hX_mem (j : Fin n) : restrictPoly K (X j) ∈ A := by
    let sum_alg : A := ∑ k : Fin r,
      ⟨restrictPoly K (monomial (β k + Finsupp.single j 1) (1 : ℂ)),
        hB_sub _ ((mem_goodExponents_iff.mp (hβ_good k)).2 j)⟩ * h k
    have heq : sum_alg.1 = restrictPoly K (X j) := by
      ext ⟨z, hzK⟩
      have h1 := congr_arg (fun u : A ↦ u.1 ⟨z, hzK⟩) hh
      rw [subalgebra_finset_sum_apply] at h1
      simp only [Subalgebra.coe_one, ContinuousMap.one_apply, Subalgebra.coe_mul,
        ContinuousMap.mul_apply, f_alg, restrictPoly_apply] at h1
      have hstep (k : Fin r) : eval z (monomial (β k + Finsupp.single j 1) (1 : ℂ)) =
          z j * eval z (monomial (β k) (1 : ℂ)) := by
        rw [show monomial (β k + Finsupp.single j 1) (1 : ℂ) = X j * monomial (β k) (1 : ℂ) by
          rw [X, monomial_mul_monomial, one_mul, add_comm], map_mul, eval_X]
      dsimp only [sum_alg]; rw [subalgebra_finset_sum_apply]
      simp only [Subalgebra.coe_mul, ContinuousMap.mul_apply, restrictPoly_apply, eval_X,
        hstep, mul_assoc]
      simp_rw [← Finset.mul_sum]; rw [h1, mul_one]
    rw [← heq]; exact sum_alg.2
  refine ⟨r, β, fun k ↦ (mem_goodExponents_iff.mp (hβ_good k)).1, h, hβ_good, hh, fun P ↦ ?_⟩
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact (show restrictPoly K (C c) = algebraMap ℂ C(K, ℂ) c by ext; simp) ▸
      Subalgebra.algebraMap_mem _ c
  | add p q ihp ihq =>
    exact (show restrictPoly K (p + q) = restrictPoly K p + restrictPoly K q by ext; simp) ▸
      Subalgebra.add_mem _ ihp ihq
  | mul_X p j ih =>
    exact (show restrictPoly K (p * X j) = restrictPoly K p * restrictPoly K (X j) by ext; simp) ▸
      Subalgebra.mul_mem _ ih (hX_mem j)

private lemma nonempty_of_characterSpace {K : Set (Fin n → ℂ)} {A : Subalgebra ℂ C(K, ℂ)}
    (ψ : WeakDual.characterSpace ℂ A) : K.Nonempty := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have h10 : (1 : A) = 0 := by ext ⟨_, hz⟩; exact False.elim hz
    have h1 := map_one (WeakDual.CharacterSpace.toAlgHom ψ); rw [h10, map_zero] at h1
    exact absurd h1 zero_ne_one
  · exact hKne

/-- A character of a closed subalgebra `A ⊆ C(K, ℂ)` that agrees with point evaluation at `z ∈ K`
on a dense subalgebra `S ⊆ A` agrees with evaluation at `z` on all of `A`. -/
theorem characterSpace_eq_eval_of_dense {K : Set (Fin n → ℂ)} [CompactSpace K]
    {S A : Subalgebra ℂ C(K, ℂ)} [CompleteSpace A]
    (hA : (A : Set C(K, ℂ)) = closure (S : Set C(K, ℂ)))
    (ψ : WeakDual.characterSpace ℂ A) {z : Fin n → ℂ} (hzK : z ∈ K)
    (hS : ∀ v (hv : v ∈ S), ψ ⟨v, SetLike.mem_coe.mp (hA.symm ▸ subset_closure hv)⟩ = v ⟨z, hzK⟩)
    (f : A) : ψ f = f.1 ⟨z, hzK⟩ := by
  have hu_mem : f.1 ∈ closure (S : Set C(K, ℂ)) := hA ▸ f.2
  rw [Metric.mem_closure_iff] at hu_mem; by_contra hne
  set δ := dist (ψ f) (f.1 ⟨z, hzK⟩); have hδ : 0 < δ := dist_pos.mpr hne
  obtain ⟨v, hvS, hvf⟩ := hu_mem (δ / 2) (half_pos hδ)
  let vs : A := ⟨v, SetLike.mem_coe.mp (hA.symm ▸ subset_closure hvS)⟩
  have h1 : dist (ψ f) (ψ vs) < δ / 2 := by
    rw [dist_eq_norm, ← map_sub]; exact (characterSpace_norm_apply_le ψ (f - vs)).trans_lt
      (by change ‖f.1 - v‖ < δ / 2; rwa [← dist_eq_norm])
  have h2 : dist (ψ vs) (f.1 ⟨z, hzK⟩) ≤ δ / 2 := by
    rw [hS v hvS, dist_eq_norm, ← ContinuousMap.sub_apply]
    exact (ContinuousMap.norm_coe_le_norm (v - f.1) ⟨z, hzK⟩).trans
      (by rw [← dist_eq_norm, dist_comm]; exact hvf.le)
  exact lt_irrefl δ ((dist_triangle (ψ f) (ψ vs) (f.1 ⟨z, hzK⟩)).trans_lt (by linarith))

private lemma eval_restrictPoly_eq_of_eval_w {K : Set (Fin n → ℂ)} {A : Subalgebra ℂ C(K, ℂ)}
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)} (hB_sub : ∀ b ∈ B, restrictPoly K b ∈ A)
    {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)}
    (hg : B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)))
    (ψ_hom : A →ₐ[ℂ] ℂ) {z : Fin n → ℂ}
    (hzw : monomialMap g z = fun i ↦ ψ_hom ⟨restrictPoly K (monomial (g i) 1),
      hB_sub _ (by rw [hg]; exact Algebra.subset_adjoin ⟨i, rfl⟩)⟩)
    (b : MvPolynomial (Fin n) ℂ) (hb : b ∈ B) :
    ψ_hom ⟨restrictPoly K b, hB_sub b hb⟩ = eval z b := by
  obtain ⟨Q, rfl⟩ := (mem_adjoin_range_monomial_iff g).mp (hg ▸ hb)
  rw [← eval_w_eq_algHom_aeval hB_sub hg ψ_hom Q, ← hzw, eval_aeval_monomial_eq_eval_monomialMap]

private lemma characterSpace_uniformClosureAlg_eq_eval
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB : IsFGMonomialAlgebra B) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hsub : K ⊆ goodLocus B) (hconv : IsAlgConvex B K)
    (ψ : WeakDual.characterSpace ℂ (uniformClosureAlg B hK)) :
    ∃ z, ∃ hz : z ∈ K, ∀ f : uniformClosureAlg B hK, ψ f = f.1 ⟨z, hz⟩ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompleteSpace (uniformClosureAlg B hK) :=
    (isClosed_closure : IsClosed (uniformClosureAlg B hK : Set C(K, ℂ))).completeSpace_coe
  obtain ⟨z₀, hz₀⟩ := nonempty_of_characterSpace ψ; obtain ⟨N, g, hg⟩ := hB
  let hB_sub : ∀ b ∈ B, restrictPoly K b ∈ uniformClosureAlg B hK :=
    fun b hb ↦ subset_closure (Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩)
  let ψ_hom : uniformClosureAlg B hK →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom ψ
  let w : Fin N → ℂ := fun i ↦ ψ_hom ⟨restrictPoly K (monomial (g i) 1),
    hB_sub _ (by rw [hg]; exact Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have hQ_eval := eval_w_eq_algHom_aeval hB_sub hg ψ_hom
  have hw_hull : w ∈ TauCeti.polynomialHull (monomialMap g '' K) := by
    rw [TauCeti.mem_polynomialHull_iff]; rintro Q c hc; rw [hQ_eval Q]
    refine (characterSpace_norm_apply_le ψ _).trans ?_
    change ‖restrictPoly K (MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) Q)‖ ≤ c
    have hc0 : 0 ≤ c := (norm_nonneg _).trans
      (by simpa [eval_aeval_monomial_eq_eval_monomialMap] using hc _ ⟨z₀, hz₀, rfl⟩)
    rw [ContinuousMap.norm_le _ hc0]; rintro ⟨z, hz⟩
    change ‖eval z (MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) Q)‖ ≤ c
    rw [eval_aeval_monomial_eq_eval_monomialMap]; exact hc _ ⟨z, hz, rfl⟩
  obtain ⟨z, hzK, hzw⟩ := (TauCeti.isPolynomiallyConvex_iff.mp
    (isPolynomiallyConvex_monomialMap_image_of_goodLocus ⟨N, g, hg⟩ hK hsub hconv hg)) hw_hull
  refine ⟨z, hzK, characterSpace_eq_eval_of_dense rfl ψ hzK fun v hv ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hv
  exact eval_restrictPoly_eq_of_eval_w hB_sub hg ψ_hom hzw b hb

private lemma characterSpace_uniformClosureRatAlg_eq_eval
    {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB : IsFGMonomialAlgebra B) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hsub : K ⊆ goodLocus B) (hrat : algRationalHull B K = K)
    (ψ : WeakDual.characterSpace ℂ (uniformClosureRatAlg B hK)) :
    ∃ z, ∃ hz : z ∈ K, ∀ f : uniformClosureRatAlg B hK, ψ f = f.1 ⟨z, hz⟩ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompleteSpace (uniformClosureRatAlg B hK) :=
    (isClosed_closure : IsClosed (uniformClosureRatAlg B hK : Set C(K, ℂ))).completeSpace_coe
  obtain ⟨N, g, hg⟩ := hB
  let hB_sub : ∀ b ∈ B, restrictPoly K b ∈ uniformClosureRatAlg B hK :=
    fun b hb ↦ subset_closure ⟨b, hb, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  let ψ_hom : uniformClosureRatAlg B hK →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.toAlgHom ψ
  let w : Fin N → ℂ := fun i ↦ ψ_hom ⟨restrictPoly K (monomial (g i) 1),
    hB_sub _ (by rw [hg]; exact Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have hQ_eval := eval_w_eq_algHom_aeval hB_sub hg ψ_hom
  have hw_hull : w ∈ rationalHull (monomialMap g '' K) := by
    intro Q _
    let Q₀ : MvPolynomial (Fin N) ℂ := Q - C (eval w Q)
    let b₀ : MvPolynomial (Fin n) ℂ := MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) Q₀
    have hb₀ : b₀ ∈ B := hg ▸ (mem_adjoin_range_monomial_iff g).mpr ⟨Q₀, rfl⟩
    have hψ0 : ψ_hom ⟨restrictPoly K b₀, hB_sub b₀ hb₀⟩ = 0 := by
      rw [← hQ_eval Q₀]; change eval w Q₀ = 0; simp [Q₀]
    by_contra hnot; simp only [Set.mem_image, not_exists, not_and] at hnot
    have hneK : ∀ z ∈ K, eval z b₀ ≠ 0 := fun z hzK h0 ↦ hnot (monomialMap g z) ⟨z, hzK, rfl⟩
      (by dsimp only [b₀] at h0; rw [eval_aeval_monomial_eq_eval_monomialMap] at h0
          simpa [Q₀, sub_eq_zero] using h0)
    have hcont_inv : Continuous fun z : K ↦ (eval z.1 b₀)⁻¹ :=
      ((continuous_eval b₀).comp continuous_subtype_val).inv₀ fun z ↦ hneK z.1 z.2
    let inv_elt : uniformClosureRatAlg B hK := ⟨⟨fun z : K ↦ (eval z.1 b₀)⁻¹, hcont_inv⟩,
      subset_closure ⟨1, B.one_mem, b₀, hb₀, hneK, fun _ ↦ by simp⟩⟩
    have hmul1 :
        (⟨restrictPoly K b₀, hB_sub b₀ hb₀⟩ : uniformClosureRatAlg B hK) * inv_elt = 1 := by
      ext ⟨z, hzK⟩; simp [inv_elt, mul_inv_cancel₀ (hneK z hzK)]
    have h1 := congr_arg ψ_hom hmul1; rw [map_mul, hψ0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hrat_conv := isRationallyConvex_monomialMap_image_of_goodLocus ⟨N, g, hg⟩ hK hsub hrat hg
  rw [hrat_conv] at hw_hull; obtain ⟨z, hzK, hzw⟩ := hw_hull
  have hb_eq := eval_restrictPoly_eq_of_eval_w hB_sub hg ψ_hom hzw
  refine ⟨z, hzK, characterSpace_eq_eval_of_dense rfl ψ hzK fun v hv ↦ ?_⟩
  have hv_cl : v ∈ uniformClosureRatAlg B hK := subset_closure hv
  obtain ⟨b, hb, c, hc, hc_ne, hv_eq⟩ := hv
  let vb : uniformClosureRatAlg B hK := ⟨restrictPoly K b, hB_sub b hb⟩
  let vc : uniformClosureRatAlg B hK := ⟨restrictPoly K c, hB_sub c hc⟩
  have hvr_mul : (⟨v, hv_cl⟩ : uniformClosureRatAlg B hK) * vc = vb := by
    ext ⟨w, hwK⟩; simp only [vc, vb, Subalgebra.coe_mul, ContinuousMap.mul_apply,
      hv_eq ⟨w, hwK⟩, restrictPoly_apply]; exact div_mul_cancel₀ _ (hc_ne w hwK)
  have h1 := congr_arg ψ_hom hvr_mul; rw [map_mul] at h1
  change ψ_hom ⟨v, hv_cl⟩ * ψ_hom vc = ψ_hom vb at h1; rw [hb_eq b hb, hb_eq c hc] at h1
  change ψ_hom ⟨v, hv_cl⟩ = v ⟨z, hzK⟩; rw [hv_eq ⟨z, hzK⟩, eq_div_iff (hc_ne z hzK)]; exact h1

private lemma mem_closure_of_forall_approx {K : Set (Fin n → ℂ)} [CompactSpace K]
    (S : Set C(K, ℂ)) (g : C(K, ℂ))
    (happ : ∀ ε : ℝ, 0 < ε → ∃ v ∈ S, ∀ z : K, ‖v z - g z‖ < ε) : g ∈ closure S := by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨v, hvS, hv_app⟩ := happ (ε / 2) (half_pos hε)
  refine ⟨v, hvS, ?_⟩; rw [dist_eq_norm]
  have hle : ‖g - v‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]; intro z
    simpa [norm_sub_rev] using (hv_app z).le
  exact hle.trans_lt (half_lt_self hε)

/-- **Theorem 3.3 (`\label{thm:chart}`, part `(a)` — Polynomial Chart Theorem)**:
Let `ℬ` be a finitely generated monomial algebra and `K ⊂ U_ℬ` a compact `ℬ`-convex set. Then:
1. `π(K)` is polynomially convex for every generating monomial tuple `g`;
2. every character `ψ` of `A_ℬ(K)` is evaluation at some `z ∈ K`;
3. there exist `β¹,…,βʳ ∈ G(ℬ)` and `q₁,…,qʳ ∈ ℬ` with `‖1 - ∑_{k=1}^r z^{β^k} q_k‖_K < 1`
   (`\eqref{eq:certificate}`);
4. every function holomorphic on an open neighbourhood of `K` can be uniformly approximated on `K`
   by elements of `ℬ` (and lies in `A_ℬ(K)`). -/
theorem chart_theorem_poly {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB : IsFGMonomialAlgebra B) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hsub : K ⊆ goodLocus B) (hconv : IsAlgConvex B K) :
    (∀ {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)},
      B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)) →
        TauCeti.IsPolynomiallyConvex (monomialMap g '' K)) ∧
    (∀ ψ : WeakDual.characterSpace ℂ (uniformClosureAlg B hK),
      ∃ z, ∃ hz : z ∈ K, ∀ f : uniformClosureAlg B hK, ψ f = f.1 ⟨z, hz⟩) ∧
    (∃ (r : ℕ) (β : Fin r → (Fin n →₀ ℕ)) (q : Fin r → MvPolynomial (Fin n) ℂ),
      (∀ k, β k ∈ goodExponents B) ∧ (∀ k, q k ∈ B) ∧
      ∀ z ∈ K, ‖1 - ∑ k, eval z (monomial (β k) (1 : ℂ)) * eval z (q k)‖ < 1) ∧
    (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
      IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
        (∀ ε : ℝ, 0 < ε → ∃ b ∈ B, ∀ z ∈ K, ‖eval z b - f z‖ < ε) ∧
        ∃ hf_cont : Continuous fun z : K ↦ f z.1,
          (⟨fun z : K ↦ f z.1, hf_cont⟩ : C(K, ℂ)) ∈ uniformClosureAlg B hK) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompleteSpace (uniformClosureAlg B hK) :=
    (isClosed_closure : IsClosed (uniformClosureAlg B hK : Set C(K, ℂ))).completeSpace_coe
  have hchar := characterSpace_uniformClosureAlg_eq_eval hB hK hsub hconv
  let hB_sub : ∀ b ∈ B, restrictPoly K b ∈ uniformClosureAlg B hK :=
    fun b hb ↦ subset_closure (Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩)
  obtain ⟨r, β, hβ_mem, h, hβ_good, hh, hpoly_mem⟩ :=
    exists_good_sum_and_poly_mem hK hB_sub hsub hchar
  let f_alg : Fin r → uniformClosureAlg B hK := fun k ↦
    ⟨restrictPoly K (monomial (β k) (1 : ℂ)), hB_sub _ (hβ_mem k)⟩
  have hK_poly : TauCeti.IsPolynomiallyConvex K := by
    rw [TauCeti.isPolynomiallyConvex_iff]; conv_rhs => rw [← hconv]
    exact polynomialHull_subset_algHull B K
  refine ⟨fun hg ↦ isPolynomiallyConvex_monomialMap_image_of_goodLocus hB hK hsub hconv hg,
    hchar, ?_, fun Ω f hΩ hKΩ hf ↦ ?_⟩
  · let M_sum : ℝ := ∑ k : Fin r, (‖f_alg k‖ + 1)
    have hM_nonneg : 0 ≤ M_sum := Finset.sum_nonneg fun k _ ↦ by positivity
    let η : ℝ := 1 / (2 * (M_sum + 1)); have hη_pos : 0 < η := by positivity
    have hq_ex (k : Fin r) : ∃ qk ∈ B, dist (h k).1 (restrictPoly K qk) < η := by
      obtain ⟨v, hvB, hvk⟩ := Metric.mem_closure_iff.mp (h k).2 η hη_pos
      obtain ⟨qk, hqk, rfl⟩ := Subalgebra.mem_map.mp hvB; exact ⟨qk, hqk, hvk⟩
    choose q hqB hq_dist using hq_ex; refine ⟨r, β, q, hβ_good, hqB, fun z hzK ↦ ?_⟩
    have h1_eq : (1 : ℂ) = ∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * (h k).1 ⟨z, hzK⟩ := by
      have h1 := congr_arg (fun u : uniformClosureAlg B hK ↦ u.1 ⟨z, hzK⟩) hh
      rw [subalgebra_finset_sum_apply] at h1; simpa [f_alg] using h1.symm
    have hdiff : (1 : ℂ) - ∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * eval z (q k) =
        ∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * ((h k).1 ⟨z, hzK⟩ - eval z (q k)) := by
      rw [congr_arg (· - _) h1_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff]
    calc ‖∑ k : Fin r, eval z (monomial (β k) (1 : ℂ)) * ((h k).1 ⟨z, hzK⟩ - eval z (q k))‖
        ≤ ∑ k : Fin r, ‖eval z (monomial (β k) (1 : ℂ)) * ((h k).1 ⟨z, hzK⟩ - eval z (q k))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin r, (‖f_alg k‖ + 1) * η := by
          refine Finset.sum_le_sum fun k _ ↦ ?_; rw [norm_mul]
          have h1 : ‖eval z (monomial (β k) (1 : ℂ))‖ ≤ ‖f_alg k‖ + 1 := by
            have hle : ‖eval z (monomial (β k) (1 : ℂ))‖ ≤ ‖f_alg k‖ :=
              ContinuousMap.norm_coe_le_norm (f_alg k).1 ⟨z, hzK⟩
            linarith
          have h2 : ‖(h k).1 ⟨z, hzK⟩ - eval z (q k)‖ ≤ η := by
            have hle := ContinuousMap.norm_coe_le_norm ((h k).1 - restrictPoly K (q k)) ⟨z, hzK⟩
            rw [← dist_eq_norm] at hle; exact hle.trans (hq_dist k).le
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = M_sum / (2 * (M_sum + 1)) := by dsimp only [η]; rw [← Finset.sum_mul]; ring
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  · have happrox : ∀ ε : ℝ, 0 < ε → ∃ b ∈ B, ∀ z ∈ K, ‖eval z b - f z‖ < ε := by
      intro ε hε; obtain ⟨P, hP⟩ := oka_weil_polynomial hK hK_poly hΩ hKΩ hf (half_pos hε)
      obtain ⟨v, hvB, hvP⟩ := Metric.mem_closure_iff.mp (hpoly_mem P) (ε / 2) (half_pos hε)
      obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hvB; refine ⟨b, hb, fun z hzK ↦ ?_⟩
      have h1 : ‖eval z b - eval z P‖ < ε / 2 := by
        have hle := ContinuousMap.norm_coe_le_norm (restrictPoly K b - restrictPoly K P) ⟨z, hzK⟩
        rw [← dist_eq_norm, dist_comm] at hle; exact hle.trans_lt hvP
      rw [← dist_eq_norm] at h1 ⊢
      exact (dist_triangle (eval z b) (eval z P) (f z)).trans_lt
        (by linarith [show dist (eval z P) (f z) < ε / 2 by simpa [dist_eq_norm] using hP z hzK])
    have hf_cont : Continuous fun z : K ↦ f z.1 :=
      hf.continuousOn.comp_continuous continuous_subtype_val fun z ↦ hKΩ z.2
    refine ⟨happrox, hf_cont, mem_closure_of_forall_approx _ _ fun ε hε ↦ ?_⟩
    obtain ⟨b, hb, hb_app⟩ := happrox ε hε
    exact ⟨restrictPoly K b, Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩, fun z ↦ hb_app z.1 z.2⟩

/-- **Theorem 3.3 (`\label{thm:chart}`, part `(b)` — Rational Chart Theorem)**:
Let `ℬ` be a finitely generated monomial algebra and `K ⊂ U_ℬ` a compact set with
`\mathcal{R}_{\mathcal{B}}(K) = K`. Then:
1. `π(K)` is rationally convex for every generating monomial tuple `g`;
2. every character `ψ` of `A^{\mathrm{rat}}_{\mathcal{B}}(K)` is evaluation at some `z ∈ K`;
3. every function holomorphic on an open neighbourhood of `K` can be uniformly approximated on `K`
   by quotients `b / c` (`b, c ∈ ℬ`, `c ≠ 0` on `K`) and lies in
   `A^{\mathrm{rat}}_{\mathcal{B}}(K)`. -/
theorem chart_theorem_rat {B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB : IsFGMonomialAlgebra B) {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hsub : K ⊆ goodLocus B) (hrat : algRationalHull B K = K) :
    (∀ {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)},
      B = Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)) →
        IsRationallyConvex (monomialMap g '' K)) ∧
    (∀ ψ : WeakDual.characterSpace ℂ (uniformClosureRatAlg B hK),
      ∃ z, ∃ hz : z ∈ K, ∀ f : uniformClosureRatAlg B hK, ψ f = f.1 ⟨z, hz⟩) ∧
    (∀ (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
      IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
        (∀ ε : ℝ, 0 < ε → ∃ b ∈ B, ∃ c ∈ B, (∀ w ∈ K, eval w c ≠ 0) ∧
          ∀ z ∈ K, ‖eval z b / eval z c - f z‖ < ε) ∧
        ∃ hf_cont : Continuous fun z : K ↦ f z.1,
          (⟨fun z : K ↦ f z.1, hf_cont⟩ : C(K, ℂ)) ∈ uniformClosureRatAlg B hK) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompleteSpace (uniformClosureRatAlg B hK) :=
    (isClosed_closure : IsClosed (uniformClosureRatAlg B hK : Set C(K, ℂ))).completeSpace_coe
  have hchar := characterSpace_uniformClosureRatAlg_eq_eval hB hK hsub hrat
  let hB_sub : ∀ b ∈ B, restrictPoly K b ∈ uniformClosureRatAlg B hK :=
    fun b hb ↦ subset_closure ⟨b, hb, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  obtain ⟨_, _, _, _, _, _, hpoly_mem⟩ := exists_good_sum_and_poly_mem hK hB_sub hsub hchar
  have hK_rat : IsRationallyConvex K := (subset_algRationalHull ⊤ K).antisymm'
    ((rationalHull_subset_algRationalHull B K).trans hrat.le)
  refine ⟨fun hg ↦ isRationallyConvex_monomialMap_image_of_goodLocus hB hK hsub hrat hg,
    hchar, fun Ω f hΩ hKΩ hf ↦ ?_⟩
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ b ∈ B, ∃ c ∈ B, (∀ w ∈ K, eval w c ≠ 0) ∧
      ∀ z ∈ K, ‖eval z b / eval z c - f z‖ < ε := by
    intro ε hε; obtain ⟨P, Q, hQ_ne, hPQ⟩ := oka_weil_rational hK hK_rat hΩ hKΩ hf (half_pos hε)
    let q_elt : uniformClosureRatAlg B hK := ⟨restrictPoly K Q, hpoly_mem Q⟩
    obtain ⟨u_inv, hu_inv⟩ : IsUnit q_elt := isUnit_of_forall_characterSpace_ne_zero fun ψ ↦ by
      obtain ⟨z, hzK, hψz⟩ := hchar ψ; rw [hψz q_elt]; exact hQ_ne z hzK
    let q_inv : uniformClosureRatAlg B hK := (u_inv⁻¹ : (uniformClosureRatAlg B hK)ˣ)
    have hcont_quot : Continuous fun z : K ↦ eval z.1 P / eval z.1 Q :=
      ((continuous_eval P).comp continuous_subtype_val).div
        ((continuous_eval Q).comp continuous_subtype_val) fun z ↦ hQ_ne z.1 z.2
    have hquot_mem : (⟨fun z : K ↦ eval z.1 P / eval z.1 Q, hcont_quot⟩ : C(K, ℂ)) ∈
        uniformClosureRatAlg B hK := by
      have heq : (⟨fun z : K ↦ eval z.1 P / eval z.1 Q, hcont_quot⟩ : C(K, ℂ)) =
          (⟨restrictPoly K P, hpoly_mem P⟩ * q_inv).1 := by
        ext ⟨z, hzK⟩
        have h1 := congr_arg (fun a : uniformClosureRatAlg B hK ↦ a.1 ⟨z, hzK⟩)
          (show q_elt * q_inv = 1 by rw [← hu_inv]; exact Units.mul_inv u_inv)
        simp only [q_elt, Subalgebra.coe_mul, Subalgebra.coe_one, ContinuousMap.mul_apply,
          ContinuousMap.one_apply, restrictPoly_apply] at h1
        simp [div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1]
      rw [heq]; exact (⟨restrictPoly K P, hpoly_mem P⟩ * q_inv).2
    obtain ⟨v, hvR, hv_dist⟩ := Metric.mem_closure_iff.mp hquot_mem (ε / 2) (half_pos hε)
    obtain ⟨b, hb, c, hc, hc_ne, hv_eq⟩ := hvR; refine ⟨b, hb, c, hc, hc_ne, fun z hzK ↦ ?_⟩
    have h1 : ‖eval z b / eval z c - eval z P / eval z Q‖ < ε / 2 := by
      have hle := ContinuousMap.norm_coe_le_norm
        (v - ⟨fun w : K ↦ eval w.1 P / eval w.1 Q, hcont_quot⟩) ⟨z, hzK⟩
      rw [← dist_eq_norm, dist_comm] at hle; simpa [hv_eq ⟨z, hzK⟩] using hle.trans_lt hv_dist
    rw [← dist_eq_norm] at h1 ⊢
    exact (dist_triangle (eval z b / eval z c) (eval z P / eval z Q) (f z)).trans_lt (by
      linarith [show dist (eval z P / eval z Q) (f z) < ε / 2 by
        simpa [dist_eq_norm] using hPQ z hzK])
  have hf_cont : Continuous fun z : K ↦ f z.1 :=
    hf.continuousOn.comp_continuous continuous_subtype_val fun z ↦ hKΩ z.2
  refine ⟨happrox, hf_cont, mem_closure_of_forall_approx _ _ fun ε hε ↦ ?_⟩
  obtain ⟨b, hb, c, hc, hc_ne, hbc_app⟩ := happrox ε hε
  have hcont_bc : Continuous fun z : K ↦ eval z.1 b / eval z.1 c :=
    ((continuous_eval b).comp continuous_subtype_val).div
      ((continuous_eval c).comp continuous_subtype_val) fun z ↦ hc_ne z.1 z.2
  exact ⟨⟨fun z : K ↦ eval z.1 b / eval z.1 c, hcont_bc⟩,
    ⟨b, hb, c, hc, hc_ne, fun _ ↦ rfl⟩, fun z ↦ hbc_app z.1 z.2⟩

end ChartTheorem

/-! ### Gordan's Lemma, Theorem 3.4, and Theorem A -/

section RationalPolyhedral

variable {n : ℕ}

/-- A convex cone `Γ ⊆ ℝⁿ` is *rational polyhedral* if it is the set of nonnegative linear
combinations of finitely many vectors with rational coordinates. -/
def IsRationalPolyhedralCone (Γ : ConvexCone ℝ (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (v : Fin m → (Fin n → ℚ)),
    (Γ : Set (Fin n → ℝ)) =
      ConvexCone.hull ℝ (insert (0 : Fin n → ℝ) (Set.range fun l i ↦ (v l i : ℝ)))

private lemma mem_hull_insert_zero_range_iff {m : ℕ} (w : Fin m → (Fin n → ℝ))
    {x : Fin n → ℝ} :
    x ∈ ConvexCone.hull ℝ (insert (0 : Fin n → ℝ) (Set.range w)) ↔
      ∃ t : Fin m → ℝ, (∀ l, 0 ≤ t l) ∧ x = ∑ l : Fin m, t l • w l := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let C : ConvexCone ℝ (Fin n → ℝ) :=
      { carrier := {y | ∃ t : Fin m → ℝ, (∀ l, 0 ≤ t l) ∧ y = ∑ l : Fin m, t l • w l}
        smul_mem' := by
          rintro c hc _ ⟨t, ht, rfl⟩
          refine ⟨fun l ↦ c * t l, fun l ↦ mul_nonneg hc.le (ht l), ?_⟩
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ smul_smul c (t l) (w l)
        add_mem' := by
          rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
          refine ⟨fun l ↦ t₁ l + t₂ l, fun l ↦ add_nonneg (ht₁ l) (ht₂ l), ?_⟩
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ (add_smul (t₁ l) (t₂ l) (w l)).symm }
    refine ConvexCone.hull_min (C := C) ?_ hx; rintro y (rfl | ⟨l, rfl⟩)
    · exact ⟨0, fun _ ↦ le_rfl, by simp⟩
    · refine ⟨Pi.single l 1, fun j ↦ by by_cases hjl : j = l <;> simp [hjl], ?_⟩
      simp [Pi.single_apply]
  · rintro ⟨t, ht, rfl⟩
    let H := ConvexCone.hull ℝ (insert (0 : Fin n → ℝ) (Set.range w))
    have h0H : (0 : Fin n → ℝ) ∈ H := ConvexCone.subset_hull (Or.inl rfl)
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using h0H
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; refine H.add_mem ?_ ih
      rcases (ht a).eq_or_lt with hta0 | htapos
      · rw [← hta0, zero_smul]; exact h0H
      · exact H.smul_mem htapos (ConvexCone.subset_hull (Or.inr ⟨a, rfl⟩))

/-- **Gordan's Lemma (`\cite[Proposition 1.2.17]{CLS}`)**: If `Γ ⊆ ℝ₊ⁿ` is a rational polyhedral
exponent cone, then `𝒫^Γ` is a finitely generated monomial algebra. -/
theorem fg_polyCone_of_isRationalPolyhedralCone {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) (hrat : IsRationalPolyhedralCone Γ) :
    IsFGMonomialAlgebra (polyCone Γ hΓ.zero_mem) := by
  classical
  obtain ⟨m, v, hv⟩ := hrat
  have hv_nonneg (l : Fin m) (i : Fin n) : 0 ≤ v l i := by
    have hmem : (fun j ↦ (v l j : ℝ)) ∈ (Γ : Set (Fin n → ℝ)) := by
      rw [hv]; exact ConvexCone.subset_hull (Or.inr ⟨l, rfl⟩)
    exact Rat.cast_nonneg.mp (hΓ.subset_positiveOrthant hmem i)
  let D : Fin m → ℕ := fun l ↦ ∏ i : Fin n, (v l i).den
  have hD_pos (l : Fin m) : 0 < D l := Finset.prod_pos fun i _ ↦ (v l i).den_pos
  let u : Fin m → (Fin n →₀ ℕ) := fun l ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (v l i).num.toNat * (D l / (v l i).den)
  have hu_eq (l : Fin m) : toRealVec (u l) = (D l : ℝ) • (fun i ↦ (v l i : ℝ)) := by
    ext i; simp only [toRealVec_apply, u, Finsupp.equivFunOnFinite_symm_apply_apply,
      Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    have hdiv : ((v l i).den : ℝ) * ((D l / (v l i).den : ℕ) : ℝ) = (D l : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel'
        (Finset.dvd_prod_of_mem (fun j ↦ (v l j).den) (Finset.mem_univ i))
    have hnum : (((v l i).num.toNat : ℕ) : ℝ) = ((v l i).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hv_nonneg l i))
    have hden_ne : ((v l i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (v l i).den_pos.ne'
    rw [hnum, Rat.cast_def, ← hdiv]; field_simp [hden_ne]
  have hΓ_u : ∀ x : Fin n → ℝ,
      x ∈ Γ ↔ ∃ t : Fin m → ℝ, (∀ l, 0 ≤ t l) ∧ x = ∑ l : Fin m, t l • toRealVec (u l) := by
    intro x; rw [← SetLike.mem_coe, hv, SetLike.mem_coe, mem_hull_insert_zero_range_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun l ↦ t l / (D l : ℝ), fun l ↦ div_nonneg (ht l) (Nat.cast_nonneg _),
        Finset.sum_congr rfl fun l _ ↦ ?_⟩
      rw [hu_eq, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hD_pos l).ne')]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨fun l ↦ t l * (D l : ℝ), fun l ↦ mul_nonneg (ht l) (Nat.cast_nonneg _),
        Finset.sum_congr rfl fun l _ ↦ by rw [hu_eq, smul_smul]⟩
  have hu_mem (l : Fin m) : u l ∈ coneMonoid Γ hΓ.zero_mem := by
    rw [mem_coneMonoid_iff, hu_eq]; refine Γ.smul_mem (Nat.cast_pos.mpr (hD_pos l)) ?_
    change (fun i ↦ (v l i : ℝ)) ∈ (Γ : Set (Fin n → ℝ))
    rw [hv]; exact ConvexCone.subset_hull (Or.inr ⟨l, rfl⟩)
  let B_max : ℕ := ∑ l : Fin m, ∑ i : Fin n, u l i
  let box : Finset (Fin n →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (B_max + 1)).image
      Finsupp.equivFunOnFinite.symm
  let remFinset : Finset (Fin n →₀ ℕ) :=
    @Finset.filter _ (fun γ ↦ γ ∈ coneMonoid Γ hΓ.zero_mem) (Classical.decPred _) box
  let g : Fin (m + remFinset.card) → (Fin n →₀ ℕ) :=
    Fin.addCases u fun k ↦ (remFinset.equivFin.symm k).1
  let B_gen := Algebra.adjoin ℂ
    (Set.range fun idx : Fin (m + remFinset.card) ↦ monomial (g idx) (1 : ℂ))
  refine ⟨m + remFinset.card, g, le_antisymm ?_ ?_⟩
  · intro p hp; rw [mem_polyCone_iff] at hp; rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun α hα ↦ ?_
    obtain ⟨t, ht, hα_sum⟩ := (hΓ_u (toRealVec α)).mp (hp α hα)
    let k : Fin m → ℕ := fun l ↦ Nat.floor (t l); let α₀ : Fin n →₀ ℕ := ∑ l : Fin m, k l • u l
    have hα₀_eq (i : Fin n) : (α₀ i : ℝ) = ∑ l : Fin m, (k l : ℝ) * (u l i : ℝ) := by
      simp [α₀, Finset.sum_apply]
    have hα_eq (i : Fin n) : (α i : ℝ) = ∑ l : Fin m, t l * (u l i : ℝ) := by
      simpa using congr_fun hα_sum i
    have hα₀_le (i : Fin n) : α₀ i ≤ α i := (@Nat.cast_le ℝ _ _ _).mp <| by
      rw [hα₀_eq i, hα_eq i]; exact Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_right (Nat.floor_le (ht l)) (Nat.cast_nonneg _)
    let γ : Fin n →₀ ℕ := α - α₀
    have hαγ : α = α₀ + γ := Finsupp.ext fun i ↦ by
      change α i = α₀ i + (α i - α₀ i); have := hα₀_le i; omega
    have hγ_sum : toRealVec γ = ∑ l : Fin m, (t l - (k l : ℝ)) • toRealVec (u l) := by
      ext i; have hsub : (γ i : ℝ) = (α i : ℝ) - (α₀ i : ℝ) := Nat.cast_sub (hα₀_le i)
      simp only [toRealVec_apply, hsub, hα₀_eq i, hα_eq i, ← Finset.sum_sub_distrib, sub_mul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hγ_cone : γ ∈ coneMonoid Γ hΓ.zero_mem := by
      rw [mem_coneMonoid_iff, hΓ_u]
      exact ⟨fun l ↦ t l - (k l : ℝ), fun l ↦ sub_nonneg.mpr (Nat.floor_le (ht l)), hγ_sum⟩
    have hγ_box : γ ∈ box := by
      rw [Finset.mem_image]
      refine ⟨fun i ↦ γ i, Fintype.mem_piFinset.mpr fun i ↦ ?_, by ext i; simp⟩
      rw [Finset.mem_range, Nat.lt_succ_iff]; refine (@Nat.cast_le ℝ _ _ _).mp ?_
      rw [show (γ i : ℝ) = ∑ l : Fin m, (t l - (k l : ℝ)) * (u l i : ℝ) by
        simpa using congr_fun hγ_sum i]
      calc ∑ l : Fin m, (t l - (k l : ℝ)) * (u l i : ℝ)
          ≤ ∑ l : Fin m, 1 * (u l i : ℝ) := Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_right (by have := Nat.lt_floor_add_one (t l); linarith)
                (Nat.cast_nonneg _)
        _ ≤ (B_max : ℝ) := by
            simp only [one_mul, B_max, Nat.cast_sum]; exact Finset.sum_le_sum fun l _ ↦
              Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
    have hmon_γ : monomial γ (1 : ℂ) ∈ B_gen := by
      have hid : g (Fin.natAdd m (remFinset.equivFin ⟨γ, Finset.mem_filter.mpr
        ⟨hγ_box, hγ_cone⟩⟩)) = γ := by simp [g]
      rw [← hid]; exact Algebra.subset_adjoin ⟨_, rfl⟩
    have hmon_α₀ : monomial α₀ (1 : ℂ) ∈ B_gen := by
      dsimp only [α₀]; induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, monomial_zero']; exact Subalgebra.one_mem _
      | insert a s ha ih =>
        rw [Finset.sum_insert ha,
          show monomial (k a • u a + ∑ x ∈ s, k x • u x) (1 : ℂ) =
            (monomial (u a) (1 : ℂ)) ^ (k a) * monomial (∑ x ∈ s, k x • u x) (1 : ℂ) by
            rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one]]
        refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ (k a)) ih
        have hid : g (Fin.castAdd remFinset.card a) = u a := by simp [g]
        rw [← hid]; exact Algebra.subset_adjoin ⟨_, rfl⟩
    rw [show monomial α (p.coeff α) = C (p.coeff α) * (monomial α₀ 1 * monomial γ 1) by
      rw [monomial_mul_monomial, mul_one, ← hαγ, C_mul_monomial, mul_one]]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.mul_mem _ hmon_α₀ hmon_γ)
  · refine Algebra.adjoin_le ?_; rintro _ ⟨idx, rfl⟩; refine monomial_mem_polyCone ?_ 1
    induction idx using Fin.addCases with
    | left l => simp only [g, Fin.addCases_left]; exact hu_mem l
    | right k => simp only [g, Fin.addCases_right]
                 exact (Finset.mem_filter.mp (remFinset.equivFin.symm k).2).2

/-- **Theorem 3.4 (`\label{thm:A}`, part `(a)`) and Theorem A**:
Let `Γ ⊆ ℝ₊ⁿ` be a rational polyhedral exponent cone and `K ⊂ ℂⁿ` a compact set.
1. For any generating monomial tuple `g` of `𝒫^Γ`, `K` is `Γ`-convex iff `K ⊆ U_Γ` and `π(K)` is
   polynomially convex;
2. if `K` is `Γ`-convex, then the Oka--Weil property holds on `K`. -/
theorem rational_polyhedral_oka_weil_poly {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) (hrat : IsRationalPolyhedralCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    (∀ {N : ℕ} {g : Fin N → (Fin n →₀ ℕ)},
      polyCone Γ hΓ.zero_mem =
        Algebra.adjoin ℂ (Set.range fun i : Fin N ↦ monomial (g i) (1 : ℂ)) →
        (IsAlgConvex (polyCone Γ hΓ.zero_mem) K ↔
          K ⊆ goodLocusCone Γ hΓ.zero_mem ∧ TauCeti.IsPolynomiallyConvex (monomialMap g '' K))) ∧
    (IsAlgConvex (polyCone Γ hΓ.zero_mem) K → HasOkaWeilProperty Γ hΓ.zero_mem K) := by
  have hfg := fg_polyCone_of_isRationalPolyhedralCone hΓ hrat
  refine ⟨fun hg ↦ ⟨fun hconv ↦ ?_, fun ⟨hsub, hpoly⟩ ↦ ?_⟩, fun hconv ↦ ?_⟩
  · have hsub := subset_goodLocus_of_isAlgConvex hΓ hK hconv
    exact ⟨hsub, (chart_theorem_poly hfg hK hsub hconv).1 hg⟩
  · refine (subset_algHull _ K).antisymm' fun z hz ↦ ?_
    rw [algHull_eq_preimage_polynomialHull hg,
      TauCeti.isPolynomiallyConvex_iff_polynomialHull_eq.mp hpoly] at hz
    obtain ⟨z', hz'K, hzz'⟩ := hz
    have hfibre : z ∈ monomialFibre Γ hΓ.zero_mem z' := fun α hα ↦ by
      obtain ⟨Q, hQ⟩ := (mem_adjoin_range_monomial_iff _).mp (hg ▸ monomial_mem_polyCone hα 1)
      simp only [← hQ, eval_aeval_monomial_eq_eval_monomialMap, hzz']
    rw [monomialFibre_eq_singleton_of_mem_goodLocus (hsub hz'K), mem_singleton_iff] at hfibre
    exact hfibre ▸ hz'K
  · have hsub := subset_goodLocus_of_isAlgConvex hΓ hK hconv
    exact fun Ω f hΩ hKΩ hf ε hε ↦
      ((chart_theorem_poly hfg hK hsub hconv).2.2.2 Ω f hΩ hKΩ hf).1 ε hε

/-- **Theorem 3.4 (`\label{thm:A}`, part `(b)`)**:
Let `Γ ⊆ ℝ₊ⁿ` be a rational polyhedral exponent cone and `K ⊂ ℂⁿ` a compact set with
`\mathcal{R}_{𝒫^Γ}(K) = K`. Then every function holomorphic on an open neighbourhood of `K`
is a uniform limit on `K` of quotients `p / q` with `p, q ∈ 𝒫^Γ` and `q` nonvanishing on `K`. -/
theorem rational_polyhedral_oka_weil_rat {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) (hrat : IsRationalPolyhedralCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hconv : algRationalHull (polyCone Γ hΓ.zero_mem) K = K) :
    HasRationalOkaWeilProperty Γ hΓ.zero_mem K := by
  have hfg := fg_polyCone_of_isRationalPolyhedralCone hΓ hrat
  have hsub := subset_goodLocus_of_isRationallyConvex hΓ hK hconv
  exact fun Ω f hΩ hKΩ hf ε hε ↦
    ((chart_theorem_rat hfg hK hsub hconv).2.2 Ω f hΩ hKΩ hf).1 ε hε

end RationalPolyhedral

end Papers.arxiv_2610_21181
