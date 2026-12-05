module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oliver Jenkinson and Mark Pollicott, "An elementary proof of Brémont's theorem on the convergence
of equilibrium measures at temperature zero", arXiv:2610.19990v1 (source cold12.tex, submitted
2026-10-14, updated 2026-10-15), https://arxiv.org/abs/2610.19990v1. Original paper copyright (c)
2026 Oliver Jenkinson and Mark Pollicott, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_19990/README.md. -/

public import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Bounded Algebraic Limits and Exponential-Sum Elimination

Real-analytic functions $\mathcal{A}$ on $\mathbb{R}$, the exponential-sum subalgebras
$\mathcal{E} \subseteq \mathcal{A}$ (over $\mathbb{R}$) and
$\mathcal{E}_{\mathbb{Q}} \subseteq \mathcal{A}$ (over $\mathbb{Q}$), convergence and
algebraicity of bounded continuous functions satisfying exponential-sum polynomial relations, and
field-theoretic elimination of an auxiliary algebraic element over a subring of $\mathcal{A}$.

## Main declarations

- `Papers.arxiv_2610_19990.analyticFunSubalgebra`,
  `Papers.arxiv_2610_19990.analyticFunSubalgebra_def`,
  `Papers.arxiv_2610_19990.mem_analyticFunSubalgebra_iff`,
  `Papers.arxiv_2610_19990.instIsDomainAnalyticFunSubalgebra`
- `Papers.arxiv_2610_19990.expFun`, `Papers.arxiv_2610_19990.expFun_def`,
  `Papers.arxiv_2610_19990.expFun_apply`, `Papers.arxiv_2610_19990.expFun_zero`,
  `Papers.arxiv_2610_19990.expFun_add`
- `Papers.arxiv_2610_19990.expSumReal`, `Papers.arxiv_2610_19990.expSumReal_def`,
  `Papers.arxiv_2610_19990.expSumRat`, `Papers.arxiv_2610_19990.expSumRat_def`,
  `Papers.arxiv_2610_19990.expFun_mem_expSumReal`,
  `Papers.arxiv_2610_19990.expFun_mem_expSumRat`,
  `Papers.arxiv_2610_19990.expSumRat_subset_expSumReal`,
  `Papers.arxiv_2610_19990.mem_expSumReal_iff`, `Papers.arxiv_2610_19990.mem_expSumRat_iff`,
  `Papers.arxiv_2610_19990.finsetSum_mem_expSumReal`,
  `Papers.arxiv_2610_19990.finsetSum_mem_expSumRat`
- `Papers.arxiv_2610_19990.exists_expPoly_repr_expSumReal`,
  `Papers.arxiv_2610_19990.exists_expPoly_repr_expSumRat`,
  `Papers.arxiv_2610_19990.tendsto_of_bdd_expSum_relation`,
  `Papers.arxiv_2610_19990.isAlgebraic_of_bdd_expRat_relation`
- `Papers.arxiv_2610_19990.exists_relation_of_poly_eval_zero`

## Source correspondence

- `cold12.tex`:
  - Lines 293–297: $\mathcal{E}$ and $\mathcal{E}_{\mathbb{Q}}$ (`expSumReal`,
    `expSumRat`, `mem_expSumReal_iff`, `mem_expSumRat_iff`).
  - `\label{lem:bounded}` (lines 322–371): joint exponential-polynomial normal form
    (`exists_expPoly_repr_expSumReal`, `exists_expPoly_repr_expSumRat`), convergence
    (`tendsto_of_bdd_expSum_relation`), and algebraicity degree bound
    (`isAlgebraic_of_bdd_expRat_relation`).
  - Lines 386–461: integral domain $\mathcal{A}$ (`analyticFunSubalgebra`,
    `instIsDomainAnalyticFunSubalgebra`) and field-theoretic elimination in
    $\mathrm{Frac}(\mathcal{A})$ over $\mathrm{Frac}(R)$ (`exists_relation_of_poly_eval_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2610_19990

/-! ### The integral domain of real-analytic functions -/

section AnalyticFun

/-- The $\mathbb{R}$-subalgebra $\mathcal{A}$ of globally real-analytic functions
$\mathbb{R} \to \mathbb{R}$. -/
def analyticFunSubalgebra : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {a : ℝ → ℝ | AnalyticOnNhd ℝ a Set.univ}
  mul_mem' ha hb := ha.mul hb
  one_mem' := analyticOnNhd_const
  add_mem' ha hb := ha.add hb
  zero_mem' := analyticOnNhd_const
  algebraMap_mem' _ := analyticOnNhd_const

/-- Membership specification for `analyticFunSubalgebra`. -/
theorem analyticFunSubalgebra_def (a : ℝ → ℝ) :
    a ∈ analyticFunSubalgebra ↔ AnalyticOnNhd ℝ a Set.univ := Iff.rfl

@[simp]
theorem mem_analyticFunSubalgebra_iff {a : ℝ → ℝ} :
    a ∈ analyticFunSubalgebra ↔ AnalyticOnNhd ℝ a Set.univ := Iff.rfl

/-- Every element of `analyticFunSubalgebra` is analytic everywhere on $\mathbb{R}$. -/
theorem analyticOnNhd_analyticFun (a : analyticFunSubalgebra) :
    AnalyticOnNhd ℝ (a : ℝ → ℝ) Set.univ := a.2

/-- Every element of `analyticFunSubalgebra` is continuous on $\mathbb{R}$. -/
theorem continuous_analyticFun (a : analyticFunSubalgebra) : Continuous (a : ℝ → ℝ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (a.2 t (Set.mem_univ t)).continuousAt

@[simp]
theorem analyticFun_zero_apply (t : ℝ) : ((0 : analyticFunSubalgebra) : ℝ → ℝ) t = 0 := rfl

@[simp]
theorem analyticFun_one_apply (t : ℝ) : ((1 : analyticFunSubalgebra) : ℝ → ℝ) t = 1 := rfl

@[simp]
theorem analyticFun_add_apply (a b : analyticFunSubalgebra) (t : ℝ) :
    ((a + b : analyticFunSubalgebra) : ℝ → ℝ) t = (a : ℝ → ℝ) t + (b : ℝ → ℝ) t := rfl

@[simp]
theorem analyticFun_neg_apply (a : analyticFunSubalgebra) (t : ℝ) :
    ((-a : analyticFunSubalgebra) : ℝ → ℝ) t = -(a : ℝ → ℝ) t := rfl

@[simp]
theorem analyticFun_sub_apply (a b : analyticFunSubalgebra) (t : ℝ) :
    ((a - b : analyticFunSubalgebra) : ℝ → ℝ) t = (a : ℝ → ℝ) t - (b : ℝ → ℝ) t := rfl

@[simp]
theorem analyticFun_mul_apply (a b : analyticFunSubalgebra) (t : ℝ) :
    ((a * b : analyticFunSubalgebra) : ℝ → ℝ) t = (a : ℝ → ℝ) t * (b : ℝ → ℝ) t := rfl

@[simp]
theorem analyticFun_pow_apply (a : analyticFunSubalgebra) (n : ℕ) (t : ℝ) :
    ((a ^ n : analyticFunSubalgebra) : ℝ → ℝ) t = (a : ℝ → ℝ) t ^ n := by
  simp

@[simp]
theorem analyticFun_smul_apply (r : ℝ) (a : analyticFunSubalgebra) (t : ℝ) :
    ((r • a : analyticFunSubalgebra) : ℝ → ℝ) t = r * (a : ℝ → ℝ) t := rfl

@[simp]
theorem analyticFun_algebraMap_apply (r : ℝ) (t : ℝ) :
    ((algebraMap ℝ analyticFunSubalgebra r : analyticFunSubalgebra) : ℝ → ℝ) t = r := rfl

@[simp]
theorem analyticFun_ratAlgebraMap_apply (q : ℚ) (t : ℝ) :
    ((algebraMap ℚ analyticFunSubalgebra q : analyticFunSubalgebra) : ℝ → ℝ) t = (q : ℝ) := rfl

@[simp]
theorem analyticFun_sum_apply {ι : Type*} (s : Finset ι) (f : ι → analyticFunSubalgebra)
    (t : ℝ) :
    ((∑ i ∈ s, f i : analyticFunSubalgebra) : ℝ → ℝ) t = ∑ i ∈ s, (f i : ℝ → ℝ) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem analyticFunSubalgebra_noZeroDivisors : NoZeroDivisors analyticFunSubalgebra where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have ha_fun : (a : ℝ → ℝ) ≠ 0 := fun h ↦ ha (Subtype.ext h)
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, (a : ℝ → ℝ) t₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact ha_fun (funext h)
      have ha_ne : ∀ᶠ t in nhds t₀, (a : ℝ → ℝ) t ≠ 0 :=
        (a.2 t₀ (Set.mem_univ t₀)).continuousAt.eventually_ne ht₀
      have hb_nhds : (b : ℝ → ℝ) =ᶠ[nhds t₀] 0 := ha_ne.mono fun t ht ↦ by
        have hmul : (a : ℝ → ℝ) t * (b : ℝ → ℝ) t = 0 := by
          simpa using congrArg (fun f : analyticFunSubalgebra ↦ (f : ℝ → ℝ) t) hab
        exact (mul_eq_zero.mp hmul).resolve_left ht
      have hb_zero : Set.EqOn (b : ℝ → ℝ) 0 Set.univ :=
        b.2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ t₀) hb_nhds
      exact Subtype.ext (funext fun t ↦ hb_zero (Set.mem_univ t))

/-- The ring of real-analytic functions $\mathbb{R} \to \mathbb{R}$ is an integral domain. -/
instance instIsDomainAnalyticFunSubalgebra : IsDomain analyticFunSubalgebra :=
  have _ : Nontrivial analyticFunSubalgebra :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun f : analyticFunSubalgebra ↦ (f : ℝ → ℝ) 0) h)⟩⟩
  have _ : NoZeroDivisors analyticFunSubalgebra := analyticFunSubalgebra_noZeroDivisors
  NoZeroDivisors.to_isDomain analyticFunSubalgebra

end AnalyticFun

/-! ### Exponential-sum subalgebras -/

section ExpSum

/-- The exponential function $t \mapsto e^{\gamma t}$ viewed in `analyticFunSubalgebra`. -/
noncomputable def expFun (γ : ℝ) : analyticFunSubalgebra :=
  ⟨fun t ↦ Real.exp (γ * t), (analyticOnNhd_const.mul analyticOnNhd_id).rexp⟩

/-- Unfolding identity for `expFun`. -/
theorem expFun_def (γ : ℝ) : (expFun γ : ℝ → ℝ) = fun t ↦ Real.exp (γ * t) := rfl

@[simp]
theorem expFun_apply (γ t : ℝ) : (expFun γ : ℝ → ℝ) t = Real.exp (γ * t) := rfl

@[simp]
theorem expFun_zero : expFun 0 = 1 := by
  ext t; simp

/-- Addition of exponents corresponds to multiplication of `expFun`. -/
theorem expFun_add (γ₁ γ₂ : ℝ) : expFun (γ₁ + γ₂) = expFun γ₁ * expFun γ₂ := by
  ext t
  simp [add_mul, Real.exp_add]

/-- The $\mathbb{R}$-subalgebra $\mathcal{E}$ of real exponential sums in
`analyticFunSubalgebra`. -/
noncomputable def expSumReal : Subalgebra ℝ analyticFunSubalgebra :=
  Algebra.adjoin ℝ (Set.range expFun)

/-- Unfolding identity for `expSumReal`. -/
theorem expSumReal_def : expSumReal = Algebra.adjoin ℝ (Set.range expFun) := rfl

/-- The $\mathbb{Q}$-subalgebra $\mathcal{E}_{\mathbb{Q}}$ of rational-coefficient exponential
sums in `analyticFunSubalgebra`. -/
noncomputable def expSumRat : Subalgebra ℚ analyticFunSubalgebra :=
  Algebra.adjoin ℚ (Set.range expFun)

/-- Unfolding identity for `expSumRat`. -/
theorem expSumRat_def : expSumRat = Algebra.adjoin ℚ (Set.range expFun) := rfl

/-- Every exponential generator $t \mapsto e^{\gamma t}$ belongs to `expSumReal`. -/
theorem expFun_mem_expSumReal (γ : ℝ) : expFun γ ∈ expSumReal :=
  Algebra.subset_adjoin ⟨γ, rfl⟩

/-- Every exponential generator $t \mapsto e^{\gamma t}$ belongs to `expSumRat`. -/
theorem expFun_mem_expSumRat (γ : ℝ) : expFun γ ∈ expSumRat :=
  Algebra.subset_adjoin ⟨γ, rfl⟩

/-- Every rational-coefficient exponential sum is a real exponential sum. -/
theorem expSumRat_subset_expSumReal :
    (expSumRat : Set analyticFunSubalgebra) ⊆ expSumReal := by
  intro q hq
  change q ∈ expSumRat at hq
  rw [expSumRat_def] at hq
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    exact expFun_mem_expSumReal γ
  | algebraMap r =>
    have hEq : algebraMap ℚ analyticFunSubalgebra r =
        algebraMap ℝ analyticFunSubalgebra (r : ℝ) := by
      ext t; simp
    rw [hEq]
    exact expSumReal.algebraMap_mem (r : ℝ)
  | add x y _ _ hx hy => exact expSumReal.add_mem hx hy
  | mul x y _ _ hx hy => exact expSumReal.mul_mem hx hy

private theorem exists_expSum_add {F : Type*} (φ : F → ℝ)
    {q₁ q₂ : analyticFunSubalgebra} {K₁ K₂ : ℕ}
    {b₁ : Fin K₁ → F} {γ₁ : Fin K₁ → ℝ} {b₂ : Fin K₂ → F} {γ₂ : Fin K₂ → ℝ}
    (hq₁ : ∀ t : ℝ, (q₁ : ℝ → ℝ) t = ∑ k : Fin K₁, φ (b₁ k) * Real.exp (γ₁ k * t))
    (hq₂ : ∀ t : ℝ, (q₂ : ℝ → ℝ) t = ∑ k : Fin K₂, φ (b₂ k) * Real.exp (γ₂ k * t)) :
    ∃ (K : ℕ) (b : Fin K → F) (γ : Fin K → ℝ),
      ∀ t : ℝ, ((q₁ + q₂ : analyticFunSubalgebra) : ℝ → ℝ) t =
        ∑ k : Fin K, φ (b k) * Real.exp (γ k * t) := by
  refine ⟨K₁ + K₂, Fin.addCases b₁ b₂, Fin.addCases γ₁ γ₂, fun t ↦ ?_⟩
  rw [analyticFun_add_apply, hq₁ t, hq₂ t, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp

private theorem exists_expSum_mul {F : Type*} [CommRing F] (φ : F →+* ℝ)
    {q₁ q₂ : analyticFunSubalgebra} {K₁ K₂ : ℕ}
    {b₁ : Fin K₁ → F} {γ₁ : Fin K₁ → ℝ} {b₂ : Fin K₂ → F} {γ₂ : Fin K₂ → ℝ}
    (hq₁ : ∀ t : ℝ, (q₁ : ℝ → ℝ) t = ∑ k : Fin K₁, φ (b₁ k) * Real.exp (γ₁ k * t))
    (hq₂ : ∀ t : ℝ, (q₂ : ℝ → ℝ) t = ∑ k : Fin K₂, φ (b₂ k) * Real.exp (γ₂ k * t)) :
    ∃ (K : ℕ) (b : Fin K → F) (γ : Fin K → ℝ),
      ∀ t : ℝ, ((q₁ * q₂ : analyticFunSubalgebra) : ℝ → ℝ) t =
        ∑ k : Fin K, φ (b k) * Real.exp (γ k * t) := by
  refine ⟨K₁ * K₂,
    fun k ↦ b₁ (finProdFinEquiv.symm k).1 * b₂ (finProdFinEquiv.symm k).2,
    fun k ↦ γ₁ (finProdFinEquiv.symm k).1 + γ₂ (finProdFinEquiv.symm k).2, fun t ↦ ?_⟩
  rw [analyticFun_mul_apply, hq₁ t, hq₂ t, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_).symm
  simp only [map_mul, add_mul, Real.exp_add]
  ring

/-- Explicit finite-sum characterization of `expSumReal`. -/
theorem mem_expSumReal_iff {q : analyticFunSubalgebra} :
    q ∈ expSumReal ↔
      ∃ (K : ℕ) (b γ : Fin K → ℝ),
        ∀ t : ℝ, (q : ℝ → ℝ) t = ∑ k : Fin K, b k * Real.exp (γ k * t) := by
  constructor
  · intro hq
    rw [expSumReal_def] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      exact ⟨1, fun _ ↦ 1, fun _ ↦ γ, fun t ↦ by simp⟩
    | algebraMap r =>
      exact ⟨1, fun _ ↦ r, fun _ ↦ 0, fun t ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨K₁, b₁, γ₁, hx'⟩ := hx
      obtain ⟨K₂, b₂, γ₂, hy'⟩ := hy
      exact exists_expSum_add id hx' hy'
    | mul x y _ _ hx hy =>
      obtain ⟨K₁, b₁, γ₁, hx'⟩ := hx
      obtain ⟨K₂, b₂, γ₂, hy'⟩ := hy
      exact exists_expSum_mul (RingHom.id ℝ) hx' hy'
  · rintro ⟨K, b, γ, hq⟩
    have hEq : q = ∑ k : Fin K, b k • expFun (γ k) := by
      ext t; simp [hq t]
    rw [hEq]
    exact sum_mem fun k _ ↦ expSumReal.smul_mem (expFun_mem_expSumReal (γ k)) (b k)

/-- Explicit finite-sum characterization of `expSumRat`. -/
theorem mem_expSumRat_iff {q : analyticFunSubalgebra} :
    q ∈ expSumRat ↔
      ∃ (K : ℕ) (b : Fin K → ℚ) (γ : Fin K → ℝ),
        ∀ t : ℝ, (q : ℝ → ℝ) t = ∑ k : Fin K, (b k : ℝ) * Real.exp (γ k * t) := by
  constructor
  · intro hq
    rw [expSumRat_def] at hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨γ, rfl⟩ := hx
      exact ⟨1, fun _ ↦ 1, fun _ ↦ γ, fun t ↦ by simp⟩
    | algebraMap r =>
      exact ⟨1, fun _ ↦ r, fun _ ↦ 0, fun t ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨K₁, b₁, γ₁, hx'⟩ := hx
      obtain ⟨K₂, b₂, γ₂, hy'⟩ := hy
      exact exists_expSum_add (Rat.cast : ℚ → ℝ) hx' hy'
    | mul x y _ _ hx hy =>
      obtain ⟨K₁, b₁, γ₁, hx'⟩ := hx
      obtain ⟨K₂, b₂, γ₂, hy'⟩ := hy
      exact exists_expSum_mul (Rat.castHom ℝ) hx' hy'
  · rintro ⟨K, b, γ, hq⟩
    have hEq : q = ∑ k : Fin K, b k • expFun (γ k) := by
      ext t
      simp only [analyticFun_sum_apply, Subalgebra.coe_smul, Pi.smul_apply]
      rw [hq t]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((b k : ℚ) • (expFun (γ k) : ℝ → ℝ)) t = (b k : ℝ) * Real.exp (γ k * t)
      simp [Rat.smul_def]
    rw [hEq]
    exact sum_mem fun k _ ↦ expSumRat.smul_mem (expFun_mem_expSumRat (γ k)) (b k)

/-- Finite sums of elements of `expSumReal` belong to `expSumReal`. -/
theorem finsetSum_mem_expSumReal {ι : Type*} (s : Finset ι)
    {f : ι → analyticFunSubalgebra} (hf : ∀ i ∈ s, f i ∈ expSumReal) :
    ∑ i ∈ s, f i ∈ expSumReal :=
  sum_mem hf

/-- Finite sums of elements of `expSumRat` belong to `expSumRat`. -/
theorem finsetSum_mem_expSumRat {ι : Type*} (s : Finset ι)
    {f : ι → analyticFunSubalgebra} (hf : ∀ i ∈ s, f i ∈ expSumRat) :
    ∑ i ∈ s, f i ∈ expSumRat :=
  sum_mem hf

end ExpSum

/-! ### Joint normal form, convergence, and algebraicity (`lem:bounded`) -/

section BoundedLemma

private theorem exists_expPoly_repr_aux {F : Type*} [CommRing F] (φ : F →+* ℝ)
    {D : ℕ} {q : Fin (D + 1) → analyticFunSubalgebra}
    (hq_rep : ∀ j, ∃ (m : ℕ) (c : Fin m → F) (γ : Fin m → ℝ),
      ∀ t : ℝ, (q j : ℝ → ℝ) t = ∑ k : Fin m, φ (c k) * Real.exp (γ k * t))
    (hq_ne : ∃ j, q j ≠ 0) :
    ∃ (K : ℕ) (hK : 1 ≤ K) (lam : Fin K → ℝ) (b : Fin (D + 1) → Fin K → F),
      StrictMono lam ∧
      (∀ j t, (q j : ℝ → ℝ) t = ∑ k : Fin K, φ (b j k) * Real.exp (lam k * t)) ∧
      ∃ j, b j ⟨K - 1, by omega⟩ ≠ 0 := by
  classical
  choose m c γ hrep using hq_rep
  let Γ_all : Finset ℝ := Finset.univ.biUnion fun j : Fin (D + 1) ↦ Finset.univ.image (γ j)
  let coeff : Fin (D + 1) → ℝ → F := fun j μ ↦ ∑ k : Fin (m j), if γ j k = μ then c j k else 0
  have hsum_all : ∀ j t,
      (q j : ℝ → ℝ) t = ∑ μ ∈ Γ_all, φ (coeff j μ) * Real.exp (μ * t) := by
    intro j t
    rw [hrep j t]
    have hcoeff : ∀ μ, φ (coeff j μ) * Real.exp (μ * t) =
        ∑ k : Fin (m j), if γ j k = μ then φ (c j k) * Real.exp (μ * t) else 0 := by
      intro μ
      simp only [coeff, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h <;> simp
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_mem : γ j k ∈ Γ_all :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    rw [Finset.sum_eq_single (γ j k)
      (fun μ _ hne ↦ ite_eq_right fun heq ↦ (hne heq.symm).elim)
      (fun hnot ↦ (hnot hk_mem).elim)]
    simp
  let Γ : Finset ℝ := Γ_all.filter (fun μ ↦ ∃ j : Fin (D + 1), coeff j μ ≠ 0)
  have hsum_Γ : ∀ j t,
      (q j : ℝ → ℝ) t = ∑ μ ∈ Γ, φ (coeff j μ) * Real.exp (μ * t) := by
    intro j t
    rw [hsum_all j t]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Γ_all) fun μ hμ_all hμ_not ↦ ?_
    simp only [Γ, Finset.mem_filter, not_and, not_exists] at hμ_not
    have hzero : coeff j μ = 0 := not_not.mp (hμ_not hμ_all j)
    simp [hzero]
  have hΓ_ne : Γ.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨j₀, hj₀⟩ := hq_ne
    apply hj₀
    ext t
    rw [hsum_Γ j₀ t, h_empty, Finset.sum_empty, analyticFun_zero_apply]
  let K := Γ.card
  have hK : 1 ≤ K := hΓ_ne.card_pos
  let e : Fin K ≃o Γ := Γ.orderIsoOfFin rfl
  let lam : Fin K → ℝ := fun k ↦ (e k : ℝ)
  let b : Fin (D + 1) → Fin K → F := fun j k ↦ coeff j (lam k)
  refine ⟨K, hK, lam, b, ?_, ?_, ?_⟩
  · intro i j hij
    exact Subtype.coe_lt_coe.mpr (e.strictMono hij)
  · intro j t
    rw [hsum_Γ j t]
    symm
    rw [← Finset.sum_coe_sort Γ]
    exact Fintype.sum_equiv e.toEquiv
      (fun k ↦ φ (b j k) * Real.exp (lam k * t))
      (fun μ ↦ φ (coeff j μ) * Real.exp ((μ : ℝ) * t))
      fun k ↦ rfl
  · have htop_mem : lam ⟨K - 1, by omega⟩ ∈ Γ := (e ⟨K - 1, by omega⟩).2
    simpa [b, Γ] using (Finset.mem_filter.mp htop_mem).2

/-- Joint exponential-polynomial normal form for a finite family in `expSumReal` not all
identically zero. -/
theorem exists_expPoly_repr_expSumReal {D : ℕ} {q : Fin (D + 1) → analyticFunSubalgebra}
    (hq_mem : ∀ j, q j ∈ expSumReal) (hq_ne : ∃ j, q j ≠ 0) :
    ∃ (K : ℕ) (hK : 1 ≤ K) (lam : Fin K → ℝ) (b : Fin (D + 1) → Fin K → ℝ),
      StrictMono lam ∧
      (∀ j t, (q j : ℝ → ℝ) t = ∑ k : Fin K, b j k * Real.exp (lam k * t)) ∧
      ∃ j, b j ⟨K - 1, by omega⟩ ≠ 0 :=
  exists_expPoly_repr_aux (RingHom.id ℝ) (fun j ↦ mem_expSumReal_iff.mp (hq_mem j)) hq_ne

/-- Joint exponential-polynomial normal form for a finite family in `expSumRat` not all
identically zero. -/
theorem exists_expPoly_repr_expSumRat {D : ℕ} {q : Fin (D + 1) → analyticFunSubalgebra}
    (hq_mem : ∀ j, q j ∈ expSumRat) (hq_ne : ∃ j, q j ≠ 0) :
    ∃ (K : ℕ) (hK : 1 ≤ K) (lam : Fin K → ℝ) (b : Fin (D + 1) → Fin K → ℚ),
      StrictMono lam ∧
      (∀ j t, (q j : ℝ → ℝ) t = ∑ k : Fin K, (b j k : ℝ) * Real.exp (lam k * t)) ∧
      ∃ j, b j ⟨K - 1, by omega⟩ ≠ 0 :=
  exists_expPoly_repr_aux (Rat.castHom ℝ) (fun j ↦ mem_expSumRat_iff.mp (hq_mem j)) hq_ne

private theorem tendsto_exp_neg_mul_sum_atTop {K : ℕ} {c lam : Fin K → ℝ}
    (hlam : StrictMono lam) {i₀ : Fin K} (hmax : ∀ i : Fin K, i₀ < i → c i = 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-lam i₀ * t) * ∑ k : Fin K, c k * Real.exp (lam k * t))
      Filter.atTop (nhds (c i₀)) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-lam i₀ * t) * ∑ k : Fin K, c k * Real.exp (lam k * t)) =
      fun t : ℝ ↦ ∑ k : Fin K, c k * Real.exp ((lam k - lam i₀) * t) := by
    ext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc Real.exp (-lam i₀ * t) * (c k * Real.exp (lam k * t))
        = c k * (Real.exp (-lam i₀ * t) * Real.exp (lam k * t)) := by ring
      _ = c k * Real.exp (-lam i₀ * t + lam k * t) := by rw [← Real.exp_add]
      _ = c k * Real.exp ((lam k - lam i₀) * t) := by congr 2; ring
  rw [hfun]
  have hsum : ∑ k : Fin K, (if k = i₀ then c i₀ else 0) = c i₀ := by simp
  rw [← hsum]
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  rcases lt_trichotomy k i₀ with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    have hneg : lam k - lam i₀ < 0 := sub_neg.mpr (hlam hlt)
    have hlin : Filter.Tendsto (fun t : ℝ ↦ (lam k - lam i₀) * t) Filter.atTop Filter.atBot := by
      rw [Filter.tendsto_atTop_atBot]
      intro b
      refine ⟨b / (lam k - lam i₀), fun t ht ↦ ?_⟩
      have hmul := mul_le_mul_of_nonpos_left ht hneg.le
      rwa [mul_div_cancel₀ _ hneg.ne] at hmul
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp ((lam k - lam i₀) * t))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa [mul_zero] using hexp.const_mul (c k)
  · simp
  · rw [ite_eq_right hgt.ne', hmax k hgt]
    simp

private theorem isRoot_of_seq_tendsto_of_expPoly_rel {D K : ℕ} (hK : 1 ≤ K)
    {lam : Fin K → ℝ} (hlam : StrictMono lam) {b : Fin (D + 1) → Fin K → ℝ}
    {q : Fin (D + 1) → analyticFunSubalgebra}
    (hb_eq : ∀ j t, (q j : ℝ → ℝ) t = ∑ k : Fin K, b j k * Real.exp (lam k * t))
    {y : ℝ → ℝ}
    (hrel : ∀ t : ℝ, ∑ j : Fin (D + 1), (q j : ℝ → ℝ) t * y t ^ (j : ℕ) = 0)
    {tSeq : ℕ → ℝ} (ht_top : Filter.Tendsto tSeq Filter.atTop Filter.atTop)
    {yStar : ℝ} (hy_tend : Filter.Tendsto (y ∘ tSeq) Filter.atTop (nhds yStar)) :
    (∑ j : Fin (D + 1), Polynomial.C (b j ⟨K - 1, by omega⟩) *
      Polynomial.X ^ (j : ℕ)).IsRoot yStar := by
  let i₀ : Fin K := ⟨K - 1, by omega⟩
  have hmax : ∀ j (i : Fin K), i₀ < i → b j i = 0 := fun j i hi ↦ by
    exfalso
    have : i.val < K := i.isLt
    have : i₀.val < i.val := hi
    dsimp [i₀] at this
    omega
  have hscaled : ∀ j : Fin (D + 1),
      Filter.Tendsto (fun n ↦ Real.exp (-lam i₀ * tSeq n) * (q j : ℝ → ℝ) (tSeq n))
        Filter.atTop (nhds (b j i₀)) := fun j ↦ by
    have hq_fun : (fun t ↦ Real.exp (-lam i₀ * t) * (q j : ℝ → ℝ) t) =
        fun t ↦ Real.exp (-lam i₀ * t) * ∑ k : Fin K, b j k * Real.exp (lam k * t) := by
      ext t; rw [hb_eq j t]
    have htend := tendsto_exp_neg_mul_sum_atTop hlam (hmax j)
    rw [← hq_fun] at htend
    exact htend.comp ht_top
  have hterm : ∀ j : Fin (D + 1),
      Filter.Tendsto (fun n ↦
        (Real.exp (-lam i₀ * tSeq n) * (q j : ℝ → ℝ) (tSeq n)) * y (tSeq n) ^ (j : ℕ))
        Filter.atTop (nhds (b j i₀ * yStar ^ (j : ℕ))) := fun j ↦
    (hscaled j).mul (hy_tend.pow (j : ℕ))
  have hsum_tend : Filter.Tendsto (fun n ↦
      ∑ j : Fin (D + 1),
        (Real.exp (-lam i₀ * tSeq n) * (q j : ℝ → ℝ) (tSeq n)) * y (tSeq n) ^ (j : ℕ))
      Filter.atTop (nhds (∑ j : Fin (D + 1), b j i₀ * yStar ^ (j : ℕ))) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hzero_seq : (fun n ↦
      ∑ j : Fin (D + 1),
        (Real.exp (-lam i₀ * tSeq n) * (q j : ℝ → ℝ) (tSeq n)) * y (tSeq n) ^ (j : ℕ)) =
      fun _ ↦ 0 := by
    ext n
    have hmul : ∑ j : Fin (D + 1),
        (Real.exp (-lam i₀ * tSeq n) * (q j : ℝ → ℝ) (tSeq n)) * y (tSeq n) ^ (j : ℕ) =
        Real.exp (-lam i₀ * tSeq n) *
          ∑ j : Fin (D + 1), (q j : ℝ → ℝ) (tSeq n) * y (tSeq n) ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hrel (tSeq n), mul_zero]
  rw [hzero_seq] at hsum_tend
  have heval_zero : ∑ j : Fin (D + 1), b j i₀ * yStar ^ (j : ℕ) = 0 :=
    tendsto_nhds_unique hsum_tend tendsto_const_nhds
  rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
  simpa using heval_zero

private theorem coeff_sum_C_mul_X_pow {F : Type*} [CommRing F] {D : ℕ}
    (c : Fin (D + 1) → F) (j₀ : Fin (D + 1)) :
    (∑ j : Fin (D + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).coeff (j₀ : ℕ) =
      c j₀ := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j₀]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro j _ hj
    rw [Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_right fun heq ↦ (hj (Fin.ext heq.symm)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ j₀)).elim

/-- If a bounded continuous function $y : \mathbb{R} \to \mathbb{R}$ satisfies a nontrivial
polynomial relation with coefficients in $\mathcal{E}$, then $\lim_{t \to \infty} y(t)$ exists. -/
theorem tendsto_of_bdd_expSum_relation {y : ℝ → ℝ} (hy_cont : Continuous y)
    (hy_bdd : ∃ M : ℝ, ∀ t : ℝ, |y t| ≤ M) {D : ℕ}
    {q : Fin (D + 1) → analyticFunSubalgebra}
    (hq_mem : ∀ j, q j ∈ expSumReal) (hq_ne : ∃ j, q j ≠ 0)
    (hrel : ∀ t : ℝ, ∑ j : Fin (D + 1), (q j : ℝ → ℝ) t * y t ^ (j : ℕ) = 0) :
    ∃ L : ℝ, Filter.Tendsto y Filter.atTop (nhds L) := by
  obtain ⟨K, hK, lam, b, hlam, hb_eq, j₀, hj₀⟩ :=
    exists_expPoly_repr_expSumReal hq_mem hq_ne
  let i₀ : Fin K := ⟨K - 1, by omega⟩
  let Q : Polynomial ℝ := ∑ j : Fin (D + 1), Polynomial.C (b j i₀) * Polynomial.X ^ (j : ℕ)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (j₀ : ℕ)) hQ0
    rw [coeff_sum_C_mul_X_pow (fun j ↦ b j i₀) j₀, Polynomial.coeff_zero] at hcoeff
    exact hj₀ hcoeff
  obtain ⟨M, hM⟩ := hy_bdd
  have hb_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop y :=
    ⟨M, Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ (abs_le.mp (hM t)).2⟩⟩
  have hb_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop y :=
    ⟨-M, Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ (abs_le.mp (hM t)).1⟩⟩
  have hle : Filter.liminf y Filter.atTop ≤ Filter.limsup y Filter.atTop :=
    Filter.liminf_le_limsup hb_le hb_ge
  rcases hle.eq_or_lt with heq | hlt
  · exact ⟨Filter.liminf y Filter.atTop,
      tendsto_of_liminf_eq_limsup rfl heq.symm hb_le hb_ge⟩
  · exfalso
    have hroot : ∀ c ∈ Set.Ioo (Filter.liminf y Filter.atTop) (Filter.limsup y Filter.atTop),
        Q.IsRoot c := by
      intro c ⟨hc_inf, hc_sup⟩
      have hfreq_lt : ∃ᶠ t in Filter.atTop, y t < c :=
        Filter.frequently_lt_of_liminf_lt hb_le.isCoboundedUnder_ge hc_inf
      have hfreq_gt : ∃ᶠ t in Filter.atTop, c < y t :=
        Filter.frequently_lt_of_lt_limsup hb_ge.isCoboundedUnder_le hc_sup
      have h_step : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ y t = c := by
        intro n
        obtain ⟨a, ha_ge, ha_lt⟩ := Filter.frequently_atTop.mp hfreq_lt (n : ℝ)
        obtain ⟨b', hb'_ge, hb'_gt⟩ := Filter.frequently_atTop.mp hfreq_gt a
        obtain ⟨t, ht_Icc, ht_eq⟩ :=
          intermediate_value_Icc hb'_ge hy_cont.continuousOn ⟨ha_lt.le, hb'_gt.le⟩
        exact ⟨t, ha_ge.trans ht_Icc.1, ht_eq⟩
      choose tSeq ht_ge ht_eq using h_step
      have ht_top : Filter.Tendsto tSeq Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono ht_ge tendsto_natCast_atTop_atTop
      have hy_tend : Filter.Tendsto (y ∘ tSeq) Filter.atTop (nhds c) := by
        have hconst : (y ∘ tSeq) = fun _ ↦ c := funext ht_eq
        rw [hconst]
        exact tendsto_const_nhds
      exact isRoot_of_seq_tendsto_of_expPoly_rel hK hlam hb_eq hrel ht_top hy_tend
    have hinf_roots : Set.Infinite {x : ℝ | Q.IsRoot x} :=
      (Set.Ioo_infinite hlt).mono hroot
    exact hQ_ne (Polynomial.eq_zero_of_infinite_isRoot Q hinf_roots)

/-- If a function $y : \mathbb{R} \to \mathbb{R}$ converges to $L$ as $t \to \infty$ and satisfies
a nontrivial polynomial relation of degree at most $D$ with coefficients in
$\mathcal{E}_{\mathbb{Q}}$, then $L$ is algebraic over $\mathbb{Q}$ of degree at most $D$. -/
theorem isAlgebraic_of_bdd_expRat_relation {y : ℝ → ℝ} {D : ℕ}
    {q : Fin (D + 1) → analyticFunSubalgebra}
    (hq_mem : ∀ j, q j ∈ expSumRat) (hq_ne : ∃ j, q j ≠ 0)
    (hrel : ∀ t : ℝ, ∑ j : Fin (D + 1), (q j : ℝ → ℝ) t * y t ^ (j : ℕ) = 0)
    {L : ℝ} (hL : Filter.Tendsto y Filter.atTop (nhds L)) :
    IsAlgebraic ℚ L ∧ (minpoly ℚ L).natDegree ≤ D := by
  obtain ⟨K, hK, lam, b, hlam, hb_eq, j₀, hj₀⟩ :=
    exists_expPoly_repr_expSumRat hq_mem hq_ne
  let i₀ : Fin K := ⟨K - 1, by omega⟩
  let Q : Polynomial ℚ := ∑ j : Fin (D + 1), Polynomial.C (b j i₀) * Polynomial.X ^ (j : ℕ)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hcoeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff (j₀ : ℕ)) hQ0
    rw [coeff_sum_C_mul_X_pow (fun j ↦ b j i₀) j₀, Polynomial.coeff_zero] at hcoeff
    exact hj₀ hcoeff
  have hQ_deg : Q.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (b j i₀) (j : ℕ)).trans (by omega)
  have hroot := isRoot_of_seq_tendsto_of_expPoly_rel hK hlam (b := fun j k ↦ (b j k : ℝ))
    hb_eq hrel tendsto_natCast_atTop_atTop (hL.comp tendsto_natCast_atTop_atTop)
  have hQ_aeval : Polynomial.aeval L Q = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum] at hroot
    simpa [Q, Polynomial.eval_finsetSum] using hroot
  refine ⟨⟨Q, hQ_ne, hQ_aeval⟩, ?_⟩
  exact (Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ L hQ_ne hQ_aeval)).trans hQ_deg

end BoundedLemma

/-! ### Field-theoretic algebraic elimination -/

section Elimination

private theorem exists_relation_of_poly_eval_zero_aux
    {R A F K : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [Field F] [Field K] [Algebra R F] [IsFractionRing R F] [Algebra A K] [IsFractionRing A K]
    [Algebra F K] (j : R →+* A)
    (hcomm : ∀ r : R, algebraMap F K (algebraMap R F r) = algebraMap A K (j r))
    (N : ℕ) (z y : A) (Φ Ψ₁ Ψ₂ : Polynomial R)
    (hΦ_deg : Φ.natDegree ≤ N) (hΦ_zero : Φ.coeff 0 = 1)
    (hz : Polynomial.eval z (Φ.map j) = 0)
    (hΨ₁ : Polynomial.eval z (Ψ₁.map j) ≠ 0)
    (hy_eq : y * Polynomial.eval z (Ψ₁.map j) = Polynomial.eval z (Ψ₂.map j)) :
    ∃ q : Fin (N + 1) → R, (∃ i, q i ≠ 0) ∧
      ∑ i : Fin (N + 1), j (q i) * y ^ (i : ℕ) = 0 := by
  have h_ring : (algebraMap F K).comp (algebraMap R F) = (algebraMap A K).comp j :=
    RingHom.ext hcomm
  let zK : K := algebraMap A K z
  let yK : K := algebraMap A K y
  let ΦF : Polynomial F := Φ.map (algebraMap R F)
  have hΦF_ne : ΦF ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial F ↦ p.coeff 0) h0
    rw [Polynomial.coeff_map, hΦ_zero, map_one, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have h_aeval_map : ∀ (P : Polynomial R),
      Polynomial.aeval zK (P.map (algebraMap R F)) =
        algebraMap A K (Polynomial.eval z (P.map j)) := by
    intro P
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_ring,
      Polynomial.eval_map, Polynomial.hom_eval₂]
  have hΦF_aeval : Polynomial.aeval zK ΦF = 0 := by
    rw [h_aeval_map Φ, hz, map_zero]
  have hz_int : IsIntegral F zK :=
    IsAlgebraic.isIntegral ⟨ΦF, hΦF_ne, hΦF_aeval⟩
  let V : IntermediateField F K := IntermediateField.adjoin F {zK}
  have _ : FiniteDimensional F V := IntermediateField.adjoin.finiteDimensional hz_int
  have hfinrank_le : Module.finrank F V ≤ N := by
    rw [IntermediateField.adjoin.finrank hz_int]
    have hdeg1 : (minpoly F zK).natDegree ≤ ΦF.natDegree :=
      Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F zK hΦF_ne hΦF_aeval)
    have hdeg2 : ΦF.natDegree ≤ Φ.natDegree := Polynomial.natDegree_map_le
    exact hdeg1.trans (hdeg2.trans hΦ_deg)
  have h_eval_mem : ∀ (P : Polynomial R),
      algebraMap A K (Polynomial.eval z (P.map j)) ∈ V := by
    intro P
    rw [← h_aeval_map P]
    exact (IntermediateField.algebra_adjoin_le_adjoin F {zK})
      (Polynomial.aeval_mem_adjoin_singleton F zK)
  have hd₁_ne : algebraMap A K (Polynomial.eval z (Ψ₁.map j)) ≠ 0 := by
    intro h0
    exact hΨ₁ ((IsFractionRing.injective A K) (h0.trans (map_zero _).symm))
  have hy_div : yK =
      algebraMap A K (Polynomial.eval z (Ψ₂.map j)) /
        algebraMap A K (Polynomial.eval z (Ψ₁.map j)) := by
    have hmul : yK * algebraMap A K (Polynomial.eval z (Ψ₁.map j)) =
        algebraMap A K (Polynomial.eval z (Ψ₂.map j)) := by
      dsimp [yK]
      rw [← map_mul, hy_eq]
    exact eq_div_of_mul_eq hd₁_ne hmul
  have hy_mem : yK ∈ V := by
    rw [hy_div]
    exact V.div_mem (h_eval_mem Ψ₂) (h_eval_mem Ψ₁)
  let yV : V := ⟨yK, hy_mem⟩
  let v : Fin (N + 1) → V := fun i ↦ yV ^ (i : ℕ)
  have h_not_ind : ¬ LinearIndependent F v := by
    intro hlin
    have hcard := hlin.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨p, hp_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h_not_ind
  have hp_sum_K : ∑ i : Fin (N + 1), algebraMap F K (p i) * yK ^ (i : ℕ) = 0 := by
    have hval := congrArg Subtype.val hp_sum
    simpa [v, yV, Algebra.smul_def] using hval
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) p
  choose q hq using hb
  have hq_ne : q i₀ ≠ 0 := by
    intro hq0
    have hmul0 : algebraMap R F (b : R) * p i₀ = 0 := by
      rw [← Algebra.smul_def, ← hq i₀, hq0, map_zero]
    have hb_ne : algebraMap R F (b : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    exact hi₀ ((mul_eq_zero.mp hmul0).resolve_left hb_ne)
  have hrel_alg : ∑ i : Fin (N + 1), j (q i) * y ^ (i : ℕ) = 0 := by
    apply IsFractionRing.injective A K
    rw [map_sum, map_zero]
    have hsum_eq : ∑ i : Fin (N + 1), algebraMap A K (j (q i) * y ^ (i : ℕ)) =
        algebraMap F K (algebraMap R F (b : R)) *
          ∑ i : Fin (N + 1), algebraMap F K (p i) * yK ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, ← hcomm (q i), hq i, Algebra.smul_def, map_mul]
      dsimp [yK]
      ring
    rw [hsum_eq, hp_sum_K, mul_zero]
  exact ⟨q, ⟨i₀, hq_ne⟩, hrel_alg⟩

/-- Field-theoretic elimination over any subring $R \subseteq \mathcal{A}$: if $z \in \mathcal{A}$
is annihilated by a polynomial $\Phi \in R[X]$ of degree at most $N$ with constant term $1$, and
$y \cdot \Psi_1(z) = \Psi_2(z)$ with $\Psi_1(z) \ne 0$, then $y$ satisfies a nontrivial polynomial
relation of degree at most $N$ with coefficients in $R$. -/
theorem exists_relation_of_poly_eval_zero (R : Subring analyticFunSubalgebra) (N : ℕ)
    (z y : analyticFunSubalgebra) (Φ Ψ₁ Ψ₂ : Polynomial R)
    (hΦ_deg : Φ.natDegree ≤ N) (hΦ_zero : Φ.coeff 0 = 1)
    (hz : ∀ t : ℝ, ((Polynomial.eval z (Φ.map R.subtype) : analyticFunSubalgebra) : ℝ → ℝ) t = 0)
    (hΨ₁ : Polynomial.eval z (Ψ₁.map R.subtype) ≠ 0)
    (hy_eq : y * Polynomial.eval z (Ψ₁.map R.subtype) =
      Polynomial.eval z (Ψ₂.map R.subtype)) :
    ∃ q : Fin (N + 1) → R, (∃ j, q j ≠ 0) ∧
      ∀ t : ℝ, ∑ j : Fin (N + 1),
        ((q j : analyticFunSubalgebra) : ℝ → ℝ) t * (y : ℝ → ℝ) t ^ (j : ℕ) = 0 := by
  have hι_R : Function.Injective ((algebraMap analyticFunSubalgebra
      (FractionRing analyticFunSubalgebra)).comp R.subtype) :=
    (IsFractionRing.injective analyticFunSubalgebra _).comp Subtype.coe_injective
  let ι_F : FractionRing R →+* FractionRing analyticFunSubalgebra :=
    IsFractionRing.lift (K := FractionRing R) hι_R
  let _ : Algebra (FractionRing R) (FractionRing analyticFunSubalgebra) := ι_F.toAlgebra
  have hcomm : ∀ r : R, algebraMap (FractionRing R) (FractionRing analyticFunSubalgebra)
      (algebraMap R (FractionRing R) r) =
      algebraMap analyticFunSubalgebra (FractionRing analyticFunSubalgebra) (R.subtype r) :=
    fun r ↦ IsFractionRing.lift_algebraMap hι_R r
  have hz_zero : Polynomial.eval z (Φ.map R.subtype) = 0 :=
    Subtype.ext (funext hz)
  obtain ⟨q, hq_ne, hrel_alg⟩ :=
    exists_relation_of_poly_eval_zero_aux R.subtype hcomm N z y Φ Ψ₁ Ψ₂
      hΦ_deg hΦ_zero hz_zero hΨ₁ hy_eq
  refine ⟨q, hq_ne, fun t ↦ ?_⟩
  have hev := congrArg (fun f : analyticFunSubalgebra ↦ (f : ℝ → ℝ) t) hrel_alg
  rw [analyticFun_sum_apply, analyticFun_zero_apply] at hev
  exact (Finset.sum_congr rfl fun j _ ↦ by
    rw [analyticFun_mul_apply, analyticFun_pow_apply, R.subtype_apply]).symm.trans hev

end Elimination

end Papers.arxiv_2610_19990
