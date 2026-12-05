module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28224.NecessaryConditionsCore
public import Papers.arxiv_2610_28224.NecessaryConditionsEquilibrium
public import Papers.arxiv_2610_28224.NecessaryConditionsMultipliers

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Necessary Optimality Conditions in RKHS Model Order Reduction

Entrypoint formalization of Section 4 of *Norm-optimal model order reduction in reproducing kernel
Hilbert spaces* (`arXiv:2610.28224`), re-exporting `NecessaryConditionsCore` (`def:gmodspacediff`,
antiholomorphicity propagation, `thm:orthocond`, `thm:MLcRKHS`),
`NecessaryConditionsMultipliers` (`def:multipliers`, `thm:mzMLc`), and
`NecessaryConditionsEquilibrium` (`def:EquibFun`, `thm:equibCond`, `thm:equibCondDistinct`), and
proving:

- `embeddedSlice_localMin_orthocond` (`rem:opticonds`): embedded finite-dimensional Hilbert-space
  variant without an ambient RKHS assumption;
- `equiv_ortho_mlc_full`, `equiv_ortho_mlc_support` (`thm:equivMlcOrtho`): equivalence between
  orthogonality (`V_r + D V_r`, `Ṽ_r + D Ṽ_r`) and Hermite interpolation;
- `erratum2_orthocond_mlc_counterexample`: 5-dimensional real-`C²` polynomial RKHS counterexample
  witnessing the necessity of kernel antiholomorphicity in `thm:orthocond` and `thm:MLcRKHS`.

## Formalization Notes

In `thm:orthocond` (`necessary_conditions.tex:215`), `thm:MLcRKHS` (`line 412`), and
`thm:equivMlcOrtho` (`line 474`), the hypothesis `(λ ↦ ξ_λ) ∈ C^m(Ω, H)` (real `C^m`) is not
sufficient for `∂ξ_λ / ∂λ = 0`: `erratum2_orthocond_mlc_counterexample` exhibits a 5-dimensional
real-`C²` polynomial RKHS where `G_r = ξ_0` is a strict local minimizer of `morError G` yet both
orthogonality and Meier–Luenberger interpolation fail. Adding `∀ z ∈ Ω, wirtingerDeriv
(kernelSliceExt H Ω) z 1 = 0` (automatic whenever all `G ∈ H` are holomorphic on open `Ω`) repairs
the theorems, and holds even for `1 ≤ m_j ≤ m`.
-/

@[expose] public section
noncomputable section

open Complex InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section EmbeddedAndEquivalence

variable {Ω : Set ℂ}

/-- Zero-extended embedded kernel slice `ℂ → H₀` (`rem:opticonds`). -/
def embeddedSliceExt {Ω : Set ℂ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (toFun : H₀ →ₗ[ℂ] (↥Ω → ℂ)) {r : ℕ} (φ : Fin r → H₀) (z : ℂ) : H₀ := by
  classical exact if hz : z ∈ Ω then embeddedSlice toFun φ ⟨z, hz⟩ else 0

theorem embeddedSliceExt_apply_mem {Ω : Set ℂ} {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] (toFun : H₀ →ₗ[ℂ] (↥Ω → ℂ)) {r : ℕ} (φ : Fin r → H₀)
    {z : ℂ} (hz : z ∈ Ω) :
    embeddedSliceExt toFun φ z = embeddedSlice toFun φ ⟨z, hz⟩ := by
  classical simp [embeddedSliceExt, hz]

/-- Hilbert-not-RKHS variant of `orthocond` (`rem:opticonds`): for a finite system `φ : Fin r → H₀`
in a complex inner-product space `H₀` (not assumed to be an RKHS) with linear evaluation map
`toFun : H₀ →ₗ[ℂ] (↥Ω → ℂ)`, any local minimizer `G_r` of `morError G` over embedded `r`-slice
combinations satisfies `⟪G - G_r, D_{\bar λ} ξ_{λ̃_j} + H₁⟫ = 0`. -/
theorem embeddedSlice_localMin_orthocond {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] (toFun : H₀ →ₗ[ℂ] (↥Ω → ℂ))
    {r : ℕ} (φ : Fin r → H₀) (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (1 : WithTop ℕ∞) (embeddedSliceExt toFun φ) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (embeddedSliceExt toFun φ) z 1 = 0)
    (G Gr : H₀) {lam : Fin r → ↥Ω} (hlam : Function.Injective lam)
    {γ : Fin r → ℂ} (hγ : ∀ j, γ j ≠ 0)
    (hGr : Gr = ∑ j : Fin r, γ j • embeddedSlice toFun φ (lam j))
    (hmin : IsLocalMinOn (morError G)
      {F : H₀ | ∃ μ : Fin r → ↥Ω, Function.Injective μ ∧
        F ∈ Submodule.span ℂ (Set.range fun j ↦ embeddedSlice toFun φ (μ j))} Gr) :
    ∀ j : Fin r, ∀ H₁ ∈ Submodule.span ℂ (Set.range fun l ↦ embeddedSlice toFun φ (lam l)),
      ⟪G - Gr, TauCeti.conjWirtingerDeriv (embeddedSliceExt toFun φ) (lam j).1 1 + H₁⟫_ℂ = 0 := by
  let S : ℕ → ℂ → H₀ := fun i ↦ Nat.rec
    (embeddedSliceExt toFun φ) (fun _ prev z ↦ TauCeti.conjWirtingerDeriv prev z 1) i
  have hstep : ∀ i z, S (i + 1) z = TauCeti.conjWirtingerDeriv (S i) z 1 := fun _ _ ↦ rfl
  have hS0 : ∀ z : ↥Ω, S 0 z.1 = embeddedSlice toFun φ z := fun z ↦
    embeddedSliceExt_apply_mem toFun φ z.2
  have hGr' : Gr = ∑ j : Fin r, ∑ i ∈ Finset.range 1,
      (fun l _ ↦ γ l) j i • S i (lam j).1 := by
    rw [hGr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hS0 (lam j)]
  have hmin' : IsLocalMinOn (morError G)
      {F : H₀ | ∃ (μ : Fin r → ↥Ω), Function.Injective μ ∧
        F ∈ Submodule.span ℂ
          {v : H₀ | ∃ (j : Fin r) (i : ℕ), i < 1 ∧ v = S i (μ j).1}}
      Gr := by
    rcases hmin with ⟨hmem, δ, hδ, hloc⟩
    refine ⟨?_, δ, hδ, fun F ⟨μ, hμ, hF⟩ hdist ↦ ?_⟩
    · rcases hmem with ⟨μ, hμ, hmem⟩
      refine ⟨μ, hμ, Submodule.span_mono ?_ hmem⟩
      rintro _ ⟨j, rfl⟩
      exact ⟨j, 0, zero_lt_one, (hS0 (μ j)).symm⟩
    · refine hloc F ⟨μ, hμ, Submodule.span_mono ?_ hF⟩ hdist
      rintro _ ⟨j, i, hi, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact ⟨j, (hS0 (μ j)).symm⟩
  have hortho := slice_localMin_ortho S hstep hΩ hm hanti G Gr hlam
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun j ↦ hγ j) hGr' hmin'
  intro j H₁ hH₁
  have h0 : ⟪G - Gr, S 1 (lam j).1⟫_ℂ = 0 := hortho j 1 le_rfl
  have h1 : ⟪G - Gr, H₁⟫_ℂ = 0 := by
    have hle : Submodule.span ℂ (Set.range fun l ↦ embeddedSlice toFun φ (lam l)) ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ⟪G - Gr, embeddedSlice toFun φ (lam l)⟫_ℂ = 0
      rw [← hS0 (lam l)]
      exact hortho l 0 zero_le_one
    exact hle hH₁
  have h0' : ⟪G - Gr, TauCeti.conjWirtingerDeriv (embeddedSliceExt toFun φ) (lam j).1 1⟫_ℂ = 0 :=
    h0
  rw [inner_add_right, h0', h1, zero_add]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

/-- Equivalence between full orthogonality (`V_r + D V_r`) and full Hermite interpolation
(`thm:equivMlcOrtho`). -/
theorem equiv_ortho_mlc_full {m k : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (G Gr : H) {lam : Fin k → ↥Ω} {mult : Fin k → ℕ}
    (hmult : ∀ j, 1 ≤ mult j ∧ mult j ≤ m) :
    (∀ H₁ ∈ modelSubspaceDiff H Ω lam mult, ∀ H₂ ∈ derivModelSubspaceDiff H Ω lam mult,
        ⟪G - Gr, H₁ + H₂⟫_ℂ = 0) ↔
      (∀ j : Fin k, ∀ i ≤ mult j,
        iteratedWirtingerDeriv H Ω G i (lam j).1 = iteratedWirtingerDeriv H Ω Gr i (lam j).1) := by
  constructor
  · intro hortho j i hi
    have him : i ≤ m := hi.trans (hmult j).2
    have hinner : ⟪G - Gr, conjWirtingerSlice H Ω i (lam j).1⟫_ℂ = 0 := by
      by_cases hilt : i < mult j
      · have hmem : conjWirtingerSlice H Ω i (lam j).1 ∈ modelSubspaceDiff H Ω lam mult := by
          rw [modelSubspaceDiff_def]
          exact Submodule.subset_span ⟨j, i, hilt, rfl⟩
        simpa using hortho _ hmem 0 (Submodule.zero_mem _)
      · obtain rfl : i = mult j := by omega
        have hpos : 0 < mult j := (hmult j).1
        have hmem : conjWirtingerSlice H Ω (mult j) (lam j).1 ∈
            derivModelSubspaceDiff H Ω lam mult := by
          rw [derivModelSubspaceDiff_def]
          exact Submodule.subset_span ⟨j, mult j - 1, Nat.sub_lt hpos zero_lt_one,
            by rw [show mult j - 1 + 1 = mult j by omega]⟩
        simpa using hortho 0 (Submodule.zero_mem _) _ hmem
    rw [← sub_eq_zero, ← inner_conjWirtingerSlice_iterated_eq hΩ hm G him (lam j).1 (lam j).2,
      ← inner_conjWirtingerSlice_iterated_eq hΩ hm Gr him (lam j).1 (lam j).2,
      ← inner_sub_right, ← inner_conj_symm, hinner, map_zero]
  · intro hmlc H₁ hH₁ H₂ hH₂
    have hper : ∀ j i, i ≤ mult j → ⟪G - Gr, conjWirtingerSlice H Ω i (lam j).1⟫_ℂ = 0 := by
      intro j i hi
      have him : i ≤ m := hi.trans (hmult j).2
      have h0 : iteratedWirtingerDeriv H Ω G i (lam j).1 -
          iteratedWirtingerDeriv H Ω Gr i (lam j).1 = 0 := sub_eq_zero.mpr (hmlc j i hi)
      rw [← inner_conjWirtingerSlice_iterated_eq hΩ hm G him (lam j).1 (lam j).2,
        ← inner_conjWirtingerSlice_iterated_eq hΩ hm Gr him (lam j).1 (lam j).2,
        ← inner_sub_right, ← inner_conj_symm, map_eq_zero] at h0
      exact h0
    have h1 : modelSubspaceDiff H Ω lam mult ≤ LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [modelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, rfl⟩
      exact hper j i hi.le
    have h2 : derivModelSubspaceDiff H Ω lam mult ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [derivModelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, rfl⟩
      exact hper j (i + 1) hi
    have h1' : ⟪G - Gr, H₁⟫_ℂ = 0 := h1 hH₁
    have h2' : ⟪G - Gr, H₂⟫_ℂ = 0 := h2 hH₂
    rw [inner_add_right, h1', h2', add_zero]

/-- Equivalence between support-restricted orthogonality (`Ṽ_r + D Ṽ_r`) and active-index
Hermite interpolation (`thm:equivMlcOrtho`). -/
theorem equiv_ortho_mlc_support {m k : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (G Gr : H) {lam : Fin k → ↥Ω} {mult : Fin k → ℕ}
    (hmult : ∀ j, 1 ≤ mult j ∧ mult j ≤ m) (γ : Fin k → ℕ → ℂ) :
    (∀ H₁ ∈ supportModelSubspaceDiff H Ω lam mult γ,
        ∀ H₂ ∈ supportDerivModelSubspaceDiff H Ω lam mult γ, ⟪G - Gr, H₁ + H₂⟫_ℂ = 0) ↔
      (∀ j : Fin k, ∀ i < mult j, γ j i ≠ 0 →
        iteratedWirtingerDeriv H Ω G i (lam j).1 = iteratedWirtingerDeriv H Ω Gr i (lam j).1 ∧
        iteratedWirtingerDeriv H Ω G (i + 1) (lam j).1 =
          iteratedWirtingerDeriv H Ω Gr (i + 1) (lam j).1) := by
  have hstep_eq : ∀ j i, i ≤ m →
      (⟪G - Gr, conjWirtingerSlice H Ω i (lam j).1⟫_ℂ = 0 ↔
        iteratedWirtingerDeriv H Ω G i (lam j).1 = iteratedWirtingerDeriv H Ω Gr i (lam j).1) := by
    intro j i him
    rw [← inner_conjWirtingerSlice_iterated_eq hΩ hm G him (lam j).1 (lam j).2,
      ← inner_conjWirtingerSlice_iterated_eq hΩ hm Gr him (lam j).1 (lam j).2,
      inner_eq_zero_symm, inner_sub_right, sub_eq_zero]
  constructor
  · intro hortho j i hi hγ
    refine ⟨?_, ?_⟩
    · have hmem : conjWirtingerSlice H Ω i (lam j).1 ∈
          supportModelSubspaceDiff H Ω lam mult γ := by
        rw [supportModelSubspaceDiff_def]
        exact Submodule.subset_span ⟨j, i, hi, hγ, rfl⟩
      exact (hstep_eq j i (hi.le.trans (hmult j).2)).mp <| by
        simpa using hortho _ hmem 0 (Submodule.zero_mem _)
    · have hmem : conjWirtingerSlice H Ω (i + 1) (lam j).1 ∈
          supportDerivModelSubspaceDiff H Ω lam mult γ := by
        rw [supportDerivModelSubspaceDiff_def]
        exact Submodule.subset_span ⟨j, i, hi, hγ, rfl⟩
      exact (hstep_eq j (i + 1) (hi.trans_le (hmult j).2)).mp <| by
        simpa using hortho 0 (Submodule.zero_mem _) _ hmem
  · intro hmlc H₁ hH₁ H₂ hH₂
    have h1 : supportModelSubspaceDiff H Ω lam mult γ ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [supportModelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, hγ, rfl⟩
      exact (hstep_eq j i (hi.le.trans (hmult j).2)).mpr (hmlc j i hi hγ).1
    have h2 : supportDerivModelSubspaceDiff H Ω lam mult γ ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [supportDerivModelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, hγ, rfl⟩
      exact (hstep_eq j (i + 1) (hi.trans_le (hmult j).2)).mpr (hmlc j i hi hγ).2
    have h1' : ⟪G - Gr, H₁⟫_ℂ = 0 := h1 hH₁
    have h2' : ⟪G - Gr, H₂⟫_ℂ = 0 := h2 hH₂
    rw [inner_add_right, h1', h2', add_zero]

end EmbeddedAndEquivalence

section Erratum2Counterexample

/-- Explicit 5-dimensional polynomial RKHS on `ℂ` witnessing Erratum 2 (`thm:orthocond` and
`thm:MLcRKHS` without antiholomorphicity): `z ↦ ξ_z` is `C^2` on `ℂ`, `G_r = ξ_0` is a strict
local minimizer of `morError G` on `genModelSpace H Set.univ 1` (`δ = 1 / 10`), yet both
`⟪G - G_r, conjWirtingerSlice H Set.univ 1 0⟫_ℂ ≠ 0` and
`iteratedWirtingerDeriv H Set.univ G 1 0 ≠ iteratedWirtingerDeriv H Set.univ G_r 1 0`. -/
theorem erratum2_orthocond_mlc_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : RKHS ℂ H ↥(Set.univ : Set ℂ) ℂ) (G Gr : H),
      ContDiffOn ℝ (2 : WithTop ℕ∞) (kernelSliceExt H Set.univ) Set.univ ∧
      IsLocalMinOn (morError G) (genModelSpace H Set.univ 1) Gr ∧
      Gr = (1 : ℂ) • RKHS.scalarKer H ⟨0, trivial⟩ ∧
      ⟪G - Gr, conjWirtingerSlice H Set.univ 1 0⟫_ℂ ≠ 0 ∧
      iteratedWirtingerDeriv H Set.univ G 1 0 ≠ iteratedWirtingerDeriv H Set.univ Gr 1 0 := by
  let H₀ := EuclideanSpace ℂ (Fin 5)
  let toFun : H₀ →ₗ[ℂ] (↥(Set.univ : Set ℂ) → ℂ) :=
    { toFun := fun c z ↦
        c.ofLp 0 + c.ofLp 1 * (z.1.re : ℂ) + c.ofLp 2 * ((2 * z.1.re + z.1.re ^ 2 : ℝ) : ℂ) +
          c.ofLp 3 * (z.1.im : ℂ) + c.ofLp 4 * ((z.1.im + z.1.im ^ 2 : ℝ) : ℂ)
      map_add' := fun u v ↦ by
        ext z
        have h : ∀ i : Fin 5, (u + v).ofLp i = u.ofLp i + v.ofLp i := fun _ ↦ rfl
        change (u + v).ofLp 0 + (u + v).ofLp 1 * _ + (u + v).ofLp 2 * _ +
            (u + v).ofLp 3 * _ + (u + v).ofLp 4 * _ = _
        simp only [Pi.add_apply, h]; ring
      map_smul' := fun a u ↦ by
        ext z
        have h : ∀ i : Fin 5, (a • u).ofLp i = a * u.ofLp i := fun _ ↦ rfl
        change (a • u).ofLp 0 + (a • u).ofLp 1 * _ + (a • u).ofLp 2 * _ +
            (a • u).ofLp 3 * _ + (a • u).ofLp 4 * _ = _
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h]; ring }
  let φ : Fin 5 → H₀ := EuclideanSpace.basisFun (Fin 5) ℂ
  have hφ : LinearIndependent ℂ φ :=
    (EuclideanSpace.basisFun (Fin 5) ℂ).orthonormal.linearIndependent
  let H := FinDimFunctionSpace toFun φ hφ
  have hto : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hz0 : toFun c ⟨0, trivial⟩ = 0 := congrFun hc ⟨0, trivial⟩
    have hz1 : toFun c ⟨1, trivial⟩ = 0 := congrFun hc ⟨1, trivial⟩
    have hzm1 : toFun c ⟨-1, trivial⟩ = 0 := congrFun hc ⟨-1, trivial⟩
    have hzI : toFun c ⟨Complex.I, trivial⟩ = 0 := congrFun hc ⟨Complex.I, trivial⟩
    have hzmI : toFun c ⟨-Complex.I, trivial⟩ = 0 := congrFun hc ⟨-Complex.I, trivial⟩
    simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, Complex.zero_re, Complex.ofReal_zero,
      mul_zero, add_zero, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, neg_zero, Complex.I_re, Complex.I_im] at hz0 hz1 hzm1 hzI hzmI
    norm_num at hz0 hz1 hzm1 hzI hzmI
    have hc0 : c.ofLp 0 = 0 := hz0
    have hc2 : c.ofLp 2 = 0 := by linear_combination (1 / 2 : ℂ) * (hz1 + hzm1 - 2 * hc0)
    have hc1 : c.ofLp 1 = 0 := by linear_combination hz1 - hc0 - 3 * hc2
    have hc3 : c.ofLp 3 = 0 := by linear_combination -hzmI + hc0
    have hc4 : c.ofLp 4 = 0 := by linear_combination (1 / 2 : ℂ) * (hzI - hc0 - hc3)
    ext i
    fin_cases i <;> assumption
  let instR : RKHS ℂ H ↥(Set.univ : Set ℂ) ℂ := FinDimFunctionSpace.rkhsOfInjective hto
  let e : Fin 5 → H := fun k ↦ ⟨φ k⟩
  have hφ_ofLp : ∀ k j : Fin 5, (φ k).ofLp j = if k = j then 1 else 0 := fun k j ↦ by
    simp [φ, EuclideanSpace.basisFun_apply, eq_comm]
  have hinner_e : ∀ (k : Fin 5) (u : H), ⟪e k, u⟫_ℂ = u.coords.ofLp k := fun k u ↦ by
    change ⟪EuclideanSpace.basisFun (Fin 5) ℂ k, u.coords⟫_ℂ = u.coords.ofLp k
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have he_eval : ∀ k : Fin 5, ∀ z : ℂ, evalExt H Set.univ (e k) z = toFun (φ k) ⟨z, trivial⟩ := by
    intro k z
    rw [evalExt_apply_mem (e k) (Set.mem_univ z)]
    have hsum : (e k).toAmbient = φ k := by
      change ∑ j : Fin 5, (φ k).ofLp j • φ j = φ k
      rw [Finset.sum_eq_single k]
      · simp [hφ_ofLp]
      · intro j _ hjk; simp [hφ_ofLp, hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    change toFun (e k).toAmbient ⟨z, trivial⟩ = toFun (φ k) ⟨z, trivial⟩
    rw [hsum]
  let coordFn : Fin 5 → ℂ → ℂ := fun k z ↦ match k with
    | 0 => 1
    | 1 => (z.re : ℂ)
    | 2 => ((2 * z.re + z.re ^ 2 : ℝ) : ℂ)
    | 3 => (z.im : ℂ)
    | 4 => ((z.im + z.im ^ 2 : ℝ) : ℂ)
  have hlin_ofLp : ∀ (c : Fin 5 → ℂ) (k : Fin 5),
      (∑ j : Fin 5, c j • e j).coords.ofLp k = c k := fun c k ↦ by
    have hsum_ofLp : ∀ (T : Finset (Fin 5)) (g : Fin 5 → H₀),
        (∑ j ∈ T, g j).ofLp k = ∑ j ∈ T, (g j).ofLp k := fun T g ↦ by
      induction T using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a).ofLp k + (∑ j ∈ s, g j).ofLp k = _
        rw [ih]
    change (∑ j : Fin 5, c j • φ j).ofLp k = c k
    rw [hsum_ofLp]
    change ∑ j : Fin 5, c j * (φ j).ofLp k = c k
    rw [Finset.sum_eq_single k]
    · simp [hφ_ofLp]
    · intro j _ hjk; simp [hφ_ofLp, hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hker_eq : ∀ z : ℂ,
      kernelSliceExt H Set.univ z = ∑ k : Fin 5, coordFn k z • e k := by
    intro z
    ext k
    have hcoords :
        (kernelSliceExt H Set.univ z).coords.ofLp k = star (toFun (φ k) ⟨z, trivial⟩) := by
      rw [← hinner_e k (kernelSliceExt H Set.univ z), kernelSliceExt_apply_mem (Set.mem_univ z),
        RKHS.inner_scalarKer_right]
      have hev : (e k : ↥(Set.univ : Set ℂ) → ℂ) ⟨z, trivial⟩ = evalExt H Set.univ (e k) z :=
        (evalExt_apply_mem (e k) (Set.mem_univ z)).symm
      rw [hev, he_eval]; rfl
    rw [hlin_ofLp, hcoords]
    fin_cases k <;> simp [toFun, hφ_ofLp, coordFn]
  have hre_cd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z : ℂ ↦ (z.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have him_cd : ContDiff ℝ (2 : WithTop ℕ∞) (fun z : ℂ ↦ (z.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  have hcoord_cd : ∀ k : Fin 5, ContDiff ℝ (2 : WithTop ℕ∞) (coordFn k) := fun k ↦ by
    fin_cases k
    · simpa [coordFn] using contDiff_const
    · exact hre_cd
    · simp only [coordFn, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_pow]
      exact (contDiff_const.mul hre_cd).add (hre_cd.pow 2)
    · exact him_cd
    · simp only [coordFn, Complex.ofReal_add, Complex.ofReal_pow]
      exact him_cd.add (him_cd.pow 2)
  have hcd2 : ContDiffOn ℝ (2 : WithTop ℕ∞) (kernelSliceExt H Set.univ) Set.univ := by
    rw [show kernelSliceExt H Set.univ = fun z ↦ ∑ k : Fin 5, coordFn k z • e k from funext hker_eq]
    exact (ContDiff.sum fun k _ ↦ (hcoord_cd k).smul contDiff_const).contDiffOn
  let G : H := e 0 + Complex.I • e 1
  let Gr : H := e 0
  have hGr_ker : Gr = (1 : ℂ) • RKHS.scalarKer H ⟨0, trivial⟩ := by
    rw [one_smul, ← kernelSliceExt_apply_mem (H := H) (Ω := Set.univ) (Set.mem_univ 0),
      hker_eq 0]
    ext k
    rw [hlin_ofLp]
    change (φ 0).ofLp k = coordFn k 0
    rw [hφ_ofLp]
    fin_cases k <;> simp [coordFn]
  have hGr_mem : Gr ∈ genModelSpace H Set.univ 1 := by
    refine ⟨fun _ ↦ ⟨0, trivial⟩, fun a b _ ↦ Subsingleton.elim a b, ?_⟩
    rw [hGr_ker]
    exact Submodule.smul_mem _ 1 (Submodule.subset_span ⟨0, rfl⟩)
  have hmin : IsLocalMinOn (morError G) (genModelSpace H Set.univ 1) Gr := by
    refine ⟨hGr_mem, 1 / 10, by norm_num, fun Gtilde hGt hdist ↦ ?_⟩
    rw [morError_def, morError_def]
    rcases hGt with ⟨μ, _, hGt_span⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hGt_span
    rcases hGt_span with ⟨c, rfl⟩
    let c₀ : ℂ := c 0
    let w : ℂ := (μ 0).1
    rw [Fin.sum_univ_one, show c 0 • RKHS.scalarKer H (μ 0) =
      c₀ • kernelSliceExt H Set.univ w from by rw [kernelSliceExt_apply_mem (Set.mem_univ w)]]
    have hdist' : ‖Gr - c₀ • kernelSliceExt H Set.univ w‖ < 1 / 10 := by
      simpa [c₀, w, kernelSliceExt_apply_mem (Set.mem_univ w)] using hdist
    have hdist_sq : ‖Gr - c₀ • kernelSliceExt H Set.univ w‖ ^ 2 < (1 / 10 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (Gr - c₀ • kernelSliceExt H Set.univ w)]
    have hnorm_sq_Gr : ‖G - Gr‖ ^ 2 = 1 := by
      rw [show G - Gr = Complex.I • e 1 from by dsimp [G, Gr]; abel,
        norm_smul, Complex.norm_I, one_mul]
      have he1 : ‖e 1‖ = 1 := (EuclideanSpace.basisFun (Fin 5) ℂ).orthonormal.1 1
      rw [he1, one_pow]
    have hcoord_G : ∀ k : Fin 5, G.coords.ofLp k =
        if k = 0 then 1 else if k = 1 then Complex.I else 0 := fun k ↦ by
      change (φ 0).ofLp k + Complex.I * (φ 1).ofLp k = _
      rw [hφ_ofLp 0 k, hφ_ofLp 1 k]
      fin_cases k <;> simp
    have hcoord_Gr : ∀ k : Fin 5, Gr.coords.ofLp k = if k = 0 then 1 else 0 := fun k ↦ by
      change (φ 0).ofLp k = _
      rw [hφ_ofLp 0 k]
      simp [eq_comm]
    have hcoord_Gt : ∀ k : Fin 5, (c₀ • kernelSliceExt H Set.univ w).coords.ofLp k =
        c₀ * coordFn k w := fun k ↦ by
      change c₀ * (kernelSliceExt H Set.univ w).coords.ofLp k = _
      rw [hker_eq w, hlin_ofLp]
    have hnorm_sq_le : ∀ (u : H) (k : Fin 5), ‖u.coords.ofLp k‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u k ↦ by
      change ‖u.coords.ofLp k‖ ^ 2 ≤ ‖u.coords‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u.coords.ofLp i‖) (Finset.mem_univ k)
    have h0_lt : ‖1 - c₀‖ < 1 / 10 := by
      have hle := hnorm_sq_le (Gr - c₀ • kernelSliceExt H Set.univ w) 0
      have hval : (Gr - c₀ • kernelSliceExt H Set.univ w).coords.ofLp 0 = 1 - c₀ := by
        change Gr.coords.ofLp 0 - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp 0 = 1 - c₀
        rw [hcoord_Gr 0, hcoord_Gt 0]; simp [coordFn]
      rw [hval] at hle
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (hle.trans_lt hdist_sq)
    have h1_lt : ‖c₀ * (w.re : ℂ)‖ < 1 / 10 := by
      have hle := hnorm_sq_le (Gr - c₀ • kernelSliceExt H Set.univ w) 1
      have hval : (Gr - c₀ • kernelSliceExt H Set.univ w).coords.ofLp 1 = -(c₀ * (w.re : ℂ)) := by
        change Gr.coords.ofLp 1 - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp 1 = _
        rw [hcoord_Gr 1, hcoord_Gt 1]; simp [coordFn]
      rw [hval, norm_neg] at hle
      exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (hle.trans_lt hdist_sq)
    have ha_gt : 9 / 10 < c₀.re := by
      have hre : |1 - c₀.re| ≤ ‖1 - c₀‖ := by simpa using Complex.abs_re_le_norm (1 - c₀)
      linarith [(abs_lt.mp (lt_of_le_of_lt hre h0_lt)).1,
        (abs_lt.mp (lt_of_le_of_lt hre h0_lt)).2]
    have hc_gt : 9 / 10 < ‖c₀‖ := by
      have h1 : ‖(1 : ℂ)‖ ≤ ‖1 - c₀‖ + ‖c₀‖ := by simpa using norm_add_le (1 - c₀) c₀
      rw [norm_one] at h1
      linarith
    have hx_lt : |w.re| < 1 / 9 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1_lt
      nlinarith [abs_nonneg w.re]
    have hsq_ge : 1 ≤ ‖G - c₀ • kernelSliceExt H Set.univ w‖ ^ 2 := by
      have hnorm_eq : ‖G - c₀ • kernelSliceExt H Set.univ w‖ ^ 2 =
          ∑ k : Fin 5,
            ‖G.coords.ofLp k - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp k‖ ^ 2 := by
        change ‖(G - c₀ • kernelSliceExt H Set.univ w).coords‖ ^ 2 = _
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      rw [hnorm_eq, Fin.sum_univ_five]
      have ht0 : ‖G.coords.ofLp 0 - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp 0‖ ^ 2 =
          (1 - c₀.re) ^ 2 + c₀.im ^ 2 := by
        rw [hcoord_G 0, hcoord_Gt 0]
        simp only [Fin.isValue, ↓reduceIte, coordFn, mul_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp [sq]
      have ht1 : ‖G.coords.ofLp 1 - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp 1‖ ^ 2 =
          (c₀.re * w.re) ^ 2 + (1 - c₀.im * w.re) ^ 2 := by
        rw [hcoord_G 1, hcoord_Gt 1]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, coordFn, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        simp [Complex.mul_re, Complex.mul_im]; ring
      have ht2 : ‖G.coords.ofLp 2 - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp 2‖ ^ 2 =
          (c₀.re ^ 2 + c₀.im ^ 2) * (w.re * (2 + w.re)) ^ 2 := by
        rw [hcoord_G 2, hcoord_Gt 2]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub, norm_neg, norm_mul, mul_pow,
          coordFn, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        ring
      have ht34 : 0 ≤ ‖G.coords.ofLp 3 - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp 3‖ ^ 2 +
          ‖G.coords.ofLp 4 - (c₀ • kernelSliceExt H Set.univ w).coords.ofLp 4‖ ^ 2 := by positivity
      have hfac : 1 ≤ c₀.re ^ 2 * (2 + w.re) ^ 2 := by
        have h2x : (17 / 9 : ℝ) < 2 + w.re := by linarith [(abs_lt.mp hx_lt).1]
        nlinarith [sq_nonneg (c₀.re - 9 / 10), sq_nonneg (2 + w.re - 17 / 9)]
      nlinarith [sq_nonneg (1 - c₀.re), sq_nonneg (c₀.im - w.re), sq_nonneg w.re,
        mul_nonneg (sub_nonneg.mpr hfac) (sq_nonneg w.re),
        sq_nonneg (c₀.im * (w.re * (2 + w.re))), sq_nonneg (c₀.re * w.re), sq_nonneg (c₀.im * w.re)]
    rw [← hnorm_sq_Gr] at hsq_ge
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_ge
  have hderiv_at0 : ∀ k : Fin 5,
      fderiv ℝ (coordFn k) 0 1 = (if k = 1 then 1 else if k = 2 then 2 else 0) ∧
      fderiv ℝ (coordFn k) 0 Complex.I = (if k = 3 ∨ k = 4 then 1 else 0) := by
    let reC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
    let imC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
    have hre_fd : fderiv ℝ (fun z : ℂ ↦ (z.re : ℂ)) 0 = reC := reC.hasFDerivAt.fderiv
    have him_fd : fderiv ℝ (fun z : ℂ ↦ (z.im : ℂ)) 0 = imC := imC.hasFDerivAt.fderiv
    have hre1 : fderiv ℝ (fun z : ℂ ↦ (z.re : ℂ)) 0 1 = 1 := by rw [hre_fd]; simp [reC]
    have hreI : fderiv ℝ (fun z : ℂ ↦ (z.re : ℂ)) 0 Complex.I = 0 := by rw [hre_fd]; simp [reC]
    have him1 : fderiv ℝ (fun z : ℂ ↦ (z.im : ℂ)) 0 1 = 0 := by rw [him_fd]; simp [imC]
    have himI : fderiv ℝ (fun z : ℂ ↦ (z.im : ℂ)) 0 Complex.I = 1 := by rw [him_fd]; simp [imC]
    have hd_re : DifferentiableAt ℝ (fun z : ℂ ↦ (z.re : ℂ)) 0 := reC.differentiableAt
    have hd_im : DifferentiableAt ℝ (fun z : ℂ ↦ (z.im : ℂ)) 0 := imC.differentiableAt
    intro k
    fin_cases k
    · simp [coordFn]
    · simp [coordFn, hre1, hreI]
    · have h2fn : coordFn 2 = fun z : ℂ ↦ (2 : ℂ) * (z.re : ℂ) + (z.re : ℂ) * (z.re : ℂ) :=
        funext fun z ↦ by simp [coordFn, pow_two]
      have h2_fd :=
        ((hd_re.hasFDerivAt.const_mul (2 : ℂ)).fun_add
          (hd_re.hasFDerivAt.fun_mul hd_re.hasFDerivAt)).fderiv
      rw [h2fn, h2_fd]
      simp [hre1, hreI]
    · simp [coordFn, him1, himI]
    · have h4fn : coordFn 4 = fun z : ℂ ↦ (z.im : ℂ) + (z.im : ℂ) * (z.im : ℂ) :=
        funext fun z ↦ by simp [coordFn, pow_two]
      have h4_fd := (hd_im.hasFDerivAt.fun_add (hd_im.hasFDerivAt.fun_mul hd_im.hasFDerivAt)).fderiv
      rw [h4fn, h4_fd]
      simp [him1, himI]
  have hslice1 : conjWirtingerSlice H Set.univ 1 0 =
      (2 : ℂ)⁻¹ • (e 1 + (2 : ℂ) • e 2 + Complex.I • (e 3 + e 4)) := by
    have hsum_fd : fderiv ℝ (kernelSliceExt H Set.univ) 0 =
        ∑ k : Fin 5, (fderiv ℝ (coordFn k) 0).smulRight (e k) := by
      rw [show kernelSliceExt H Set.univ = fun z ↦ ∑ k : Fin 5, coordFn k z • e k from
        funext hker_eq]
      have hda : ∀ k : Fin 5, DifferentiableAt ℝ (coordFn k) 0 := fun k ↦
        ((hcoord_cd k).differentiable (by norm_num)).differentiableAt
      exact (HasFDerivAt.fun_sum fun k _ ↦ (hda k).hasFDerivAt.smul_const (e k)).fderiv
    rw [conjWirtingerSlice_succ,
      show conjWirtingerSlice H Set.univ 0 = kernelSliceExt H Set.univ from rfl,
      TauCeti.conjWirtingerDeriv_apply, hsum_fd]
    have h1 := fun k ↦ (hderiv_at0 k).1
    have h2 := fun k ↦ (hderiv_at0 k).2
    simp [Fin.sum_univ_five, h1, h2]
  have hne_ortho : ⟪G - Gr, conjWirtingerSlice H Set.univ 1 0⟫_ℂ ≠ 0 := by
    rw [hslice1, show G - Gr = Complex.I • e 1 from by dsimp [G, Gr]; abel, inner_smul_left,
      inner_smul_right]
    simp_rw [inner_add_right, inner_smul_right, hinner_e]
    change (starRingEnd ℂ) Complex.I * ((2 : ℂ)⁻¹ *
      (((φ 1).ofLp 1 + (2 : ℂ) * (φ 2).ofLp 1) + Complex.I * ((φ 3).ofLp 1 + (φ 4).ofLp 1))) ≠ 0
    simp only [hφ_ofLp]
    norm_num
  have hne_mlc :
      iteratedWirtingerDeriv H Set.univ G 1 0 ≠ iteratedWirtingerDeriv H Set.univ Gr 1 0 := by
    rw [← inner_conjWirtingerSlice_iterated_eq (m := 2) isOpen_univ hcd2 G (by norm_num) 0 trivial,
      ← inner_conjWirtingerSlice_iterated_eq (m := 2) isOpen_univ hcd2 Gr (by norm_num) 0 trivial]
    intro h
    have hsub : ⟪conjWirtingerSlice H Set.univ 1 0, G - Gr⟫_ℂ = 0 := by
      rw [inner_sub_right, h, sub_self]
    exact hne_ortho (by rw [← inner_conj_symm, hsub, map_zero])
  exact ⟨H, inferInstance, inferInstance, inferInstance, instR, G, Gr, hcd2, hmin, hGr_ker,
    hne_ortho, hne_mlc⟩

end Erratum2Counterexample

end Papers.arxiv_2610_28224
