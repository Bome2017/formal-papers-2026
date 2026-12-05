module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Core Definitions for Non-Hermitian Open Quantum Systems (`arXiv:2602.14105`)

Shared canonical mathematical structures, operators, and API lemmas for the formalization of
Naomichi Hatano and Gonzalo Ordonez, *Non-Hermitian Quantum Mechanics of Open Quantum Systems:
Revisiting The One-Body Problem* (`arXiv:2602.14105v1`).

## Main declarations

* `Papers.arxiv_2602_14105.TripleDeltaPotential`: compactly supported three-delta continuum
  potential configuration `(m, ℏ, ℓ, V₀, V₁)` (`eq10`, `eq50`), with scaled parameters `v₀`, `v₁`,
  `α₀`, `α₁` and dispersion energy.
* `Papers.arxiv_2602_14105.TightBindingImpurity`: two-site impurity tight-binding lattice
  configuration `(W, W₁, V₀, a)` (`eq420`), with dimensionless parameters `w₁`, `v₀`, `θ`,
  tight-binding dispersion, and self-energy.
* `Papers.arxiv_2602_14105.LeadSeq`, `Papers.arxiv_2602_14105.SystemVec`,
  `Papers.arxiv_2602_14105.EnvSpace`, `Papers.arxiv_2602_14105.SplitHilbert`,
  `Papers.arxiv_2602_14105.TotalLattice`: canonical `ℓ²` Hilbert spaces for the tight-binding
  lattice and its Feshbach `P ⊕ Q` decomposition (`eq710`--`eq800`).
* `Papers.arxiv_2602_14105.semiInfLeadOp`, `Papers.arxiv_2602_14105.tbPHP`,
  `Papers.arxiv_2602_14105.tbPHQ`, `Papers.arxiv_2602_14105.tbQHP`,
  `Papers.arxiv_2602_14105.tbQHQ`, `Papers.arxiv_2602_14105.tbBlockOp`,
  `Papers.arxiv_2602_14105.tbSplitEquiv`: bounded self-adjoint Feshbach block operators on the
  split lattice space and unitary equivalence with `ℓ²(ℤ, ℂ)`.
* `Papers.arxiv_2602_14105.QuadraticPencil`: finite-dimensional symmetric quadratic eigenvalue
  pencil `(Θ λ² + Hsys λ + I_N) ψ = 0` (`eq860`) and its `2N × 2N` companion matrices `A`, `B`,
  `C`, `D` (`eq890`, `eq975`, `eqE170a`).

## Source correspondence

* `RMP-Hatano-Ordonez.tex`, Secs. 2.1--2.2 (`eq10`, `eq30`, `eq50`), Secs. 2.4--2.6 (`eq420`,
  `eq523`--`eq580`), Sec. 3.1 (`eq710`--`eq810`), Sec. 3.2 (`eq860`--`eq975`), App. E.2 (`eqE170a`).

## Formalization Notes

None in `Defs.lean` (errata witnesses and repairs appear in the section modules and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2602_14105

open scoped ENNReal InnerProductSpace Matrix

noncomputable section

/-- Continuum one-body potential scattering configuration with three delta potentials
`V(x) = -V₀ δ(x) + V₁ (δ(x + ℓ) + δ(x - ℓ))` (`eq10`, `eq50`). -/
@[ext]
structure TripleDeltaPotential where
  /-- Particle mass `m > 0`. -/
  m : ℝ
  /-- Reduced Planck constant `ℏ > 0`. -/
  hbar : ℝ
  /-- Half-width `ℓ > 0` of the compact potential support `[-ℓ, ℓ]`. -/
  ell : ℝ
  /-- Central attractive delta strength `V₀` (entering as `-V₀ δ(x)`). -/
  V₀ : ℝ
  /-- Outer barrier delta strength `V₁` at `x = ±ℓ`. -/
  V₁ : ℝ
  /-- Positivity of mass `m`. -/
  hm : 0 < m
  /-- Positivity of reduced Planck constant `ℏ`. -/
  hℏ : 0 < hbar
  /-- Positivity of support radius `ℓ`. -/
  hℓ : 0 < ell

namespace TripleDeltaPotential

/-- Scaled central delta parameter `v₀ = m V₀ / ℏ²`. -/
def v₀ (p : TripleDeltaPotential) : ℝ := p.m * p.V₀ / p.hbar ^ 2

/-- Scaled barrier delta parameter `v₁ = m V₁ / ℏ²`. -/
def v₁ (p : TripleDeltaPotential) : ℝ := p.m * p.V₁ / p.hbar ^ 2

/-- Dimensionless central delta strength `α₀ = ℓ v₀`. -/
def α₀ (p : TripleDeltaPotential) : ℝ := p.ell * p.v₀

/-- Dimensionless barrier delta strength `α₁ = ℓ v₁`. -/
def α₁ (p : TripleDeltaPotential) : ℝ := p.ell * p.v₁

/-- Continuum energy dispersion `E(K) = (ℏ K)² / (2 m)`. -/
def energy (p : TripleDeltaPotential) (K : ℂ) : ℂ :=
  ((p.hbar : ℂ) * K) ^ 2 / (2 * (p.m : ℂ))

theorem v₀_def (p : TripleDeltaPotential) : p.v₀ = p.m * p.V₀ / p.hbar ^ 2 := by rfl

theorem v₁_def (p : TripleDeltaPotential) : p.v₁ = p.m * p.V₁ / p.hbar ^ 2 := by rfl

theorem α₀_def (p : TripleDeltaPotential) : p.α₀ = p.ell * p.v₀ := by rfl

theorem α₁_def (p : TripleDeltaPotential) : p.α₁ = p.ell * p.v₁ := by rfl

@[simp, grind =]
theorem energy_apply (p : TripleDeltaPotential) (K : ℂ) :
    p.energy K = ((p.hbar : ℂ) * K) ^ 2 / (2 * (p.m : ℂ)) := by rfl

/-- Standard benchmark triple-delta configuration `m = 1, ℏ = 1, ℓ = 1, V₀ = 3, V₁ = 1`. -/
def benchmark : TripleDeltaPotential where
  m := 1
  hbar := 1
  ell := 1
  V₀ := 3
  V₁ := 1
  hm := zero_lt_one
  hℏ := zero_lt_one
  hℓ := zero_lt_one

/-- Double-barrier configuration `V₀ = 0, V₁ = 1` with `m = 1, ℏ = 1, ℓ = 1`. -/
def doubleBarrier : TripleDeltaPotential where
  m := 1
  hbar := 1
  ell := 1
  V₀ := 0
  V₁ := 1
  hm := zero_lt_one
  hℏ := zero_lt_one
  hℓ := zero_lt_one

@[simp]
theorem benchmark_α₀ : benchmark.α₀ = 3 := by simp [α₀_def, v₀_def, benchmark]

@[simp]
theorem benchmark_α₁ : benchmark.α₁ = 1 := by simp [α₁_def, v₁_def, benchmark]

@[simp]
theorem doubleBarrier_α₀ : doubleBarrier.α₀ = 0 := by simp [α₀_def, v₀_def, doubleBarrier]

@[simp]
theorem doubleBarrier_α₁ : doubleBarrier.α₁ = 1 := by simp [α₁_def, v₁_def, doubleBarrier]

end TripleDeltaPotential

/-- Two-site impurity tight-binding lattice configuration (`eq420`, `eq537`). -/
@[ext]
structure TightBindingImpurity where
  /-- Environmental hopping amplitude `W > 0`. -/
  W : ℝ
  /-- System-coupling hopping amplitude `W₁ > 0` across `(-1, 0)`, `(0, 1)`, `(1, 2)`. -/
  W₁ : ℝ
  /-- On-site impurity potential `V₀` at sites `0` and `1`. -/
  V₀ : ℝ
  /-- Lattice spacing `a > 0`. -/
  a : ℝ
  /-- Positivity of environmental hopping `W`. -/
  hW : 0 < W
  /-- Positivity of central hopping `W₁`. -/
  hW₁ : 0 < W₁
  /-- Positivity of lattice spacing `a`. -/
  ha : 0 < a

namespace TightBindingImpurity

/-- Dimensionless central hopping `w₁ = W₁ / W` (`eq537`). -/
def w₁ (tb : TightBindingImpurity) : ℝ := tb.W₁ / tb.W

/-- Dimensionless impurity potential `v₀ = V₀ / W` (`eq537`). -/
def v₀ (tb : TightBindingImpurity) : ℝ := tb.V₀ / tb.W

/-- Dimensionless coupling parameter `θ = 1 - w₁²` (`eq537`). -/
def theta (tb : TightBindingImpurity) : ℝ := 1 - tb.w₁ ^ 2

/-- Tight-binding energy from wave number `K`: `E(K) = -2 W cos(K a)` (`eqC30`). -/
def dispersion (tb : TightBindingImpurity) (K : ℂ) : ℂ :=
  -2 * (tb.W : ℂ) * Complex.cos (K * (tb.a : ℂ))

/-- Tight-binding energy from spectral variable `λ = exp(i K a)`: `-W (λ + λ⁻¹)` (`eq535b`). -/
def energyOfLambda (tb : TightBindingImpurity) (lam : ℂ) : ℂ :=
  -(tb.W : ℂ) * (lam + lam⁻¹)

/-- Retarded self-energy `Σ(λ) = -(W₁² / W) λ` (`eq570`). -/
def selfEnergy (tb : TightBindingImpurity) (lam : ℂ) : ℂ :=
  -((tb.W₁ : ℂ) ^ 2 / (tb.W : ℂ)) * lam

/-- Effective `2 × 2` system Hamiltonian matrix `H_eff(λ)` (`eq580`). -/
def effectiveMatrix (tb : TightBindingImpurity) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tb.V₀ : ℂ) + tb.selfEnergy lam, -(tb.W₁ : ℂ);
     -(tb.W₁ : ℂ), (tb.V₀ : ℂ) + tb.selfEnergy lam]

theorem w₁_def (tb : TightBindingImpurity) : tb.w₁ = tb.W₁ / tb.W := by rfl

theorem v₀_def (tb : TightBindingImpurity) : tb.v₀ = tb.V₀ / tb.W := by rfl

theorem theta_def (tb : TightBindingImpurity) : tb.theta = 1 - tb.w₁ ^ 2 := by rfl

@[simp, grind =]
theorem dispersion_apply (tb : TightBindingImpurity) (K : ℂ) :
    tb.dispersion K = -2 * (tb.W : ℂ) * Complex.cos (K * (tb.a : ℂ)) := by rfl

@[simp, grind =]
theorem energyOfLambda_apply (tb : TightBindingImpurity) (lam : ℂ) :
    tb.energyOfLambda lam = -(tb.W : ℂ) * (lam + lam⁻¹) := by rfl

@[simp, grind =]
theorem selfEnergy_apply (tb : TightBindingImpurity) (lam : ℂ) :
    tb.selfEnergy lam = -((tb.W₁ : ℂ) ^ 2 / (tb.W : ℂ)) * lam := by rfl

theorem effectiveMatrix_def (tb : TightBindingImpurity) (lam : ℂ) :
    tb.effectiveMatrix lam =
      !![(tb.V₀ : ℂ) + tb.selfEnergy lam, -(tb.W₁ : ℂ);
         -(tb.W₁ : ℂ), (tb.V₀ : ℂ) + tb.selfEnergy lam] := by rfl

@[simp]
theorem effectiveMatrix_00 (tb : TightBindingImpurity) (lam : ℂ) :
    tb.effectiveMatrix lam 0 0 = (tb.V₀ : ℂ) + tb.selfEnergy lam := by rfl

@[simp]
theorem effectiveMatrix_01 (tb : TightBindingImpurity) (lam : ℂ) :
    tb.effectiveMatrix lam 0 1 = -(tb.W₁ : ℂ) := by rfl

@[simp]
theorem effectiveMatrix_10 (tb : TightBindingImpurity) (lam : ℂ) :
    tb.effectiveMatrix lam 1 0 = -(tb.W₁ : ℂ) := by rfl

@[simp]
theorem effectiveMatrix_11 (tb : TightBindingImpurity) (lam : ℂ) :
    tb.effectiveMatrix lam 1 1 = (tb.V₀ : ℂ) + tb.selfEnergy lam := by rfl

theorem energyOfLambda_exp (tb : TightBindingImpurity) (K : ℂ) :
    tb.energyOfLambda (Complex.exp (Complex.I * K * (tb.a : ℂ))) = tb.dispersion K := by
  simp only [energyOfLambda_apply, dispersion_apply, Complex.cos]
  rw [← Complex.exp_neg]
  have h1 : -(Complex.I * K * (tb.a : ℂ)) = -(K * (tb.a : ℂ)) * Complex.I := by ring
  have h2 : Complex.I * K * (tb.a : ℂ) = K * (tb.a : ℂ) * Complex.I := by ring
  rw [h1, h2]
  ring

/-- Benchmark tight-binding configuration `W = 1, W₁ = 1/2, V₀ = 0, a = 1` (Table 1). -/
def tableOneBenchmark : TightBindingImpurity where
  W := 1
  W₁ := 1 / 2
  V₀ := 0
  a := 1
  hW := zero_lt_one
  hW₁ := by norm_num
  ha := zero_lt_one

@[simp]
theorem tableOneBenchmark_w₁ : tableOneBenchmark.w₁ = 1 / 2 := by
  simp [w₁_def, tableOneBenchmark]

@[simp]
theorem tableOneBenchmark_v₀ : tableOneBenchmark.v₀ = 0 := by
  simp [v₀_def, tableOneBenchmark]

@[simp]
theorem tableOneBenchmark_theta : tableOneBenchmark.theta = 3 / 4 := by
  simp [theta_def, tableOneBenchmark_w₁]; norm_num

end TightBindingImpurity

/-- Canonical `ℓ²(ℕ, ℂ)` sequence space for each semi-infinite lattice lead. -/
abbrev LeadSeq : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Canonical `2`-dimensional Hilbert space `EuclideanSpace ℂ (Fin 2)` for the central sites
`{0, 1}` (`P`-subspace). -/
abbrev SystemVec : Type := EuclideanSpace ℂ (Fin 2)

/-- Direct sum `ℓ²(ℕ, ℂ) ⊕₂ ℓ²(ℕ, ℂ)` of the left and right semi-infinite leads (`Q`-subspace). -/
abbrev EnvSpace : Type := WithLp 2 (LeadSeq × LeadSeq)

/-- Feshbach-split Hilbert space `SystemVec ⊕₂ EnvSpace`. -/
abbrev SplitHilbert : Type := WithLp 2 (SystemVec × EnvSpace)

/-- Canonical `ℓ²(ℤ, ℂ)` total lattice Hilbert space. -/
abbrev TotalLattice : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- Index bijection `ℤ ≃ Fin 2 ⊕ (ℕ ⊕ ℕ)` splitting sites `{0, 1}` from left lead
`n = -1 - k` and right lead `n = 2 + k`. -/
def latticeSplitEquiv : ℤ ≃ Fin 2 ⊕ (ℕ ⊕ ℕ) where
  toFun n :=
    if n = 0 then Sum.inl 0
    else if n = 1 then Sum.inl 1
    else if n ≤ -1 then Sum.inr (Sum.inl (-n - 1).toNat)
    else Sum.inr (Sum.inr (n - 2).toNat)
  invFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr (Sum.inl k) => -1 - (k : ℤ)
    | Sum.inr (Sum.inr k) => 2 + (k : ℤ)
  left_inv n := by
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases hneg : n ≤ -1
        · simp only [h0, ↓reduceIte, h1, hneg]
          omega
        · simp only [h0, ↓reduceIte, h1, hneg]
          omega
  right_inv x := by
    rcases x with i | (k | k)
    · fin_cases i <;> simp
    · have h1 : (-1 - (k : ℤ)) ≠ 0 := by omega
      have h2 : (-1 - (k : ℤ)) ≠ 1 := by omega
      have h3 : (-1 - (k : ℤ)) ≤ -1 := by omega
      simp [h1, h2, h3]
    · have h1 : (2 + (k : ℤ)) ≠ 0 := by omega
      have h2 : (2 + (k : ℤ)) ≠ 1 := by omega
      have h3 : ¬ (2 + (k : ℤ)) ≤ -1 := by omega
      simp [h1, h2, h3]

@[simp]
theorem latticeSplitEquiv_zero : latticeSplitEquiv 0 = Sum.inl 0 := by rfl

@[simp]
theorem latticeSplitEquiv_one : latticeSplitEquiv 1 = Sum.inl 1 := by rfl

@[simp]
theorem latticeSplitEquiv_symm_inl_zero : latticeSplitEquiv.symm (Sum.inl 0) = 0 := by rfl

@[simp]
theorem latticeSplitEquiv_symm_inl_one : latticeSplitEquiv.symm (Sum.inl 1) = 1 := by rfl

@[simp]
theorem latticeSplitEquiv_symm_inr_inl (k : ℕ) :
    latticeSplitEquiv.symm (Sum.inr (Sum.inl k)) = -1 - (k : ℤ) := by rfl

@[simp]
theorem latticeSplitEquiv_symm_inr_inr (k : ℕ) :
    latticeSplitEquiv.symm (Sum.inr (Sum.inr k)) = 2 + (k : ℤ) := by rfl

private lemma memℓp_shiftLeft (f : LeadSeq) :
    Memℓp (fun k : ℕ ↦ f (k + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hs : Summable (fun k : ℕ ↦ ‖f k‖ ^ (2 : ℝ)) := f.2.summable (by norm_num)
  exact (summable_nat_add_iff (f := fun k : ℕ ↦ ‖f k‖ ^ (2 : ℝ)) 1).mpr hs

private lemma memℓp_shiftRight (f : LeadSeq) :
    Memℓp (fun k : ℕ ↦ match k with | 0 => 0 | k + 1 => f k) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hs : Summable (fun k : ℕ ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal) := f.2.summable (by norm_num)
  let g : ℕ → ℝ := fun k ↦ ‖match k with | 0 => (0 : ℂ) | k + 1 => f k‖ ^ (2 : ℝ≥0∞).toReal
  have hs1 : Summable (fun k : ℕ ↦ g (k + 1)) := hs
  exact (summable_nat_add_iff (f := g) 1).mp hs1

/-- Left shift `(S_L f)_k = f_{k+1}` on `ℓ²(ℕ, ℂ)`. -/
def leadShiftLeft : LeadSeq →L[ℂ] LeadSeq :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ f (k + 1), memℓp_shiftLeft f⟩
      map_add' := fun f g ↦ by ext k; rfl
      map_smul' := fun c f ↦ by ext k; rfl }
    1
    (fun f ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsq : ‖(⟨fun k ↦ f (k + 1), memℓp_shiftLeft f⟩ : LeadSeq)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hfl := lp.norm_rpow_eq_tsum h2 (⟨fun k ↦ f (k + 1), memℓp_shiftLeft f⟩ : LeadSeq)
        have hfr := lp.norm_rpow_eq_tsum h2 f
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hfl hfr
        change ‖(⟨fun k ↦ f (k + 1), memℓp_shiftLeft f⟩ : LeadSeq)‖ ^ 2 =
          ∑' k : ℕ, ‖f (k + 1)‖ ^ 2 at hfl
        rw [hfl, hfr]
        have hs0 : Summable (fun k : ℕ ↦ ‖f k‖ ^ 2) := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using f.2.summable h2
        rw [hs0.tsum_eq_zero_add]
        exact le_add_of_nonneg_of_le (sq_nonneg _) le_rfl
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f)]
      exact Real.sqrt_le_sqrt hsq)

/-- Right shift `(S_R f)_0 = 0`, `(S_R f)_{k+1} = f_k` on `ℓ²(ℕ, ℂ)`. -/
def leadShiftRight : LeadSeq →L[ℂ] LeadSeq :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ match k with | 0 => 0 | k + 1 => f k, memℓp_shiftRight f⟩
      map_add' := fun f g ↦ by
        ext k
        change (match k with | 0 => (0 : ℂ) | k + 1 => (f + g) k) =
          (match k with | 0 => (0 : ℂ) | k + 1 => f k) +
          (match k with | 0 => (0 : ℂ) | k + 1 => g k)
        cases k <;> simp
      map_smul' := fun c f ↦ by
        ext k
        cases k <;> simp }
    1
    (fun f ↦ by
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsq : ‖(⟨fun k ↦ match k with | 0 => 0 | k + 1 => f k,
          memℓp_shiftRight f⟩ : LeadSeq)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hfl := lp.norm_rpow_eq_tsum h2
          (⟨fun k ↦ match k with | 0 => 0 | k + 1 => f k, memℓp_shiftRight f⟩ : LeadSeq)
        have hfr := lp.norm_rpow_eq_tsum h2 f
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hfl hfr
        change ‖(⟨fun k ↦ match k with | 0 => 0 | k + 1 => f k,
            memℓp_shiftRight f⟩ : LeadSeq)‖ ^ 2 =
          ∑' k : ℕ, ‖match k with | 0 => (0 : ℂ) | k + 1 => f k‖ ^ 2 at hfl
        rw [hfl, hfr]
        have hs1 : Summable (fun k : ℕ ↦
            ‖match k with | 0 => (0 : ℂ) | k + 1 => f k‖ ^ 2) := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_shiftRight f).summable h2
        rw [hs1.tsum_eq_zero_add]
        simp
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f)]
      exact Real.sqrt_le_sqrt hsq)

@[simp, grind =]
theorem leadShiftLeft_apply (f : LeadSeq) (k : ℕ) :
    (leadShiftLeft f) k = f (k + 1) := by rfl

@[simp, grind =]
theorem leadShiftRight_apply_zero (f : LeadSeq) :
    (leadShiftRight f) 0 = 0 := by rfl

@[simp, grind =]
theorem leadShiftRight_apply_succ (f : LeadSeq) (k : ℕ) :
    (leadShiftRight f) (k + 1) = f k := by rfl

theorem leadShiftLeft_adjoint : leadShiftLeft.adjoint = leadShiftRight := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs1 : Summable (fun k : ℕ ↦ ⟪(leadShiftRight x) k, y k⟫_ℂ) := lp.summable_inner _ _
  rw [hs1.tsum_eq_zero_add]
  simp

theorem leadShiftRight_adjoint : leadShiftRight.adjoint = leadShiftLeft := by
  rw [← leadShiftLeft_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- Semi-infinite tridiagonal Dirichlet lead operator `(H_lead u)_k = -W (u_{k-1} + u_{k+1})`
(with `u_{-1} = 0`) on `ℓ²(ℕ, ℂ)` (`eq800d`). -/
def semiInfLeadOp (W : ℝ) : LeadSeq →L[ℂ] LeadSeq :=
  (-(W : ℂ)) • (leadShiftLeft + leadShiftRight)

theorem semiInfLeadOp_def (W : ℝ) :
    semiInfLeadOp W = (-(W : ℂ)) • (leadShiftLeft + leadShiftRight) := by rfl

@[simp, grind =]
theorem semiInfLeadOp_apply_zero (W : ℝ) (f : LeadSeq) :
    (semiInfLeadOp W f) 0 = -(W : ℂ) * f 1 := by
  rw [semiInfLeadOp_def, smul_apply, add_apply,
    lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    leadShiftLeft_apply, leadShiftRight_apply_zero]
  ring

@[simp, grind =]
theorem semiInfLeadOp_apply_succ (W : ℝ) (f : LeadSeq) (k : ℕ) :
    (semiInfLeadOp W f) (k + 1) = -(W : ℂ) * (f k + f (k + 2)) := by
  rw [semiInfLeadOp_def, smul_apply, add_apply,
    lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    leadShiftLeft_apply, leadShiftRight_apply_succ]
  ring

theorem isSelfAdjoint_semiInfLeadOp (W : ℝ) : IsSelfAdjoint (semiInfLeadOp W) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [semiInfLeadOp_def, smul_apply, add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, map_neg, Complex.conj_ofReal]
  have h1 := (ContinuousLinearMap.eq_adjoint_iff leadShiftRight leadShiftLeft).mp
    leadShiftLeft_adjoint.symm x y
  have h2 := (ContinuousLinearMap.eq_adjoint_iff leadShiftLeft leadShiftRight).mp
    leadShiftRight_adjoint.symm x y
  rw [h1, h2]
  ring

/-- `P H P` block on `EuclideanSpace ℂ (Fin 2)` (`eq800a`). -/
def tbPHP (tb : TightBindingImpurity) : SystemVec →L[ℂ] SystemVec :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 2) ℂ).symm.toLinearMap ∘ₗ
      Matrix.toLin' !![(tb.V₀ : ℂ), -(tb.W₁ : ℂ); -(tb.W₁ : ℂ), (tb.V₀ : ℂ)] ∘ₗ
      (EuclideanSpace.equiv (Fin 2) ℂ).toLinearMap)

/-- `P H Q` coupling block from `EnvSpace` to `SystemVec` (`eq800b`). -/
def tbPHQ (tb : TightBindingImpurity) : EnvSpace →L[ℂ] SystemVec :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with
      | 0 => -(tb.W₁ : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
          WithLp.fstL 2 ℂ LeadSeq LeadSeq
      | 1 => -(tb.W₁ : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
          WithLp.sndL 2 ℂ LeadSeq LeadSeq

/-- `Q H P` coupling block from `SystemVec` to `EnvSpace` (`eq800c`). -/
def tbQHP (tb : TightBindingImpurity) : SystemVec →L[ℂ] EnvSpace :=
  WithLp.inlL 2 ℂ LeadSeq LeadSeq ∘L
    (-(tb.W₁ : ℂ) • (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 ∘L
        (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap))) +
  WithLp.inrL 2 ℂ LeadSeq LeadSeq ∘L
    (-(tb.W₁ : ℂ) • (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1 ∘L
        (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap)))

/-- `Q H Q` environmental block on `EnvSpace` (`eq800d`). -/
def tbQHQ (tb : TightBindingImpurity) : EnvSpace →L[ℂ] EnvSpace :=
  ContinuousLinearMap.blockOp (semiInfLeadOp tb.W) 0 0 (semiInfLeadOp tb.W)

/-- Feshbach-split tight-binding Hamiltonian on `SplitHilbert` (`eq420`, `eq800`). -/
def tbBlockOp (tb : TightBindingImpurity) : SplitHilbert →L[ℂ] SplitHilbert :=
  ContinuousLinearMap.blockOp (tbPHP tb) (tbPHQ tb) (tbQHP tb) (tbQHQ tb)

theorem tbPHP_def (tb : TightBindingImpurity) :
    tbPHP tb =
      LinearMap.toContinuousLinearMap
        ((EuclideanSpace.equiv (Fin 2) ℂ).symm.toLinearMap ∘ₗ
          Matrix.toLin' !![(tb.V₀ : ℂ), -(tb.W₁ : ℂ); -(tb.W₁ : ℂ), (tb.V₀ : ℂ)] ∘ₗ
          (EuclideanSpace.equiv (Fin 2) ℂ).toLinearMap) := by rfl

theorem tbPHQ_def (tb : TightBindingImpurity) :
    tbPHQ tb =
      (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun i : Fin 2 ↦
          match i with
          | 0 => -(tb.W₁ : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
              WithLp.fstL 2 ℂ LeadSeq LeadSeq
          | 1 => -(tb.W₁ : ℂ) • lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
              WithLp.sndL 2 ℂ LeadSeq LeadSeq := by rfl

theorem tbQHP_def (tb : TightBindingImpurity) :
    tbQHP tb =
      WithLp.inlL 2 ℂ LeadSeq LeadSeq ∘L
        (-(tb.W₁ : ℂ) • (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 ∘L
            (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap))) +
      WithLp.inrL 2 ℂ LeadSeq LeadSeq ∘L
        (-(tb.W₁ : ℂ) • (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0 ∘L
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1 ∘L
            (EuclideanSpace.equiv (Fin 2) ℂ).toContinuousLinearMap))) := by rfl

theorem tbQHQ_def (tb : TightBindingImpurity) :
    tbQHQ tb = ContinuousLinearMap.blockOp (semiInfLeadOp tb.W) 0 0 (semiInfLeadOp tb.W) := by
  rfl

theorem tbBlockOp_def (tb : TightBindingImpurity) :
    tbBlockOp tb = ContinuousLinearMap.blockOp (tbPHP tb) (tbPHQ tb) (tbQHP tb) (tbQHQ tb) := by
  rfl

@[simp, grind =]
theorem tbPHP_apply_0 (tb : TightBindingImpurity) (v : SystemVec) :
    (tbPHP tb v) 0 = (tb.V₀ : ℂ) * v 0 - (tb.W₁ : ℂ) * v 1 := by
  simp [tbPHP_def, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

@[simp, grind =]
theorem tbPHP_apply_1 (tb : TightBindingImpurity) (v : SystemVec) :
    (tbPHP tb v) 1 = -(tb.W₁ : ℂ) * v 0 + (tb.V₀ : ℂ) * v 1 := by
  simp [tbPHP_def, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem tbPHQ_apply_0 (tb : TightBindingImpurity) (q : EnvSpace) :
    (tbPHQ tb q) 0 = -(tb.W₁ : ℂ) * q.fst 0 := by
  rw [tbPHQ_def]
  change -(tb.W₁ : ℂ) * q.fst 0 = -(tb.W₁ : ℂ) * q.fst 0
  rfl

@[simp, grind =]
theorem tbPHQ_apply_1 (tb : TightBindingImpurity) (q : EnvSpace) :
    (tbPHQ tb q) 1 = -(tb.W₁ : ℂ) * q.snd 0 := by
  rw [tbPHQ_def]
  change -(tb.W₁ : ℂ) * q.snd 0 = -(tb.W₁ : ℂ) * q.snd 0
  rfl

@[simp, grind =]
theorem tbQHP_apply_fst (tb : TightBindingImpurity) (v : SystemVec) :
    (tbQHP tb v).fst = lp.single 2 0 (-(tb.W₁ : ℂ) * v 0) := by
  rw [tbQHP_def]
  ext k
  simp only [add_apply, WithLp.add_fst, ContinuousLinearMap.comp_apply, WithLp.inlL_apply,
    WithLp.inrL_apply, WithLp.toLp_fst, add_zero, smul_apply, lp.singleContinuousLinearMap_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases k <;> simp [lp.single_apply]

@[simp, grind =]
theorem tbQHP_apply_snd (tb : TightBindingImpurity) (v : SystemVec) :
    (tbQHP tb v).snd = lp.single 2 0 (-(tb.W₁ : ℂ) * v 1) := by
  rw [tbQHP_def]
  ext k
  simp only [add_apply, WithLp.add_snd, ContinuousLinearMap.comp_apply, WithLp.inlL_apply,
    WithLp.inrL_apply, WithLp.toLp_snd, zero_add, smul_apply, lp.singleContinuousLinearMap_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases k <;> simp [lp.single_apply]

@[simp, grind =]
theorem tbQHQ_apply_fst (tb : TightBindingImpurity) (q : EnvSpace) :
    (tbQHQ tb q).fst = semiInfLeadOp tb.W q.fst := by
  simp [tbQHQ_def]

@[simp, grind =]
theorem tbQHQ_apply_snd (tb : TightBindingImpurity) (q : EnvSpace) :
    (tbQHQ tb q).snd = semiInfLeadOp tb.W q.snd := by
  simp [tbQHQ_def]

theorem isSelfAdjoint_tbPHP (tb : TightBindingImpurity) : IsSelfAdjoint (tbPHP tb) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, tbPHP_apply_0, tbPHP_apply_1]
  simp only [map_sub, map_add, map_mul, map_neg, Complex.conj_ofReal]
  ring

theorem tbPHQ_eq_adjoint_tbQHP (tb : TightBindingImpurity) : tbPHQ tb = (tbQHP tb).adjoint := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun q v ↦ ?_
  rw [PiLp.inner_apply, WithLp.prod_inner_apply, Fin.sum_univ_two]
  change ⟪(tbPHQ tb q) 0, v 0⟫_ℂ + ⟪(tbPHQ tb q) 1, v 1⟫_ℂ =
    ⟪q.fst, (tbQHP tb v).fst⟫_ℂ + ⟪q.snd, (tbQHP tb v).snd⟫_ℂ
  simp only [tbQHP_apply_fst, tbQHP_apply_snd, lp.inner_single_right, tbPHQ_apply_0,
    tbPHQ_apply_1, RCLike.inner_apply, map_mul, map_neg, Complex.conj_ofReal]
  ring

theorem isSelfAdjoint_tbQHQ (tb : TightBindingImpurity) : IsSelfAdjoint (tbQHQ tb) := by
  rw [tbQHQ_def, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  exact ⟨isSelfAdjoint_semiInfLeadOp tb.W, isSelfAdjoint_semiInfLeadOp tb.W,
    (ContinuousLinearMap.eq_adjoint_iff (0 : LeadSeq →L[ℂ] LeadSeq) 0).mpr fun _ _ ↦ by simp⟩

theorem isSelfAdjoint_tbBlockOp (tb : TightBindingImpurity) : IsSelfAdjoint (tbBlockOp tb) := by
  rw [tbBlockOp_def, ContinuousLinearMap.isSelfAdjoint_blockOp_iff]
  exact ⟨isSelfAdjoint_tbPHP tb, isSelfAdjoint_tbQHQ tb, tbPHQ_eq_adjoint_tbQHP tb⟩

/-- Linear isometric equivalence from `TotalLattice = ℓ²(ℤ, ℂ)` onto `SplitHilbert`, splitting
sites `{0, 1}` from the left (`n ≤ -1`) and right (`n ≥ 2`) leads. -/
def tbSplitEquiv : TotalLattice ≃ₗᵢ[ℂ] SplitHilbert := by
  let fwd : TotalLattice →ₗ[ℂ] SplitHilbert :=
    { toFun := fun f ↦ WithLp.toLp 2
        ((EuclideanSpace.equiv (Fin 2) ℂ).symm ![f 0, f 1],
          WithLp.toLp 2
            (⟨fun k : ℕ ↦ f (-1 - (k : ℤ)), by
                change Memℓp (fun k : ℕ ↦ f (-1 - (k : ℤ))) 2
                rw [memℓp_gen_iff (by norm_num)]
                have hs := f.2.summable (by norm_num)
                have hinj : Function.Injective (fun k : ℕ ↦ -1 - (k : ℤ)) := fun a b h ↦ by
                  dsimp only at h
                  omega
                exact hs.comp_injective hinj⟩,
              ⟨fun k : ℕ ↦ f (2 + (k : ℤ)), by
                change Memℓp (fun k : ℕ ↦ f (2 + (k : ℤ))) 2
                rw [memℓp_gen_iff (by norm_num)]
                have hs := f.2.summable (by norm_num)
                have hinj : Function.Injective (fun k : ℕ ↦ 2 + (k : ℤ)) := fun a b h ↦ by
                  dsimp only at h
                  omega
                exact hs.comp_injective hinj⟩))
      map_add' := fun f g ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
        · ext i; fin_cases i <;> simp
        · ext k; rfl
        · ext k; rfl
      map_smul' := fun c f ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
        · ext i; fin_cases i <;> simp
        · ext k; rfl
        · ext k; rfl }
  let bwdFun : SplitHilbert → ℤ → ℂ := fun x n ↦
    match latticeSplitEquiv n with
    | Sum.inl i => x.fst i
    | Sum.inr (Sum.inl k) => x.snd.fst k
    | Sum.inr (Sum.inr k) => x.snd.snd k
  have hbwd_mem (x : SplitHilbert) : Memℓp (bwdFun x) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    let g : Fin 2 ⊕ (ℕ ⊕ ℕ) → ℝ := fun y ↦
      match y with
      | Sum.inl i => ‖x.fst i‖ ^ (2 : ℝ)
      | Sum.inr (Sum.inl k) => ‖x.snd.fst k‖ ^ (2 : ℝ)
      | Sum.inr (Sum.inr k) => ‖x.snd.snd k‖ ^ (2 : ℝ)
    have hfst : Summable (g ∘ Sum.inl) := Summable.of_finite
    have hl : Summable (fun k : ℕ ↦ g (Sum.inr (Sum.inl k))) := x.snd.fst.2.summable (by norm_num)
    have hr : Summable (fun k : ℕ ↦ g (Sum.inr (Sum.inr k))) := x.snd.snd.2.summable (by norm_num)
    have hlr : Summable (g ∘ Sum.inr) := Summable.sum (g ∘ Sum.inr) hl hr
    have hsum := (Summable.sum g hfst hlr).comp_injective latticeSplitEquiv.injective
    refine hsum.congr fun n ↦ ?_
    simp only [Function.comp_apply, bwdFun, g]
    cases latticeSplitEquiv n with
    | inl i => rfl
    | inr lr => cases lr <;> rfl
  let bwd : SplitHilbert →ₗ[ℂ] TotalLattice :=
    { toFun := fun x ↦ ⟨bwdFun x, hbwd_mem x⟩
      map_add' := fun x y ↦ by
        ext n
        simp only [bwdFun, lp.coeFn_add, Pi.add_apply]
        cases latticeSplitEquiv n with
        | inl i => rfl
        | inr lr => cases lr <;> rfl
      map_smul' := fun c x ↦ by
        ext n
        simp only [bwdFun, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        cases latticeSplitEquiv n with
        | inl i => rfl
        | inr lr => cases lr <;> rfl }
  refine LinearIsometryEquiv.ofBounds
    { toLinearMap := fwd
      invFun := bwd
      left_inv := fun f ↦ by
        ext n
        by_cases h0 : n = 0
        · simp [fwd, bwd, bwdFun, h0]
        · by_cases h1 : n = 1
          · simp [fwd, bwd, bwdFun, h1]
          · by_cases hneg : n ≤ -1
            · have h2 : -1 - ((-n - 1).toNat : ℤ) = n := by omega
              have h3 : latticeSplitEquiv n = Sum.inr (Sum.inl (-n - 1).toNat) := by
                simp [latticeSplitEquiv, h0, h1, hneg]
              change bwdFun (fwd f) n = f n
              dsimp [bwdFun]
              rw [h3]
              exact congrArg f h2
            · have h2 : 2 + ((n - 2).toNat : ℤ) = n := by omega
              have h3 : latticeSplitEquiv n = Sum.inr (Sum.inr (n - 2).toNat) := by
                simp [latticeSplitEquiv, h0, h1, hneg]
              change bwdFun (fwd f) n = f n
              dsimp [bwdFun]
              rw [h3]
              exact congrArg f h2
      right_inv := fun x ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
        · ext i
          fin_cases i <;> simp [fwd, bwd, bwdFun]
        · ext k
          have h0 : (-1 - (k : ℤ)) ≠ 0 := by omega
          have h1 : (-1 - (k : ℤ)) ≠ 1 := by omega
          have hneg : (-1 - (k : ℤ)) ≤ -1 := by omega
          have h3 : latticeSplitEquiv (-1 - (k : ℤ)) = Sum.inr (Sum.inl k) := by
            simp [latticeSplitEquiv, h0, h1, hneg]
          change bwdFun x (-1 - (k : ℤ)) = x.snd.fst k
          dsimp [bwdFun]
          rw [h3]
        · ext k
          have h0 : (2 + (k : ℤ)) ≠ 0 := by omega
          have h1 : (2 + (k : ℤ)) ≠ 1 := by omega
          have hneg : ¬ (2 + (k : ℤ)) ≤ -1 := by omega
          have h3 : latticeSplitEquiv (2 + (k : ℤ)) = Sum.inr (Sum.inr k) := by
            simp [latticeSplitEquiv, h0, h1, hneg]
          change bwdFun x (2 + (k : ℤ)) = x.snd.snd k
          dsimp [bwdFun]
          rw [h3] }
    (fun f ↦ by
      have hn : ‖fwd f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          Fin.sum_univ_two]
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hfl := lp.norm_rpow_eq_tsum h2 (fwd f).snd.fst
        have hfr := lp.norm_rpow_eq_tsum h2 (fwd f).snd.snd
        have hf := lp.norm_rpow_eq_tsum h2 f
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hfl hfr hf
        rw [hfl, hfr, hf]
        have hs : Summable (fun n : ℤ ↦ ‖f n‖ ^ 2) := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using f.2.summable h2
        let g : Fin 2 ⊕ (ℕ ⊕ ℕ) → ℝ := fun y ↦ ‖f (latticeSplitEquiv.symm y)‖ ^ 2
        have hg : Summable g := hs.comp_injective latticeSplitEquiv.symm.injective
        have hg1 : Summable (g ∘ Sum.inl) := hg.comp_injective Sum.inl_injective
        have hg2 : Summable (g ∘ Sum.inr) := hg.comp_injective Sum.inr_injective
        have hg2l : Summable ((g ∘ Sum.inr) ∘ Sum.inl) := hg2.comp_injective Sum.inl_injective
        have hg2r : Summable ((g ∘ Sum.inr) ∘ Sum.inr) := hg2.comp_injective Sum.inr_injective
        have heqv : (∑' n : ℤ, ‖f n‖ ^ 2) =
            (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2) +
              ((∑' k : ℕ, ‖f (-1 - (k : ℤ))‖ ^ 2) + (∑' k : ℕ, ‖f (2 + (k : ℤ))‖ ^ 2)) := by
          rw [← latticeSplitEquiv.symm.tsum_eq (fun n : ℤ ↦ ‖f n‖ ^ 2)]
          change (∑' y : Fin 2 ⊕ (ℕ ⊕ ℕ), g y) = _
          rw [Summable.tsum_sum (f := g) hg1 hg2,
            Summable.tsum_sum (f := fun y : ℕ ⊕ ℕ ↦ g (Sum.inr y)) hg2l hg2r,
            tsum_fintype, Fin.sum_univ_two]
          simp only [g, latticeSplitEquiv_symm_inl_zero,
            latticeSplitEquiv_symm_inl_one, latticeSplitEquiv_symm_inr_inl,
            latticeSplitEquiv_symm_inr_inr]
        have hfst0 : (fwd f).fst 0 = f 0 := rfl
        have hfst1 : (fwd f).fst 1 = f 1 := rfl
        have hsnd1 : ∀ k, (fwd f).snd.fst k = f (-1 - (k : ℤ)) := fun _ ↦ rfl
        have hsnd2 : ∀ k, (fwd f).snd.snd k = f (2 + (k : ℤ)) := fun _ ↦ rfl
        simp only [hfst0, hfst1, hsnd1, hsnd2]
        rw [heqv]
      change ‖fwd f‖ ≤ ‖f‖
      rw [← Real.sqrt_sq (norm_nonneg (fwd f)), ← Real.sqrt_sq (norm_nonneg f)]
      exact Real.sqrt_le_sqrt hn.le)
    (fun x ↦ by
      have hn : ‖bwd x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
          Fin.sum_univ_two]
        have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have hfl := lp.norm_rpow_eq_tsum h2 x.snd.fst
        have hfr := lp.norm_rpow_eq_tsum h2 x.snd.snd
        have hb := lp.norm_rpow_eq_tsum h2 (bwd x)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hfl hfr hb
        rw [hfl, hfr, hb]
        have hs_fst : Summable (fun i : Fin 2 ↦ ‖x.fst i‖ ^ 2) := Summable.of_finite
        have hs_l : Summable (fun k : ℕ ↦ ‖x.snd.fst k‖ ^ 2) := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using x.snd.fst.2.summable h2
        have hs_r : Summable (fun k : ℕ ↦ ‖x.snd.snd k‖ ^ 2) := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using x.snd.snd.2.summable h2
        have heqv : (∑' n : ℤ, ‖bwd x n‖ ^ 2) =
            (‖x.fst 0‖ ^ 2 + ‖x.fst 1‖ ^ 2) +
              ((∑' k : ℕ, ‖x.snd.fst k‖ ^ 2) + (∑' k : ℕ, ‖x.snd.snd k‖ ^ 2)) := by
          rw [← latticeSplitEquiv.symm.tsum_eq (fun n : ℤ ↦ ‖bwd x n‖ ^ 2)]
          let g : Fin 2 ⊕ (ℕ ⊕ ℕ) → ℝ := fun y ↦
            match y with
            | Sum.inl i => ‖x.fst i‖ ^ 2
            | Sum.inr (Sum.inl k) => ‖x.snd.fst k‖ ^ 2
            | Sum.inr (Sum.inr k) => ‖x.snd.snd k‖ ^ 2
          have hcongr : (fun y : Fin 2 ⊕ (ℕ ⊕ ℕ) ↦ ‖bwd x (latticeSplitEquiv.symm y)‖ ^ 2) = g := by
            funext y
            change ‖bwdFun x (latticeSplitEquiv.symm y)‖ ^ 2 = g y
            dsimp only [bwdFun]
            rw [latticeSplitEquiv.apply_symm_apply]
            rcases y with i | (k | k) <;> rfl
          rw [hcongr]
          have hg1 : Summable (fun i : Fin 2 ↦ g (Sum.inl i)) := hs_fst
          have hg2 : Summable (fun y : ℕ ⊕ ℕ ↦ g (Sum.inr y)) :=
            Summable.sum (fun y : ℕ ⊕ ℕ ↦ g (Sum.inr y)) hs_l hs_r
          have hg2l : Summable (fun k : ℕ ↦ g (Sum.inr (Sum.inl k))) := hs_l
          have hg2r : Summable (fun k : ℕ ↦ g (Sum.inr (Sum.inr k))) := hs_r
          rw [Summable.tsum_sum (f := g) hg1 hg2,
            Summable.tsum_sum (f := fun y : ℕ ⊕ ℕ ↦ g (Sum.inr y)) hg2l hg2r,
            tsum_fintype, Fin.sum_univ_two]
        exact heqv.le
      change ‖bwd x‖ ≤ ‖x‖
      rw [← Real.sqrt_sq (norm_nonneg (bwd x)), ← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt hn)

@[simp]
theorem tbSplitEquiv_fst_zero (f : TotalLattice) : (tbSplitEquiv f).fst 0 = f 0 := by rfl

@[simp]
theorem tbSplitEquiv_fst_one (f : TotalLattice) : (tbSplitEquiv f).fst 1 = f 1 := by rfl

@[simp]
theorem tbSplitEquiv_snd_fst (f : TotalLattice) (k : ℕ) :
    (tbSplitEquiv f).snd.fst k = f (-1 - (k : ℤ)) := by rfl

@[simp]
theorem tbSplitEquiv_snd_snd (f : TotalLattice) (k : ℕ) :
    (tbSplitEquiv f).snd.snd k = f (2 + (k : ℤ)) := by rfl

@[simp]
theorem tbSplitEquiv_symm_zero (x : SplitHilbert) : tbSplitEquiv.symm x 0 = x.fst 0 := by rfl

@[simp]
theorem tbSplitEquiv_symm_one (x : SplitHilbert) : tbSplitEquiv.symm x 1 = x.fst 1 := by rfl

@[simp]
theorem tbSplitEquiv_symm_neg_sub (x : SplitHilbert) (k : ℕ) :
    tbSplitEquiv.symm x (-1 - (k : ℤ)) = x.snd.fst k := by
  have h1 : (-1 - (k : ℤ)) ≠ 0 := by omega
  have h2 : (-1 - (k : ℤ)) ≠ 1 := by omega
  have h3 : (-1 - (k : ℤ)) ≤ -1 := by omega
  have h4 : latticeSplitEquiv (-1 - (k : ℤ)) = Sum.inr (Sum.inl k) := by
    simp [latticeSplitEquiv, h1, h2, h3]
  change (match latticeSplitEquiv (-1 - (k : ℤ)) with
    | Sum.inl i => x.fst i
    | Sum.inr (Sum.inl j) => x.snd.fst j
    | Sum.inr (Sum.inr j) => x.snd.snd j) = x.snd.fst k
  rw [h4]

@[simp]
theorem tbSplitEquiv_symm_two_add (x : SplitHilbert) (k : ℕ) :
    tbSplitEquiv.symm x (2 + (k : ℤ)) = x.snd.snd k := by
  have h1 : (2 + (k : ℤ)) ≠ 0 := by omega
  have h2 : (2 + (k : ℤ)) ≠ 1 := by omega
  have h3 : ¬ (2 + (k : ℤ)) ≤ -1 := by omega
  have h4 : latticeSplitEquiv (2 + (k : ℤ)) = Sum.inr (Sum.inr k) := by
    simp [latticeSplitEquiv, h1, h2, h3]
  change (match latticeSplitEquiv (2 + (k : ℤ)) with
    | Sum.inl i => x.fst i
    | Sum.inr (Sum.inl j) => x.snd.fst j
    | Sum.inr (Sum.inr j) => x.snd.snd j) = x.snd.snd k
  rw [h4]

/-- Total tight-binding Hamiltonian on `TotalLattice = ℓ²(ℤ, ℂ)` conjugated from `tbBlockOp`
(`eq420`, `eq440`). -/
def tbHamiltonian (tb : TightBindingImpurity) : TotalLattice →L[ℂ] TotalLattice :=
  tbSplitEquiv.symm.toLinearIsometry.toContinuousLinearMap ∘L tbBlockOp tb ∘L
    tbSplitEquiv.toLinearIsometry.toContinuousLinearMap

theorem tbHamiltonian_def (tb : TightBindingImpurity) :
    tbHamiltonian tb =
      tbSplitEquiv.symm.toLinearIsometry.toContinuousLinearMap ∘L tbBlockOp tb ∘L
        tbSplitEquiv.toLinearIsometry.toContinuousLinearMap := by rfl

theorem isSelfAdjoint_tbHamiltonian (tb : TightBindingImpurity) :
    IsSelfAdjoint (tbHamiltonian tb) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [tbHamiltonian_def]
  change ⟪tbSplitEquiv.symm (tbBlockOp tb (tbSplitEquiv f)), g⟫_ℂ =
    ⟪f, tbSplitEquiv.symm (tbBlockOp tb (tbSplitEquiv g))⟫_ℂ
  rw [tbSplitEquiv.symm.inner_map_eq_flip, ← tbSplitEquiv.inner_map_eq_flip]
  simp only [LinearIsometryEquiv.symm_symm]
  exact (ContinuousLinearMap.eq_adjoint_iff (tbBlockOp tb) (tbBlockOp tb)).mp
    (ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_tbBlockOp tb)).symm
    (tbSplitEquiv f) (tbSplitEquiv g)

/-- General `N`-site quadratic eigenvalue pencil `(Θ λ² + Hsys λ + I_N) ψ = 0` (`eq860`), with
companion generalized eigenvalue matrices `A` and `B` (`eq890`, `eq975`). -/
@[ext]
structure QuadraticPencil (N : ℕ) where
  /-- Quadratic lead-coupling matrix `Θ̂ = I_N - P H Q H P / W²` (`eq860` corrected). -/
  thetaMat : Matrix (Fin N) (Fin N) ℂ
  /-- Scaled system Hamiltonian `H_sys = P H P / W` (`eq860`). -/
  hSys : Matrix (Fin N) (Fin N) ℂ
  /-- Symmetry of `Θ̂`. -/
  thetaMat_symm : thetaMat.IsSymm
  /-- Symmetry of `H_sys`. -/
  hSys_symm : hSys.IsSymm

namespace QuadraticPencil

variable {N : ℕ}

/-- Matrix polynomial `P(λ) = Θ̂ λ² + H_sys λ + I_N` (`eq860`). -/
def eval (qp : QuadraticPencil N) (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  lam ^ 2 • qp.thetaMat + lam • qp.hSys + 1

/-- Linearized `2N × 2N` matrix `A = [[0, I_N], [I_N, H_sys]]` (`eq890`). -/
def matA (qp : QuadraticPencil N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 0 1 1 qp.hSys

/-- Linearized `2N × 2N` matrix `B = [[I_N, 0], [0, -Θ̂]]` (`eq890`). -/
def matB (qp : QuadraticPencil N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 1 0 0 (-qp.thetaMat)

/-- Extraction `2N × N` matrix `C = [I_N; 0]` (`eq975`). -/
def matC (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ match i with | Sum.inl r => if r = j then 1 else 0 | Sum.inr _ => 0

/-- Extraction `2N × N` matrix `D = [0; I_N]` (`eqE170a`). -/
def matD (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ match i with | Sum.inl _ => 0 | Sum.inr r => if r = j then 1 else 0

theorem eval_def (qp : QuadraticPencil N) (lam : ℂ) :
    qp.eval lam = lam ^ 2 • qp.thetaMat + lam • qp.hSys + 1 := by rfl

theorem matA_def (qp : QuadraticPencil N) :
    qp.matA = Matrix.fromBlocks 0 1 1 qp.hSys := by rfl

theorem matB_def (qp : QuadraticPencil N) :
    qp.matB = Matrix.fromBlocks 1 0 0 (-qp.thetaMat) := by rfl

theorem matC_def (N : ℕ) :
    matC N = Matrix.of fun i j ↦
      match i with | Sum.inl r => if r = j then 1 else 0 | Sum.inr _ => 0 := by rfl

theorem matD_def (N : ℕ) :
    matD N = Matrix.of fun i j ↦
      match i with | Sum.inl _ => 0 | Sum.inr r => if r = j then 1 else 0 := by rfl

theorem matA_transpose (qp : QuadraticPencil N) : qp.matAᵀ = qp.matA := by
  rw [matA_def, Matrix.fromBlocks_transpose]
  simp [qp.hSys_symm.eq]

theorem matB_transpose (qp : QuadraticPencil N) : qp.matBᵀ = qp.matB := by
  rw [matB_def, Matrix.fromBlocks_transpose]
  simp [qp.thetaMat_symm.eq]

/-- Two-site quadratic pencil induced by `TightBindingImpurity` (`eq850`). -/
def ofTightBinding (tb : TightBindingImpurity) : QuadraticPencil 2 where
  thetaMat := !![(tb.theta : ℂ), 0; 0, (tb.theta : ℂ)]
  hSys := !![(tb.v₀ : ℂ), -(tb.w₁ : ℂ); -(tb.w₁ : ℂ), (tb.v₀ : ℂ)]
  thetaMat_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  hSys_symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem ofTightBinding_thetaMat (tb : TightBindingImpurity) :
    (ofTightBinding tb).thetaMat = !![(tb.theta : ℂ), 0; 0, (tb.theta : ℂ)] := by rfl

theorem ofTightBinding_hSys (tb : TightBindingImpurity) :
    (ofTightBinding tb).hSys = !![(tb.v₀ : ℂ), -(tb.w₁ : ℂ); -(tb.w₁ : ℂ), (tb.v₀ : ℂ)] := by rfl

end QuadraticPencil

end

end Papers.arxiv_2602_14105
