module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
public import Papers.arxiv_2602_19924.SphereFrame
public import Papers.arxiv_2602_19924.Examples
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 6 Concrete Examples and Recovery Calculations (`Examples 1–3`)

This module formalizes Section 6 Examples 1–3 from C. Muñoz-Cabello, T. Nishimura, and
R. Oset Sinha, *Recovery problem of parametrizations from Legendre data* (`arXiv:2602.19924`)
(see `Papers.arxiv-2602.19924.ExamplesSec6Approx` for Examples 4–5):

* **Section 6.1 (Constant mapping)**: Constant maps `f(x) = X₀` are frontals (`constMap_isFrontal`)
  and not pseudo regular frontals for `n ≥ 1`, yet ARE regular frontals via `sphereParam`
  (refuting `_23022026_recovery.tex:1960`); the concentric spheres
  `f_k(x) = X₀ + (1 / (k + 1)) • ν^n(x)` converge pointwise to `X₀`, satisfy Eq. (1) recovery,
  and are singular at `(π/2, 0)` when `n = 2` (refuting `_23022026_recovery.tex:1964, 1968`);
* **Section 6.2 (Cuspidal cross-cap)**: `Reg(f) = Reg(ν) = {y ≠ 0}`, orthonormal frame
  `{ν, μ₁, μ₂}`, Eq. (1) recovery for `y > 0` and all `y ≠ 0`, and erratum for the printed sign
  of `μ₁` and missing `1 / cos θ₁` at `_23022026_recovery.tex:2010, 2015`;
* **Section 6.3 (Cross-cap)**: Orthonormal frame and recovery on `ℝ^2 \ {(0, 0)}`, printed `μ₁`
  sign erratum (`_23022026_recovery.tex:2047`), and witness `(1, 0) ∉ Reg(ν)` (`L2022`).
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Matrix Real

namespace Papers.arxiv_2602_19924

section Helpers

private theorem inner_eq_sum {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u v = ∑ i : Fin m, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm (v i) (u i)

private theorem norm_eq_one_of_inner_sq {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (h : ∑ i : Fin m, (v i) ^ 2 = 1) : ‖v‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq, h]

private theorem fd_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private theorem fd_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y * g y) (f x • g' + g x • f') x := hf.mul hg

private theorem fd_cmul {n : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => c * f y) (c • f') x := hf.const_mul c

private theorem fd_pow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' x) (k : ℕ) :
    HasFDerivAt (fun y => f y ^ k) ((k • f x ^ (k - 1)) • f') x := hf.pow k

private theorem hasFDerivAt_euclid {n m : ℕ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g' : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ j, HasFDerivAt (g j) (g' j) x) :
    HasFDerivAt (fun y => (EuclideanSpace.equiv (Fin m) ℝ).symm (fun j => g j y))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi g')) x :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp x
    (hasFDerivAt_pi.mpr hg)

private theorem fderiv_vec3_apply {n : ℕ} {g₀ g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀' g₁' g₂' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x v : EuclideanSpace ℝ (Fin n)}
    (h₀ : HasFDerivAt g₀ g₀' x) (h₁ : HasFDerivAt g₁ g₁' x) (h₂ : HasFDerivAt g₂ g₂' x) :
    fderiv ℝ (fun y => !₂[g₀ y, g₁ y, g₂ y]) x v = !₂[g₀' v, g₁' v, g₂' v] := by
  have h := hasFDerivAt_euclid (g := fun j y => ![g₀ y, g₁ y, g₂ y] j)
    (g' := fun j => Fin.cases g₀' (Fin.cases g₁' (fun _ => g₂')) j)
    fun j => by fin_cases j <;> simpa using ‹_›
  have heq : (fun y => !₂[g₀ y, g₁ y, g₂ y]) =
      fun y => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun j : Fin 3 => ![g₀ y, g₁ y, g₂ y] j) :=
    rfl
  rw [heq, h.fderiv]
  ext j; fin_cases j <;> rfl

private theorem isGaussMap_of_deriv {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_an : AnalyticOnNhd ℝ ν U)
    (hν_unit : ∀ x ∈ U, ∑ k : Fin (n + 1), (ν x k) ^ 2 = 1)
    (horth : ∀ x ∈ U, ∀ i : Fin n,
      inner ℝ (fderiv ℝ f x (EuclideanSpace.single i 1)) (ν x) = 0) :
    IsGaussMap U f ν := by
  rw [isGaussMap_iff]
  refine ⟨hν_an, fun x hx => norm_eq_one_of_inner_sq (hν_unit x hx), fun x hx v => ?_⟩
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hv, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, real_inner_smul_left, horth x hx i, mul_zero]

private theorem injective_of_minor2 {n : ℕ}
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)) (r₁ r₂ : Fin n)
    (hdet : L (EuclideanSpace.single 0 1) r₁ * L (EuclideanSpace.single 1 1) r₂ -
      L (EuclideanSpace.single 0 1) r₂ * L (EuclideanSpace.single 1 1) r₁ ≠ 0) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hvexp : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hrow : ∀ r, v 0 * L (EuclideanSpace.single 0 1) r +
      v 1 * L (EuclideanSpace.single 1 1) r = 0 := fun r => by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin n) => w r) hv
    rw [hvexp] at this
    simpa [map_add, map_smul, smul_eq_mul] using this
  have h1 := hrow r₁; have h2 := hrow r₂
  have hv0 : v 0 = 0 := by
    have hm : (L (EuclideanSpace.single 0 1) r₁ * L (EuclideanSpace.single 1 1) r₂ -
        L (EuclideanSpace.single 0 1) r₂ * L (EuclideanSpace.single 1 1) r₁) * v 0 = 0 := by
      linear_combination L (EuclideanSpace.single 1 1) r₂ * h1 -
        L (EuclideanSpace.single 1 1) r₁ * h2
    exact (mul_eq_zero.mp hm).resolve_left hdet
  have hv1 : v 1 = 0 := by
    have hm : (L (EuclideanSpace.single 0 1) r₁ * L (EuclideanSpace.single 1 1) r₂ -
        L (EuclideanSpace.single 0 1) r₂ * L (EuclideanSpace.single 1 1) r₁) * v 1 = 0 := by
      linear_combination L (EuclideanSpace.single 0 1) r₁ * h2 -
        L (EuclideanSpace.single 0 1) r₂ * h1
    exact (mul_eq_zero.mp hm).resolve_left hdet
  ext i; fin_cases i <;> assumption

private theorem not_injective_of_partial_zero {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (h0 : L (EuclideanSpace.single i 1) = 0) :
    ¬ Function.Injective L := by
  intro hinj
  have hne : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h; have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) => v i) h; simp at this
  exact hne (hinj (h0.trans L.map_zero.symm))

private theorem ratio_deriv_zero_of_fderiv_zero {n : ℕ}
    {g r h : EuclideanSpace ℝ (Fin n) → ℝ} {p v : EuclideanSpace ℝ (Fin n)}
    (hr : DifferentiableAt ℝ r p) (hh : DifferentiableAt ℝ h p)
    (hgr : ∀ q, g q = r q * h q)
    (hdg : fderiv ℝ g p v = 0) (hdh : fderiv ℝ h p v = 0) (hp : h p ≠ 0) :
    fderiv ℝ r p v = 0 := by
  have hmul := fd_mul hr.hasFDerivAt hh.hasFDerivAt
  have heq : (fun q => r q * h q) = g := funext fun q => (hgr q).symm
  rw [heq] at hmul
  have hval := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hmul.fderiv
  simp only [add_apply, smul_apply, smul_eq_mul] at hval
  rw [hdg, hdh, mul_zero, zero_add] at hval
  exact (mul_eq_zero.mp hval.symm).resolve_left hp

private theorem coord_fderiv_eq_zero_of_fderiv_eq_zero {n m : ℕ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p v : EuclideanSpace ℝ (Fin n)} (hν : DifferentiableAt ℝ ν p)
    (hd : fderiv ℝ ν p v = 0) (k : Fin m) :
    fderiv ℝ (fun q => ν q k) p v = 0 := by
  have hp : HasFDerivAt (fun q => ν q k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ ν p)) p := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hν.hasFDerivAt
  rw [hp.fderiv]; simp [hd]

private theorem coord_differentiableAt {n m : ℕ}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin n)} (hν : DifferentiableAt ℝ ν p) (k : Fin m) :
    DifferentiableAt ℝ (fun q => ν q k) p := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp p hν

private theorem injective_of_coord_ratios
    {ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 2)} (hν : DifferentiableAt ℝ ν p)
    (hkill : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun q => ν q 0) p v = 0 →
      fderiv ℝ (fun q => ν q 1) p v = 0 →
      fderiv ℝ (fun q => ν q 2) p v = 0 → v 0 = 0 ∧ v 1 = 0) :
    Function.Injective (fderiv ℝ ν p) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  obtain ⟨hv0, hv1⟩ := hkill v
    (coord_fderiv_eq_zero_of_fderiv_eq_zero hν hv 0)
    (coord_fderiv_eq_zero_of_fderiv_eq_zero hν hv 1)
    (coord_fderiv_eq_zero_of_fderiv_eq_zero hν hv 2)
  ext i; fin_cases i <;> assumption

private theorem sphereParam_regularSet_dense (n : ℕ) :
    Set.univ ⊆ closure (regularSet Set.univ (sphereParam n)) := by
  intro θ _
  let δ : ℕ → ℝ := fun k => min (1 / ((k : ℝ) + 1)) (Real.pi / 4)
  let θSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
    (EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun j => if Real.cos (θ j) ≠ 0 then θ j else θ j + δ k)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => lt_min (by positivity) (by positivity)
  have hδ_lt : ∀ k : ℕ, δ k < Real.pi := fun k =>
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hmem : ∀ k : ℕ, θSeq k ∈ regularSet Set.univ (sphereParam n) := by
    intro k
    rw [mem_regularSet_sphereParam_iff]
    intro j _
    change Real.cos (if Real.cos (θ j) ≠ 0 then θ j else θ j + δ k) ≠ 0
    split_ifs with hcos
    · exact hcos
    · rw [not_ne_iff] at hcos
      rw [Real.cos_add, hcos, zero_mul, zero_sub, neg_ne_zero]
      have hsin2 : Real.sin (θ j) ^ 2 = 1 := by
        have h := Real.sin_sq_add_cos_sq (θ j)
        rw [hcos, zero_pow two_ne_zero, add_zero] at h
        exact h
      have hsin_ne : Real.sin (θ j) ≠ 0 := fun hs => by
        rw [hs, zero_pow two_ne_zero] at hsin2
        exact zero_ne_one hsin2
      exact mul_ne_zero hsin_ne (Real.sin_pos_of_pos_of_lt_pi (hδ_pos k) (hδ_lt k)).ne'
  have htend_fn : Tendsto
      (fun k (j : Fin n) => if Real.cos (θ j) ≠ 0 then θ j else θ j + δ k)
      atTop (𝓝 fun j => θ j) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hcos : Real.cos (θ j) ≠ 0
    · simp [hcos]
    · simp only [hcos, ↓reduceIte]
      have hδ0 : Tendsto δ atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat
          (fun k => (hδ_pos k).le) (fun k => min_le_left _ _)
      simpa using tendsto_const_nhds.add hδ0
  have htend : Tendsto θSeq atTop (𝓝 θ) := by
    have hθ_eq : (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => θ j) = θ := by ext j; rfl
    have hcomp :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt.tendsto.comp htend_fn
    rwa [hθ_eq] at hcomp
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

private theorem partial0_zero_of_const_in_first_y0 {x : ℝ}
    {ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hν : DifferentiableAt ℝ ν !₂[x, 0])
    (hconst : ∀ s : ℝ, ν !₂[s, 0] = ν !₂[0, 0]) :
    fderiv ℝ ν !₂[x, 0] (EuclideanSpace.single 0 1) = 0 := by
  have hline : HasDerivAt (fun s : ℝ => !₂[s, (0 : ℝ)])
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    have heq : (fun s : ℝ => !₂[s, (0 : ℝ)]) =
        fun s : ℝ => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext s i; fin_cases i <;> simp
    rw [heq]; simpa using (hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
  have hd : HasDerivAt (fun s : ℝ => ν !₂[s, 0])
      (fderiv ℝ ν !₂[x, 0] (EuclideanSpace.single 0 1)) x := by
    simpa [Function.comp_def] using hν.hasFDerivAt.comp_hasDerivAt x hline
  have hc : HasDerivAt (fun s : ℝ => ν !₂[s, 0]) 0 x :=
    (hasDerivAt_const x (ν !₂[0, 0])).congr_of_eventuallyEq (Eventually.of_forall hconst)
  exact hd.unique hc

private theorem orthonormal_scaled_basis3 {v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    {sA sE : ℝ} (hsA : 0 < sA) (hsE : 0 < sE)
    (hn0 : inner ℝ v₀ v₀ = sE ^ 2)
    (hn1 : inner ℝ v₁ v₁ = sA ^ 2 * sE ^ 2)
    (hn2 : inner ℝ v₂ v₂ = sA ^ 2)
    (h01 : inner ℝ v₀ v₁ = 0) (h02 : inner ℝ v₀ v₂ = 0) (h12 : inner ℝ v₁ v₂ = 0) :
    Orthonormal ℝ ![(1 / sE) • v₀, (1 / (sA * sE)) • v₁, (1 / sA) • v₂] := by
  have h10 : inner ℝ v₁ v₀ = 0 := by rw [real_inner_comm, h01]
  have h20 : inner ℝ v₂ v₀ = 0 := by rw [real_inner_comm, h02]
  have h21 : inner ℝ v₂ v₁ = 0 := by rw [real_inner_comm, h12]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    rw [real_inner_smul_left, real_inner_smul_right]
  all_goals first
    | (rw [hn0]; field_simp)
    | (rw [hn1]; field_simp)
    | (rw [hn2]; field_simp)
    | (rw [h01]; simp) | (rw [h02]; simp) | (rw [h10]; simp)
    | (rw [h12]; simp) | (rw [h20]; simp) | (rw [h21]; simp)

end Helpers

/-! ## Section 6.1: Constant Mapping and Concentric Spheres -/

section Sec6_Constant

/-- The constant mapping `f(x) = X₀` from `ℝ^n` to `ℝ^{n+1}` (`_23022026_recovery.tex:1958`). -/
def constMap (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (_ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  X₀

/-- Evaluation of `constMap`. -/
@[simp]
theorem constMap_apply (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    constMap n X₀ x = X₀ := by rfl

/-- **Section 6.1**: Every constant mapping `constMap n X₀` is a frontal on `ℝ^n`. -/
theorem constMap_isFrontal (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    IsFrontal Set.univ (constMap n X₀) := by
  rw [isFrontal_iff]
  refine ⟨analyticOnNhd_const, fun _ => EuclideanSpace.single 0 1, ?_⟩
  rw [isGaussMap_iff]
  refine ⟨analyticOnNhd_const, fun _ _ => by simp, fun x _ v => ?_⟩
  have h0 : fderiv ℝ (constMap n X₀) x = 0 := fderiv_const_apply X₀
  rw [h0, zero_apply, inner_zero_left]

/-- **Section 6.1**: For `n ≥ 1`, `constMap n X₀` is not a pseudo regular frontal, since its
regular locus is empty. -/
theorem constMap_not_isPseudoRegularFrontal {n : ℕ} (hn : 0 < n)
    (X₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    ¬ IsPseudoRegularFrontal Set.univ (constMap n X₀) := by
  rw [isPseudoRegularFrontal_iff]
  rintro ⟨_, hprf⟩
  rw [isPseudoRegularFrontalWith_iff] at hprf
  have hreg_empty : regularSet Set.univ (constMap n X₀) = ∅ := by
    ext x
    simp only [mem_regularSet_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
    refine not_injective_of_partial_zero (fderiv ℝ (constMap n X₀) x) ⟨0, hn⟩ ?_
    have h0 : fderiv ℝ (constMap n X₀) x = 0 := fderiv_const_apply X₀
    rw [h0, zero_apply]
  rw [hreg_empty, closure_empty] at hprf
  exact hprf.2.1 (mem_univ 0)

/-- **Section 6.1 erratum (`n = 1`)**: Under Definition 3, `constMap 1 X₀` IS a regular frontal on
`ℝ` with Gauss map `ν(x) = (cos x, sin x)` (`sphereParam 1`), refuting
`_23022026_recovery.tex:1960`. -/
theorem constMap_isRegularFrontal_n1 (X₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRegularFrontal Set.univ (constMap 1 X₀) := by
  rw [isRegularFrontal_iff]
  refine ⟨sphereParam 1, ?_⟩
  rw [isRegularFrontalWith_iff, isGaussMap_iff]
  refine ⟨analyticOnNhd_const,
    ⟨analyticOnNhd_sphereParam 1, fun x _ => norm_sphereParam 1 x, fun x _ v => ?_⟩, ?_⟩
  · have h0 : fderiv ℝ (constMap 1 X₀) x = 0 := fderiv_const_apply X₀
    rw [h0, zero_apply, inner_zero_left]
  · intro x _
    exact subset_closure ((mem_regularSet_sphereParam_iff 1 x).mpr fun j hj => by omega)

/-- **Section 6.1 erratum (general `n`)**: Under Definition 3, `constMap n X₀` is a regular frontal
on `ℝ^n` for every `n` via `sphereParam n`, refuting `_23022026_recovery.tex:1960`. -/
theorem constMap_isRegularFrontal (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    IsRegularFrontal Set.univ (constMap n X₀) := by
  rw [isRegularFrontal_iff]
  refine ⟨sphereParam n, ?_⟩
  rw [isRegularFrontalWith_iff, isGaussMap_iff]
  refine ⟨analyticOnNhd_const,
    ⟨analyticOnNhd_sphereParam n, fun x _ => norm_sphereParam n x, fun x _ v => ?_⟩,
    sphereParam_regularSet_dense n⟩
  have h0 : fderiv ℝ (constMap n X₀) x = 0 := fderiv_const_apply X₀
  rw [h0, zero_apply, inner_zero_left]

/-- Sequence of concentric spheres `f_k(x) = X₀ + (1 / (k + 1)) • ν^n(x)` approximating
`constMap n X₀` (`_23022026_recovery.tex:1963`). -/
def constApprox (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  X₀ + (1 / ((k : ℝ) + 1)) • sphereParam n θ

/-- Evaluation of `constApprox`. -/
@[simp]
theorem constApprox_apply (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    constApprox n X₀ k θ = X₀ + (1 / ((k : ℝ) + 1)) • sphereParam n θ := by rfl

/-- **Section 6.1**: `constApprox n X₀ k` converges pointwise to `X₀` as `k → ∞`. -/
theorem constApprox_tendsto (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (θ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k : ℕ => constApprox n X₀ k θ) atTop (𝓝 X₀) := by
  have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) • sphereParam n θ) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := sphereParam n θ))
  simpa [constApprox] using tendsto_const_nhds.add h0

private theorem constApprox_analytic (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    AnalyticOnNhd ℝ (constApprox n X₀ k) Set.univ := by
  have heq : constApprox n X₀ k =
      fun θ => X₀ + (1 / ((k : ℝ) + 1)) • sphereParam n θ := funext (constApprox_apply n X₀ k)
  rw [heq]
  exact analyticOnNhd_const.add (analyticOnNhd_const.smul (analyticOnNhd_sphereParam n))

private theorem constApprox_fderiv (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (constApprox n X₀ k) θ =
      (1 / ((k : ℝ) + 1)) • fderiv ℝ (sphereParam n) θ := by
  have h : HasFDerivAt (fun x => X₀ + (1 / ((k : ℝ) + 1)) • sphereParam n x)
      (0 + (1 / ((k : ℝ) + 1)) • fderiv ℝ (sphereParam n) θ) θ :=
    (hasFDerivAt_const X₀ θ).add
      (((differentiable_sphereParam n θ).hasFDerivAt).const_smul (1 / ((k : ℝ) + 1)))
  rw [zero_add] at h
  have heq : constApprox n X₀ k =
      fun x => X₀ + (1 / ((k : ℝ) + 1)) • sphereParam n x := funext (constApprox_apply n X₀ k)
  rw [heq, h.fderiv]

/-- **Section 6.1**: `sphereParam n` is a Gauss map of `constApprox n X₀ k` on `ℝ^n`. -/
theorem constApprox_isGaussMap (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    IsGaussMap Set.univ (constApprox n X₀ k) (sphereParam n) := by
  refine isGaussMap_of_deriv (analyticOnNhd_sphereParam n) (fun θ _ => ?_) (fun θ _ i => ?_)
  · rw [← EuclideanSpace.real_norm_sq_eq, norm_sphereParam, one_pow]
  · rw [constApprox_fderiv, smul_apply, real_inner_smul_left,
      ← sphereDeriv_def, real_inner_comm, inner_sphereParam_sphereDeriv_eq_zero, mul_zero]

/-- **Section 6.1**: `constApprox n X₀ k` is a regular frontal on `ℝ^n` for every `n` and `k`. -/
theorem constApprox_isRegularFrontal (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    IsRegularFrontal Set.univ (constApprox n X₀ k) := by
  rw [isRegularFrontal_iff]
  refine ⟨sphereParam n, ?_⟩
  rw [isRegularFrontalWith_iff]
  exact ⟨constApprox_analytic n X₀ k, constApprox_isGaussMap n X₀ k,
    sphereParam_regularSet_dense n⟩

/-- **Section 6.1 erratum (`n = 2`)**: At `θ = (π/2, 0)`, neither `constApprox 2 X₀ k` nor
`sphereParam 2` is regular, refuting `Reg(f_k) = ℝ^n` and `Reg(ν_k) = ℝ^n` at
`_23022026_recovery.tex:1964, 1968`. -/
theorem constApprox_not_regular_everywhere_n2 (X₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    !₂[Real.pi / 2, (0 : ℝ)] ∉ regularSet Set.univ (constApprox 2 X₀ k) ∧
      !₂[Real.pi / 2, (0 : ℝ)] ∉ regularSet Set.univ (sphereParam 2) := by
  set θ : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi / 2, (0 : ℝ)]
  have hν_not : θ ∉ regularSet Set.univ (sphereParam 2) := by
    rw [mem_regularSet_sphereParam_iff]
    push Not
    exact ⟨0, by decide, by simp [θ, Real.cos_pi_div_two]⟩
  refine ⟨?_, hν_not⟩
  rw [mem_regularSet_iff]
  rintro ⟨_, hinj⟩
  have hderiv0 : sphereDeriv 2 1 θ = 0 := by
    rw [← norm_eq_zero, norm_sphereDeriv]
    have hfilt : (Finset.univ.filter (fun j : Fin 2 => j < 1)) = {0} := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.prod_singleton]
    simp [θ, Real.cos_pi_div_two]
  refine not_injective_of_partial_zero (fderiv ℝ (constApprox 2 X₀ k) θ) 1 ?_ hinj
  rw [constApprox_fderiv, smul_apply, ← sphereDeriv_def, hderiv0, smul_zero]

/-- **Section 6.1 (`n = 1` recovery)**: Exact recovery `a_k ν + b₁ μ₁ = f_k` for `n = 1`. -/
theorem constApprox_recovery_n1 (X₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let ν := sphereParam 1
    let μ₁ := sphereDeriv 1 0
    let a := inner ℝ X₀ (ν x) + 1 / ((k : ℝ) + 1)
    let b₁ := inner ℝ X₀ (μ₁ x)
    a • ν x + b₁ • μ₁ x = constApprox 1 X₀ k x := by
  have hν := sphereParam_one x
  have hμ0 : sphereDeriv 1 0 x 0 = -Real.sin (x 0) := by
    have h := sphereDeriv_snoc_last_zero 0
      ((EuclideanSpace.equiv (Fin 0) ℝ).symm (Fin.elim0)) (x 0)
    have hs : snoc ((EuclideanSpace.equiv (Fin 0) ℝ).symm Fin.elim0) (x 0) = x := by
      ext i; fin_cases i; exact snoc_last _ _
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hs, h0] at h
    simpa using h
  have hμ1 : sphereDeriv 1 0 x 1 = Real.cos (x 0) := by
    have h := sphereDeriv_snoc_last_one 0
      ((EuclideanSpace.equiv (Fin 0) ℝ).symm (Fin.elim0)) (x 0)
    have hs : snoc ((EuclideanSpace.equiv (Fin 0) ℝ).symm Fin.elim0) (x 0) = x := by
      ext i; fin_cases i; exact snoc_last _ _
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hs, h0] at h
    simpa using h
  ext j
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [constApprox_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum,
      Fin.sum_univ_two, Fin.isValue, hν.1, hν.2, hμ0, hμ1]
    have hc := Real.cos_sq_add_sin_sq (x 0)
    linear_combination X₀ 0 * hc
  · simp only [constApprox_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum,
      Fin.sum_univ_two, Fin.isValue, hν.1, hν.2, hμ0, hμ1]
    have hc := Real.cos_sq_add_sin_sq (x 0)
    linear_combination X₀ 1 * hc

/-- **Section 6.1 (general `n` recovery)**: At every regular point `θ ∈ Reg(ν^n)`,
`a_k(θ) ν^n(θ) + ∑ i, b_i(θ) μ̂_i(θ) = constApprox n X₀ k θ`. -/
theorem constApprox_recovery (n : ℕ) (X₀ : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ regularSet Set.univ (sphereParam n)) :
    (inner ℝ X₀ (sphereParam n θ) + 1 / ((k : ℝ) + 1)) • sphereParam n θ +
      ∑ i : Fin n, inner ℝ X₀ (sphereUnitDeriv n i θ) • sphereUnitDeriv n i θ =
      constApprox n X₀ k θ := by
  have hexp := eq_sum_sphereFrame hθ X₀
  rw [add_smul, add_assoc]
  conv_lhs =>
    arg 2; rw [add_comm]
  rw [← add_assoc, ← hexp, constApprox_apply]

end Sec6_Constant

/-! ## Section 6.2: Cuspidal Cross-Cap -/

section Sec6_CuspidalCrosscap

/-- Height function `a(x, y) = -3 x y^3 / √(9 x^2 y^2 + 4 y^6 + 4)` of `cuspidalCrosscapMap`
(`_23022026_recovery.tex:1988`). -/
def cuspidalCrosscapHeight (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(3 * p 0 * p 1 ^ 3) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)

/-- Evaluation of `cuspidalCrosscapHeight`. -/
@[simp]
theorem cuspidalCrosscapHeight_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapHeight p =
      -(3 * p 0 * p 1 ^ 3) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4) := by rfl

/-- `heightFunction cuspidalCrosscapMap cuspidalCrosscapNu = cuspidalCrosscapHeight`. -/
theorem cuspidalCrosscapHeight_eq (p : EuclideanSpace ℝ (Fin 2)) :
    heightFunction cuspidalCrosscapMap cuspidalCrosscapNu p = cuspidalCrosscapHeight p := by
  rw [heightFunction_apply, inner_eq_sum, Fin.sum_univ_three]
  simp only [cuspidalCrosscapMap_apply, cuspidalCrosscapNu_apply, cuspidalCrosscapHeight_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Corrected first orthonormal tangent vector `μ₁` for the cuspidal cross-cap
(`+` sign; `_23022026_recovery.tex:2010` prints `-`). -/
def cuspidalCrosscapMu1 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let A := 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6
  let s := √A * √(A + 4)
  !₂[(4 * p 1 ^ 3) / s, (6 * p 0 * p 1) / s, A / s]

/-- Evaluation of `cuspidalCrosscapMu1`. -/
@[simp]
theorem cuspidalCrosscapMu1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapMu1 p =
      let A := 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6
      let s := √A * √(A + 4)
      !₂[(4 * p 1 ^ 3) / s, (6 * p 0 * p 1) / s, A / s] := by rfl

/-- Literal printed `μ₁` at `_23022026_recovery.tex:2010` with the spurious `-` sign. -/
def cuspidalCrosscapMu1Printed (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  -cuspidalCrosscapMu1 p

/-- Second orthonormal tangent vector `μ₂` for the cuspidal cross-cap
(`_23022026_recovery.tex:2012`). -/
def cuspidalCrosscapMu2 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let sA := √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6)
  !₂[(3 * p 0 * p 1) / sA, (-2 * p 1 ^ 3) / sA, 0]

/-- Evaluation of `cuspidalCrosscapMu2`. -/
@[simp]
theorem cuspidalCrosscapMu2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapMu2 p =
      let sA := √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6)
      !₂[(3 * p 0 * p 1) / sA, (-2 * p 1 ^ 3) / sA, 0] := by rfl

/-- `cos θ₁` for the cuspidal cross-cap (`_23022026_recovery.tex:1992`). -/
def cuspidalCrosscapCosTheta1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √((9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) / (9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4))

/-- Evaluation of `cuspidalCrosscapCosTheta1`. -/
@[simp]
theorem cuspidalCrosscapCosTheta1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapCosTheta1 p =
      √((9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) /
        (9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)) := by rfl

/-- Printed coefficient `b₁` (`_23022026_recovery.tex:2006`, valid for `y > 0`). -/
def cuspidalCrosscapB1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 * p 1 ^ 2 * (9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 10)) /
    (√(9 * p 0 ^ 2 + 4 * p 1 ^ 4) * √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4))

/-- Evaluation of `cuspidalCrosscapB1`. -/
@[simp]
theorem cuspidalCrosscapB1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapB1 p =
      (p 0 * p 1 ^ 2 * (9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 10)) /
        (√(9 * p 0 ^ 2 + 4 * p 1 ^ 4) * √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)) := by rfl

/-- Signed coefficient `b₁` valid for all `y ≠ 0` (`= sgn(y) * cuspidalCrosscapB1`). -/
def cuspidalCrosscapB1Signed (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 * p 1 ^ 3 * (9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 10)) /
    (√(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) * √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4))

/-- Evaluation of `cuspidalCrosscapB1Signed`. -/
@[simp]
theorem cuspidalCrosscapB1Signed_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapB1Signed p =
      (p 0 * p 1 ^ 3 * (9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 10)) /
        (√(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) *
          √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)) := by rfl

/-- Coefficient `b₂` for the cuspidal cross-cap (`_23022026_recovery.tex:2006`). -/
def cuspidalCrosscapB2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 * p 0 ^ 2 * p 1 - 2 * p 1 ^ 5) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4)

/-- Evaluation of `cuspidalCrosscapB2`. -/
@[simp]
theorem cuspidalCrosscapB2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    cuspidalCrosscapB2 p =
      (3 * p 0 ^ 2 * p 1 - 2 * p 1 ^ 5) / √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4) := by rfl

/-- **Section 6.2**: `Reg(cuspidalCrosscapMap) = { (x, y) | y ≠ 0 }`
(`_23022026_recovery.tex:1985`). -/
theorem cuspidalCrosscapMap_regularSet :
    regularSet Set.univ cuspidalCrosscapMap = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≠ 0} := by
  have hfd : ∀ p v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ cuspidalCrosscapMap p v =
        !₂[v 0, 2 * p 1 * v 1, p 1 ^ 3 * v 0 + 3 * p 0 * p 1 ^ 2 * v 1] := by
    intro p v
    have hx := fd_coord (0 : Fin 2) p; have hy := fd_coord (1 : Fin 2) p
    rw [show cuspidalCrosscapMap = fun q : EuclideanSpace ℝ (Fin 2) =>
        !₂[q 0, q 1 ^ 2, q 0 * q 1 ^ 3] from funext cuspidalCrosscapMap_apply,
      fderiv_vec3_apply hx (fd_pow hy 2) (fd_mul hx (fd_pow hy 3))]
    ext j; fin_cases j
    · simp
    · simp
    · simp; ring
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hinj hy0
    refine not_injective_of_partial_zero (fderiv ℝ cuspidalCrosscapMap p) 1 ?_ hinj
    rw [hfd]; ext j; fin_cases j <;> simp [hy0]
  · intro hy
    refine injective_of_minor2 (fderiv ℝ cuspidalCrosscapMap p) 0 1 ?_
    rw [hfd, hfd]
    simpa using mul_ne_zero two_ne_zero hy

/-- **Section 6.2**: `Reg(cuspidalCrosscapNu) = { (x, y) | y ≠ 0 }`
(`_23022026_recovery.tex:1985`). -/
theorem cuspidalCrosscapNu_regularSet :
    regularSet Set.univ cuspidalCrosscapNu = {p : EuclideanSpace ℝ (Fin 2) | p 1 ≠ 0} := by
  have hν_an := cuspidalCrosscapNu_isGaussMap; rw [isGaussMap_iff] at hν_an
  ext p; rw [mem_regularSet_iff]; simp only [mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hinj hy0
    have hpeq : !₂[p 0, 0] = p := by ext i; fin_cases i <;> simp [hy0]
    have hconst : ∀ s : ℝ, cuspidalCrosscapNu !₂[s, 0] = cuspidalCrosscapNu !₂[0, 0] := by
      intro s; ext i; fin_cases i <;> simp [cuspidalCrosscapNu_apply]
    refine not_injective_of_partial_zero (fderiv ℝ cuspidalCrosscapNu p) 0 ?_ hinj
    rw [← hpeq]
    exact partial0_zero_of_const_in_first_y0
      (hpeq ▸ (hν_an.1 p trivial).differentiableAt) hconst
  · intro hq
    have hdiff := (hν_an.1 p trivial).differentiableAt
    refine injective_of_coord_ratios hdiff fun v hd0 hd1 hd2 => ?_
    have h2_ne : cuspidalCrosscapNu p 2 ≠ 0 := by
      simp only [cuspidalCrosscapNu_apply, Matrix.cons_val]
      exact div_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2_diff := coord_differentiableAt hdiff 2
    have hqx := fd_coord (0 : Fin 2) p; have hqy := fd_coord (1 : Fin 2) p
    have hr0 := (fd_pow hqy 3).neg
    have hdr0 := ratio_deriv_zero_of_fderiv_zero hr0.differentiableAt h2_diff
      (fun r => by simp [cuspidalCrosscapNu_apply]; ring) hd0 hd2 h2_ne
    rw [hr0.fderiv] at hdr0
    have hv1 : v 1 = 0 := by
      simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
        EuclideanSpace.coe_proj] at hdr0
      norm_num at hdr0
      exact hdr0.resolve_left hq
    have hr1 := fd_cmul (-(3 / 2 : ℝ)) (fd_mul hqx hqy)
    have hdr1 := ratio_deriv_zero_of_fderiv_zero hr1.differentiableAt h2_diff
      (fun r => by simp [cuspidalCrosscapNu_apply]; ring) hd1 hd2 h2_ne
    rw [hr1.fderiv] at hdr1
    have hv0 : v 0 = 0 := by
      simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj, hv1, mul_zero,
        zero_add] at hdr1
      have hzero : p 1 * v 0 = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_left hq
    exact ⟨hv0, hv1⟩

/-- **Section 6.2**: `{ν, μ₁, μ₂}` is an orthonormal basis on `{y ≠ 0}`. -/
theorem cuspidalCrosscap_orthonormal {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ≠ 0) :
    Orthonormal ℝ ![cuspidalCrosscapNu p, cuspidalCrosscapMu1 p, cuspidalCrosscapMu2 p] := by
  set A := 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6
  set E := A + 4
  have hA : 0 < A := by
    have : 0 < p 1 ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hp) 3
    positivity
  have hE : 0 < E := by positivity
  set v₀ : EuclideanSpace ℝ (Fin 3) := !₂[-2 * p 1 ^ 3, -3 * p 0 * p 1, 2]
  set v₁ : EuclideanSpace ℝ (Fin 3) := !₂[4 * p 1 ^ 3, 6 * p 0 * p 1, A]
  set v₂ : EuclideanSpace ℝ (Fin 3) := !₂[3 * p 0 * p 1, -2 * p 1 ^ 3, 0]
  have horth := orthonormal_scaled_basis3 (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)
    (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hE)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hE.le]; simp [v₀, E, A]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hA.le, Real.sq_sqrt hE.le]
        simp [v₁, E, A]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hA.le]; simp [v₂, A]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₁, A]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₂]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₁, v₂]; ring)
  have heq : ![cuspidalCrosscapNu p, cuspidalCrosscapMu1 p, cuspidalCrosscapMu2 p] =
      ![(1 / √E) • v₀, (1 / (√A * √E)) • v₁, (1 / √A) • v₂] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [cuspidalCrosscapNu_apply, cuspidalCrosscapMu1_apply, cuspidalCrosscapMu2_apply,
        v₀, v₁, v₂, A, E, div_eq_inv_mul, mul_comm]
  rwa [heq]

/-- **Section 6.2 (Eq. (1) recovery for all `y ≠ 0`)**:
`a ν + b₁_signed μ₁ + (b₂ / cos θ₁) μ₂ = f`. -/
theorem cuspidalCrosscap_recovery_eq1_signed {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 ≠ 0) :
    cuspidalCrosscapHeight p • cuspidalCrosscapNu p +
      cuspidalCrosscapB1Signed p • cuspidalCrosscapMu1 p +
      (cuspidalCrosscapB2 p / cuspidalCrosscapCosTheta1 p) • cuspidalCrosscapMu2 p =
      cuspidalCrosscapMap p := by
  set A := 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6
  set E := A + 4
  have hA : 0 < A := by
    have : 0 < p 1 ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hp) 3
    positivity
  have hE : 0 < E := by positivity
  have hsA : √A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsE : √E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have hcos : cuspidalCrosscapCosTheta1 p = √A / √E := by
    rw [cuspidalCrosscapCosTheta1_apply, Real.sqrt_div hA.le]
  dsimp [A, E] at hA hE hsA hsE hcos
  ext k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalCrosscapHeight_apply,
      cuspidalCrosscapNu_apply, cuspidalCrosscapB1Signed_apply, cuspidalCrosscapMu1_apply,
      cuspidalCrosscapB2_apply, cuspidalCrosscapMu2_apply, cuspidalCrosscapMap_apply, hcos,
      Matrix.cons_val_zero]
    generalize h_sA : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) = sA at hsA ⊢
    generalize h_sE : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4) = sE at hsE ⊢
    have hsqA : sA ^ 2 = 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4 := h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hsA, hsE]; rw [hsqA, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalCrosscapHeight_apply,
      cuspidalCrosscapNu_apply, cuspidalCrosscapB1Signed_apply, cuspidalCrosscapMu1_apply,
      cuspidalCrosscapB2_apply, cuspidalCrosscapMu2_apply, cuspidalCrosscapMap_apply, hcos,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    generalize h_sA : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) = sA at hsA ⊢
    generalize h_sE : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4) = sE at hsE ⊢
    have hsqA : sA ^ 2 = 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4 := h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hsA, hsE]; rw [hsqA, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalCrosscapHeight_apply,
      cuspidalCrosscapNu_apply, cuspidalCrosscapB1Signed_apply, cuspidalCrosscapMu1_apply,
      cuspidalCrosscapB2_apply, cuspidalCrosscapMu2_apply, cuspidalCrosscapMap_apply, hcos,
      Matrix.cons_val]
    generalize h_sA : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) = sA at hsA ⊢
    generalize h_sE : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4) = sE at hsE ⊢
    have hsqA : sA ^ 2 = 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4 := h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hsA, hsE]; rw [hsqA, hsqE]; ring

/-- **Section 6.2 (Eq. (1) recovery for `y > 0`)**:
`a ν + b₁ μ₁ + (b₂ / cos θ₁) μ₂ = f`. -/
theorem cuspidalCrosscap_recovery_eq1 {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 1) :
    cuspidalCrosscapHeight p • cuspidalCrosscapNu p +
      cuspidalCrosscapB1 p • cuspidalCrosscapMu1 p +
      (cuspidalCrosscapB2 p / cuspidalCrosscapCosTheta1 p) • cuspidalCrosscapMu2 p =
      cuspidalCrosscapMap p := by
  have hb : cuspidalCrosscapB1 p = cuspidalCrosscapB1Signed p := by
    have hfac : 9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 = p 1 ^ 2 * (9 * p 0 ^ 2 + 4 * p 1 ^ 4) := by
      ring
    have hrt : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6) =
        p 1 * √(9 * p 0 ^ 2 + 4 * p 1 ^ 4) := by
      rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
    rw [cuspidalCrosscapB1_apply, cuspidalCrosscapB1Signed_apply, hrt]
    have hne : √(9 * p 0 ^ 2 + 4 * p 1 ^ 4) ≠ 0 :=
      (Real.sqrt_pos.mpr (by have : 0 < p 1 ^ 4 := pow_pos hp 4; positivity)).ne'
    have hEne : √(9 * p 0 ^ 2 * p 1 ^ 2 + 4 * p 1 ^ 6 + 4) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hp.ne', hne, hEne]
  rw [hb]
  exact cuspidalCrosscap_recovery_eq1_signed hp.ne'

/-- **Section 6.2 erratum**: At `(1, 1)`, the literal printed formula at
`_23022026_recovery.tex:2010, 2015` (with `-μ₁` and unscaled `b₂`) fails to recover `f(1, 1)`. -/
theorem cuspidalCrosscap_erratum_printed_formula :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    cuspidalCrosscapHeight p • cuspidalCrosscapNu p +
      cuspidalCrosscapB1 p • cuspidalCrosscapMu1Printed p +
      cuspidalCrosscapB2 p • cuspidalCrosscapMu2 p ≠ cuspidalCrosscapMap p := by
  intro p h
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cuspidalCrosscapHeight_apply,
    cuspidalCrosscapNu_apply, cuspidalCrosscapB1_apply, cuspidalCrosscapMu1Printed,
    cuspidalCrosscapMu1_apply, PiLp.neg_apply, cuspidalCrosscapB2_apply,
    cuspidalCrosscapMu2_apply, cuspidalCrosscapMap_apply, p, Matrix.cons_val] at h2
  norm_num at h2
  rw [neg_div, neg_mul] at h2
  have hpos : 0 ≤ 3 / √17 * (2 / √17) + 23 / (√13 * √17) * (13 / (√13 * √17)) := by positivity
  linarith

end Sec6_CuspidalCrosscap

/-! ## Section 6.3: Cross-Cap -/

section Sec6_Crosscap

/-- Height function `a(x, y) = -x y^2 / √(x^2 + 4 y^4 + 4 y^2)` of `crosscapMap`
(`_23022026_recovery.tex:2025`). -/
def crosscapHeight (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(p 0 * p 1 ^ 2) / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2)

/-- Evaluation of `crosscapHeight`. -/
@[simp]
theorem crosscapHeight_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crosscapHeight p = -(p 0 * p 1 ^ 2) / √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2) := by rfl

/-- `heightFunction crosscapMap crosscapNu = crosscapHeight`. -/
theorem crosscapHeight_eq (p : EuclideanSpace ℝ (Fin 2)) :
    heightFunction crosscapMap crosscapNu p = crosscapHeight p := by
  rw [heightFunction_apply, inner_eq_sum, Fin.sum_univ_three]
  simp only [crosscapMap_apply, crosscapNu_apply, crosscapHeight_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Corrected first orthonormal tangent vector `μ₁` for the cross-cap
(`+` sign; `_23022026_recovery.tex:2047` prints `-`). -/
def crosscapMu1 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let A := p 0 ^ 2 + 4 * p 1 ^ 4
  let s := √A * √(A + 4 * p 1 ^ 2)
  !₂[(4 * p 1 ^ 3) / s, (2 * p 0 * p 1) / s, A / s]

/-- Evaluation of `crosscapMu1`. -/
@[simp]
theorem crosscapMu1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crosscapMu1 p =
      let A := p 0 ^ 2 + 4 * p 1 ^ 4
      let s := √A * √(A + 4 * p 1 ^ 2)
      !₂[(4 * p 1 ^ 3) / s, (2 * p 0 * p 1) / s, A / s] := by rfl

/-- Literal printed `μ₁` at `_23022026_recovery.tex:2047` with the spurious `-` sign. -/
def crosscapMu1Printed (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  -crosscapMu1 p

/-- Second orthonormal tangent vector `μ₂` for the cross-cap (`_23022026_recovery.tex:2049`). -/
def crosscapMu2 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let sA := √(p 0 ^ 2 + 4 * p 1 ^ 4)
  !₂[p 0 / sA, (-2 * p 1 ^ 2) / sA, 0]

/-- Evaluation of `crosscapMu2`. -/
@[simp]
theorem crosscapMu2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crosscapMu2 p =
      let sA := √(p 0 ^ 2 + 4 * p 1 ^ 4)
      !₂[p 0 / sA, (-2 * p 1 ^ 2) / sA, 0] := by rfl

/-- Coefficient `b₁` for the cross-cap (`_23022026_recovery.tex:2043`). -/
def crosscapB1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 * p 1 * (p 0 ^ 2 + 4 * p 1 ^ 4 + 6 * p 1 ^ 2)) /
    (√(p 0 ^ 2 + 4 * p 1 ^ 4) * √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2))

/-- Evaluation of `crosscapB1`. -/
@[simp]
theorem crosscapB1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crosscapB1 p =
      (p 0 * p 1 * (p 0 ^ 2 + 4 * p 1 ^ 4 + 6 * p 1 ^ 2)) /
        (√(p 0 ^ 2 + 4 * p 1 ^ 4) * √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2)) := by rfl

/-- Coefficient `b₂` for the cross-cap (`_23022026_recovery.tex:2043`, already scaled by
`1 / cos θ₁`). -/
def crosscapB2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 ^ 2 - 2 * p 1 ^ 4) / √(p 0 ^ 2 + 4 * p 1 ^ 4)

/-- Evaluation of `crosscapB2`. -/
@[simp]
theorem crosscapB2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crosscapB2 p = (p 0 ^ 2 - 2 * p 1 ^ 4) / √(p 0 ^ 2 + 4 * p 1 ^ 4) := by rfl

private theorem crosscap_AE_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    0 < p 0 ^ 2 + 4 * p 1 ^ 4 ∧ 0 < p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2 := by
  have hne : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h; push Not at h; apply hp; ext i; fin_cases i <;> simp [h.1, h.2]
  rcases hne with h0 | h1
  · have : 0 < p 0 ^ 2 := sq_pos_of_ne_zero h0
    exact ⟨by positivity, by positivity⟩
  · have : 0 < p 1 ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact pow_pos (sq_pos_of_ne_zero h1) 2
    exact ⟨by positivity, by positivity⟩

/-- **Section 6.3**: `{ν, μ₁, μ₂}` is an orthonormal basis on `ℝ^2 \ {(0, 0)}`. -/
theorem crosscap_orthonormal {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    Orthonormal ℝ ![crosscapNu p, crosscapMu1 p, crosscapMu2 p] := by
  set A := p 0 ^ 2 + 4 * p 1 ^ 4
  set E := A + 4 * p 1 ^ 2
  obtain ⟨hA, hE⟩ := crosscap_AE_pos hp
  set v₀ : EuclideanSpace ℝ (Fin 3) := !₂[-2 * p 1 ^ 2, -p 0, 2 * p 1]
  set v₁ : EuclideanSpace ℝ (Fin 3) := !₂[4 * p 1 ^ 3, 2 * p 0 * p 1, A]
  set v₂ : EuclideanSpace ℝ (Fin 3) := !₂[p 0, -2 * p 1 ^ 2, 0]
  have horth := orthonormal_scaled_basis3 (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)
    (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hE)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hE.le]; simp [v₀]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hA.le, Real.sq_sqrt hE.le]
        simp [v₁]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three, Real.sq_sqrt hA.le]; simp [v₂]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₁]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₀, v₂]; ring)
    (by rw [inner_eq_sum, Fin.sum_univ_three]; simp [v₁, v₂]; ring)
  have heq : ![crosscapNu p, crosscapMu1 p, crosscapMu2 p] =
      ![(1 / √E) • v₀, (1 / (√A * √E)) • v₁, (1 / √A) • v₂] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [crosscapNu_apply, crosscapMu1_apply, crosscapMu2_apply,
        v₀, v₁, v₂, A, E, div_eq_inv_mul, mul_comm]
  rwa [heq]

/-- **Section 6.3**: Recovery identity `a ν + b₁ μ₁ + b₂ μ₂ = f` on `ℝ^2 \ {(0, 0)}`. -/
theorem crosscap_recovery {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    crosscapHeight p • crosscapNu p + crosscapB1 p • crosscapMu1 p +
      crosscapB2 p • crosscapMu2 p = crosscapMap p := by
  set A := p 0 ^ 2 + 4 * p 1 ^ 4
  set E := A + 4 * p 1 ^ 2
  obtain ⟨hA, hE⟩ := crosscap_AE_pos hp
  have hsA : √A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsE : √E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  dsimp [A, E] at hA hE hsA hsE
  ext k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crosscapHeight_apply,
      crosscapNu_apply, crosscapB1_apply, crosscapMu1_apply, crosscapB2_apply,
      crosscapMu2_apply, crosscapMap_apply, Matrix.cons_val_zero]
    generalize h_sA : √(p 0 ^ 2 + 4 * p 1 ^ 4) = sA at hsA ⊢
    generalize h_sE : √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2) = sE at hsE ⊢
    have hsqA : sA ^ 2 = p 0 ^ 2 + 4 * p 1 ^ 4 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2 := h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hsA, hsE]; rw [hsqA, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crosscapHeight_apply,
      crosscapNu_apply, crosscapB1_apply, crosscapMu1_apply, crosscapB2_apply,
      crosscapMu2_apply, crosscapMap_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    generalize h_sA : √(p 0 ^ 2 + 4 * p 1 ^ 4) = sA at hsA ⊢
    generalize h_sE : √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2) = sE at hsE ⊢
    have hsqA : sA ^ 2 = p 0 ^ 2 + 4 * p 1 ^ 4 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2 := h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hsA, hsE]; rw [hsqA, hsqE]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crosscapHeight_apply,
      crosscapNu_apply, crosscapB1_apply, crosscapMu1_apply, crosscapB2_apply,
      crosscapMu2_apply, crosscapMap_apply, Matrix.cons_val]
    generalize h_sA : √(p 0 ^ 2 + 4 * p 1 ^ 4) = sA at hsA ⊢
    generalize h_sE : √(p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2) = sE at hsE ⊢
    have hsqA : sA ^ 2 = p 0 ^ 2 + 4 * p 1 ^ 4 := h_sA ▸ Real.sq_sqrt hA.le
    have hsqE : sE ^ 2 = p 0 ^ 2 + 4 * p 1 ^ 4 + 4 * p 1 ^ 2 := h_sE ▸ Real.sq_sqrt hE.le
    field_simp [hsA, hsE]; rw [hsqA, hsqE]; ring

/-- **Section 6.3 erratum (printed `μ₁`)**: At `(1, 1)`, the printed negative sign in
`_23022026_recovery.tex:2047` fails to recover `f(1, 1)`. -/
theorem crosscap_erratum_printed_formula :
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    crosscapHeight p • crosscapNu p + crosscapB1 p • crosscapMu1Printed p +
      crosscapB2 p • crosscapMu2 p ≠ crosscapMap p := by
  intro p h
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crosscapHeight_apply,
    crosscapNu_apply, crosscapB1_apply, crosscapMu1Printed, crosscapMu1_apply,
    PiLp.neg_apply, crosscapB2_apply, crosscapMu2_apply, crosscapMap_apply,
    p, Matrix.cons_val] at h2
  norm_num at h2
  rw [neg_div, neg_mul] at h2
  have hpos : 0 ≤ 1 / √9 * (2 / √9) + 11 / (√5 * √9) * (5 / (√5 * √9)) := by positivity
  linarith

/-- **Section 6.3 erratum (`Reg(ν)` at `(1, 0)`)**: `(1, 0) ∈ Reg(f)`, yet `(1, 0) ∉ Reg(ν)`
because `ν(x, 0) = (0, -1, 0)` near `(1, 0)`, refuting `Reg(ν) = ℝ^2 \ {(0, 0)}` at
`_23022026_recovery.tex:2022`. -/
theorem crosscap_erratum_regNu_at_one_zero :
    !₂[(1 : ℝ), 0] ∈ regularSet Set.univ crosscapMap ∧
      !₂[(1 : ℝ), 0] ∉ regularSet {p : EuclideanSpace ℝ (Fin 2) | p ≠ 0} crosscapNu := by
  rw [crosscapMap_regularSet, crosscapNu_regularSet]
  refine ⟨?_, by simp⟩
  intro h0
  have h := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
  simp at h

end Sec6_Crosscap

end Papers.arxiv_2602_19924

end
end
