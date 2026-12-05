module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Certified Fidelity
   Susceptibility from Classical Shadows", arXiv:2608.24732, https://arxiv.org/abs/2608.24732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_24732.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-!
# Analytic Perturbative Derivation of Fidelity Susceptibility

This module formalizes Appendix A.1 (`sec:spectral_representation`) and Eqs. (1)–(4) of
Kiran Adhikari, *Certified Fidelity Susceptibility from Classical Shadows* (`arXiv:2608.24732`).

## Main results

* `differentiated_groundState_eq`: differentiating `H(lam)|Ψ₀(lam)⟩ = E₀(lam)|Ψ₀(lam)⟩` yields
  `H_I|Ψ₀⟩ + H|∂Ψ₀⟩ = (∂E₀)|Ψ₀⟩ + E₀|∂Ψ₀⟩` (Eq. (A1)).
* `inner_excited_deriv_groundState`: projecting onto an excited eigenstate `|Ψⱼ⟩` (`j ≠ j₀`) yields
  `⟨Ψⱼ|∂Ψ₀⟩ = -⟨Ψⱼ|H_I|Ψ₀⟩ / (Eⱼ - E₀)` (Eq. (A3)).
* `norm_sq_excitedProj_deriv_eq_fidelitySusceptibility`: `‖P⊥ |∂Ψ₀⟩‖² = χ_F` (Eq. (A5)).
* `neg_second_deriv_log_fidelity_eq_fidelitySusceptibility`:
  `- (d²/dε²) ln |⟨Ψ₀(lam₀)|Ψ₀(lam₀ + ε)⟩| |_{ε=0} = χ_F(lam₀)` (Eq. (3) = Eq. (4)).
-/

public section

namespace Papers.arxiv_2608_24732

open Matrix Filter
open scoped InnerProductSpace BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Differentiating the instantaneous eigenvalue equation `H(lam)|Ψ₀(lam)⟩ = E₀(lam)|Ψ₀(lam)⟩`
gives `H_I|Ψ₀⟩ + H|∂Ψ₀⟩ = (∂E₀)|Ψ₀⟩ + E₀|∂Ψ₀⟩` (Eq. (A1)). -/
theorem differentiated_groundState_eq {H : ℝ → Matrix ι ι ℂ} {E₀ : ℝ → ℝ}
    {ψ₀ : ℝ → EuclideanSpace ℂ ι} {lam₀ : ℝ} {H_I : Matrix ι ι ℂ} {E₀' : ℝ}
    {ψ₀' : EuclideanSpace ℂ ι}
    (heig : ∀ᶠ l in 𝓝 lam₀, toEuclideanCLM (𝕜 := ℂ) (H l) (ψ₀ l) = (E₀ l : ℂ) • ψ₀ l)
    (hH : HasDerivAt H H_I lam₀) (hE : HasDerivAt E₀ E₀' lam₀) (hψ : HasDerivAt ψ₀ ψ₀' lam₀) :
    toEuclideanCLM (𝕜 := ℂ) H_I (ψ₀ lam₀) + toEuclideanCLM (𝕜 := ℂ) (H lam₀) ψ₀' =
      (E₀' : ℂ) • ψ₀ lam₀ + (E₀ lam₀ : ℂ) • ψ₀' := by
  ext i
  have hcoord : ∀ᶠ l in 𝓝 lam₀,
      ∑ k : ι, H l i k * (ψ₀ l).ofLp k = (E₀ l : ℂ) * (ψ₀ l).ofLp i := by
    filter_upwards [heig] with l hl
    have hli := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp i) hl
    simpa only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, PiLp.smul_apply,
      smul_eq_mul] using hli
  have hψ_i : ∀ k : ι, HasDerivAt (fun l => (ψ₀ l).ofLp k) (ψ₀'.ofLp k) lam₀ := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt lam₀ hψ
  have hH_ik : ∀ k : ι, HasDerivAt (fun l => H l i k) (H_I i k) lam₀ := fun k =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hH i) k
  have hL : HasDerivAt (fun l => ∑ k : ι, H l i k * (ψ₀ l).ofLp k)
      (∑ k : ι, (H_I i k * (ψ₀ lam₀).ofLp k + H lam₀ i k * ψ₀'.ofLp k)) lam₀ :=
    HasDerivAt.fun_sum fun k _ => (hH_ik k).mul (hψ_i k)
  have hR : HasDerivAt (fun l => (E₀ l : ℂ) * (ψ₀ l).ofLp i)
      ((E₀' : ℂ) * (ψ₀ lam₀).ofLp i + (E₀ lam₀ : ℂ) * ψ₀'.ofLp i) lam₀ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt lam₀ hE).mul (hψ_i i)
  have heq := hL.unique (hR.congr_of_eventuallyEq hcoord)
  rw [Finset.sum_add_distrib] at heq
  simpa only [PiLp.add_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    PiLp.smul_apply, smul_eq_mul] using heq

/-- Projecting Eq. (A1) onto an excited eigenstate `|Ψⱼ⟩` (`j ≠ j₀`) gives
`⟨Ψⱼ|∂Ψ₀⟩ = -⟨Ψⱼ|H_I|Ψ₀⟩ / (Eⱼ - E₀)` (Eq. (A3)). -/
theorem inner_excited_deriv_groundState {H : ℝ → Matrix ι ι ℂ} {E₀ : ℝ → ℝ}
    {ψ₀ : ℝ → EuclideanSpace ℂ ι} {lam₀ : ℝ} {H_I : Matrix ι ι ℂ} {E₀' : ℝ}
    {ψ₀' : EuclideanSpace ℂ ι} {j₀ : ι} (hH₀ : (H lam₀).IsHermitian)
    (hgap : ∀ j ≠ j₀, groundEnergy hH₀ j₀ < hH₀.eigenvalues j)
    (heig : ∀ᶠ l in 𝓝 lam₀, toEuclideanCLM (𝕜 := ℂ) (H l) (ψ₀ l) = (E₀ l : ℂ) • ψ₀ l)
    (hE₀ : E₀ lam₀ = groundEnergy hH₀ j₀) (hψ₀ : ψ₀ lam₀ = groundState hH₀ j₀)
    (hH : HasDerivAt H H_I lam₀) (hE : HasDerivAt E₀ E₀' lam₀) (hψ : HasDerivAt ψ₀ ψ₀' lam₀)
    {j : ι} (hj : j ≠ j₀) :
    ⟪hH₀.eigenvectorBasis j, ψ₀'⟫_ℂ =
      -⟪hH₀.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) H_I (groundState hH₀ j₀)⟫_ℂ /
        ((hH₀.eigenvalues j - groundEnergy hH₀ j₀ : ℝ) : ℂ) := by
  have hdiff := differentiated_groundState_eq heig hH hE hψ
  have hproj := congrArg (fun v => ⟪hH₀.eigenvectorBasis j, v⟫_ℂ) hdiff
  simp only [inner_add_right, inner_smul_right, hψ₀, hE₀] at hproj
  have horth : ⟪hH₀.eigenvectorBasis j, groundState hH₀ j₀⟫_ℂ = 0 := by
    rw [groundState_eq_eigenvectorBasis]
    exact hH₀.eigenvectorBasis.orthonormal.2 hj
  have hHeig : ⟪hH₀.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) (H lam₀) ψ₀'⟫_ℂ =
      (hH₀.eigenvalues j : ℂ) * ⟪hH₀.eigenvectorBasis j, ψ₀'⟫_ℂ := by
    rw [← inner_toEuclideanCLM_hermitian hH₀, toEuclideanCLM_eigenvectorBasis, inner_smul_left]
    simp only [Complex.conj_ofReal]
  rw [horth, mul_zero, zero_add, hHeig] at hproj
  have hne : ((hH₀.eigenvalues j - groundEnergy hH₀ j₀ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (hgap j hj).ne'
  rw [eq_div_iff hne]
  push_cast
  linear_combination hproj

/-- `‖P⊥ |∂Ψ₀⟩‖² = χ_F` (Eq. (A5)). -/
theorem norm_sq_excitedProj_deriv_eq_fidelitySusceptibility {H : ℝ → Matrix ι ι ℂ} {E₀ : ℝ → ℝ}
    {ψ₀ : ℝ → EuclideanSpace ℂ ι} {lam₀ : ℝ} {H_I : Matrix ι ι ℂ} {E₀' : ℝ}
    {ψ₀' : EuclideanSpace ℂ ι} {j₀ : ι} (hH₀ : (H lam₀).IsHermitian)
    (hgap : ∀ j ≠ j₀, groundEnergy hH₀ j₀ < hH₀.eigenvalues j)
    (heig : ∀ᶠ l in 𝓝 lam₀, toEuclideanCLM (𝕜 := ℂ) (H l) (ψ₀ l) = (E₀ l : ℂ) • ψ₀ l)
    (hE₀ : E₀ lam₀ = groundEnergy hH₀ j₀) (hψ₀ : ψ₀ lam₀ = groundState hH₀ j₀)
    (hH : HasDerivAt H H_I lam₀) (hE : HasDerivAt E₀ E₀' lam₀) (hψ : HasDerivAt ψ₀ ψ₀' lam₀) :
    ‖toEuclideanCLM (𝕜 := ℂ) (excitedProj hH₀ j₀) ψ₀'‖ ^ 2 =
      fidelitySusceptibility hH₀ j₀ H_I := by
  rw [← hH₀.eigenvectorBasis.sum_sq_norm_inner_right
      (toEuclideanCLM (𝕜 := ℂ) (excitedProj hH₀ j₀) ψ₀'),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h0 : ⟪hH₀.eigenvectorBasis j₀, toEuclideanCLM (𝕜 := ℂ) (excitedProj hH₀ j₀) ψ₀'⟫_ℂ = 0 := by
    rw [toEuclideanCLM_excitedProj_apply, inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right, hH₀.eigenvectorBasis.orthonormal.2 (Finset.mem_erase.mp hj).1.symm,
      mul_zero]
  rw [h0, norm_zero, sq, mul_zero, zero_add, fidelitySusceptibility_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
  have hproj_j : ⟪hH₀.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) (excitedProj hH₀ j₀) ψ₀'⟫_ℂ =
      ⟪hH₀.eigenvectorBasis j, ψ₀'⟫_ℂ := by
    rw [toEuclideanCLM_excitedProj_apply, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, orthonormal_iff_ite.mp hH₀.eigenvectorBasis.orthonormal j j]
      simp only [↓reduceIte, mul_one]
    · intro k _ hkj
      rw [inner_smul_right, hH₀.eigenvectorBasis.orthonormal.2 hkj.symm, mul_zero]
    · intro hnot
      exact absurd hj hnot
  rw [hproj_j, inner_excited_deriv_groundState hH₀ hgap heig hE₀ hψ₀ hH hE hψ hjne,
    norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]

/-- Relation between `‖P⊥ v‖²` and `‖v‖² - |⟨Ψ₀, v⟩|²`. -/
theorem norm_sq_excitedProj_eq_sub {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (j₀ : ι)
    (v : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (𝕜 := ℂ) (excitedProj hH j₀) v‖ ^ 2 =
      ‖v‖ ^ 2 - ‖⟪groundState hH j₀, v⟫_ℂ‖ ^ 2 := by
  have hsum := hH.eigenvectorBasis.sum_sq_norm_inner_right v
  have hsumP := hH.eigenvectorBasis.sum_sq_norm_inner_right
    (toEuclideanCLM (𝕜 := ℂ) (excitedProj hH j₀) v)
  rw [← hsum, ← hsumP, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have h0 : ⟪hH.eigenvectorBasis j₀, toEuclideanCLM (𝕜 := ℂ) (excitedProj hH j₀) v⟫_ℂ = 0 := by
    rw [toEuclideanCLM_excitedProj_apply, inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right, hH.eigenvectorBasis.orthonormal.2 (Finset.mem_erase.mp hj).1.symm,
      mul_zero]
  rw [h0, norm_zero, sq, mul_zero, zero_add]
  have heq : ∑ j ∈ Finset.univ.erase j₀,
      ‖⟪hH.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) (excitedProj hH j₀) v⟫_ℂ‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase j₀, ‖⟪hH.eigenvectorBasis j, v⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 2
    rw [toEuclideanCLM_excitedProj_apply, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j]
      simp only [↓reduceIte, mul_one]
    · intro k _ hkj
      rw [inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hkj.symm, mul_zero]
    · intro hnot
      exact absurd hj hnot
  rw [heq, groundState_eq_eigenvectorBasis]
  ring

omit [DecidableEq ι] in
/-- Product rule for differentiating the complex Euclidean inner product `t ↦ ⟨u t, v t⟩_ℂ`
along real-parameter curves `u, v : ℝ → EuclideanSpace ℂ ι`. -/
theorem hasDerivAt_inner_complex {u v : ℝ → EuclideanSpace ℂ ι} {t : ℝ}
    {u' v' : EuclideanSpace ℂ ι} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => ⟪u s, v s⟫_ℂ) (⟪u', v t⟫_ℂ + ⟪u t, v'⟫_ℂ) t := by
  have hsum : ∀ s, ⟪u s, v s⟫_ℂ = ∑ i : ι, (starRingEnd ℂ) ((u s).ofLp i) * (v s).ofLp i := by
    intro s
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hderiv_term : ∀ i : ι,
      HasDerivAt (fun s => (starRingEnd ℂ) ((u s).ofLp i) * (v s).ofLp i)
        ((starRingEnd ℂ) (u'.ofLp i) * (v t).ofLp i +
          (starRingEnd ℂ) ((u t).ofLp i) * v'.ofLp i) t := by
    intro i
    let proj : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
    have hui : HasDerivAt (fun s => (u s).ofLp i) (u'.ofLp i) t :=
      proj.hasFDerivAt.comp_hasDerivAt t hu
    have hvi : HasDerivAt (fun s => (v s).ofLp i) (v'.ofLp i) t :=
      proj.hasFDerivAt.comp_hasDerivAt t hv
    have hconj : HasDerivAt (fun s => (starRingEnd ℂ) ((u s).ofLp i))
        ((starRingEnd ℂ) (u'.ofLp i)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hui
    exact hconj.mul hvi
  have htot := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hderiv_term i
  have hrhs : ∑ i : ι, ((starRingEnd ℂ) (u'.ofLp i) * (v t).ofLp i +
        (starRingEnd ℂ) ((u t).ofLp i) * v'.ofLp i) = ⟪u', v t⟫_ℂ + ⟪u t, v'⟫_ℂ := by
    rw [Finset.sum_add_distrib]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hrhs] at htot
  exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall hsum)

/-- Analytic definition of fidelity susceptibility (Eq. (3) = Eq. (4)):
for a twice-differentiable normalized ground-state family `ψ₀(lam)` of `H(lam)`,
`- (d²/dε²) ln |⟨Ψ₀(lam₀)|Ψ₀(lam₀ + ε)⟩| |_{ε=0} = χ_F(lam₀)`. -/
theorem neg_second_deriv_log_fidelity_eq_fidelitySusceptibility
    {H : ℝ → Matrix ι ι ℂ} {E₀ : ℝ → ℝ}
    {ψ₀ ψ₀' : ℝ → EuclideanSpace ℂ ι} {lam₀ : ℝ} {H_I : Matrix ι ι ℂ} {E₀' : ℝ}
    {ψ₀'' : EuclideanSpace ℂ ι} {j₀ : ι} (hH₀ : (H lam₀).IsHermitian)
    (hgap : ∀ j ≠ j₀, groundEnergy hH₀ j₀ < hH₀.eigenvalues j)
    (heig : ∀ᶠ l in 𝓝 lam₀, toEuclideanCLM (𝕜 := ℂ) (H l) (ψ₀ l) = (E₀ l : ℂ) • ψ₀ l)
    (hnorm : ∀ᶠ l in 𝓝 lam₀, ‖ψ₀ l‖ = 1)
    (hE₀ : E₀ lam₀ = groundEnergy hH₀ j₀) (hψ₀ : ψ₀ lam₀ = groundState hH₀ j₀)
    (hH : HasDerivAt H H_I lam₀) (hE : HasDerivAt E₀ E₀' lam₀)
    (hψ_ev : ∀ᶠ l in 𝓝 lam₀, HasDerivAt ψ₀ (ψ₀' l) l)
    (hψ' : HasDerivAt ψ₀' ψ₀'' lam₀) :
    -deriv (deriv (fun ε => Real.log ‖⟪ψ₀ lam₀, ψ₀ (lam₀ + ε)⟫_ℂ‖)) 0 =
      fidelitySusceptibility hH₀ j₀ H_I := by
  have hψ_at : HasDerivAt ψ₀ (ψ₀' lam₀) lam₀ := hψ_ev.self_of_nhds
  -- Step 1: Differentiate ‖ψ₀(l)‖² = 1 near lam₀ to get Re⟨ψ₀, ψ₀'⟩ = 0 and Re⟨ψ₀, ψ₀''⟩ = -‖ψ₀'‖²
  have hre_inner_zero_ev : ∀ᶠ l in 𝓝 lam₀, (⟪ψ₀ l, ψ₀' l⟫_ℂ).re = 0 := by
    have hnsq_ev : ∀ᶠ l in 𝓝 lam₀, (⟪ψ₀ l, ψ₀ l⟫_ℂ).re = 1 := by
      filter_upwards [hnorm] with l hl
      rw [inner_self_eq_norm_sq_to_K, hl, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re, one_pow]
    have hnsq_ev_nhds : ∀ᶠ l in 𝓝 lam₀, ∀ᶠ t in 𝓝 l, (⟪ψ₀ t, ψ₀ t⟫_ℂ).re = 1 :=
      eventually_eventually_nhds.mpr hnsq_ev
    filter_upwards [hψ_ev, hnsq_ev_nhds] with l hl hconst
    have hd1 : HasDerivAt (fun t => (⟪ψ₀ t, ψ₀ t⟫_ℂ).re)
        (2 * (⟪ψ₀ l, ψ₀' l⟫_ℂ).re) l := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt l (hasDerivAt_inner_complex hl hl)
      have heq : (⟪ψ₀' l, ψ₀ l⟫_ℂ + ⟪ψ₀ l, ψ₀' l⟫_ℂ).re = 2 * (⟪ψ₀ l, ψ₀' l⟫_ℂ).re := by
        rw [Complex.add_re, ← inner_conj_symm (ψ₀ l) (ψ₀' l), Complex.conj_re]
        ring
      rw [Complex.reCLM_apply, heq] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hd0 : HasDerivAt (fun t => (⟪ψ₀ t, ψ₀ t⟫_ℂ).re) 0 l :=
      (hasDerivAt_const l (1 : ℝ)).congr_of_eventuallyEq hconst
    have h2 : 2 * (⟪ψ₀ l, ψ₀' l⟫_ℂ).re = 0 := hd1.unique hd0
    linarith
  have hre_inner_zero : (⟪ψ₀ lam₀, ψ₀' lam₀⟫_ℂ).re = 0 := hre_inner_zero_ev.self_of_nhds
  have hre_second : (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re = -(‖ψ₀' lam₀‖ ^ 2) := by
    have hd1 : HasDerivAt (fun t => (⟪ψ₀ t, ψ₀' t⟫_ℂ).re)
        (‖ψ₀' lam₀‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re) lam₀ := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt lam₀
        (hasDerivAt_inner_complex hψ_at hψ')
      have heq : (⟪ψ₀' lam₀, ψ₀' lam₀⟫_ℂ + ⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re =
          ‖ψ₀' lam₀‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re := by
        rw [Complex.add_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Complex.reCLM_apply, heq] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hd0 : HasDerivAt (fun t => (⟪ψ₀ t, ψ₀' t⟫_ℂ).re) 0 lam₀ :=
      (hasDerivAt_const lam₀ (0 : ℝ)).congr_of_eventuallyEq hre_inner_zero_ev
    have hsum := hd1.unique hd0
    linarith
  -- Step 2: Differentiate overlap g(ε) = ⟨ψ₀(lam₀), ψ₀(lam₀ + ε)⟩ and f(ε) = ‖g(ε)‖²
  let g : ℝ → ℂ := fun ε => ⟪ψ₀ lam₀, ψ₀ (lam₀ + ε)⟫_ℂ
  let g' : ℝ → ℂ := fun ε => ⟪ψ₀ lam₀, ψ₀' (lam₀ + ε)⟫_ℂ
  let f : ℝ → ℝ := fun ε => ‖g ε‖ ^ 2
  let f' : ℝ → ℝ := fun ε => 2 * ((starRingEnd ℂ) (g ε) * g' ε).re
  have hshift : Filter.Tendsto (fun ε : ℝ => lam₀ + ε) (𝓝 0) (𝓝 lam₀) := by
    have hc : ContinuousAt (fun ε : ℝ => lam₀ + ε) 0 :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using hc.tendsto
  have hg_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt g (g' ε) ε := by
    filter_upwards [hshift.eventually hψ_ev] with ε hε
    have hcomp : HasDerivAt (fun t => ψ₀ (lam₀ + t)) (ψ₀' (lam₀ + ε)) ε := by
      have h1 := hε.scomp ε ((hasDerivAt_id ε).const_add lam₀)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have h0 : HasDerivAt (fun _ : ℝ => ψ₀ lam₀) 0 ε := hasDerivAt_const ε (ψ₀ lam₀)
    simpa only [inner_zero_left, zero_add] using hasDerivAt_inner_complex h0 hcomp
  have hg_at : HasDerivAt g (g' 0) 0 := hg_ev.self_of_nhds
  have hg'_at : HasDerivAt g' ⟪ψ₀ lam₀, ψ₀''⟫_ℂ 0 := by
    have hcomp : HasDerivAt (fun t => ψ₀' (lam₀ + t)) ψ₀'' 0 := by
      have hψ'0 : HasDerivAt ψ₀' ψ₀'' (lam₀ + id 0) := by
        simpa only [id_eq, add_zero] using hψ'
      have h1 := hψ'0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add lam₀)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have h0 : HasDerivAt (fun _ : ℝ => ψ₀ lam₀) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) (ψ₀ lam₀)
    simpa only [inner_zero_left, zero_add] using hasDerivAt_inner_complex h0 hcomp
  have hg0 : g 0 = 1 := by
    simp only [g, add_zero, inner_self_eq_norm_sq_to_K, hψ₀, norm_groundState,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_pow]
  have hf_eq : ∀ ε, f ε = ((starRingEnd ℂ) (g ε) * g ε).re := by
    intro ε
    simp only [f]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hf_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt f (f' ε) ε := by
    filter_upwards [hg_ev] with ε hε
    have hconj : HasDerivAt (fun t => (starRingEnd ℂ) (g t)) ((starRingEnd ℂ) (g' ε)) ε :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt ε hε
    have hmul := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε (hconj.mul hε)
    have heq : ((starRingEnd ℂ) (g' ε) * g ε + (starRingEnd ℂ) (g ε) * g' ε).re = f' ε := by
      simp only [f', Complex.add_re]
      have hconj_mul : ((starRingEnd ℂ) (g' ε) * g ε).re = ((starRingEnd ℂ) (g ε) * g' ε).re := by
        rw [← Complex.conj_re ((starRingEnd ℂ) (g ε) * g' ε), map_mul,
          starRingEnd_self_apply, mul_comm]
      linarith
    rw [Complex.reCLM_apply, heq] at hmul
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall hf_eq)
  have hf'_at : HasDerivAt f' (2 * (‖g' 0‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re)) 0 := by
    have hconj : HasDerivAt (fun t => (starRingEnd ℂ) (g t)) ((starRingEnd ℂ) (g' 0)) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hg_at
    have hmul := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hconj.mul hg'_at)
    have hsc := hmul.const_mul (2 : ℝ)
    have heq : 2 * ((starRingEnd ℂ) (g' 0) * g' 0 + (starRingEnd ℂ) (g 0) * ⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re =
        2 * (‖g' 0‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re) := by
      rw [Complex.add_re, Complex.conj_mul', hg0, map_one, one_mul,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.reCLM_apply, heq] at hsc
    exact hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  -- Step 3: Compute the second derivative of log ‖g(ε)‖ = (1 / 2) * log (f(ε)) at ε = 0
  have hf0 : f 0 = 1 := by simp only [f, hg0, norm_one, one_pow]
  have hf'0 : f' 0 = 0 := by
    simp only [f', g', hg0, map_one, one_mul, add_zero, hre_inner_zero, mul_zero]
  have hf_pos_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < f ε := by
    have hcont : ContinuousAt f 0 := hf_ev.self_of_nhds.continuousAt
    exact hcont.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < f 0))
  have hlog_deriv_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      deriv (fun t => Real.log ‖g t‖) ε = (1 / 2 : ℝ) * (f' ε / f ε) := by
    have hpos_nhds := eventually_eventually_nhds.mpr hf_pos_ev
    filter_upwards [hf_ev, hf_pos_ev, hpos_nhds] with ε hε hfpos hpos_loc
    have hlog_eq : ∀ᶠ t in 𝓝 ε, Real.log ‖g t‖ = (1 / 2 : ℝ) * Real.log (f t) := by
      filter_upwards [hpos_loc] with t ht
      have hgn : 0 < ‖g t‖ := by
        by_contra hle
        push Not at hle
        have h0 : ‖g t‖ = 0 := le_antisymm hle (norm_nonneg _)
        simp only [f, h0, sq, mul_zero, lt_self_iff_false] at ht
      simp only [f, Real.log_pow, Nat.cast_ofNat]
      ring
    have hd_log : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (f t))
        ((1 / 2 : ℝ) * (f' ε / f ε)) ε :=
      (hε.log hfpos.ne').const_mul (1 / 2 : ℝ)
    exact (hd_log.congr_of_eventuallyEq hlog_eq).deriv
  have hd_quot : HasDerivAt (fun ε => (1 / 2 : ℝ) * (f' ε / f ε))
      (‖g' 0‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re) 0 := by
    have hq := hf'_at.div hf_ev.self_of_nhds (by linarith : f 0 ≠ 0)
    have hsc := hq.const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * ((2 * (‖g' 0‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re) * f 0 -
        f' 0 * f' 0) / f 0 ^ 2) = ‖g' 0‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re := by
      rw [hf0, hf'0]
      ring
    rw [hval] at hsc
    exact hsc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hsecond : deriv (deriv (fun ε => Real.log ‖g ε‖)) 0 =
      ‖g' 0‖ ^ 2 + (⟪ψ₀ lam₀, ψ₀''⟫_ℂ).re :=
    (hd_quot.congr_of_eventuallyEq hlog_deriv_ev).deriv
  -- Step 4: Match with ‖P⊥ ψ₀'‖² = χ_F
  have hnorm_proj := norm_sq_excitedProj_deriv_eq_fidelitySusceptibility
    hH₀ hgap heig hE₀ hψ₀ hH hE hψ_at
  have hsub := norm_sq_excitedProj_eq_sub hH₀ j₀ (ψ₀' lam₀)
  have hg'0 : g' 0 = ⟪groundState hH₀ j₀, ψ₀' lam₀⟫_ℂ := by
    simp only [g', add_zero, hψ₀]
  rw [hsecond, hg'0, hre_second]
  linarith

end Papers.arxiv_2608_24732
