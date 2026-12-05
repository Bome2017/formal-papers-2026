module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Abakar A. Mahamat, and
   Idriss Tondji, "Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware
   Adaptive Bregman-Kaczmarz", arXiv:2607.16003 (v1), https://arxiv.org/abs/2607.16003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_16003.RecurrenceAsymptotics
public import Papers.arxiv_2607_16003.StochasticProcess

/-!
# Main Convergence Theorems, Spectral Feasibility, and Rate Bounds (`arXiv:2607.16003`)

Final convergence theorems for the Adaptive Averaged Bregman-Kaczmarz (AABK) algorithm,
connecting the stochastic one-step descent analysis in `StochasticProcess` with the adaptive
recurrence and asymptotics in `RecurrenceAsymptotics` from Lionel Tondji, Abakar A. Mahamat, and
Idriss Tondji, *Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware Adaptive
Bregman-Kaczmarz* (`arXiv:2607.16003v1`), Sections 2.2, 2.3, 2.5, 2.6, and Appendix D.

## Main declarations

- **Automatic spectral feasibility**:
  `Papers.arxiv_2607_16003.exists_mem_range_transpose_gradient_ne`,
  `Papers.arxiv_2607_16003.alpha_mul_gamma_le_four_mul_specMax`,
  `Papers.arxiv_2607_16003.alpha_mul_gamma_le_four_mul_of_le`.
- **Main convergence and rate bounds**:
  `Papers.arxiv_2607_16003.integral_norm_le_sqrt_integral_norm_sq`,
  `Papers.arxiv_2607_16003.aabk_convergence_of_upperBound`,
  `Papers.arxiv_2607_16003.aabk_convergence`,
  `Papers.arxiv_2607_16003.aabk_rateBound_mono_upperBound`,
  `Papers.arxiv_2607_16003.aabk_rateBound_mono_noiseOpt`,
  `Papers.arxiv_2607_16003.aabk_mse_le_mono_upperBound`,
  `Papers.arxiv_2607_16003.aabk_mse_le_mono_noiseOpt`,
  `Papers.arxiv_2607_16003.aabk_l1_le_sqrt_of_upperBound`,
  `Papers.arxiv_2607_16003.aabk_late_l1_rate_of_upperBound`,
  `Papers.arxiv_2607_16003.aabk_late_l1_rate`.
- **Fixed-step auxiliary run**: `Papers.arxiv_2607_16003.aabk_constStep_oneStep_le`,
  `Papers.arxiv_2607_16003.aabk_constStep_bregmanDist_le`.

## Source correspondence

Formalizes the following parts of `main.tex` (`arXiv:2607.16003v1`):
- Section 2.2 (`\label{thm:main}`, `\label{eq:main-rate}`, lines 322–336) and Appendix D
  (`\label{app:thm-proof}`, lines 1321–1410): `exists_mem_range_transpose_gradient_ne`,
  `alpha_mul_gamma_le_four_mul_specMax`, `alpha_mul_gamma_le_four_mul_of_le`,
  `aabk_convergence_of_upperBound`, `aabk_convergence`.
- Section 2.3 (`\label{prop:taumono}`(2)–(3), lines 370–378):
  `aabk_rateBound_mono_upperBound`, `aabk_rateBound_mono_noiseOpt`.
- Section 2.5 (`\label{sec:asymp}` line 422, `\label{cor:asymp}`(2) line 446):
  `integral_norm_le_sqrt_integral_norm_sq`, `aabk_l1_le_sqrt_of_upperBound`,
  `aabk_late_l1_rate_of_upperBound`, `aabk_late_l1_rate`.
- Section 2.6 (`\label{sec:hyper}`, lines 458–465): `aabk_constStep_oneStep_le`,
  `aabk_constStep_bregmanDist_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix NNReal InnerProductSpace

namespace Papers.arxiv_2607_16003

/-! ### 1. Automatic Spectral Feasibility -/

section SpectralFeasibility

/-- For any nonzero matrix `A`, `1`-strongly convex `f`, and `xHat`, there exists a dual vector
`xStar ∈ LinearMap.range Aᵀ.toEuclideanLin` whose primal map `gradient (fConj f) xStar` differs
from `xHat`. -/
theorem exists_mem_range_transpose_gradient_ne {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    (xHat : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ LinearMap.range Aᵀ.toEuclideanLin, gradient (fConj f) xStar ≠ xHat := by
  have hi₀ : ∃ i₀ : Fin m, rowVec A i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hA
    ext i j
    have hij := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) (hnone i)
    simpa using hij
  obtain ⟨i₀, hi₀⟩ := hi₀
  by_contra h
  push Not at h
  have hf_cont : Continuous f := continuous_of_strongConvexOn_univ zero_le_one hf
  let v : EuclideanSpace ℝ (Fin n) := rowVec A i₀
  have hv_mem : v ∈ LinearMap.range Aᵀ.toEuclideanLin := rowVec_mem_range_transpose A i₀
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  let t : ℝ := (f (xHat + v) - f xHat + 1) / ‖v‖ ^ 2
  have htv_mem : t • v ∈ LinearMap.range Aᵀ.toEuclideanLin := Submodule.smul_mem _ t hv_mem
  have hgrad : gradient (fConj f) (t • v) = xHat := h (t • v) htv_mem
  have hsub : t • v ∈ subdiff f xHat :=
    (mem_subdiff_iff_gradient_fConj_eq zero_lt_one hf hf_cont).mpr hgrad
  have hle := mem_subdiff_iff.mp hsub (xHat + v)
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
  have hmul : t * ‖v‖ ^ 2 = f (xHat + v) - f xHat + 1 := div_mul_cancel₀ _ hv_pos.ne'
  linarith

private lemma sum_prod_mul_single {m τ : ℕ} {p : Fin m → ℝ} (hsum : ∑ i : Fin m, p i = 1)
    (φ : Fin m → ℝ) (j : Fin τ) :
    ∑ idx : Fin τ → Fin m, (∏ l : Fin τ, p (idx l)) * φ (idx j) = ∑ i : Fin m, p i * φ i := by
  let F : Fin τ → Fin m → ℝ := fun l i ↦ if l = j then p i * φ i else p i
  have hprod : ∀ idx : Fin τ → Fin m,
      (∏ l : Fin τ, p (idx l)) * φ (idx j) = ∏ l : Fin τ, F l (idx l) := fun idx ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ p (idx l)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun l ↦ F l (idx l)) (Finset.mem_univ j)]
    have hrest : ∏ l ∈ Finset.univ.erase j, p (idx l) =
        ∏ l ∈ Finset.univ.erase j, F l (idx l) :=
      Finset.prod_congr rfl fun l hl ↦ by
        simp [F, (Finset.mem_erase.mp hl).1]
    simp only [F, ↓reduceIte, hrest]; ring
  simp_rw [hprod, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ∑ i : Fin m, F l i) (Finset.mem_univ j)]
  have hone : ∏ l ∈ Finset.univ.erase j, ∑ i : Fin m, F l i = 1 :=
    Finset.prod_eq_one fun l hl ↦ by
      simp [F, (Finset.mem_erase.mp hl).1, hsum]
  rw [hone, mul_one]; simp [F]

private lemma sum_prod_mul_pair {m τ : ℕ} {p : Fin m → ℝ} (hsum : ∑ i : Fin m, p i = 1)
    (ψ₁ ψ₂ : Fin m → ℝ) {j l : Fin τ} (hjl : j ≠ l) :
    ∑ idx : Fin τ → Fin m, (∏ r : Fin τ, p (idx r)) * (ψ₁ (idx j) * ψ₂ (idx l)) =
      (∑ i : Fin m, p i * ψ₁ i) * (∑ i : Fin m, p i * ψ₂ i) := by
  let F : Fin τ → Fin m → ℝ := fun r i ↦
    if r = j then p i * ψ₁ i else if r = l then p i * ψ₂ i else p i
  have hj_eq : ∀ i, F j i = p i * ψ₁ i := fun i ↦ by simp [F]
  have hl_eq : ∀ i, F l i = p i * ψ₂ i := fun i ↦ by simp [F, hjl.symm]
  have hprod : ∀ idx : Fin τ → Fin m,
      (∏ r : Fin τ, p (idx r)) * (ψ₁ (idx j) * ψ₂ (idx l)) = ∏ r : Fin τ, F r (idx r) :=
    fun idx ↦ by
      have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ p (idx r)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) (fun r ↦ p (idx r)) hl_mem,
        ← Finset.mul_prod_erase Finset.univ (fun r ↦ F r (idx r)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) (fun r ↦ F r (idx r)) hl_mem]
      have hrest : ∏ r ∈ (Finset.univ.erase j).erase l, p (idx r) =
          ∏ r ∈ (Finset.univ.erase j).erase l, F r (idx r) :=
        Finset.prod_congr rfl fun r hr ↦ by
          have hr1 := (Finset.mem_erase.mp hr).1
          have hr2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [F, hr1, hr2]
      simp only [hj_eq, hl_eq, hrest]; ring
  simp_rw [hprod, ← Fintype.prod_sum]
  have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ ∑ i : Fin m, F r i) (Finset.mem_univ j),
    ← Finset.mul_prod_erase (Finset.univ.erase j) (fun r ↦ ∑ i : Fin m, F r i) hl_mem]
  have hone : ∏ r ∈ (Finset.univ.erase j).erase l, ∑ i : Fin m, F r i = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      have hr1 := (Finset.mem_erase.mp hr).1
      have hr2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [F, hr1, hr2, hsum]
  simp [hj_eq, hl_eq, hone]

private lemma sum_prod_inner_aabkNoiselessDir {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w : Fin m → ℝ} {α : ℝ}
    (hcoup : IsCoupling A p w α) {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : A.toEuclideanLin xHat = b) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∑ idx : Fin τ → Fin m,
        (∏ j : Fin τ, p (idx j)) * ⟪aabkNoiselessDir A b w x₀ idx, xHat - x₀⟫_ℝ =
      -(α / frobNormSq A) * ‖A.toEuclideanLin x₀ - b‖ ^ 2 := by
  let φ : Fin m → ℝ := fun i ↦ w i * (A.toEuclideanLin x₀ - b) i ^ 2 / ‖rowVec A i‖ ^ 2
  have hinner : ∀ idx : Fin τ → Fin m,
      ⟪aabkNoiselessDir A b w x₀ idx, xHat - x₀⟫_ℝ = -(τ : ℝ)⁻¹ * ∑ j : Fin τ, φ (idx j) :=
    fun idx ↦ by
      rw [aabkNoiselessDir_def, real_inner_smul_left, sum_inner]
      have hterm : ∀ j : Fin τ,
          ⟪(w (idx j) * ((⟪rowVec A (idx j), x₀⟫_ℝ - b (idx j)) / ‖rowVec A (idx j)‖ ^ 2)) •
              rowVec A (idx j), xHat - x₀⟫_ℝ = -φ (idx j) := fun j ↦ by
        have hneg : ⟪rowVec A (idx j), xHat - x₀⟫_ℝ = -(A.toEuclideanLin x₀ - b) (idx j) := by
          rw [inner_sub_right, inner_rowVec_eq, inner_rowVec_eq, hxHat]; simp
        rw [real_inner_smul_left, hneg, inner_rowVec_eq]
        dsimp only [φ]
        change w (idx j) * (((A.toEuclideanLin x₀).ofLp (idx j) - b.ofLp (idx j)) /
            ‖rowVec A (idx j)‖ ^ 2) * -(A.toEuclideanLin x₀ - b) (idx j) = _
        have hsub : (A.toEuclideanLin x₀).ofLp (idx j) - b.ofLp (idx j) =
            (A.toEuclideanLin x₀ - b) (idx j) := rfl
        rw [hsub]; ring
      simp_rw [hterm, Finset.sum_neg_distrib]; ring
  have hexp : ∀ idx : Fin τ → Fin m,
      (∏ j : Fin τ, p (idx j)) * ⟪aabkNoiselessDir A b w x₀ idx, xHat - x₀⟫_ℝ =
        -(τ : ℝ)⁻¹ * ∑ j : Fin τ, (∏ l : Fin τ, p (idx l)) * φ (idx j) := fun idx ↦ by
    rw [hinner idx, mul_left_comm, Finset.mul_sum]
  simp_rw [hexp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_prod_mul_single hcoup.sum_prob φ]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  rw [show ∑ i : Fin m, p i * φ i = (α / frobNormSq A) * ‖A.toEuclideanLin x₀ - b‖ ^ 2 by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [φ]; rw [← hcoup.coupling_eq i]; ring]
  field_simp

private lemma toEuclideanLin_transpose_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : Aᵀ.toEuclideanLin z = ∑ i : Fin m, z i • rowVec A i := by
  ext k
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    rowVec_apply, mul_comm]

private lemma inner_transpose_mul_self_eq_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ = ‖Aᵀ.toEuclideanLin r‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, toEuclideanLin_transpose_apply, inner_sum]
  have hlhs : ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ =
      ∑ i : Fin m, r i * ∑ k : Fin m, ⟪rowVec A i, rowVec A k⟫_ℝ * r k := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((A * Aᵀ) *ᵥ r.ofLp) i * r i = _
    rw [Matrix.mulVec, dotProduct, mul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [inner_rowVec_rowVec])
  rw [hlhs]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, sum_inner]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (rowVec A i)]; ring

private lemma sum_prod_norm_sq_aabkNoiselessDir {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {p w : Fin m → ℝ} {α : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∑ idx : Fin τ → Fin m, (∏ j : Fin τ, p (idx j)) * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2 =
      (2 * α / frobNormSq A) *
        ⟪A.toEuclideanLin x₀ - b,
          (aabkMatrix A w α τ).toEuclideanLin (A.toEuclideanLin x₀ - b)⟫_ℝ := by
  have : NeZero m := hcoup.neZero
  let r : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin x₀ - b
  let g : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (w i * (r i / ‖rowVec A i‖ ^ 2)) • rowVec A i
  have hnf : ∀ idx : Fin τ → Fin m,
      aabkNoiselessDir A b w x₀ idx = ((τ : ℝ)⁻¹) • ∑ j : Fin τ, g (idx j) := fun idx ↦ by
    rw [aabkNoiselessDir_def]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
      simp only [g, r, WithLp.ofLp_sub, Pi.sub_apply, inner_rowVec_eq])
  have hsq : ∀ idx : Fin τ → Fin m, ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2 =
      ((τ : ℝ)⁻¹) ^ 2 * ∑ j : Fin τ, ∑ l : Fin τ, ⟪g (idx j), g (idx l)⟫_ℝ := fun idx ↦ by
    rw [hnf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _)
  have hterm : ∀ j l : Fin τ,
      (∑ idx : Fin τ → Fin m, (∏ s : Fin τ, p (idx s)) * ⟪g (idx j), g (idx l)⟫_ℝ) =
        if j = l then ∑ i : Fin m, p i * ‖g i‖ ^ 2 else ‖∑ i : Fin m, p i • g i‖ ^ 2 := by
    intro j l
    by_cases hjl : j = l
    · subst hjl; simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      exact sum_prod_mul_single hcoup.sum_prob (fun i ↦ ‖g i‖ ^ 2) j
    · simp only [hjl, ↓reduceIte]
      have hcoord : ∀ idx : Fin τ → Fin m,
          (∏ s : Fin τ, p (idx s)) * ⟪g (idx j), g (idx l)⟫_ℝ =
            ∑ k : Fin n, (∏ s : Fin τ, p (idx s)) * (g (idx j) k * g (idx l) k) := fun idx ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      have hcoord_sum : ∀ k : Fin n,
          (∑ idx : Fin τ → Fin m, (∏ s : Fin τ, p (idx s)) * (g (idx j) k * g (idx l) k)) =
            (∑ i : Fin m, p i * g i k) * (∑ i : Fin m, p i * g i k) := fun k ↦
        sum_prod_mul_pair hcoup.sum_prob (fun i ↦ g i k) (fun i ↦ g i k) hjl
      simp_rw [hcoord_sum, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Finset.sum_apply, smul_eq_mul]
  have hsum_all :
      ∑ idx : Fin τ → Fin m, (∏ j : Fin τ, p (idx j)) * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2 =
        (τ : ℝ)⁻¹ * (∑ i : Fin m, p i * ‖g i‖ ^ 2) +
          ((τ : ℝ) - 1) / (τ : ℝ) * ‖∑ i : Fin m, p i • g i‖ ^ 2 := by
    have hexp : ∀ idx : Fin τ → Fin m,
        (∏ j : Fin τ, p (idx j)) * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2 =
          ((τ : ℝ)⁻¹) ^ 2 * ∑ j : Fin τ, ∑ l : Fin τ,
            (∏ s : Fin τ, p (idx s)) * ⟪g (idx j), g (idx l)⟫_ℝ := fun idx ↦ by
      rw [hsq idx, mul_left_comm, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcomm2 : ∀ j : Fin τ,
        (∑ idx : Fin τ → Fin m,
            ∑ l : Fin τ, (∏ s : Fin τ, p (idx s)) * ⟪g (idx j), g (idx l)⟫_ℝ) =
          ∑ l : Fin τ, ∑ idx : Fin τ → Fin m,
            (∏ s : Fin τ, p (idx s)) * ⟪g (idx j), g (idx l)⟫_ℝ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hcomm2, hterm]
    have hsum_if : ∀ j : Fin τ,
        (∑ l : Fin τ, if j = l then ∑ i : Fin m, p i * ‖g i‖ ^ 2
          else ‖∑ i : Fin m, p i • g i‖ ^ 2) =
          ∑ i : Fin m, p i * ‖g i‖ ^ 2 + ((τ : ℝ) - 1) * ‖∑ i : Fin m, p i • g i‖ ^ 2 := fun j ↦ by
      have hsplit : ∀ l : Fin τ,
          (if j = l then ∑ i : Fin m, p i * ‖g i‖ ^ 2 else ‖∑ i : Fin m, p i • g i‖ ^ 2) =
            ‖∑ i : Fin m, p i • g i‖ ^ 2 +
              if l = j then (∑ i : Fin m, p i * ‖g i‖ ^ 2 - ‖∑ i : Fin m, p i • g i‖ ^ 2) else 0 :=
        fun l ↦ by split_ifs with h1 h2 h2 <;> [subst h1; exact absurd h1.symm h2;
          exact absurd h2.symm h1; skip] <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hsum_if, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
    field_simp
  have hsum1 : ∑ i : Fin m, p i * ‖g i‖ ^ 2 = (α / frobNormSq A) * ∑ i : Fin m, w i * r i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow_ne : ‖rowVec A i‖ ≠ 0 := norm_ne_zero_iff.mpr (hrow i)
    dsimp only [g]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcalc : p i * ((w i * (r i / ‖rowVec A i‖ ^ 2)) ^ 2 * ‖rowVec A i‖ ^ 2) =
        (p i * w i / ‖rowVec A i‖ ^ 2) * (w i * r i ^ 2) := by
      have hrow2 : ‖rowVec A i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hrow_ne; field_simp
    rw [hcalc, hcoup.coupling_eq i]
  have hsum2_vec : ∑ i : Fin m, p i • g i = (α / frobNormSq A) • Aᵀ.toEuclideanLin r := by
    rw [toEuclideanLin_transpose_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]; rw [smul_smul, smul_smul]; congr 1
    rw [show p i * (w i * (r i / ‖rowVec A i‖ ^ 2)) = (p i * w i / ‖rowVec A i‖ ^ 2) * r i by ring,
      hcoup.coupling_eq i]
  have hsum2 : ‖∑ i : Fin m, p i • g i‖ ^ 2 =
      (α / frobNormSq A) ^ 2 * ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ := by
    rw [hsum2_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_transpose_mul_self_eq_norm_sq]
  have hdiag_quad : ∑ i : Fin m, w i * r i ^ 2 = ⟪r, (Matrix.diagonal w).toEuclideanLin r⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w i * r i ^ 2 = ((Matrix.diagonal w *ᵥ r.ofLp) i) * r i
    simp [Matrix.mulVec_diagonal, sq]; ring
  rw [hsum_all, hsum1, hsum2, hdiag_quad]
  change (τ : ℝ)⁻¹ * (α / frobNormSq A * ⟪r, (Matrix.diagonal w).toEuclideanLin r⟫_ℝ) +
      ((τ : ℝ) - 1) / (τ : ℝ) * ((α / frobNormSq A) ^ 2 * ⟪r, (A * Aᵀ).toEuclideanLin r⟫_ℝ) =
    (2 * α / frobNormSq A) * ⟪r, (aabkMatrix A w α τ).toEuclideanLin r⟫_ℝ
  rw [aabkMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
  have hfrob : frobNormSq A ≠ 0 := (frobNormSq_pos_of_forall_rowVec_ne_zero hrow).ne'
  field_simp

/-- Automatic spectral feasibility: under the coupling condition, nonzero rows, `1`-strong
convexity, consistent `A xHat = b`, Bregman error bound, and `0 < τ`, the parameters always
satisfy `α * γ ≤ 4 * σ_max(T)` where `γ = θ / ‖A‖_F^2`. -/
theorem alpha_mul_gamma_le_four_mul_specMax {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w : Fin m → ℝ} {α θ : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) :
    α * (θ / frobNormSq A) ≤ 4 * specMax (aabkMatrix A w α τ) := by
  have : NeZero m := hcoup.neZero
  have hA : A ≠ 0 := ne_zero_of_forall_rowVec_ne_zero hrow
  have hfrob : 0 < frobNormSq A := frobNormSq_pos hA
  have hα : 0 < α := hcoup.alpha_pos
  have hsT : 0 < specMax (aabkMatrix A w α τ) :=
    specMax_aabkMatrix_pos A hτ hα.le (hcoup.weight_pos hrow)
  have hf_cont : Continuous f := continuous_of_strongConvexOn_univ zero_le_one hf
  obtain ⟨x₀Star, hx₀Star_mem, hx₀_ne⟩ := exists_mem_range_transpose_gradient_ne hA hf xHat
  let x₀ : EuclideanSpace ℝ (Fin n) := gradient (fConj f) x₀Star
  have hx₀_sub : x₀Star ∈ subdiff f x₀ := gradient_fConj_mem_subdiff zero_lt_one hf hf_cont x₀Star
  have hD₀_pos : 0 < bregmanDist f x₀Star x₀ xHat := by
    have hlb := bregmanDist_ge_half_mul_norm_sq hf hx₀_sub xHat
    have hnorm : 0 < ‖x₀ - xHat‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₀_ne))
    linarith
  let η : ℝ := 1 / (2 * specMax (aabkMatrix A w α τ))
  let P : (Fin τ → Fin m) → ℝ := fun idx ↦ ∏ j : Fin τ, p (idx j)
  have hP_nn : ∀ idx, 0 ≤ P idx := fun idx ↦ Finset.prod_nonneg fun j _ ↦ hcoup.prob_nonneg (idx j)
  have hP_sum : ∑ idx : Fin τ → Fin m, P idx = 1 := by
    simpa only [P, hcoup.sum_prob, Finset.prod_const_one] using
      (Fintype.prod_sum (fun (_ : Fin τ) (i : Fin m) ↦ p i)).symm
  have hstep_le : ∀ idx : Fin τ → Fin m,
      0 ≤ bregmanDist f x₀Star x₀ xHat +
        η * ⟪aabkNoiselessDir A b w x₀ idx, xHat - x₀⟫_ℝ +
        (η ^ 2 / 2) * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2 := fun idx ↦ by
    let x₁Star := x₀Star - η • aabkNoiselessDir A b w x₀ idx
    let x₁ := gradient (fConj f) x₁Star
    have hnn : 0 ≤ bregmanDist f x₁Star x₁ xHat :=
      bregmanDist_nonneg (gradient_fConj_mem_subdiff zero_lt_one hf hf_cont x₁Star) xHat
    exact hnn.trans (bregmanDist_oneStep_le hf hf_cont rfl rfl rfl)
  have hsum_nn : 0 ≤ ∑ idx : Fin τ → Fin m, P idx * (bregmanDist f x₀Star x₀ xHat +
      η * ⟪aabkNoiselessDir A b w x₀ idx, xHat - x₀⟫_ℝ +
      (η ^ 2 / 2) * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2) :=
    Finset.sum_nonneg fun idx _ ↦ mul_nonneg (hP_nn idx) (hstep_le idx)
  have hsum_eq :
      ∑ idx : Fin τ → Fin m, P idx * (bregmanDist f x₀Star x₀ xHat +
        η * ⟪aabkNoiselessDir A b w x₀ idx, xHat - x₀⟫_ℝ +
        (η ^ 2 / 2) * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2) =
      bregmanDist f x₀Star x₀ xHat +
        η * ∑ idx : Fin τ → Fin m, P idx * ⟪aabkNoiselessDir A b w x₀ idx, xHat - x₀⟫_ℝ +
        (η ^ 2 / 2) * ∑ idx : Fin τ → Fin m, P idx * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum, one_mul]
    congr 1
    · congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_; ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_; ring
  rw [hsum_eq, sum_prod_inner_aabkNoiselessDir hτ hcoup hxHat x₀] at hsum_nn
  have hnorm_le : ∑ idx : Fin τ → Fin m, P idx * ‖aabkNoiselessDir A b w x₀ idx‖ ^ 2 ≤
      (2 * α / frobNormSq A) * specMax (aabkMatrix A w α τ) * ‖A.toEuclideanLin x₀ - b‖ ^ 2 := by
    rw [sum_prod_norm_sq_aabkNoiselessDir hτ b hcoup hrow x₀]
    have hc : 0 ≤ 2 * α / frobNormSq A := div_nonneg (mul_nonneg zero_le_two hα.le) hfrob.le
    exact (mul_le_mul_of_nonneg_left
      (inner_toEuclideanLin_le_specMax_mul_norm_sq (aabkMatrix A w α τ) _) hc).trans_eq (by ring)
  have hη_sq_nn : 0 ≤ η ^ 2 / 2 := by positivity
  have hcomb : 0 ≤ bregmanDist f x₀Star x₀ xHat +
      η * (-(α / frobNormSq A) * ‖A.toEuclideanLin x₀ - b‖ ^ 2) +
      (η ^ 2 / 2) * ((2 * α / frobNormSq A) * specMax (aabkMatrix A w α τ) *
        ‖A.toEuclideanLin x₀ - b‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hnorm_le hη_sq_nn]
  have hres_coeff : η * (-(α / frobNormSq A) * ‖A.toEuclideanLin x₀ - b‖ ^ 2) +
      (η ^ 2 / 2) * ((2 * α / frobNormSq A) * specMax (aabkMatrix A w α τ) *
        ‖A.toEuclideanLin x₀ - b‖ ^ 2) =
      -(α / (4 * specMax (aabkMatrix A w α τ) * frobNormSq A)) *
        ‖A.toEuclideanLin x₀ - b‖ ^ 2 := by
    dsimp only [η]; field_simp; ring
  rw [add_assoc, hres_coeff] at hcomb
  have heb_x₀ := heb.bound hx₀_sub hx₀Star_mem
  have hcoeff_nn : 0 ≤ α / (4 * specMax (aabkMatrix A w α τ) * frobNormSq A) := by positivity
  have hfinal : 0 ≤ (1 - α * (θ / frobNormSq A) / (4 * specMax (aabkMatrix A w α τ))) *
      bregmanDist f x₀Star x₀ xHat := by
    have hmul := mul_le_mul_of_nonneg_left heb_x₀ hcoeff_nn
    have hid : (1 - α * (θ / frobNormSq A) / (4 * specMax (aabkMatrix A w α τ))) *
        bregmanDist f x₀Star x₀ xHat =
        bregmanDist f x₀Star x₀ xHat -
          (α / (4 * specMax (aabkMatrix A w α τ) * frobNormSq A)) *
            (θ * bregmanDist f x₀Star x₀ xHat) := by
      field_simp
    linarith
  have h1sub : 0 ≤ 1 - α * (θ / frobNormSq A) / (4 * specMax (aabkMatrix A w α τ)) :=
    nonneg_of_mul_nonneg_left hfinal hD₀_pos
  have hdiv : α * (θ / frobNormSq A) / (4 * specMax (aabkMatrix A w α τ)) ≤ 1 := by linarith
  exact (div_le_one (by positivity)).mp hdiv

/-- Automatic spectral feasibility for any upper bound `U ≥ σ_max(T)`. -/
theorem alpha_mul_gamma_le_four_mul_of_le {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w : Fin m → ℝ}
    {α θ U : ℝ} (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) (hU : specMax (aabkMatrix A w α τ) ≤ U) :
    α * (θ / frobNormSq A) ≤ 4 * U := by
  linarith [alpha_mul_gamma_le_four_mul_specMax hτ hcoup hrow hf hxHat heb]

end SpectralFeasibility

/-! ### 2. Main Convergence Theorems, Monotonicity in `τ`, and `L^1` Rates -/

section MainConvergenceTheorems

private lemma integral_norm_le_sqrt_integral_norm_sq_of_memLp {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Type*}
    [NormedAddCommGroup E] {g : Ω → E} (hg : MemLp g 2 μ) :
    (∫ ω, ‖g ω‖ ∂μ) ≤ Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hg_norm_int : Integrable (fun ω ↦ ‖g ω‖) μ := hg.norm.integrable one_le_two
  have hg_sq_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  set m : ℝ := ∫ ω, ‖g ω‖ ∂μ
  have hvar_nn : 0 ≤ ∫ ω, (‖g ω‖ - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ ω, (‖g ω‖ - m) ^ 2 ∂μ = (∫ ω, ‖g ω‖ ^ 2 ∂μ) - m ^ 2 := by
    simp_rw [sub_sq]
    have h2m_int : Integrable (fun ω ↦ 2 * ‖g ω‖ * m) μ :=
      (hg_norm_int.const_mul 2).mul_const m
    rw [integral_add (f := fun ω ↦ ‖g ω‖ ^ 2 - 2 * ‖g ω‖ * m) (g := fun _ ↦ m ^ 2)
        (hg_sq_int.sub h2m_int) (integrable_const (m ^ 2)),
      integral_sub (f := fun ω ↦ ‖g ω‖ ^ 2) (g := fun ω ↦ 2 * ‖g ω‖ * m)
        hg_sq_int h2m_int,
      integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ ω, ‖g ω‖ ^ 2 ∂μ) - 2 * m * m + m ^ 2 = _
    ring
  rw [hexp, sub_nonneg] at hvar_nn
  exact Real.le_sqrt_of_sq_le hvar_nn

/-- Cauchy–Schwarz `L^1`-to-`L^2` bound for the AABK iterate error on a probability space
(`\label{cor:asymp}`(2)): `E[‖x_k - xHat‖] ≤ √(E[‖x_k - xHat‖^2])`. -/
theorem integral_norm_le_sqrt_integral_norm_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (w : Fin m → ℝ)
    {p σ : Fin m → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    (x₀Star xHat : EuclideanSpace ℝ (Fin n)) {I : ℕ → Fin τ → Ω → Fin m}
    {ε : ℕ → Fin τ → Ω → ℝ} (hstep : AABKStepAssumptions μ ℱ p σ I ε)
    (η : ℕ → ℝ) (k : ℕ) :
    (∫ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω)
        η k - xHat‖ ∂μ) ≤
      Real.sqrt (∫ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω)
        (fun t j ↦ ε t j ω) η k - xHat‖ ^ 2 ∂μ) :=
  integral_norm_le_sqrt_integral_norm_sq_of_memLp
    ((memLp_aabkPrimalIter A b w hf x₀Star hstep η k).sub (memLp_const xHat))

private lemma aabk_params_pos {m n τ : ℕ} (hτ : 0 < τ) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {p w : Fin m → ℝ} {α θ U : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) (hU : specMax (aabkMatrix A w α τ) ≤ U) :
    0 < α ∧ 0 < frobNormSq A ∧ 0 < θ / frobNormSq A ∧ 0 < U ∧
      α * (θ / frobNormSq A) ≤ 4 * U := by
  have : NeZero m := hcoup.neZero
  have hα : 0 < α := hcoup.alpha_pos
  have hfrob : 0 < frobNormSq A := frobNormSq_pos_of_forall_rowVec_ne_zero hrow
  have hU_pos : 0 < U :=
    (specMax_aabkMatrix_pos A hτ hα.le (hcoup.weight_pos hrow)).trans_le hU
  exact ⟨hα, hfrob, div_pos heb.pos hfrob, hU_pos,
    alpha_mul_gamma_le_four_mul_of_le hτ hcoup hrow hf hxHat heb hU⟩

/-- Main convergence theorem for AABK (`\label{thm:main}`, `\label{eq:main-rate}`,
`\label{app:thm-proof}`) with any spectral upper bound `U ≥ σ_max(T)`. -/
theorem aabk_convergence_of_upperBound {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ U : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ_pos : ∃ i, 0 < σ i)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (hU : specMax (aabkMatrix A w α τ) ≤ U) :
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let x₀ : EuclideanSpace ℝ (Fin n) := gradient (fConj f) x₀Star
    let β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star x₀ xHat / C
    let η : ℕ → ℝ := etaOpt α γ U β₀
    let β : ℕ → ℝ := betaSeq α γ U β₀
    let xStar : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    0 < C ∧ 0 ≤ β₀ ∧ (x₀ ≠ xHat → 0 < β₀) ∧
      (∀ k, ∫ ω, bregmanDist f (xStar k ω) (x k ω) xHat ∂μ ≤ (C / (τ : ℝ)) * β k) ∧
      (∀ k, ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤ (2 * C / (τ : ℝ)) * β k) ∧
      (∀ k, ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤ 2 * hSeq α γ U β₀
        (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace τ k / frobNormSq A) ∧
      Antitone β ∧ (x₀ ≠ xHat → StrictAnti β) ∧ Tendsto β atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖x k ω - xHat‖ ∂μ) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨hα, hfrob, hγ, hU_pos, hαγ⟩ := aabk_params_pos hτ hcoup hrow hf hxHat heb hU
  have hC : 0 < noiseConst p w A σ := noiseConst_pos hcoup hrow hσ_pos
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hf_cont : Continuous f := continuous_of_strongConvexOn_univ zero_le_one hf
  have hx₀_sub : x₀Star ∈ subdiff f (gradient (fConj f) x₀Star) :=
    gradient_fConj_mem_subdiff zero_lt_one hf hf_cont x₀Star
  have hD₀_nn : 0 ≤ bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat :=
    bregmanDist_nonneg hx₀_sub xHat
  have hβ₀_nn : 0 ≤ (τ : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat /
      noiseConst p w A σ := by positivity
  have hβ₀_pos : gradient (fConj f) x₀Star ≠ xHat →
      0 < (τ : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat /
        noiseConst p w A σ := fun hne ↦ by
    have hlb := bregmanDist_ge_half_mul_norm_sq hf hx₀_sub xHat
    have hnorm : 0 < ‖gradient (fConj f) x₀Star - xHat‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hD₀_pos : 0 < bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat := by linarith
    positivity
  set γ : ℝ := θ / frobNormSq A; set C : ℝ := noiseConst p w A σ
  set x₀ : EuclideanSpace ℝ (Fin n) := gradient (fConj f) x₀Star
  set β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star x₀ xHat / C
  set η : ℕ → ℝ := etaOpt α γ U β₀; set β : ℕ → ℝ := betaSeq α γ U β₀
  have hbreg : ∀ k, ∫ ω, bregmanDist f
        (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
        (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
        xHat ∂μ ≤ (C / (τ : ℝ)) * β k := fun k ↦ by
    induction k with
    | zero =>
      simp only [aabkDualIter_zero, aabkPrimalIter_zero, integral_const, probReal_univ, one_smul]
      change bregmanDist f x₀Star x₀ xHat ≤ (C / (τ : ℝ)) * betaSeq α γ U β₀ 0
      rw [betaSeq_zero]; dsimp only [β₀]; field_simp; exact le_rfl
    | succ k ih =>
      have hη_nn := etaOpt_nonneg hα hγ hU_pos hαγ hβ₀_nn k
      have hη_le := (etaOpt_lt_inv hα hγ hU_pos hαγ hβ₀_nn k).le
      have hstep_k := integral_bregmanDist_aabkIter_succ_le hτ hcoup hf hxHat heb hx₀Star
        hstep k hU hη_nn hη_le
      have hcoef_nn := one_sub_mul_etaOpt_nonneg hα hγ hU_pos hαγ hβ₀_nn k
      have hmul := mul_le_mul_of_nonneg_left ih hcoef_nn
      have hquad := betaSeq_succ_eq_quad hα hγ hU_pos hαγ hβ₀_nn k
      have hcomb : (1 - γ * α * η k * (1 - η k * U)) * ((C / (τ : ℝ)) * β k) +
          (η k ^ 2 / (2 * (τ : ℝ))) * C = (C / (τ : ℝ)) * β (k + 1) := by
        dsimp only [η, β]; rw [hquad]; ring
      linarith
  have hmse : ∀ k, ∫ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω)
      (fun t j ↦ ε t j ω) η k - xHat‖ ^ 2 ∂μ ≤ (2 * C / (τ : ℝ)) * β k := fun k ↦ by
    have hx_memLp := (memLp_aabkPrimalIter A b w hf x₀Star hstep η k).sub (memLp_const xHat)
    have hint_sq : Integrable (fun ω ↦ ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω)
        (fun t j ↦ ε t j ω) η k - xHat‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hx_memLp.aestronglyMeasurable).mp hx_memLp
    have hint_D := (integrable_bregmanDist_aabkIter A b w hf x₀Star xHat hstep η k).const_mul 2
    have hpt : ∀ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω)
          η k - xHat‖ ^ 2 ≤
        2 * bregmanDist f
          (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
          (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
          xHat := fun ω ↦ by
      have hlb := bregmanDist_ge_half_mul_norm_sq hf
        (aabkDualIter_mem_subdiff A b w hf x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
        xHat
      linarith
    have hint_mono := integral_mono hint_sq hint_D hpt
    rw [integral_const_mul] at hint_mono
    have hbound : 2 * ∫ ω, bregmanDist f
          (aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
          (aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k)
          xHat ∂μ ≤ (2 * C / (τ : ℝ)) * β k :=
      (mul_le_mul_of_nonneg_left (hbreg k) zero_le_two).trans_eq (by ring)
    exact hint_mono.trans hbound
  have hmse_hSeq : ∀ k, ∫ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω)
      (fun t j ↦ ε t j ω) η k - xHat‖ ^ 2 ∂μ ≤
      2 * hSeq α γ U β₀ (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace τ k /
        frobNormSq A := fun k ↦ by
    have heq : 2 * hSeq α γ U β₀ (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace
        τ k / frobNormSq A = (2 * C / (τ : ℝ)) * β k := by
      rw [hSeq_def]
      have hC_eq := noiseConst_eq_alpha_div_frob_mul_trace (σ := σ) hcoup
      change 2 * (α * (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace * β k /
          (τ : ℝ)) / frobNormSq A = (2 * noiseConst p w A σ / (τ : ℝ)) * β k
      rw [hC_eq]; field_simp [hfrob.ne', hτ_pos.ne']
    rw [heq]; exact hmse k
  have hant : Antitone β := betaSeq_antitone hα hγ hU_pos hαγ hβ₀_nn
  have hstrict : x₀ ≠ xHat → StrictAnti β := fun hne ↦
    betaSeq_strictAnti hα hγ hU_pos hαγ (hβ₀_pos hne)
  have hβ_lim : Tendsto β atTop (𝓝 0) := tendsto_betaSeq_zero hα hγ hU_pos hαγ hβ₀_nn
  have hmse_lim : Tendsto (fun k ↦ ∫ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω)
      (fun t j ↦ ε t j ω) η k - xHat‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hβ_lim.const_mul (2 * C / (τ : ℝ)))
      (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hmse
  have hl1_lim : Tendsto (fun k ↦ ∫ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω)
      (fun t j ↦ ε t j ω) η k - xHat‖ ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hmse_lim)
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ integral_norm_le_sqrt_integral_norm_sq A b w hf x₀Star xHat hstep η k)
  exact ⟨hC, hβ₀_nn, hβ₀_pos, hbreg, hmse, hmse_hSeq, hant, hstrict, hβ_lim, hmse_lim, hl1_lim⟩

/-- Main convergence theorem (`\label{thm:main}`, `\label{eq:main-rate}`) at `U = σ_max(T)`. -/
theorem aabk_convergence {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ_pos : ∃ i, 0 < σ i)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) :
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let U : ℝ := specMax (aabkMatrix A w α τ)
    let x₀ : EuclideanSpace ℝ (Fin n) := gradient (fConj f) x₀Star
    let β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star x₀ xHat / C
    let η : ℕ → ℝ := etaOpt α γ U β₀
    let β : ℕ → ℝ := betaSeq α γ U β₀
    let xStar : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    0 < C ∧ 0 ≤ β₀ ∧ (x₀ ≠ xHat → 0 < β₀) ∧
      (∀ k, ∫ ω, bregmanDist f (xStar k ω) (x k ω) xHat ∂μ ≤ (C / (τ : ℝ)) * β k) ∧
      (∀ k, ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤ (2 * C / (τ : ℝ)) * β k) ∧
      (∀ k, ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤ 2 * hSeq α γ U β₀
        (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace τ k / frobNormSq A) ∧
      Antitone β ∧ (x₀ ≠ xHat → StrictAnti β) ∧ Tendsto β atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖x k ω - xHat‖ ∂μ) atTop (𝓝 0) :=
  aabk_convergence_of_upperBound hτ hcoup hrow hσ_pos hf hxHat heb hx₀Star hstep le_rfl

/-- Certified monotonicity of the MSE convergence-rate bound in batch size `τ ≥ 1`
(`\label{prop:taumono}`(2)) using `aabkSpectralUpperBound`. -/
theorem aabk_rateBound_mono_upperBound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ_pos : ∃ i, 0 < σ i)
    (hcond : α * specMax A ^ 2 / frobNormSq A ≤ specMax (Matrix.diagonal w))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (k : ℕ) :
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let U : ℕ → ℝ := aabkSpectralUpperBound A w α
    (2 * C / (τ₂ : ℝ)) * betaSeq α γ (U τ₂) ((τ₂ : ℝ) * D₀ / C) k ≤
      (2 * C / (τ₁ : ℝ)) * betaSeq α γ (U τ₁) ((τ₁ : ℝ) * D₀ / C) k := by
  dsimp only
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hU_spec := specMax_aabkMatrix_le_upperBound A w hτ₂ hcoup.alpha_pos.le
  obtain ⟨hα, _, hγ, hU₂, hαγ⟩ := aabk_params_pos hτ₂ hcoup hrow hf hxHat heb hU_spec
  have hC : 0 < noiseConst p w A σ := noiseConst_pos hcoup hrow hσ_pos
  have hmono := div_tau_mul_betaSeq_mono hτ₁ hτ hα hγ hU₂
    (aabkSpectralUpperBound_antitone hcond hτ₁ hτ) hαγ hC hD₀ k
  set γ := θ / frobNormSq A; set C := noiseConst p w A σ; set U := aabkSpectralUpperBound A w α
  have hl : (2 * C / (τ₂ : ℝ)) * betaSeq α γ (U τ₂) ((τ₂ : ℝ) * D₀ / C) k =
      2 * ((C / (τ₂ : ℝ)) * betaSeq α γ (U τ₂) ((τ₂ : ℝ) * D₀ / C) k) := by ring
  have hr : (2 * C / (τ₁ : ℝ)) * betaSeq α γ (U τ₁) ((τ₁ : ℝ) * D₀ / C) k =
      2 * ((C / (τ₁ : ℝ)) * betaSeq α γ (U τ₁) ((τ₁ : ℝ) * D₀ / C) k) := by ring
  linarith

/-- Unconditional monotonicity of the MSE convergence-rate bound in batch size `τ ≥ 1` for the
optimal noise-aware weights `noiseOptWeight A σ α` and probabilities `noiseOptProb A σ`
(`\label{prop:taumono}`(3)). -/
theorem aabk_rateBound_mono_noiseOpt {m n : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {σ : Fin m → ℝ} {α θ : ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (k : ℕ) :
    let p := noiseOptProb A σ
    let w := noiseOptWeight A σ α
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let U : ℕ → ℝ := aabkSpectralUpperBound A w α
    (2 * C / (τ₂ : ℝ)) * betaSeq α γ (U τ₂) ((τ₂ : ℝ) * D₀ / C) k ≤
      (2 * C / (τ₁ : ℝ)) * betaSeq α γ (U τ₁) ((τ₁ : ℝ) * D₀ / C) k :=
  aabk_rateBound_mono_upperBound (isCoupling_noiseOpt hrow hσ hα) hrow ⟨0, hσ 0⟩
    (alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight
      (ne_zero_of_forall_rowVec_ne_zero hrow) hσ hα.le)
    hf hxHat heb hD₀ hτ₁ hτ k

/-- For `τ₂ ≥ τ₁ ≥ 1` and a `τ₂`-batch AABK run with `U(τ₂) = aabkSpectralUpperBound A w α τ₂`,
the expected squared error is bounded by the `τ₁`-batch MSE rate bound
(`\label{prop:taumono}`(2)). -/
theorem aabk_mse_le_mono_upperBound {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ₁ τ₂ : ℕ}
    (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ_pos : ∃ i, 0 < σ i)
    (hcond : α * specMax A ^ 2 / frobNormSq A ≤ specMax (Matrix.diagonal w))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ₂ → Ω → Fin m} {ε : ℕ → Fin τ₂ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (k : ℕ) :
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let U : ℕ → ℝ := aabkSpectralUpperBound A w α
    let D₀ : ℝ := bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat
    let η : ℕ → ℝ := etaOpt α γ (U τ₂) ((τ₂ : ℝ) * D₀ / C)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      aabkPrimalIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) η t
    ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤
      (2 * C / (τ₁ : ℝ)) * betaSeq α γ (U τ₁) ((τ₁ : ℝ) * D₀ / C) k := by
  dsimp only
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ
  have hU_spec := specMax_aabkMatrix_le_upperBound A w hτ₂ hcoup.alpha_pos.le
  have hconv := aabk_convergence_of_upperBound hτ₂ hcoup hrow hσ_pos hf hxHat heb hx₀Star
    hstep hU_spec
  have hD₀ : 0 ≤ bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat :=
    bregmanDist_nonneg (gradient_fConj_mem_subdiff zero_lt_one hf
      (continuous_of_strongConvexOn_univ zero_le_one hf) x₀Star) xHat
  exact (hconv.2.2.2.2.1 k).trans
    (aabk_rateBound_mono_upperBound hcoup hrow hσ_pos hcond hf hxHat heb hD₀ hτ₁ hτ k)

/-- Unconditional MSE monotonicity in batch size (`\label{prop:taumono}`(3)) for optimal
noise-aware weights `noiseOptWeight A σ α` and probabilities `noiseOptProb A σ`. -/
theorem aabk_mse_le_mono_noiseOpt {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ₁ τ₂ : ℕ} [NeZero m]
    (hτ₁ : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {σ : Fin m → ℝ} {α θ : ℝ}
    (hrow : ∀ i, rowVec A i ≠ 0) (hσ : ∀ i, 0 < σ i) (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ₂ → Ω → Fin m} {ε : ℕ → Fin τ₂ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ (noiseOptProb A σ) σ I ε) (k : ℕ) :
    let p := noiseOptProb A σ
    let w := noiseOptWeight A σ α
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let U : ℕ → ℝ := aabkSpectralUpperBound A w α
    let D₀ : ℝ := bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat
    let η : ℕ → ℝ := etaOpt α γ (U τ₂) ((τ₂ : ℝ) * D₀ / C)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      aabkPrimalIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) η t
    ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤
      (2 * C / (τ₁ : ℝ)) * betaSeq α γ (U τ₁) ((τ₁ : ℝ) * D₀ / C) k :=
  aabk_mse_le_mono_upperBound hτ₁ hτ (isCoupling_noiseOpt hrow hσ hα) hrow ⟨0, hσ 0⟩
    (alpha_mul_specMax_sq_div_frob_le_specMax_diagonal_noiseOptWeight
      (ne_zero_of_forall_rowVec_ne_zero hrow) hσ hα.le)
    hf hxHat heb hx₀Star hstep k

/-- Global `L^1` error bound `E[‖x_k - xHat‖] ≤ √(2 C / τ * β_k)` for all `k` under any
spectral upper bound `U ≥ σ_max(T)`. -/
theorem aabk_l1_le_sqrt_of_upperBound {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ U : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ_pos : ∃ i, 0 < σ i)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (hU : specMax (aabkMatrix A w α τ) ≤ U) (k : ℕ) :
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat / C
    let η : ℕ → ℝ := etaOpt α γ U β₀
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      aabkPrimalIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) η t
    ∫ ω, ‖x k ω - xHat‖ ∂μ ≤ Real.sqrt ((2 * C / (τ : ℝ)) * betaSeq α γ U β₀ k) := by
  dsimp only
  have hconv := aabk_convergence_of_upperBound hτ hcoup hrow hσ_pos hf hxHat heb hx₀Star hstep hU
  have hl1 := integral_norm_le_sqrt_integral_norm_sq A b w hf x₀Star xHat hstep
    (etaOpt α (θ / frobNormSq A) U ((τ : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star)
      xHat / noiseConst p w A σ)) k
  exact hl1.trans (Real.sqrt_le_sqrt (hconv.2.2.2.2.1 k))

/-- Late-iteration `L^1` convergence rate (`\label{cor:asymp}`(2)) for any spectral upper bound
`U ≥ σ_max(T)` when `x₀ ≠ xHat`. -/
theorem aabk_late_l1_rate_of_upperBound {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ U : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ_pos : ∃ i, 0 < σ i)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (hU : specMax (aabkMatrix A w α τ) ≤ U)
    (hx₀_ne : gradient (fConj f) x₀Star ≠ xHat) :
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat / C
    let η : ℕ → ℝ := etaOpt α γ U β₀
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    ∃ M, ∀ᶠ k in atTop, ∫ ω, ‖x k ω - xHat‖ ∂μ ≤
      (2 / (γ * α * Real.sqrt (τ : ℝ))) * Real.sqrt (C / (k : ℝ)) *
        (1 + M * (Real.log (k : ℝ) / (k : ℝ))) := by
  dsimp only
  obtain ⟨hα, _, hγ, hU_pos, hαγ⟩ := aabk_params_pos hτ hcoup hrow hf hxHat heb hU
  have hconv := aabk_convergence_of_upperBound hτ hcoup hrow hσ_pos hf hxHat heb hx₀Star hstep hU
  have hC : 0 < noiseConst p w A σ := hconv.1
  have hβ₀ : 0 < (τ : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat /
      noiseConst p w A σ := hconv.2.2.1 hx₀_ne
  obtain ⟨M₀, hev⟩ := betaSeq_div_sub_one_eventually_le hα hγ hU_pos hαγ hβ₀
  refine ⟨max M₀ 0, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with k hk_bd hk2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_gt : (1 : ℝ) < k := Nat.one_lt_cast.mpr (by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt
  have hlog_div_nn : 0 ≤ Real.log (k : ℝ) / (k : ℝ) := div_nonneg hlog_pos.le hk_pos.le
  set γ : ℝ := θ / frobNormSq A
  set C : ℝ := noiseConst p w A σ
  set β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star) xHat / C
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hratio_le : betaSeq α γ U β₀ k / (2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) ≤
      1 + M * (Real.log (k : ℝ) / (k : ℝ)) := by
    have h1 := (abs_le.mp hk_bd).2
    have h2 : M₀ * (Real.log (k : ℝ) / (k : ℝ)) ≤ M * (Real.log (k : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_div_nn
    linarith
  have hden_pos : 0 < 2 / (α ^ 2 * γ ^ 2 * (k : ℝ)) := by positivity
  have hβ_le : betaSeq α γ U β₀ k ≤
      (2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) * (1 + M * (Real.log (k : ℝ) / (k : ℝ))) :=
    (div_le_iff₀ hden_pos).mp hratio_le |>.trans_eq (by ring)
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hprod_le : (2 * C / (τ : ℝ)) * betaSeq α γ U β₀ k ≤
      ((2 / (γ * α * Real.sqrt (τ : ℝ))) ^ 2 * (C / (k : ℝ))) *
        (1 + M * (Real.log (k : ℝ) / (k : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hβ_le (by positivity : 0 ≤ 2 * C / (τ : ℝ))
    have hsq_τ : Real.sqrt (τ : ℝ) ^ 2 = (τ : ℝ) := Real.sq_sqrt hτ_pos.le
    have hid : (2 * C / (τ : ℝ)) * (2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) =
        (2 / (γ * α * Real.sqrt (τ : ℝ))) ^ 2 * (C / (k : ℝ)) := by
      have hsqrt_ne : Real.sqrt (τ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hτ_pos).ne'
      calc (2 * C / (τ : ℝ)) * (2 / (α ^ 2 * γ ^ 2 * (k : ℝ)))
          = (2 * C / (Real.sqrt (τ : ℝ) ^ 2)) * (2 / (α ^ 2 * γ ^ 2 * (k : ℝ))) := by rw [hsq_τ]
        _ = (2 / (γ * α * Real.sqrt (τ : ℝ))) ^ 2 * (C / (k : ℝ)) := by field_simp
    rwa [← mul_assoc, hid] at hmul
  have hl1_le := aabk_l1_le_sqrt_of_upperBound hτ hcoup hrow hσ_pos hf hxHat heb hx₀Star
    hstep hU k
  have hsqrt_le : Real.sqrt ((2 * C / (τ : ℝ)) * betaSeq α γ U β₀ k) ≤
      Real.sqrt (((2 / (γ * α * Real.sqrt (τ : ℝ))) ^ 2 * (C / (k : ℝ))) *
        (1 + M * (Real.log (k : ℝ) / (k : ℝ)))) := Real.sqrt_le_sqrt hprod_le
  have hsqrt_eq : Real.sqrt (((2 / (γ * α * Real.sqrt (τ : ℝ))) ^ 2 * (C / (k : ℝ))) *
        (1 + M * (Real.log (k : ℝ) / (k : ℝ)))) =
      (2 / (γ * α * Real.sqrt (τ : ℝ))) * Real.sqrt (C / (k : ℝ)) *
        Real.sqrt (1 + M * (Real.log (k : ℝ) / (k : ℝ))) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hsqrt_one : Real.sqrt (1 + M * (Real.log (k : ℝ) / (k : ℝ))) ≤
      1 + M * (Real.log (k : ℝ) / (k : ℝ)) := by
    have ht_nn : 0 ≤ M * (Real.log (k : ℝ) / (k : ℝ)) := mul_nonneg hM_nn hlog_div_nn
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hpre_nn : 0 ≤ (2 / (γ * α * Real.sqrt (τ : ℝ))) * Real.sqrt (C / (k : ℝ)) := by
    positivity
  calc ∫ ω, ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω)
          (etaOpt α γ U β₀) k - xHat‖ ∂μ
      ≤ Real.sqrt ((2 * C / (τ : ℝ)) * betaSeq α γ U β₀ k) := hl1_le
    _ ≤ (2 / (γ * α * Real.sqrt (τ : ℝ))) * Real.sqrt (C / (k : ℝ)) *
          Real.sqrt (1 + M * (Real.log (k : ℝ) / (k : ℝ))) := hsqrt_le.trans_eq hsqrt_eq
    _ ≤ (2 / (γ * α * Real.sqrt (τ : ℝ))) * Real.sqrt (C / (k : ℝ)) *
          (1 + M * (Real.log (k : ℝ) / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_one hpre_nn

/-- Late-iteration `L^1` convergence rate (`\label{cor:asymp}`(2)) at `U = σ_max(T)`. -/
theorem aabk_late_l1_rate {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0) (hσ_pos : ∃ i, 0 < σ i)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (hx₀_ne : gradient (fConj f) x₀Star ≠ xHat) :
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let U : ℝ := specMax (aabkMatrix A w α τ)
    let x₀ : EuclideanSpace ℝ (Fin n) := gradient (fConj f) x₀Star
    let β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star x₀ xHat / C
    let η : ℕ → ℝ := etaOpt α γ U β₀
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    ∃ M, ∀ᶠ k in atTop, ∫ ω, ‖x k ω - xHat‖ ∂μ ≤
      (2 / (γ * α * Real.sqrt (τ : ℝ))) * Real.sqrt (C / (k : ℝ)) *
        (1 + M * (Real.log (k : ℝ) / (k : ℝ))) :=
  aabk_late_l1_rate_of_upperBound hτ hcoup hrow hσ_pos hf hxHat heb hx₀Star hstep le_rfl hx₀_ne

end MainConvergenceTheorems

/-! ### 3. Section 2.6 Fixed-Step Auxiliary Run (`\label{sec:hyper}`) -/

section FixedStepAuxiliaryRun

/-- One-step expected Bregman descent for the auxiliary constant-step AABK run with step size
`η_k = 1 / (2 σ_max(T))` (`\label{sec:hyper}`, line 460). -/
theorem aabk_constStep_oneStep_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (k : ℕ) :
    let sT : ℝ := specMax (aabkMatrix A w α τ)
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let η : ℕ → ℝ := fun _ ↦ 1 / (2 * sT)
    let xStar : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      aabkDualIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) η t
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      aabkPrimalIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) η t
    ∫ ω, bregmanDist f (xStar (k + 1) ω) (x (k + 1) ω) xHat ∂μ ≤
      (1 - α * γ / (4 * sT)) * ∫ ω, bregmanDist f (xStar k ω) (x k ω) xHat ∂μ +
        C / (8 * (τ : ℝ) * sT ^ 2) := by
  dsimp only
  have : NeZero m := hcoup.neZero
  have hsT : 0 < specMax (aabkMatrix A w α τ) :=
    specMax_aabkMatrix_pos A hτ hcoup.alpha_pos.le (hcoup.weight_pos hrow)
  have hη_nn : (0 : ℝ) ≤ 1 / (2 * specMax (aabkMatrix A w α τ)) := by positivity
  have hη_le : 1 / (2 * specMax (aabkMatrix A w α τ)) ≤ 1 / specMax (aabkMatrix A w α τ) :=
    div_le_div_of_nonneg_left zero_le_one hsT (by linarith)
  have hstep_k := integral_bregmanDist_aabkIter_succ_le_specMax
    (η := fun _ ↦ 1 / (2 * specMax (aabkMatrix A w α τ))) hτ hcoup hf hxHat heb hx₀Star hstep k
    hη_nn hη_le
  have hc1 : 1 - θ / frobNormSq A * α * (1 / (2 * specMax (aabkMatrix A w α τ))) *
      (1 - 1 / (2 * specMax (aabkMatrix A w α τ)) * specMax (aabkMatrix A w α τ)) =
      1 - α * (θ / frobNormSq A) / (4 * specMax (aabkMatrix A w α τ)) := by
    field_simp; ring
  have hc2 : (1 / (2 * specMax (aabkMatrix A w α τ))) ^ 2 / (2 * (τ : ℝ)) *
      noiseConst p w A σ =
      noiseConst p w A σ / (8 * (τ : ℝ) * specMax (aabkMatrix A w α τ) ^ 2) := by
    have hτ_ne : (τ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hτ).ne'
    field_simp; ring
  rwa [hc1, hc2] at hstep_k

/-- Unrolled expected Bregman-distance bound for the auxiliary constant-step AABK run with step
size `η_k = 1 / (2 σ_max(T))` (`\label{sec:hyper}`, line 464). -/
theorem aabk_constStep_bregmanDist_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {m n τ : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {p w σ : Fin m → ℝ} {α θ : ℝ}
    (hcoup : IsCoupling A p w α) (hrow : ∀ i, rowVec A i ≠ 0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ 1 f)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : A.toEuclideanLin xHat = b)
    (heb : HasBregmanErrorBound A b f xHat θ)
    {x₀Star : EuclideanSpace ℝ (Fin n)} (hx₀Star : x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {I : ℕ → Fin τ → Ω → Fin m} {ε : ℕ → Fin τ → Ω → ℝ}
    (hstep : AABKStepAssumptions μ ℱ p σ I ε) (k : ℕ) :
    let sT : ℝ := specMax (aabkMatrix A w α τ)
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let x₀ : EuclideanSpace ℝ (Fin n) := gradient (fConj f) x₀Star
    let η : ℕ → ℝ := fun _ ↦ 1 / (2 * sT)
    let xStar : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      aabkDualIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) η t
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      aabkPrimalIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) η t
    ∫ ω, bregmanDist f (xStar k ω) (x k ω) xHat ∂μ ≤
      (1 - α * γ / (4 * sT)) ^ k * bregmanDist f x₀Star x₀ xHat +
        C / (2 * (τ : ℝ) * α * γ * sT) := by
  dsimp only
  obtain ⟨hα, _, hγ, hsT, hαγ⟩ := aabk_params_pos hτ hcoup hrow hf hxHat heb le_rfl
  have hcNoise : 0 ≤ noiseConst p w A σ := noiseConst_nonneg hcoup.prob_nonneg w A σ
  let u : ℕ → ℝ := fun t ↦ ∫ ω, bregmanDist f
    (aabkDualIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω)
      (fun _ ↦ 1 / (2 * specMax (aabkMatrix A w α τ))) t)
    (aabkPrimalIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω)
      (fun _ ↦ 1 / (2 * specMax (aabkMatrix A w α τ))) t) xHat ∂μ
  have hrec : ∀ t, u (t + 1) ≤
      (1 - α * (θ / frobNormSq A) / (4 * specMax (aabkMatrix A w α τ))) * u t +
        noiseConst p w A σ / (8 * (τ : ℝ) * specMax (aabkMatrix A w α τ) ^ 2) :=
    fun t ↦ aabk_constStep_oneStep_le hτ hcoup hrow hf hxHat heb hx₀Star hstep t
  have hunroll := geometric_recurrence_unroll_constStep (u := u) hα hγ hsT hαγ hτ hcNoise hrec k
  simpa only [u, aabkDualIter_zero, aabkPrimalIter_zero, integral_const, probReal_univ, one_smul]
    using hunroll

end FixedStepAuxiliaryRun

end Papers.arxiv_2607_16003
