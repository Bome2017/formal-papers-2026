module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debraj Banerjee, Santanu Mahapatra, Kunal N. Chaudhury,
"Local-Minima-Preserving Continuous Relaxation of Ising Problems",
arXiv:2606.30333 (v1), https://arxiv.org/abs/2606.30333.
Original paper copyright (c) 2026 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Calculus.SecondOrderTaylor
public import Papers.arxiv_2606_30333.HypercubeOpt
public import Papers.arxiv_2606_30333.IsingModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Landscape Equivalence Theorem for Continuous Ising Relaxations

Continuous Hamiltonian relaxation `Papers.arxiv_2606_30333.relaxedHamiltonian` on the scaled
hypercube `[-λ, λ]^n` and proof of the landscape equivalence theorem (in
`namespace Papers.arxiv_2606_30333`):

1. Continuous Ising energy `Papers.arxiv_2606_30333.isingContEnergy`, separable attractor
   regularizer `Papers.arxiv_2606_30333.attractorSum`, and relaxed Hamiltonian
   `Papers.arxiv_2606_30333.relaxedHamiltonian`.
2. Coordinate-line expansion, Fréchet differentiability, and partial-derivative formula
   `Papers.arxiv_2606_30333.fderiv_relaxedHamiltonian_single`.
3. Corner-localization lemma (`Papers.arxiv_2606_30333.contLocalMinSet_subset_scaledSpinCube`):
   under strict interior concavity `f''(x) < 0` on `(-λ, λ)`, every local minimizer over
   `[-λ, λ]^n` lies at a corner `{-λ, λ}^n`.
4. Discrete-to-continuous embedding
   (`Papers.arxiv_2606_30333.smul_isingLocalMinSet_subset_contLocalMinSet`) and
   continuous-to-discrete recovery
   (`Papers.arxiv_2606_30333.contLocalMinSet_subset_smul_isingLocalMinSet`).
5. **Landscape Equivalence Theorem**
   (`Papers.arxiv_2606_30333.contLocalMinSet_eq_smul_isingLocalMinSet`): for every coupling
   matrix `J` and admissible attractor `f`,
   `contLocalMinSet J f r = (fun s ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet J`.

## Main declarations

- `Papers.arxiv_2606_30333.isingContEnergy`, `Papers.arxiv_2606_30333.attractorSum`,
  `Papers.arxiv_2606_30333.relaxedHamiltonian`, `Papers.arxiv_2606_30333.contLocalMinSet`.
- `Papers.arxiv_2606_30333.isingContEnergy_toLp_smul`,
  `Papers.arxiv_2606_30333.hasFDerivAt_isingContEnergy`,
  `Papers.arxiv_2606_30333.hasFDerivAt_relaxedHamiltonian`,
  `Papers.arxiv_2606_30333.fderiv_relaxedHamiltonian_single`.
- `Papers.arxiv_2606_30333.contLocalMinSet_subset_scaledSpinCube`.
- `Papers.arxiv_2606_30333.smul_isingLocalMinSet_subset_contLocalMinSet`,
  `Papers.arxiv_2606_30333.contLocalMinSet_subset_smul_isingLocalMinSet_of_le_margin`,
  `Papers.arxiv_2606_30333.contLocalMinSet_subset_smul_isingLocalMinSet`.
- `Papers.arxiv_2606_30333.contLocalMinSet_eq_smul_isingLocalMinSet`,
  `Papers.arxiv_2606_30333.mem_contLocalMinSet_iff_mem_scaledSpinCube_and_signVec`,
  `Papers.arxiv_2606_30333.mem_contLocalMinSet_iff_signVec_of_mem_scaledSpinCube`,
  `Papers.arxiv_2606_30333.contLocalMinSet_zero`.

## Source correspondence

- `\label{eq:IsingD}`, `\label{eq:attractor_class}` (`isingContEnergy`,
  `attractorSum`, `relaxedHamiltonian`, `contLocalMinSet`).
- `\label{lemma:S_hat_in_corner}` (`contLocalMinSet_subset_scaledSpinCube`).
- `\label{lemma:S_star_subset_S_hat}` (`smul_isingLocalMinSet_subset_contLocalMinSet`).
- `\label{lemma:S_hat_subset_S_star}` (`contLocalMinSet_subset_smul_isingLocalMinSet`).
- `\label{thm:S_hat_equals_S_star}` (`contLocalMinSet_eq_smul_isingLocalMinSet`,
  `mem_contLocalMinSet_iff_mem_scaledSpinCube_and_signVec`,
  `mem_contLocalMinSet_iff_signVec_of_mem_scaledSpinCube`).

## Formalization Notes

- In the prose restatement of `\label{thm:S_hat_equals_S_star}` (`\x^* \in
  \loc_{\lambda\bbQ_n}(\cH) \iff \sign(\x^*) \in \loc_{\bbH_n}(\cE)`), the corner constraint
  `x^* ∈ scaledSpinCube n r` is implicit; the exact equivalence for arbitrary `x ∈ scaledCube n r`
  is `mem_contLocalMinSet_iff_mem_scaledSpinCube_and_signVec`, and on `scaledSpinCube n r` it is
  `mem_contLocalMinSet_iff_signVec_of_mem_scaledSpinCube`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2606_30333

/-! ### Continuous Ising energy, attractor sum, and relaxed Hamiltonian -/

section HamiltonianAndDerivs

variable {n : ℕ}

/-- Continuous extension of the homogeneous Ising energy `-(1 / 2) * (xᵀ J x)` to
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def isingContEnergy (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  isingEnergy J x.ofLp

/-- Definitional formula for `isingContEnergy`. -/
theorem isingContEnergy_def (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    isingContEnergy J x = -(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (J *ᵥ x.ofLp)) := rfl

@[simp, grind =]
theorem isingContEnergy_apply (J : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    isingContEnergy J x = -(1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (J *ᵥ x.ofLp)) := rfl

/-- Degree-two homogeneity on scaled spin vectors:
`isingContEnergy J (WithLp.toLp 2 (c • s)) = c ^ 2 * isingEnergy J s`. -/
theorem isingContEnergy_toLp_smul (J : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (s : Fin n → ℝ) :
    isingContEnergy J (WithLp.toLp 2 (c • s)) = c ^ 2 * isingEnergy J s := by
  simpa [isingContEnergy] using isingEnergy_smul J c s

/-- Coordinate-separable attractor regularizer `∑ i, f (x i)`. -/
def attractorSum (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, f (x i)

/-- Definitional formula for `attractorSum`. -/
theorem attractorSum_def (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    attractorSum f x = ∑ i : Fin n, f (x i) := rfl

@[simp, grind =]
theorem attractorSum_apply (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    attractorSum f x = ∑ i : Fin n, f (x i) := rfl

/-- Continuous-relaxation Hamiltonian `H(x) = E(x) + A_f(x)`. -/
noncomputable def relaxedHamiltonian (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  isingContEnergy J x + attractorSum f x

/-- Definitional formula for `relaxedHamiltonian`. -/
theorem relaxedHamiltonian_def (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    relaxedHamiltonian J f x = isingContEnergy J x + attractorSum f x := rfl

@[simp, grind =]
theorem relaxedHamiltonian_apply (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    relaxedHamiltonian J f x = isingContEnergy J x + ∑ i : Fin n, f (x i) := rfl

/-- Set of local minimizers of `relaxedHamiltonian J f` over the scaled hypercube `[-r, r]^n`. -/
def contLocalMinSet (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ scaledCube n r ∧ IsLocalMinOn (relaxedHamiltonian J f) (scaledCube n r) x}

/-- Definitional formula for `contLocalMinSet`. -/
theorem contLocalMinSet_def (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) (r : ℝ) :
    contLocalMinSet J f r =
      {x | x ∈ scaledCube n r ∧ IsLocalMinOn (relaxedHamiltonian J f) (scaledCube n r) x} := rfl

@[simp, grind =]
theorem mem_contLocalMinSet_iff (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ contLocalMinSet J f r ↔
      x ∈ scaledCube n r ∧ IsLocalMinOn (relaxedHamiltonian J f) (scaledCube n r) x := Iff.rfl

/-- Fréchet derivative linear functional `v ↦ -(J *ᵥ x) ⬝ᵥ v` of `isingContEnergy J` at `x`. -/
noncomputable def isingContGradCLM (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, (-(J *ᵥ x.ofLp) i) • EuclideanSpace.proj i

/-- Fréchet derivative linear functional `v ↦ ∑ i, (-(J *ᵥ x) i + deriv f (x i)) * v i` of
`relaxedHamiltonian J f` at `x`. -/
noncomputable def hamiltonianGradCLM (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, (-(J *ᵥ x.ofLp) i + deriv f (x i)) • EuclideanSpace.proj i

private lemma isingContEnergy_add_smul_expand (J : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : J.IsSymm) (x v : EuclideanSpace ℝ (Fin n)) :
    isingContEnergy J (x + v) =
      isingContEnergy J x - (∑ i : Fin n, (J *ᵥ x.ofLp) i * v i) + isingContEnergy J v := by
  have hcomm : x.ofLp ⬝ᵥ (J *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (J *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
  have hsum : (x.ofLp + v.ofLp) ⬝ᵥ (J *ᵥ (x.ofLp + v.ofLp)) =
      x.ofLp ⬝ᵥ (J *ᵥ x.ofLp) + 2 * (v.ofLp ⬝ᵥ (J *ᵥ x.ofLp)) +
        v.ofLp ⬝ᵥ (J *ᵥ v.ofLp) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    linarith
  have hdot : v.ofLp ⬝ᵥ (J *ᵥ x.ofLp) = ∑ i : Fin n, (J *ᵥ x.ofLp) i * v i := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [isingContEnergy_apply, show (x + v).ofLp = x.ofLp + v.ofLp from rfl, hsum, hdot,
    isingContEnergy_apply, isingContEnergy_apply]
  ring

/-- Fréchet differentiability of `isingContEnergy J` for a symmetric matrix `J`. -/
theorem hasFDerivAt_isingContEnergy {J : Matrix (Fin n) (Fin n) ℝ} (hSymm : J.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (isingContEnergy J) (isingContGradCLM J x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun v : EuclideanSpace ℝ (Fin n) ↦
      isingContEnergy J (x + v) - isingContEnergy J x - isingContGradCLM J x v) =
      isingContEnergy J := by
    ext v
    rw [isingContEnergy_add_smul_expand J hSymm x v]
    simp only [isingContGradCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [hrem]
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, |J i j|
  have hbound : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖isingContEnergy J v‖ ≤ (1 / 2 : ℝ) * M * ‖v‖ ^ 2 := by
    intro v
    rw [Real.norm_eq_abs, isingContEnergy_apply, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hcoord : ∀ i : Fin n, |v i| ≤ ‖v‖ := fun i ↦ PiLp.norm_apply_le v i
    have hdot_abs : |v.ofLp ⬝ᵥ (J *ᵥ v.ofLp)| ≤ M * ‖v‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec]
      calc
        |∑ i : Fin n, v i * ∑ j : Fin n, J i j * v j|
            ≤ ∑ i : Fin n, |v i * ∑ j : Fin n, J i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |v i| * |∑ j : Fin n, J i j * v j| :=
            Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin n, ‖v‖ * ∑ j : Fin n, |J i j * v j| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul (hcoord i) (Finset.abs_sum_le_sum_abs _ _)
              (abs_nonneg _) (norm_nonneg v)
        _ ≤ ∑ i : Fin n, ‖v‖ * ∑ j : Fin n, |J i j| * ‖v‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
        _ = M * ‖v‖ ^ 2 := by
            simp only [M, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
    calc
      (1 / 2 : ℝ) * |v.ofLp ⬝ᵥ (J *ᵥ v.ofLp)| ≤ (1 / 2 : ℝ) * (M * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdot_abs (by positivity)
      _ = (1 / 2 : ℝ) * M * ‖v‖ ^ 2 := by ring
  have hsq_o : (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ 2) =o[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      (fun v ↦ ‖v‖) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hc] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg v)
  have hbig : isingContEnergy J =O[𝓝 (0 : EuclideanSpace ℝ (Fin n))]
      (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * M)
      (Eventually.of_forall fun v ↦ (hbound v).trans_eq (by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_assoc]))
  exact Asymptotics.isLittleO_norm_right.mp (hbig.trans_isLittleO hsq_o)

/-- Fréchet differentiability of `relaxedHamiltonian J f` at `x` when `J` is symmetric and `f`
is differentiable at each coordinate `x i`. -/
theorem hasFDerivAt_relaxedHamiltonian {J : Matrix (Fin n) (Fin n) ℝ} (hSymm : J.IsSymm)
    {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ i : Fin n, DifferentiableAt ℝ f (x i)) :
    HasFDerivAt (relaxedHamiltonian J f) (hamiltonianGradCLM J f x) x := by
  have hE := hasFDerivAt_isingContEnergy hSymm x
  have hA : HasFDerivAt (attractorSum f)
      (∑ i : Fin n, deriv f (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (y i))
          (deriv f (x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i _ ↦ by
      have hp : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) → ℝ)
          (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      exact (hf i).hasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) x hp
    exact HasFDerivAt.fun_sum hcoord
  have hsum : hamiltonianGradCLM J f x =
      isingContGradCLM J x + ∑ i : Fin n, deriv f (x i) • EuclideanSpace.proj (𝕜 := ℝ) i := by
    simp only [hamiltonianGradCLM, isingContGradCLM, ← Finset.sum_add_distrib, ← add_smul]
  rw [hsum]
  exact hE.fun_add hA

/-- Coordinate partial derivative of `relaxedHamiltonian J f` along the `i`-th standard basis
vector: `-(J *ᵥ x.ofLp) i + deriv f (x i)`. -/
theorem fderiv_relaxedHamiltonian_single {J : Matrix (Fin n) (Fin n) ℝ} (hSymm : J.IsSymm)
    {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ i : Fin n, DifferentiableAt ℝ f (x i))
    (i : Fin n) :
    fderiv ℝ (relaxedHamiltonian J f) x (EuclideanSpace.single i (1 : ℝ)) =
      -(J *ᵥ x.ofLp) i + deriv f (x i) := by
  rw [(hasFDerivAt_relaxedHamiltonian hSymm hf).fderiv]
  simp only [hamiltonianGradCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  simp

end HamiltonianAndDerivs

/-! ### Corner localization, embedding, recovery, and Landscape Equivalence Theorem -/

section LandscapeEquivalence

variable {n : ℕ}

/-- **Corner localization**: if `J` is a coupling matrix and `f` is twice
differentiable on `(-r, r)` with `f''(x) < 0` for all `|x| < r`, then every local minimizer of
`relaxedHamiltonian J f` over `[-r, r]^n` lies at a hypercube corner `{-r, r}^n`. -/
theorem contLocalMinSet_subset_scaledSpinCube {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ x, |x| < r → DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x < 0) :
    contLocalMinSet J f r ⊆ scaledSpinCube n r := by
  intro x hx i
  rcases hx with ⟨hxCube, hmin⟩
  by_contra hnotCorner
  have hlo : -r ≤ x i := (hxCube i).1
  have hhi : x i ≤ r := (hxCube i).2
  have hne_pos : x i ≠ r := fun h ↦ hnotCorner (Or.inl h)
  have hne_neg : x i ≠ -r := fun h ↦ hnotCorner (Or.inr h)
  have habs : |x i| < r := abs_lt.mpr ⟨lt_of_le_of_ne hlo hne_neg.symm, lt_of_le_of_ne hhi hne_pos⟩
  let δ : ℝ := r - |x i|
  have hδ : 0 < δ := sub_pos.mpr habs
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  let φ : ℝ → ℝ := fun t ↦ relaxedHamiltonian J f (x + t • e)
  have hline_feas : ∀ t : ℝ, |t| < δ → x + t • e ∈ scaledCube n r := by
    intro t ht j
    change x j + t * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j ∈ Set.Icc (-r) r
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, mul_one]
      have hsum : |x j + t| < r := by
        have h1 : |x j + t| ≤ |x j| + |t| := abs_add_le _ _
        have h2 : |x j| + δ = r := by dsimp [δ]; ring
        linarith
      exact Ioo_subset_Icc_self (abs_lt.mp hsum)
    · simp only [Pi.single_eq_of_ne hj, mul_zero, add_zero]
      exact hxCube j
  have hφ_min : IsLocalMin φ 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • e) 0 := (by fun_prop : Continuous _).continuousAt
    have h0 : Tendsto (fun t : ℝ ↦ x + t • e) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa only [ContinuousAt, zero_smul, add_zero] using hcont
    have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • e ∈ scaledCube n r := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      exact hline_feas t ht
    have htend : Tendsto (fun t : ℝ ↦ x + t • e) (𝓝 (0 : ℝ)) (𝓝[scaledCube n r] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0, hmem_nhds⟩
    change ∀ᶠ t in 𝓝 (0 : ℝ), φ 0 ≤ φ t
    simpa [φ] using htend.eventually hmin
  have hising_line : ∀ t : ℝ, isingContEnergy J (x + t • e) =
      isingContEnergy J x - t * (J *ᵥ x.ofLp) i := by
    intro t
    rw [isingContEnergy_add_smul_expand J hJ.isSymm x (t • e)]
    have hsum1 : ∑ j : Fin n, (J *ᵥ x.ofLp) j * (t • e) j = t * (J *ᵥ x.ofLp) i := by
      change ∑ j : Fin n, (J *ᵥ x.ofLp) j * (t * Pi.single (M := fun _ : Fin n ↦ ℝ) i 1 j) =
        t * (J *ᵥ x.ofLp) i
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hquad : isingContEnergy J (t • e) = 0 := by
      rw [isingContEnergy_apply]
      have hdot : (t • e).ofLp ⬝ᵥ (J *ᵥ (t • e).ofLp) = 0 := by
        change ∑ j : Fin n, (t * Pi.single (M := fun _ : Fin n ↦ ℝ) i 1 j) *
          ∑ k : Fin n, J j k * (t * Pi.single (M := fun _ : Fin n ↦ ℝ) i 1 k) = 0
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [hJ.diag_zero i]
          · intro k _ hk; simp [hk]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdot, mul_zero]
    rw [hsum1, hquad, add_zero]
  have hattr_line : ∀ t : ℝ, attractorSum f (x + t • e) =
      (∑ j ∈ Finset.univ.erase i, f (x j)) + f (x i + t) := by
    intro t
    rw [attractorSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_term : f ((x + t • e) i) = f (x i + t) := by
      change f (x i + t * Pi.single (M := fun _ : Fin n ↦ ℝ) i 1 i) = f (x i + t)
      simp
    have hrest : ∑ j ∈ Finset.univ.erase i, f ((x + t • e) j) =
        ∑ j ∈ Finset.univ.erase i, f (x j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      change f (x j + t * Pi.single (M := fun _ : Fin n ↦ ℝ) i 1 j) = f (x j)
      simp [hji]
    rw [hi_term, hrest, add_comm]
  have hφ_eq : φ = fun t : ℝ ↦
      (isingContEnergy J x + ∑ j ∈ Finset.univ.erase i, f (x j)) -
        t * (J *ᵥ x.ofLp) i + f (x i + t) := by
    ext t
    simp only [φ, relaxedHamiltonian_def, hising_line t, hattr_line t]
    ring
  have hφ_deriv_val : ∀ t : ℝ, |t| < δ →
      HasDerivAt φ (-(J *ᵥ x.ofLp) i + deriv f (x i + t)) t := by
    intro t ht
    have hxt_abs : |x i + t| < r := by
      have h1 : |x i + t| ≤ |x i| + |t| := abs_add_le _ _
      have h2 : |x i| + δ = r := by dsimp [δ]; ring
      linarith
    have hf_xt := (hf (x i + t) hxt_abs).1
    have h1 : HasDerivAt (fun s : ℝ ↦ (isingContEnergy J x +
        ∑ j ∈ Finset.univ.erase i, f (x j)) - s * (J *ᵥ x.ofLp) i) (-(J *ᵥ x.ofLp) i) t := by
      have hlin := (hasDerivAt_id t).mul_const ((J *ᵥ x.ofLp) i)
      simpa using (hasDerivAt_const t _).fun_sub hlin
    have h2 : HasDerivAt (fun s : ℝ ↦ f (x i + s)) (deriv f (x i + t)) t := by
      have hshift : HasDerivAt (fun s : ℝ ↦ x i + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (x i)
      have hcomp := hf_xt.hasDerivAt.comp_of_eq (𝕜 := ℝ) t hshift rfl
      rw [mul_one] at hcomp
      exact hcomp
    rw [hφ_eq]
    exact h1.fun_add h2
  have hφ_diff_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact (hφ_deriv_val t ht).differentiableAt
  have hφ_deriv_ev : deriv φ =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ -(J *ᵥ x.ofLp) i + deriv f (x i + t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact (hφ_deriv_val t ht).deriv
  have hφ2_deriv : HasDerivAt (deriv φ) (deriv (deriv f) (x i)) 0 := by
    have hshift : HasDerivAt (fun t : ℝ ↦ x i + t) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have hcomp : HasDerivAt (fun t : ℝ ↦ -(J *ᵥ x.ofLp) i + deriv f (x i + t))
        (deriv (deriv f) (x i)) 0 := by
      have hd2 := (hf (x i) habs).2.1.hasDerivAt.comp_of_eq (𝕜 := ℝ) (0 : ℝ) hshift
        (add_zero (x i)).symm
      rw [mul_one] at hd2
      exact hd2.const_add (-(J *ᵥ x.ofLp) i)
    exact hcomp.congr_of_eventuallyEq hφ_deriv_ev
  have hnn : 0 ≤ deriv (deriv φ) 0 :=
    ContDiff.second_deriv_nonneg_of_isLocalMin hφ_diff_nhds hφ2_deriv.differentiableAt hφ_min
  rw [hφ2_deriv.deriv] at hnn
  linarith [(hf (x i) habs).2.2]

/-- **Discrete-to-continuous inclusion**: if `J` is a coupling matrix, `0 < r`, and
`f` is even, differentiable at `±r`, and satisfies `f'(r) < 0`, then every discrete one-flip
local minimum `s ∈ isingLocalMinSet J` scales to `WithLp.toLp 2 (r • s) ∈ contLocalMinSet J f r`. -/
theorem smul_isingLocalMinSet_subset_contLocalMinSet {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hfr : DifferentiableAt ℝ f r) (hfneg : DifferentiableAt ℝ f (-r))
    (heven : ∀ x, f (-x) = f x) (hderiv_neg : deriv f r < 0) :
    (fun s : Fin n → ℝ ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet J ⊆
      contLocalMinSet J f r := by
  rintro _ ⟨s, hsMin, rfl⟩
  obtain ⟨hsSpin, hcoord⟩ := (isOneFlipLocalMin_iff_coord_nonneg hJ s).mp hsMin
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (r • s)
  have hxCorner : x ∈ scaledSpinCube n r := toLp_smul_mem_scaledSpinCube r hsSpin
  have hfx_diff : ∀ i : Fin n, DifferentiableAt ℝ f (x i) := fun i ↦ by
    rcases hxCorner i with hi | hi <;> rw [hi] <;> assumption
  have hH_diff : DifferentiableAt ℝ (relaxedHamiltonian J f) x :=
    (hasFDerivAt_relaxedHamiltonian hJ.isSymm hfx_diff).differentiableAt
  have hstrict : ∀ i : Fin n,
      x i * fderiv ℝ (relaxedHamiltonian J f) x (EuclideanSpace.single i (1 : ℝ)) < 0 := by
    intro i
    rw [fderiv_relaxedHamiltonian_single hJ.isSymm hfx_diff i]
    have hxJs : 0 ≤ x i * (J *ᵥ x.ofLp) i := by
      have hmul : x i * (J *ᵥ x.ofLp) i = r ^ 2 * (s i * (J *ᵥ s) i) := by
        change (r * s i) * ((J *ᵥ (r • s)) i) = r ^ 2 * (s i * (J *ᵥ s) i)
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hmul]
      exact mul_nonneg (sq_nonneg r) (hcoord i)
    have hodd : deriv f (-r) = -deriv f r := deriv_neg_eq_neg_deriv heven hfr hfneg
    have hxf : x i * deriv f (x i) = r * deriv f r := by
      rcases hxCorner i with hi | hi
      · rw [hi]
      · rw [hi, hodd]; ring
    have hneg_rf : r * deriv f r < 0 := mul_neg_of_pos_of_neg hr hderiv_neg
    calc
      x i * (-(J *ᵥ x.ofLp) i + deriv f (x i)) =
          -(x i * (J *ᵥ x.ofLp) i) + x i * deriv f (x i) := by ring
      _ ≤ 0 + r * deriv f r := add_le_add (neg_nonpos.mpr hxJs) hxf.le
      _ < 0 := by linarith
  exact ⟨scaledSpinCube_subset_scaledCube hr.le hxCorner,
    isLocalMinOn_of_mul_fderiv_single_neg hr hxCorner hH_diff hstrict⟩

/-- **Continuous-to-discrete recovery with a lower bound `γ₀ ≤ isingMargin J`**:
if `f` satisfies symmetry, interior concavity, and `0 < deriv f r + r * γ₀`, then every
continuous local minimizer in `contLocalMinSet J f r` is `r • s` for a one-flip local minimum
`s ∈ isingLocalMinSet J`. -/
theorem contLocalMinSet_subset_smul_isingLocalMinSet_of_le_margin
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J)
    {f : ℝ → ℝ} {r γ₀ : ℝ} (hr : 0 < r) (hγ₀_le : γ₀ ≤ isingMargin J)
    (hfr : DifferentiableAt ℝ f r) (hfneg : DifferentiableAt ℝ f (-r))
    (heven : ∀ x, f (-x) = f x)
    (hconc : ∀ x, |x| < r → DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x < 0)
    (hrob : 0 < deriv f r + r * γ₀) :
    contLocalMinSet J f r ⊆
      (fun s : Fin n → ℝ ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet J := by
  intro x hx
  have hxCorner : x ∈ scaledSpinCube n r :=
    contLocalMinSet_subset_scaledSpinCube hJ hconc hx
  let s : Fin n → ℝ := signVec x
  have hsSpin : Optimization.Qubo.IsIsingSpinVec s := isIsingSpinVec_signVec x
  have hx_eq : x = WithLp.toLp 2 (r • s) :=
    (toLp_smul_signVec_of_mem_scaledSpinCube hr hxCorner).symm
  have hfx_diff : ∀ i : Fin n, DifferentiableAt ℝ f (x i) := fun i ↦ by
    rcases hxCorner i with hi | hi <;> rw [hi] <;> assumption
  have hH_diff : DifferentiableAt ℝ (relaxedHamiltonian J f) x :=
    (hasFDerivAt_relaxedHamiltonian hJ.isSymm hfx_diff).differentiableAt
  have hsMin : IsOneFlipLocalMin J s := by
    rw [isOneFlipLocalMin_iff_coord_nonneg hJ]
    refine ⟨hsSpin, fun i ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hgamma_le : γ₀ ≤ |(J *ᵥ s) i| := hγ₀_le.trans (isingMargin_le_of_lt hsSpin hlt)
    have hsJ_le : s i * (J *ᵥ s) i ≤ -γ₀ := by
      rcases hsSpin i with hi | hi
      · rw [hi, one_mul] at hlt ⊢
        have habs : |(J *ᵥ s) i| = -(J *ᵥ s) i := abs_of_neg hlt
        linarith
      · rw [hi, neg_one_mul] at hlt ⊢
        have hpos : 0 < (J *ᵥ s) i := by linarith
        have habs : |(J *ᵥ s) i| = (J *ᵥ s) i := abs_of_pos hpos
        linarith
    have hxJx : x i * (J *ᵥ x.ofLp) i ≤ -(r ^ 2 * γ₀) := by
      have hmul : x i * (J *ᵥ x.ofLp) i = r ^ 2 * (s i * (J *ᵥ s) i) := by
        rw [hx_eq]
        change (r * s i) * ((J *ᵥ (r • s)) i) = r ^ 2 * (s i * (J *ᵥ s) i)
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hmul]
      nlinarith [sq_nonneg r, hsJ_le]
    have hnec := mul_fderiv_single_nonpos_of_isLocalMinOn hr hxCorner hH_diff hx.2 i
    rw [fderiv_relaxedHamiltonian_single hJ.isSymm hfx_diff i] at hnec
    have hodd : deriv f (-r) = -deriv f r := deriv_neg_eq_neg_deriv heven hfr hfneg
    have hxf : x i * deriv f (x i) = r * deriv f r := by
      rcases hxCorner i with hi | hi
      · rw [hi]
      · rw [hi, hodd]; ring
    have hcomb : 0 ≥ r ^ 2 * γ₀ + r * deriv f r := by
      calc
        0 ≥ x i * (-(J *ᵥ x.ofLp) i + deriv f (x i)) := hnec
        _ = -(x i * (J *ᵥ x.ofLp) i) + x i * deriv f (x i) := by ring
        _ ≥ r ^ 2 * γ₀ + r * deriv f r := add_le_add (by linarith) hxf.ge
    have hmul_pos : 0 < r * (deriv f r + r * γ₀) := mul_pos hr hrob
    linarith
  exact ⟨s, hsMin, hx_eq.symm⟩

/-- **Continuous-to-discrete recovery**: if `J` is a coupling matrix, `0 < r`,
and `f` satisfies symmetry, interior concavity, and `0 < deriv f r + r * isingMargin J`, then
`contLocalMinSet J f r ⊆ (fun s ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet J`. -/
theorem contLocalMinSet_subset_smul_isingLocalMinSet {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hfr : DifferentiableAt ℝ f r) (hfneg : DifferentiableAt ℝ f (-r))
    (heven : ∀ x, f (-x) = f x)
    (hconc : ∀ x, |x| < r → DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x < 0)
    (hrob : 0 < deriv f r + r * isingMargin J) :
    contLocalMinSet J f r ⊆
      (fun s : Fin n → ℝ ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet J :=
  contLocalMinSet_subset_smul_isingLocalMinSet_of_le_margin hJ hr le_rfl hfr hfneg heven hconc hrob

/-- **Landscape Equivalence Theorem**: for any coupling matrix `J`,
hypercube length `r > 0`, and admissible attractor `f` (with margin `isingMargin J`),
the local minima of the relaxed Hamiltonian `relaxedHamiltonian J f` over `[-r, r]^n` coincide
with the `r`-scaled one-flip local minima of `isingEnergy J`. -/
theorem contLocalMinSet_eq_smul_isingLocalMinSet {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hadm : IsAdmissibleAttractor r (isingMargin J) f) :
    contLocalMinSet J f r =
      (fun s : Fin n → ℝ ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet J := by
  refine Set.Subset.antisymm ?_ ?_
  · exact contLocalMinSet_subset_smul_isingLocalMinSet hJ hr
      (hadm.differentiable r) (hadm.differentiable (-r)) hadm.even
      (fun x hx ↦ ⟨hadm.differentiable x, hadm.differentiable_deriv x, hadm.secondDeriv_neg hx⟩)
      hadm.robustness
  · exact smul_isingLocalMinSet_subset_contLocalMinSet hJ hr
      (hadm.differentiable r) (hadm.differentiable (-r)) hadm.even hadm.deriv_at_radius_neg

/-- Pointwise characterization of `contLocalMinSet`: `x` is a local minimizer of `H` over
`[-r, r]^n` iff `x ∈ {-r, r}^n` and `signVec x` is a discrete one-flip local minimum. -/
theorem mem_contLocalMinSet_iff_mem_scaledSpinCube_and_signVec {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hadm : IsAdmissibleAttractor r (isingMargin J) f) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ contLocalMinSet J f r ↔ x ∈ scaledSpinCube n r ∧ signVec x ∈ isingLocalMinSet J := by
  rw [contLocalMinSet_eq_smul_isingLocalMinSet hJ hr hadm]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨toLp_smul_mem_scaledSpinCube r hs.1, ?_⟩
    rwa [signVec_toLp_smul_of_pos hr hs.1]
  · rintro ⟨hxCorner, hsMin⟩
    exact ⟨signVec x, hsMin, toLp_smul_signVec_of_mem_scaledSpinCube hr hxCorner⟩

/-- Restricted to hypercube corners `x ∈ scaledSpinCube n r`, `x` is a continuous local minimizer
iff `signVec x` is a discrete one-flip local minimum. -/
theorem mem_contLocalMinSet_iff_signVec_of_mem_scaledSpinCube {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hadm : IsAdmissibleAttractor r (isingMargin J) f) {x : EuclideanSpace ℝ (Fin n)}
    (hxCorner : x ∈ scaledSpinCube n r) :
    x ∈ contLocalMinSet J f r ↔ signVec x ∈ isingLocalMinSet J := by
  rw [mem_contLocalMinSet_iff_mem_scaledSpinCube_and_signVec hJ hr hadm]
  exact and_iff_right hxCorner

/-- Degenerate `J = 0` landscape equivalence: without needing the robustness margin condition,
symmetry, interior concavity, and boundary attraction equate `contLocalMinSet 0 f r` with
`scaledSpinCube n r`. -/
theorem contLocalMinSet_zero {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hfr : DifferentiableAt ℝ f r) (hfneg : DifferentiableAt ℝ f (-r))
    (heven : ∀ x, f (-x) = f x)
    (hconc : ∀ x, |x| < r → DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x < 0)
    (hderiv_neg : deriv f r < 0) :
    contLocalMinSet (0 : Matrix (Fin n) (Fin n) ℝ) f r =
      (fun s : Fin n → ℝ ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet 0 := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hxCorner := contLocalMinSet_subset_scaledSpinCube isCouplingMatrix_zero hconc hx
    refine ⟨signVec x, ?_, toLp_smul_signVec_of_mem_scaledSpinCube hr hxCorner⟩
    rw [mem_isingLocalMinSet_iff, isOneFlipLocalMin_iff_coord_nonneg isCouplingMatrix_zero]
    exact ⟨isIsingSpinVec_signVec x, fun i ↦ by simp⟩
  · exact smul_isingLocalMinSet_subset_contLocalMinSet isCouplingMatrix_zero hr hfr hfneg heven
      hderiv_neg

end LandscapeEquivalence

end Papers.arxiv_2606_30333
