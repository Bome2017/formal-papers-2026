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

public import PaperLib.Optimization.FirstOrder.Adam
public import Papers.arxiv_2606_30333.Attractors
public import Papers.arxiv_2606_30333.LandscapeEquivalence
public import Papers.arxiv_2606_30333.Reductions

/-!
# KPO & MFA Physics Bridges, MiP-CRIM Projected Adam Solver, Witnesses, and Discrepancies

Physical interpretations of the polynomial and mean-field attractors, adaptive hyperparameter
tuning guarantees, the projected-Adam MiP-CRIM solver with repaired corner acceptance, a
non-degenerate three-vertex weighted graph MAX-CUT witness, and compiling counterexamples for
all six source-level statement discrepancies (in `namespace Papers.arxiv_2606_30333`):

1. **Kerr-nonlinear parametric oscillator (KPO) reduction**: general KPO network Hamiltonian
   `Papers.arxiv_2606_30333.kpoHamiltonian` and its static uniform-detuning reduction to
   `Papers.arxiv_2606_30333.relaxedHamiltonian` with
   `Papers.arxiv_2606_30333.quarticAttractor`
   (`Papers.arxiv_2606_30333.kpoHamiltonian_zero_quadrature_eq`).
2. **Mean-field annealing (MFA) stationary-point equivalence**: interior critical points of
   `relaxedHamiltonian J (mfaAttractor α β r)` coincide with fixed points of the MFA
   self-consistency equation `x i = r * tanh (β * ((J + α • 1) *ᵥ x) i)`
   (`Papers.arxiv_2606_30333.fderiv_relaxedHamiltonian_mfaAttractor_eq_zero_iff`).
3. **Adaptive hyperparameter tuning**: choosing `0 < r < √(γ₀ / (2 * β))` with
   `0 < γ₀ ≤ isingMargin J` and `α ∈ (3 * β * r ^ 2, β * r ^ 2 + γ₀)` yields an admissible
   quartic attractor and full landscape equivalence
   (`Papers.arxiv_2606_30333.isAdmissibleAttractor_quartic_of_adaptive`,
   `Papers.arxiv_2606_30333.contLocalMinSet_quartic_of_adaptive`).
4. **MiP-CRIM projected-Adam solver**: coordinatewise hypercube projection
   `Papers.arxiv_2606_30333.projScaledCube` via `Set.projIcc`, Euclidean gradient vector
   `Papers.arxiv_2606_30333.hamiltonianGradVec`, projected-Adam epoch dynamics
   `Papers.arxiv_2606_30333.mipCrimAdamStep` / `Papers.arxiv_2606_30333.mipCrimAdamRollout`,
   repaired corner acceptance `Papers.arxiv_2606_30333.IsAcceptedCorner` (`y i * g(y) i ≤ 0`),
   certified one-flip soundness and completeness
   (`Papers.arxiv_2606_30333.isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin`), and
   ground-state argmin selection over accepted candidates
   (`Papers.arxiv_2606_30333.exists_min_isingEnergy`).
5. **Intended-domain non-vacuity and discrepancy witnesses**: a frustrated `3`-vertex weighted
   triangle MAX-CUT system satisfying all standing assumptions simultaneously
   (`Papers.arxiv_2606_30333.frustratedTriangle_mipCrim_witness`), together with six compiling
   counterexamples on genuine nonzero coupling matrices
   (`Papers.arxiv_2606_30333.erratum_step12_sign_witness`,
   `Papers.arxiv_2606_30333.erratum_quartic_concavity_boundary_witness`,
   `Papers.arxiv_2606_30333.erratum_mfa_boundary_witness`,
   `Papers.arxiv_2606_30333.erratum_quad_param_witness`,
   `Papers.arxiv_2606_30333.erratum_prose_signVec_origin_witness`,
   `Papers.arxiv_2606_30333.erratum_adaptive_sqrt_empty_witness`).

## Main declarations

- `Papers.arxiv_2606_30333.kpoHamiltonian`,
  `Papers.arxiv_2606_30333.kpoHamiltonian_zero_quadrature_eq`.
- `Papers.arxiv_2606_30333.fderiv_relaxedHamiltonian_mfaAttractor_eq_zero_iff`.
- `Papers.arxiv_2606_30333.isAdmissibleAttractor_quartic_of_adaptive`,
  `Papers.arxiv_2606_30333.contLocalMinSet_quartic_of_adaptive`.
- `Papers.arxiv_2606_30333.projScaledCube`,
  `Papers.arxiv_2606_30333.projScaledCube_mem_scaledCube`,
  `Papers.arxiv_2606_30333.projScaledCube_eq_self_of_mem`,
  `Papers.arxiv_2606_30333.hamiltonianGradVec`,
  `Papers.arxiv_2606_30333.mipCrimAdamStep`, `Papers.arxiv_2606_30333.mipCrimAdamRollout`,
  `Papers.arxiv_2606_30333.mipCrimAdamRollout_mem_scaledCube`,
  `Papers.arxiv_2606_30333.IsAcceptedCorner`, `Papers.arxiv_2606_30333.IsPaperStep12Corner`,
  `Papers.arxiv_2606_30333.isAcceptedCorner_iff_mem_contLocalMinSet`,
  `Papers.arxiv_2606_30333.isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin`,
  `Papers.arxiv_2606_30333.syncScore_eq_one_of_isAcceptedCorner`,
  `Papers.arxiv_2606_30333.exists_min_isingEnergy`.
- `Papers.arxiv_2606_30333.triangleGraph`, `Papers.arxiv_2606_30333.triangleWeights`,
  `Papers.arxiv_2606_30333.triangleCoupling`,
  `Papers.arxiv_2606_30333.frustratedTriangle_mipCrim_witness`.
- `Papers.arxiv_2606_30333.erratum_step12_sign_witness`,
  `Papers.arxiv_2606_30333.erratum_quartic_concavity_boundary_witness`,
  `Papers.arxiv_2606_30333.erratum_mfa_boundary_witness`,
  `Papers.arxiv_2606_30333.erratum_quad_param_witness`,
  `Papers.arxiv_2606_30333.erratum_prose_signVec_origin_witness`,
  `Papers.arxiv_2606_30333.erratum_adaptive_sqrt_empty_witness`.

## Source correspondence

- `\label{eq:kpo_hamiltonian_general}`, `\label{eq:kpo_hamiltonian_reduced}` (`kpoHamiltonian`,
  `kpoHamiltonian_zero_quadrature_eq`).
- `\label{eq:mfa_consistency}`, `\label{eq:attractor_fixed_point}`
  (`fderiv_relaxedHamiltonian_mfaAttractor_eq_zero_iff`).
- `\label{sec:appendix_param_tuning}` (`isAdmissibleAttractor_quartic_of_adaptive`,
  `contLocalMinSet_quartic_of_adaptive`).
- `\label{algo:mip-crim}` (`projScaledCube`, `hamiltonianGradVec`, `mipCrimAdamStep`,
  `mipCrimAdamRollout`, `IsAcceptedCorner`, `isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin`,
  `exists_min_isingEnergy`).

## Formalization Notes

- `\label{algo:mip-crim}` Step 12 tests `y^{(T)} ⊙ g(y^{(T)}) ≥ 0` instead of `≤ 0`: on the
  two-spin ferromagnet with admissible quartic attractor, `≥ 0` rejects the ground state `![1, 1]`
  and accepts the global maximum `![1, -1]` (`erratum_step12_sign_witness`), whereas `≤ 0`
  (`IsAcceptedCorner`) characterizes continuous and one-flip local minima
  (`isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin`).
- Supporting counterexamples on genuine coupling matrices for the five additional compiled
  statement discrepancies documented in `README.md#formalization-notes` are proved in
  `Section DiscrepancyWitnesses`.
-/

@[expose] public section

open Set
open scoped Matrix

namespace Papers.arxiv_2606_30333

/-! ### KPO network Hamiltonian reduction -/

section KPOReduction

variable {n : ℕ}

/-- General Kerr-nonlinear parametric oscillator (KPO) network Hamiltonian for in-phase amplitudes
`x` and quadrature amplitudes `y`, Kerr coefficient `K`, pumping amplitude `p`, per-oscillator
detunings `Δ`, and coupling strength `ξ₀`. -/
noncomputable def kpoHamiltonian (K p ξ₀ : ℝ) (Δ : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ((K / 4) * ((x i) ^ 2 + (y i) ^ 2) ^ 2 -
    (p / 2) * ((x i) ^ 2 - (y i) ^ 2) + (Δ i / 2) * ((x i) ^ 2 + (y i) ^ 2))) -
    (ξ₀ / 2) * ∑ i : Fin n, ∑ j : Fin n, J i j * (x i * x j + y i * y j)

/-- Definitional formula for `kpoHamiltonian`. -/
theorem kpoHamiltonian_def (K p ξ₀ : ℝ) (Δ : Fin n → ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    kpoHamiltonian K p ξ₀ Δ J x y =
      (∑ i : Fin n, ((K / 4) * ((x i) ^ 2 + (y i) ^ 2) ^ 2 -
        (p / 2) * ((x i) ^ 2 - (y i) ^ 2) + (Δ i / 2) * ((x i) ^ 2 + (y i) ^ 2))) -
        (ξ₀ / 2) * ∑ i : Fin n, ∑ j : Fin n, J i j * (x i * x j + y i * y j) := rfl

/-- **Static KPO reduction**: when quadrature amplitudes vanish (`y = 0`) and detuning is uniform
(`Δ = fun _ ↦ δ`), `kpoHamiltonian` equals
`relaxedHamiltonian (ξ₀ • J) (quarticAttractor (p - δ) K)`. -/
theorem kpoHamiltonian_zero_quadrature_eq (K p δ ξ₀ : ℝ) (J : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kpoHamiltonian K p ξ₀ (fun _ ↦ δ) J x 0 =
      relaxedHamiltonian (ξ₀ • J) (quarticAttractor (p - δ) K) x := by
  rw [kpoHamiltonian_def, relaxedHamiltonian_apply, isingContEnergy_apply]
  have hattr :
      (∑ i : Fin n, ((K / 4) * ((x i) ^ 2 + ((0 : EuclideanSpace ℝ (Fin n)) i) ^ 2) ^ 2 -
        (p / 2) * ((x i) ^ 2 - ((0 : EuclideanSpace ℝ (Fin n)) i) ^ 2) +
        (δ / 2) * ((x i) ^ 2 + ((0 : EuclideanSpace ℝ (Fin n)) i) ^ 2))) =
        ∑ i : Fin n, quarticAttractor (p - δ) K (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.zero_apply, quarticAttractor_apply]
    ring
  have hquad :
      (ξ₀ / 2) * (∑ i : Fin n, ∑ j : Fin n, J i j *
        (x i * x j + (0 : EuclideanSpace ℝ (Fin n)) i * (0 : EuclideanSpace ℝ (Fin n)) j)) =
        (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ ((ξ₀ • J) *ᵥ x.ofLp)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [PiLp.zero_apply, mul_zero, add_zero, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hattr, hquad]
  ring

end KPOReduction

/-! ### Mean-field annealing stationary-point equivalence -/

section MeanFieldStationaryPoints

variable {n : ℕ}

/-- **Mean-field stationary-point equivalence**: for a symmetric matrix `J`, parameters `β > 0`,
`r > 0`, and any interior point `x` (`∀ i, |x i| < r`), `x` is a stationary point of
`relaxedHamiltonian J (mfaAttractor α β r)` (`fderiv = 0`) if and only if `x` satisfies the
mean-field self-consistency equation `x i = r * tanh (β * ((J + α • 1) *ᵥ x.ofLp) i)` for all
`i`. -/
theorem fderiv_relaxedHamiltonian_mfaAttractor_eq_zero_iff {J : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : J.IsSymm) {α β r : ℝ} (hβ : 0 < β) (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, |x i| < r) :
    fderiv ℝ (relaxedHamiltonian J (mfaAttractor α β r)) x = 0 ↔
      ∀ i : Fin n,
        x i = r * Real.tanh (β * ((J + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp) i) := by
  have hf_diff : ∀ i : Fin n, DifferentiableAt ℝ (mfaAttractor α β r) (x i) :=
    fun i ↦ (hasDerivAt_mfaAttractor hr (hx i)).differentiableAt
  have hzero_iff :
      fderiv ℝ (relaxedHamiltonian J (mfaAttractor α β r)) x = 0 ↔
        ∀ i : Fin n,
          fderiv ℝ (relaxedHamiltonian J (mfaAttractor α β r)) x
            (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    constructor
    · intro h0 i
      rw [h0]
      simp
    · intro hsingle
      ext v
      have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      rw [hv, map_sum]
      simp [map_smul, hsingle]
  rw [hzero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [fderiv_relaxedHamiltonian_single hSymm hf_diff i, deriv_mfaAttractor hr (hx i)]
  have hmat : ((J + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp) i =
      (J *ᵥ x.ofLp) i + α * x i := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hmat]
  have hx_mem : x i / r ∈ Ioo (-1 : ℝ) 1 := by
    have hxi := abs_lt.mp (hx i)
    exact ⟨(lt_div_iff₀ hr).mpr (by linarith), (div_lt_iff₀ hr).mpr (by linarith)⟩
  constructor
  · intro hstat
    have hart : Real.artanh (x i / r) = β * ((J *ᵥ x.ofLp) i + α * x i) := by
      have hdiv : (1 / β) * Real.artanh (x i / r) = (J *ᵥ x.ofLp) i + α * x i := by linarith
      have hmul := congrArg (fun z ↦ β * z) hdiv
      dsimp only at hmul
      field_simp [hβ.ne'] at hmul
      linarith
    have htanh := congrArg Real.tanh hart
    rw [Real.tanh_artanh hx_mem] at htanh
    have hx_eq := (div_eq_iff hr.ne').mp htanh
    linarith [hx_eq]
  · intro hfp
    have hdiv : x i / r = Real.tanh (β * ((J *ᵥ x.ofLp) i + α * x i)) :=
      (div_eq_iff hr.ne').mpr (by linarith [hfp])
    have hart := congrArg Real.artanh hdiv
    rw [Real.artanh_tanh] at hart
    rw [hart]
    field_simp [hβ.ne']
    ring

end MeanFieldStationaryPoints

/-! ### Adaptive hyperparameter tuning guarantees -/

section AdaptiveTuning

variable {n : ℕ}

/-- **Adaptive quartic admissibility**: for any coupling matrix `J`, stiffness `β > 0`, positive
margin lower bound `0 < γ₀ ≤ isingMargin J`, radius `0 < r < √(γ₀ / (2 * β))`, and
`α ∈ Ioo (3 * β * r ^ 2) (β * r ^ 2 + γ₀)`, `quarticAttractor α β` is admissible for
`(r, isingMargin J)`. -/
theorem isAdmissibleAttractor_quartic_of_adaptive {J : Matrix (Fin n) (Fin n) ℝ}
    {α β r γ₀ : ℝ} (hβ : 0 < β) (hr_pos : 0 < r) (hγ₀_le : γ₀ ≤ isingMargin J)
    (hα : α ∈ Set.Ioo (3 * β * r ^ 2) (β * r ^ 2 + γ₀)) :
    IsAdmissibleAttractor r (isingMargin J) (quarticAttractor α β) :=
  (isAdmissibleAttractor_quarticAttractor_of_strict hβ hr_pos hα.1 hα.2).mono_margin
    hr_pos.le hγ₀_le

/-- **Adaptive landscape equivalence**: under the repaired adaptive hyperparameter tuning regime
`0 < r < √(γ₀ / (2 * β))`, `0 < γ₀ ≤ isingMargin J`, and `α ∈ (3 * β * r ^ 2, β * r ^ 2 + γ₀)`,
the continuous local minima of `relaxedHamiltonian J (quarticAttractor α β)` coincide with the
`r`-scaled one-flip local minima of `J`. -/
theorem contLocalMinSet_quartic_of_adaptive {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {α β r γ₀ : ℝ} (hβ : 0 < β) (hr_pos : 0 < r)
    (hγ₀_le : γ₀ ≤ isingMargin J) (hα : α ∈ Set.Ioo (3 * β * r ^ 2) (β * r ^ 2 + γ₀)) :
    contLocalMinSet J (quarticAttractor α β) r =
      (fun s : Fin n → ℝ ↦ WithLp.toLp 2 (r • s)) '' isingLocalMinSet J :=
  contLocalMinSet_eq_smul_isingLocalMinSet hJ hr_pos
    (isAdmissibleAttractor_quartic_of_adaptive hβ hr_pos hγ₀_le hα)

end AdaptiveTuning

/-! ### MiP-CRIM projected-Adam solver and corner acceptance -/

section MiPCRIMSolver

variable {n : ℕ}

/-- Coordinatewise Euclidean orthogonal projection onto the scaled hypercube `[-r, r]^n` (`0 ≤ r`),
defined via `Set.projIcc`. -/
noncomputable def projScaledCube (r : ℝ) (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (Set.projIcc (-r) r (by linarith) (x i) : ℝ)

/-- Definitional formula for `projScaledCube`. -/
theorem projScaledCube_def (r : ℝ) (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    projScaledCube r hr x =
      WithLp.toLp 2 fun i ↦ (Set.projIcc (-r) r (by linarith) (x i) : ℝ) := rfl

@[simp, grind =]
theorem projScaledCube_apply (r : ℝ) (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projScaledCube r hr x i = max (-r) (min r (x i)) := rfl

/-- `projScaledCube r hr x` always lies in `scaledCube n r`. -/
theorem projScaledCube_mem_scaledCube {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    projScaledCube r hr x ∈ scaledCube n r := fun i ↦
  (Set.projIcc (-r) r (by linarith) (x i)).2

/-- `projScaledCube r hr` fixes every point already in `scaledCube n r`. -/
@[simp]
theorem projScaledCube_eq_self_of_mem {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ scaledCube n r) : projScaledCube r hr x = x := by
  ext i
  change (Set.projIcc (-r) r (by linarith) (x i) : ℝ) = x i
  rw [Set.projIcc_of_mem _ (hx i)]

/-- `projScaledCube r hr` is idempotent. -/
theorem projScaledCube_idem {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    projScaledCube r hr (projScaledCube r hr x) = projScaledCube r hr x :=
  projScaledCube_eq_self_of_mem hr (projScaledCube_mem_scaledCube hr x)

/-- Coordinate gradient vector `g(x)_i = -(J *ᵥ x)_i + f'(x_i)` of `relaxedHamiltonian J f`. -/
noncomputable def hamiltonianGradVec (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ -(J *ᵥ x) i + deriv f (x i)

/-- Definitional formula for `hamiltonianGradVec`. -/
theorem hamiltonianGradVec_def (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ) :
    hamiltonianGradVec J f x = fun i ↦ -(J *ᵥ x) i + deriv f (x i) := rfl

@[simp, grind =]
theorem hamiltonianGradVec_apply (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    hamiltonianGradVec J f x i = -(J *ᵥ x) i + deriv f (x i) := rfl

/-- Agreement between `hamiltonianGradVec` and the Fréchet partial derivative of
`relaxedHamiltonian J f`. -/
theorem hamiltonianGradVec_eq_fderiv_single {J : Matrix (Fin n) (Fin n) ℝ} (hSymm : J.IsSymm)
    {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ i : Fin n, DifferentiableAt ℝ f (x i))
    (i : Fin n) :
    hamiltonianGradVec J f x.ofLp i =
      fderiv ℝ (relaxedHamiltonian J f) x (EuclideanSpace.single i (1 : ℝ)) :=
  (fderiv_relaxedHamiltonian_single hSymm hf i).symm

/-- Single MiP-CRIM inner-loop iteration: applies one `Optimization.adamStep` using
`hamiltonianGradVec J f` followed by box projection onto `[-r, r]^n`. -/
noncomputable def mipCrimAdamStep (cfg : Optimization.AdamParams) (J : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (st : Optimization.AdamState (Fin n)) :
    Optimization.AdamState (Fin n) :=
  let raw := Optimization.adamStep cfg st (hamiltonianGradVec J f st.params)
  { raw with params := (projScaledCube r hr (WithLp.toLp 2 raw.params)).ofLp }

/-- Definitional formula for `mipCrimAdamStep`. -/
theorem mipCrimAdamStep_def (cfg : Optimization.AdamParams) (J : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (st : Optimization.AdamState (Fin n)) :
    mipCrimAdamStep cfg J f r hr st =
      let raw := Optimization.adamStep cfg st (hamiltonianGradVec J f st.params)
      { raw with params := (projScaledCube r hr (WithLp.toLp 2 raw.params)).ofLp } := rfl

/-- `T`-step MiP-CRIM inner epoch rollout starting from `Optimization.AdamState.init xIn.ofLp`. -/
noncomputable def mipCrimAdamRollout (cfg : Optimization.AdamParams) (J : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ℕ → EuclideanSpace ℝ (Fin n) → Optimization.AdamState (Fin n)
  | 0, xIn => Optimization.AdamState.init xIn.ofLp
  | t + 1, xIn => mipCrimAdamStep cfg J f r hr (mipCrimAdamRollout cfg J f r hr t xIn)

@[simp, grind =]
theorem mipCrimAdamRollout_zero (cfg : Optimization.AdamParams) (J : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (xIn : EuclideanSpace ℝ (Fin n)) :
    mipCrimAdamRollout cfg J f r hr 0 xIn = Optimization.AdamState.init xIn.ofLp := rfl

@[simp, grind =]
theorem mipCrimAdamRollout_succ (cfg : Optimization.AdamParams) (J : Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r) (t : ℕ) (xIn : EuclideanSpace ℝ (Fin n)) :
    mipCrimAdamRollout cfg J f r hr (t + 1) xIn =
      mipCrimAdamStep cfg J f r hr (mipCrimAdamRollout cfg J f r hr t xIn) := rfl

/-- Every positive step `(t + 1)` of `mipCrimAdamRollout` lies inside `scaledCube n r` and keeps
nonnegative Adam second-moment accumulators when `cfg.IsAdmissible`. -/
theorem mipCrimAdamRollout_mem_scaledCube {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (t : ℕ) (xIn : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (mipCrimAdamRollout cfg J f r hr (t + 1) xIn).params ∈ scaledCube n r ∧
      ∀ i : Fin n, 0 ≤ (mipCrimAdamRollout cfg J f r hr (t + 1) xIn).secondMoment i := by
  refine ⟨?_, ?_⟩
  · rw [mipCrimAdamRollout_succ, mipCrimAdamStep_def]
    exact projScaledCube_mem_scaledCube hr _
  · have hnn : ∀ k : ℕ, ∀ i : Fin n,
        0 ≤ (mipCrimAdamRollout cfg J f r hr k xIn).secondMoment i := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [mipCrimAdamRollout_succ, mipCrimAdamStep_def]
        exact Optimization.adamStep_secondMoment_nonneg cfg _ _ i
          hcfg.beta2_nonneg hcfg.beta2_lt_one.le (ih i)
    exact hnn (t + 1)

/-- **Corner acceptance criterion**: `y i * hamiltonianGradVec J f y.ofLp i ≤ 0` for every
coordinate `i`, matching the hypercube vertex optimality condition `y i * ∂_i H(y) ≤ 0`. -/
def IsAcceptedCorner (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, y i * hamiltonianGradVec J f y.ofLp i ≤ 0

/-- Definitional formula for `IsAcceptedCorner`. -/
theorem isAcceptedCorner_def (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsAcceptedCorner J f y = ∀ i : Fin n, y i * hamiltonianGradVec J f y.ofLp i ≤ 0 := rfl

@[simp, grind =]
theorem isAcceptedCorner_iff (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsAcceptedCorner J f y ↔ ∀ i : Fin n, y i * hamiltonianGradVec J f y.ofLp i ≤ 0 := Iff.rfl

/-- **Reversed-sign corner predicate**: `0 ≤ y i * hamiltonianGradVec J f y.ofLp i` for all `i`. -/
def IsPaperStep12Corner (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, 0 ≤ y i * hamiltonianGradVec J f y.ofLp i

/-- Definitional formula for `IsPaperStep12Corner`. -/
theorem isPaperStep12Corner_def (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsPaperStep12Corner J f y = ∀ i : Fin n, 0 ≤ y i * hamiltonianGradVec J f y.ofLp i := rfl

@[simp, grind =]
theorem isPaperStep12Corner_iff (J : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsPaperStep12Corner J f y ↔ ∀ i : Fin n, 0 ≤ y i * hamiltonianGradVec J f y.ofLp i := Iff.rfl

/-- **Equivalence of corner acceptance and continuous local optimality**: for any coupling matrix
`J`, radius `r > 0`, admissible attractor `f` (with margin `isingMargin J`), and corner
`y ∈ scaledSpinCube n r`, `IsAcceptedCorner J f y` holds iff `y ∈ contLocalMinSet J f r`. -/
theorem isAcceptedCorner_iff_mem_contLocalMinSet {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hadm : IsAdmissibleAttractor r (isingMargin J) f) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ scaledSpinCube n r) :
    IsAcceptedCorner J f y ↔ y ∈ contLocalMinSet J f r := by
  have hy_diff : ∀ i : Fin n, DifferentiableAt ℝ f (y i) := fun i ↦ hadm.differentiable (y i)
  have hH_diff : DifferentiableAt ℝ (relaxedHamiltonian J f) y :=
    (hasFDerivAt_relaxedHamiltonian hJ.isSymm hy_diff).differentiableAt
  constructor
  · intro hacc
    rw [mem_contLocalMinSet_iff_signVec_of_mem_scaledSpinCube hJ hr hadm hy,
      mem_isingLocalMinSet_iff, isOneFlipLocalMin_iff_coord_nonneg hJ]
    have hsSpin : Optimization.Qubo.IsIsingSpinVec (signVec y) := isIsingSpinVec_signVec y
    have hy_eq : y = WithLp.toLp 2 (r • signVec y) :=
      (toLp_smul_signVec_of_mem_scaledSpinCube hr hy).symm
    refine ⟨hsSpin, fun i ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hgamma_le : isingMargin J ≤ |(J *ᵥ signVec y) i| := isingMargin_le_of_lt hsSpin hlt
    have hsJ_le : signVec y i * (J *ᵥ signVec y) i ≤ -isingMargin J := by
      rcases hsSpin i with hi | hi
      · rw [hi, one_mul] at hlt ⊢
        have habs : |(J *ᵥ signVec y) i| = -(J *ᵥ signVec y) i := abs_of_neg hlt
        linarith
      · rw [hi, neg_one_mul] at hlt ⊢
        have hpos : 0 < (J *ᵥ signVec y) i := by linarith
        have habs : |(J *ᵥ signVec y) i| = (J *ᵥ signVec y) i := abs_of_pos hpos
        linarith
    have hyJy : y i * (J *ᵥ y.ofLp) i ≤ -(r ^ 2 * isingMargin J) := by
      have hmul : y i * (J *ᵥ y.ofLp) i = r ^ 2 * (signVec y i * (J *ᵥ signVec y) i) := by
        conv_lhs => rw [hy_eq]
        change (r * signVec y i) * ((J *ᵥ (r • signVec y)) i) =
          r ^ 2 * (signVec y i * (J *ᵥ signVec y) i)
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hmul]
      nlinarith [sq_nonneg r, hsJ_le]
    have hodd : deriv f (-r) = -deriv f r :=
      deriv_neg_eq_neg_deriv hadm.even (hadm.differentiable r) (hadm.differentiable (-r))
    have hyf : y i * deriv f (y i) = r * deriv f r := by
      rcases hy i with hi | hi
      · rw [hi]
      · rw [hi, hodd]; ring
    have hacc_i := hacc i
    rw [hamiltonianGradVec_apply] at hacc_i
    have hcomb : r ^ 2 * isingMargin J + r * deriv f r ≤ 0 := by
      calc
        r ^ 2 * isingMargin J + r * deriv f r
            ≤ -(y i * (J *ᵥ y.ofLp) i) + y i * deriv f (y i) := add_le_add (by linarith) hyf.ge
        _ = y i * (-(J *ᵥ y.ofLp) i + deriv f (y i)) := by ring
        _ ≤ 0 := hacc_i
    have hrob_pos : 0 < r * (deriv f r + r * isingMargin J) := mul_pos hr hadm.robustness
    linarith
  · intro hmin i
    rw [hamiltonianGradVec_eq_fderiv_single hJ.isSymm hy_diff i]
    exact mul_fderiv_single_nonpos_of_isLocalMinOn hr hy hH_diff hmin.2 i

/-- **Soundness and completeness of MiP-CRIM corner acceptance**: for `s ∈ {-1, 1}^n` and
`y = WithLp.toLp 2 (r • s)` (`r > 0`), `IsAcceptedCorner J f y` holds if and only if `s` is a
discrete one-flip local minimum of `isingEnergy J`. -/
theorem isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hadm : IsAdmissibleAttractor r (isingMargin J) f) {s : Fin n → ℝ}
    (hs : Optimization.Qubo.IsIsingSpinVec s) :
    IsAcceptedCorner J f (WithLp.toLp 2 (r • s)) ↔ IsOneFlipLocalMin J s := by
  have hy : WithLp.toLp 2 (r • s) ∈ scaledSpinCube n r := toLp_smul_mem_scaledSpinCube r hs
  rw [isAcceptedCorner_iff_mem_contLocalMinSet hJ hr hadm hy,
    mem_contLocalMinSet_iff_signVec_of_mem_scaledSpinCube hJ hr hadm hy,
    signVec_toLp_smul_of_pos hr hs, mem_isingLocalMinSet_iff]

/-- Every spin vector `s` accepted by `IsAcceptedCorner` at `r • s` achieves unit synchronization
score `syncScore J s = 1` when `0 < n`. -/
theorem syncScore_eq_one_of_isAcceptedCorner (hn : 0 < n) {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hadm : IsAdmissibleAttractor r (isingMargin J) f) {s : Fin n → ℝ}
    (hs : Optimization.Qubo.IsIsingSpinVec s)
    (hacc : IsAcceptedCorner J f (WithLp.toLp 2 (r • s))) :
    syncScore J s = 1 :=
  (syncScore_eq_one_iff hn hJ hs).mpr
    ((isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin hJ hr hadm hs).mp hacc)

/-- **Energy-minimizing candidate selection**: for any nonempty finite set `S_opt` of accepted
one-flip local minima, there exists a spin vector `s* ∈ S_opt` minimizing `isingEnergy J` over
`S_opt` and certifying `IsOneFlipLocalMin J s*`. -/
theorem exists_min_isingEnergy (J : Matrix (Fin n) (Fin n) ℝ)
    (S_opt : Finset (Fin n → ℝ)) (hne : S_opt.Nonempty)
    (hvalid : ∀ s ∈ S_opt, IsOneFlipLocalMin J s) :
    ∃ sStar ∈ S_opt, IsOneFlipLocalMin J sStar ∧
      ∀ s ∈ S_opt, isingEnergy J sStar ≤ isingEnergy J s := by
  obtain ⟨sStar, hsMem, hsMin⟩ := S_opt.exists_min_image (isingEnergy J) hne
  exact ⟨sStar, hsMem, hvalid sStar hsMem, hsMin⟩

end MiPCRIMSolver

/-! ### Non-vacuous intended-domain 3-vertex frustrated MAX-CUT witness -/

section IntendedDomainWitness

/-- Undirected complete 3-vertex triangle graph `K₃` on `Fin 3`. -/
def triangleGraph : SimpleGraph (Fin 3) := ⊤

/-- Asymmetric positive edge weights `(2, 4, 6)` on the 3-vertex triangle graph `K₃`. -/
def triangleWeights : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 2
  | 1, 0 => 2
  | 0, 2 => 4
  | 2, 0 => 4
  | 1, 2 => 6
  | 2, 1 => 6
  | _, _ => 0

/-- MAX-CUT Ising coupling matrix `-(1 / 2) • graphAdjacencyMatrix triangleGraph triangleWeights`
with entries `0` on the diagonal and `-1, -2, -3` off the diagonal. -/
noncomputable def triangleCoupling : Matrix (Fin 3) (Fin 3) ℝ :=
  -(1 / 2 : ℝ) • graphAdjacencyMatrix triangleGraph triangleWeights

private lemma triangleCoupling_eq_explicit :
    triangleCoupling = Matrix.of ![![0, -1, -2], ![-1, 0, -3], ![-2, -3, 0]] := by
  classical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [triangleCoupling, graphAdjacencyMatrix_def, triangleGraph, triangleWeights] <;> norm_num

/-- **Joint intended-domain non-vacuity witness on `Fin 3`**: for the frustrated weighted MAX-CUT
triangle (`triangleCoupling`), `IsCouplingMatrix` holds, `triangleCoupling ≠ 0`,
`isingMargin triangleCoupling ≥ 1`, the adaptive quartic attractor `quarticAttractor (7 / 8) 1` at
`r = 1 / 2` is admissible, the landscape equivalence holds, the optimal cut `{2}` (cut value `10`)
maps to an accepted continuous local minimum while the empty cut `∅` (cut value `0`) is rejected,
and one projected-Adam step from the origin with `adamDefaultParams` stays in
`scaledCube 3 (1 / 2)`. -/
theorem frustratedTriangle_mipCrim_witness :
    IsCouplingMatrix triangleCoupling ∧
      triangleCoupling ≠ 0 ∧
      1 ≤ isingMargin triangleCoupling ∧
      IsAdmissibleAttractor (1 / 2 : ℝ) (isingMargin triangleCoupling)
        (quarticAttractor (7 / 8) 1) ∧
      contLocalMinSet triangleCoupling (quarticAttractor (7 / 8) 1) (1 / 2) =
        (fun s : Fin 3 → ℝ ↦ WithLp.toLp 2 ((1 / 2 : ℝ) • s)) ''
          isingLocalMinSet triangleCoupling ∧
      cutValue (graphAdjacencyMatrix triangleGraph triangleWeights) ({2} : Finset (Fin 3)) = 10 ∧
      IsAcceptedCorner triangleCoupling (quarticAttractor (7 / 8) 1)
        (WithLp.toLp 2 ((1 / 2 : ℝ) • cutSpin ({2} : Finset (Fin 3)))) ∧
      IsOneFlipLocalMin triangleCoupling (cutSpin ({2} : Finset (Fin 3))) ∧
      ¬ IsOneFlipLocalMin triangleCoupling (cutSpin (∅ : Finset (Fin 3))) ∧
      WithLp.toLp 2 (mipCrimAdamRollout Optimization.adamDefaultParams triangleCoupling
        (quarticAttractor (7 / 8) 1) (1 / 2) (by norm_num) 1 0).params ∈ scaledCube 3 (1 / 2) := by
  have hw_symm :
      ∀ i j : Fin 3, triangleGraph.Adj i j → triangleWeights i j = triangleWeights j i := by
    intro i j _
    fin_cases i <;> fin_cases j <;> rfl
  have hC : IsCouplingMatrix triangleCoupling :=
    isCouplingMatrix_neg_half_graphAdjacencyMatrix triangleGraph hw_symm
  have hne : triangleCoupling ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    rw [triangleCoupling_eq_explicit] at h01
    simp at h01
  have hgamma_ge : (1 : ℝ) ≤ isingMargin triangleCoupling := by
    let K : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, -1, -2], ![-1, 0, -3], ![-2, -3, 0]]
    have hK_eq : triangleCoupling = (10 : ℝ) ^ (-(0 : ℤ)) • K.map Int.cast := by
      rw [triangleCoupling_eq_explicit]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [K]
    simpa using lsb_le_isingMargin hC hne 0 K hK_eq
  have hadm : IsAdmissibleAttractor (1 / 2 : ℝ) (isingMargin triangleCoupling)
      (quarticAttractor (7 / 8) 1) := by
    refine isAdmissibleAttractor_quartic_of_adaptive (γ₀ := 1) (by norm_num) (by norm_num)
      hgamma_ge ?_
    simp only [Set.mem_Ioo]
    norm_num
  have hland := contLocalMinSet_eq_smul_isingLocalMinSet hC (r := 1 / 2) (by norm_num) hadm
  have hcut : cutValue (graphAdjacencyMatrix triangleGraph triangleWeights)
      ({2} : Finset (Fin 3)) = 10 := by
    classical
    rw [cutValue_def]
    have hcompl : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
    rw [hcompl]
    simp [graphAdjacencyMatrix_def, triangleGraph, triangleWeights]
    norm_num
  have hmin_cut : IsOneFlipLocalMin triangleCoupling (cutSpin ({2} : Finset (Fin 3))) := by
    rw [isOneFlipLocalMin_iff_coord_nonneg hC]
    refine ⟨isIsingSpinVec_cutSpin _, fun i ↦ ?_⟩
    rw [triangleCoupling_eq_explicit]
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cutSpin_apply]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cutSpin_apply]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cutSpin_apply]; norm_num
  have hacc_cut : IsAcceptedCorner triangleCoupling (quarticAttractor (7 / 8) 1)
      (WithLp.toLp 2 ((1 / 2 : ℝ) • cutSpin ({2} : Finset (Fin 3)))) :=
    (isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin hC (by norm_num) hadm
      (isIsingSpinVec_cutSpin _)).mpr hmin_cut
  have hnot_empty : ¬ IsOneFlipLocalMin triangleCoupling (cutSpin (∅ : Finset (Fin 3))) := by
    rw [isOneFlipLocalMin_iff_coord_nonneg hC]
    intro ⟨_, hc⟩
    have h0 := hc 0
    rw [triangleCoupling_eq_explicit] at h0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cutSpin_apply] at h0
    norm_num at h0
  have hadam := (mipCrimAdamRollout_mem_scaledCube Optimization.adamDefaultParams_isAdmissible
    triangleCoupling (quarticAttractor (7 / 8) 1) (r := 1 / 2) (by norm_num) 0 0).1
  exact ⟨hC, hne, hgamma_ge, hadm, hland, hcut, hacc_cut, hmin_cut, hnot_empty, hadam⟩

end IntendedDomainWitness

/-! ### Compiling counterexamples for source-level statement discrepancies -/

section DiscrepancyWitnesses

/-- **Corner-sign counterexample**: on the nonzero two-spin ferromagnet `ferroTwoMatrix` (`γ = 1`)
with radius `r = 1` and admissible quartic attractor `quarticAttractor 1 (1 / 4)`, the
reversed-sign predicate `IsPaperStep12Corner` (`≥ 0`) rejects the ground-state local minimum
`![1, 1]` and accepts the global maximum `![1, -1]`, whereas `IsAcceptedCorner` (`≤ 0`) accepts
`![1, 1]` and rejects `![1, -1]`. -/
theorem erratum_step12_sign_witness :
    let J := ferroTwoMatrix
    let f := quarticAttractor 1 (1 / 4)
    let yMin : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let yMax : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    IsCouplingMatrix J ∧ J ≠ 0 ∧ IsAdmissibleAttractor 1 (isingMargin J) f ∧
      IsOneFlipLocalMin J ![1, 1] ∧ ¬ IsOneFlipLocalMin J ![1, -1] ∧
      ¬ IsPaperStep12Corner J f yMin ∧ IsPaperStep12Corner J f yMax ∧
      IsAcceptedCorner J f yMin ∧ ¬ IsAcceptedCorner J f yMax := by
  obtain ⟨hJ, hne, hmin, hnot, hgamma⟩ := ferroTwoMatrix_witness
  have hadm :
      IsAdmissibleAttractor 1 (isingMargin ferroTwoMatrix) (quarticAttractor 1 (1 / 4)) := by
    rw [hgamma]
    exact isAdmissibleAttractor_quarticAttractor_of_strict (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hnot_paper_min :
      ¬ IsPaperStep12Corner ferroTwoMatrix (quarticAttractor 1 (1 / 4))
          (WithLp.toLp 2 ![(1 : ℝ), 1]) := by
    intro hp
    have h0 := hp 0
    simp [hamiltonianGradVec_apply, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  have hpaper_max :
      IsPaperStep12Corner ferroTwoMatrix (quarticAttractor 1 (1 / 4))
        (WithLp.toLp 2 ![(1 : ℝ), -1]) := by
    intro i
    fin_cases i
    · simp [hamiltonianGradVec_apply, Matrix.mulVec, dotProduct]
    · simp [hamiltonianGradVec_apply, Matrix.mulVec, dotProduct]; norm_num
  have hsMin : Optimization.Qubo.IsIsingSpinVec ![(1 : ℝ), 1] := fun i ↦ by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inl rfl
  have hsMax : Optimization.Qubo.IsIsingSpinVec ![(1 : ℝ), -1] := fun i ↦ by
    fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hacc_min :
      IsAcceptedCorner ferroTwoMatrix (quarticAttractor 1 (1 / 4))
        (WithLp.toLp 2 ![(1 : ℝ), 1]) := by
    simpa [one_smul] using
      (isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin hJ one_pos hadm hsMin).mpr hmin
  have hnot_acc_max :
      ¬ IsAcceptedCorner ferroTwoMatrix (quarticAttractor 1 (1 / 4))
          (WithLp.toLp 2 ![(1 : ℝ), -1]) := by
    simpa [one_smul] using
      mt (isAcceptedCorner_toLp_smul_iff_isOneFlipLocalMin hJ one_pos hadm hsMax).mp hnot
  exact ⟨hJ, hne, hadm, hmin, hnot, hnot_paper_min, hpaper_max, hacc_min, hnot_acc_max⟩

/-- **Quartic concavity boundary witness**: for the nonzero coupling `3 • ferroTwoMatrix`
(`γ = 3`), `r = 1`, `β = 1`, and `α = 3`, the strict inequality `3 * β * r ^ 2 < α` fails
(`3 = 3`), yet `quarticAttractor 3 1` satisfies strict interior concavity `f''(x) < 0` on `|x| < 1`
and full admissibility `IsAdmissibleAttractor`. -/
theorem erratum_quartic_concavity_boundary_witness :
    let J := (3 : ℝ) • ferroTwoMatrix
    IsCouplingMatrix J ∧ J ≠ 0 ∧
      ¬ (3 * (1 : ℝ) * (1 : ℝ) ^ 2 < 3) ∧
      (∀ x : ℝ, |x| < 1 → deriv (deriv (quarticAttractor 3 1)) x < 0) ∧
      IsAdmissibleAttractor 1 (isingMargin J) (quarticAttractor 3 1) := by
  obtain ⟨hJ0, _, _, _, hgamma0⟩ := ferroTwoMatrix_witness
  have hJ : IsCouplingMatrix ((3 : ℝ) • ferroTwoMatrix) := isCouplingMatrix_smul 3 hJ0
  have hne : ((3 : ℝ) • ferroTwoMatrix) ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp at h01
  have hgamma : isingMargin ((3 : ℝ) • ferroTwoMatrix) = 3 := by
    rw [isingMargin_smul (by norm_num : (0 : ℝ) < 3), hgamma0, mul_one]
  have hconc : ∀ x : ℝ, |x| < 1 → deriv (deriv (quarticAttractor 3 1)) x < 0 :=
    (quarticAttractor_concavity_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  have hadm : IsAdmissibleAttractor 1 (isingMargin ((3 : ℝ) • ferroTwoMatrix))
      (quarticAttractor 3 1) := by
    rw [hgamma, isAdmissibleAttractor_quarticAttractor_iff (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hJ, hne, by norm_num, hconc, hadm⟩

/-- **Mean-field boundary non-differentiability witness**: for every `α`, `β > 0`, `r > 0`,
`Real.tanh` never attains `1`, `mfaAttractor α β r` is not differentiable at `r` (so under Lean's
totalized derivative `deriv = 0`, `deriv f r < 0` fails), and `deriv (mfaAttractor α β r) x → +∞`
as `x → r⁻`. -/
theorem erratum_mfa_boundary_witness {α β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    (∀ y : ℝ, Real.tanh y ≠ 1) ∧
      ¬ DifferentiableAt ℝ (mfaAttractor α β r) r ∧
      ¬ (deriv (mfaAttractor α β r) r < 0) ∧
      Filter.Tendsto (deriv (mfaAttractor α β r)) (nhdsWithin r (Set.Iio r)) Filter.atTop := by
  obtain ⟨htanh, hnot_deriv⟩ := not_hasDerivAt_mfaAttractor_radius (α := α) hβ hr
  have hnot_diff : ¬ DifferentiableAt ℝ (mfaAttractor α β r) r :=
    fun hd ↦ hnot_deriv _ hd.hasDerivAt
  have hderiv_zero : deriv (mfaAttractor α β r) r = 0 :=
    deriv_zero_of_not_differentiableAt hnot_diff
  exact ⟨htanh, hnot_diff, by rw [hderiv_zero]; norm_num,
    tendsto_deriv_mfaAttractor_nhdsLT hβ hr⟩

/-- **Quadratic parameter-bound sharpness witness**: on `ferroTwoMatrix` (`γ = 1`, `r = 1`),
choosing `θ = 3 / 4` satisfies `0 < θ < γ`, yet `quadAttractor (3 / 4)` violates
`IsAdmissibleAttractor 1 (isingMargin ferroTwoMatrix)` and creates a spurious continuous local
minimum at `![1, -1]` whose sign vector is not a discrete one-flip local minimum. -/
theorem erratum_quad_param_witness :
    let J := ferroTwoMatrix
    let θ : ℝ := 3 / 4
    let xSpurious : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    IsCouplingMatrix J ∧ J ≠ 0 ∧ 0 < θ ∧ θ < isingMargin J ∧
      ¬ IsAdmissibleAttractor 1 (isingMargin J) (quadAttractor θ) ∧
      xSpurious ∈ contLocalMinSet J (quadAttractor θ) 1 ∧
      signVec xSpurious ∉ isingLocalMinSet J := by
  obtain ⟨hJ, hne, _, hnot, hgamma⟩ := ferroTwoMatrix_witness
  have hθ_pos : (0 : ℝ) < 3 / 4 := by norm_num
  have hθ_lt : (3 / 4 : ℝ) < isingMargin ferroTwoMatrix := by rw [hgamma]; norm_num
  have hnot_adm :
      ¬ IsAdmissibleAttractor 1 (isingMargin ferroTwoMatrix) (quadAttractor (3 / 4)) := by
    rw [hgamma, isAdmissibleAttractor_quadAttractor_iff one_pos]
    norm_num
  let xSp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  have hxCorner : xSp ∈ scaledSpinCube 2 1 := fun i ↦ by
    fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hf_diff : ∀ i : Fin 2, DifferentiableAt ℝ (quadAttractor (3 / 4)) (xSp i) :=
    fun i ↦ differentiable_quadAttractor (3 / 4) (xSp i)
  have hH_diff :
      DifferentiableAt ℝ (relaxedHamiltonian ferroTwoMatrix (quadAttractor (3 / 4))) xSp :=
    (hasFDerivAt_relaxedHamiltonian hJ.isSymm hf_diff).differentiableAt
  have hsp_min : xSp ∈ contLocalMinSet ferroTwoMatrix (quadAttractor (3 / 4)) 1 := by
    refine ⟨scaledSpinCube_subset_scaledCube zero_le_one hxCorner,
      isLocalMinOn_of_mul_fderiv_single_neg one_pos hxCorner hH_diff fun i ↦ ?_⟩
    rw [fderiv_relaxedHamiltonian_single hJ.isSymm hf_diff i]
    fin_cases i
    · simp [xSp, Matrix.mulVec, dotProduct, deriv_quadAttractor]; norm_num
    · simp [xSp, Matrix.mulVec, dotProduct, deriv_quadAttractor]; norm_num
  have hsign_eq : signVec xSp = ![(1 : ℝ), -1] := by
    ext i
    fin_cases i <;> simp [xSp]
  have hnot_spin : signVec xSp ∉ isingLocalMinSet ferroTwoMatrix := by
    rw [hsign_eq, mem_isingLocalMinSet_iff]
    exact hnot
  exact ⟨hJ, hne, hθ_pos, hθ_lt, hnot_adm, hsp_min, hnot_spin⟩

/-- **Corner-membership necessity witness for `signVec`**: on `ferroTwoMatrix` with `r = 1` and
admissible `quarticAttractor 1 (1 / 4)`, the interior origin `x = 0 ∈ scaledCube 2 1` satisfies
`signVec 0 = ![1, 1] ∈ isingLocalMinSet ferroTwoMatrix` (since `sign(0) = +1`), yet
`0 ∉ contLocalMinSet ferroTwoMatrix f 1`. -/
theorem erratum_prose_signVec_origin_witness :
    let J := ferroTwoMatrix
    let f := quarticAttractor 1 (1 / 4)
    IsCouplingMatrix J ∧ J ≠ 0 ∧ IsAdmissibleAttractor 1 (isingMargin J) f ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ scaledCube 2 1 ∧
      signVec (0 : EuclideanSpace ℝ (Fin 2)) ∈ isingLocalMinSet J ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ contLocalMinSet J f 1 := by
  obtain ⟨hJ, hne, hmin, _, hgamma⟩ := ferroTwoMatrix_witness
  have hadm :
      IsAdmissibleAttractor 1 (isingMargin ferroTwoMatrix) (quarticAttractor 1 (1 / 4)) := by
    rw [hgamma]
    exact isAdmissibleAttractor_quarticAttractor_of_strict (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h0_cube : (0 : EuclideanSpace ℝ (Fin 2)) ∈ scaledCube 2 1 :=
    fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hsign0 : signVec (0 : EuclideanSpace ℝ (Fin 2)) = ![(1 : ℝ), 1] := by
    ext i
    fin_cases i <;> simp
  have hsign_min : signVec (0 : EuclideanSpace ℝ (Fin 2)) ∈ isingLocalMinSet ferroTwoMatrix := by
    rw [hsign0, mem_isingLocalMinSet_iff]
    exact hmin
  have hnot_cont : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      contLocalMinSet ferroTwoMatrix (quarticAttractor 1 (1 / 4)) 1 := by
    rw [mem_contLocalMinSet_iff_mem_scaledSpinCube_and_signVec hJ one_pos hadm]
    rintro ⟨hcorner, _⟩
    rcases hcorner 0 with h1 | hm1
    · simp at h1
    · simp at hm1
  exact ⟨hJ, hne, hadm, h0_cube, hsign_min, hnot_cont⟩

/-- **Adaptive radius-equality empty-interval witness**: on `ferroTwoMatrix` (`γ = 1`) with
`β = 1 / 2`, setting `r = √(γ / (2 * β)) = 1` makes the open parameter interval
`Set.Ioo (3 * β * r ^ 2) (β * r ^ 2 + γ)` empty. -/
theorem erratum_adaptive_sqrt_empty_witness :
    let J := ferroTwoMatrix
    let β : ℝ := 1 / 2
    let r : ℝ := √(isingMargin J / (2 * β))
    IsCouplingMatrix J ∧ J ≠ 0 ∧ 0 < β ∧
      Set.Ioo (3 * β * r ^ 2) (β * r ^ 2 + isingMargin J) = ∅ := by
  obtain ⟨hJ, hne, _, _, hgamma⟩ := ferroTwoMatrix_witness
  have hγ_pos : 0 < isingMargin ferroTwoMatrix := by rw [hgamma]; norm_num
  exact ⟨hJ, hne, by norm_num, adaptiveInterval_eq_empty_at_sqrt (by norm_num) hγ_pos⟩

end DiscrepancyWitnesses

end Papers.arxiv_2606_30333
