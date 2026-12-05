module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08419.RadialCalculus
public import Papers.arxiv_2602_08419.SeparabilityObstruction
public import Papers.arxiv_2602_08419.LogPrimitive
public import Papers.arxiv_2602_08419.RadialMuntzSzasz
public import Papers.arxiv_2602_08419.PuncturedCubePoisson
public import Papers.arxiv_2602_08419.VariantsAndPoisson
public import Papers.arxiv_2602_08419.ErrataWitnesses

/-!
# Radial Müntz–Szász Networks (`arXiv:2602.08419v2`)

Complete Lean 4 (`v4.36.0`) formalization of the mathematical definitions, theorems,
propositions, corollaries, examples, closed-form differential operators, and physics-informed
loss formulations from:

> Gnankan Landry Regis N'guessan and Bum Jun Kim,
> *Radial Müntz–Szász Networks: Neural Architectures with Learnable Power Bases for
> Multidimensional Singularities*,
> `arXiv:2602.08419v2` (`cs.LG`, 2026), <https://arxiv.org/abs/2602.08419v2>.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero additional axioms. Empirical GPU training runs, numerical
finite-difference approximations, and experimental benchmark tables (Tables 2 and 4–14, including
Appendix E) are benchmark studies rather than formal theorems, while their exact network
architectures, parameter counts, closed-form gradients and Laplacians, exact target
representations, and training loss objectives are formalized.

## Module Architecture

- `Papers.arxiv_2602_08419.RadialCalculus` (Sections 3.1–3.2):
  radial functions and $O(d)$ orthogonal invariance, radial gradient and Laplacian calculus,
  harmonicity of $\|x\|^\mu$ ($\mu \in \{0, 2 - d\}$) and $\log\|x\|$ ($d = 2$) on
  $\mathbb{R}^d \setminus \{0\}$, $L^p(B_1)$ integrability threshold $\alpha > -d/p$, exact
  unit-ball integrals, and punctured domains $\Omega_\varepsilon$ and closed annuli $A_{a,b}$.
- `Papers.arxiv_2602_08419.SeparabilityObstruction` (Section 1 Eq. (1),
  Section 3.5 Eqs. (12)–(13), Appendix A.1):
  additive and multiplicative separability on $\mathbb{R}^d \setminus \{0\}$, the 2D $C^2$
  radial-separable quadratic obstruction ($h(r) = c r^2 + b$), multiplicative Gaussian
  obstruction ($\exp(a(x^2 + y^2) + b)$), higher-dimensional extension ($d \ge 2$), $d = 1$
  sharpness witness, and coordinate-wise MSN non-representability of $\log\|x\|$ and
  $\|x\|^\alpha$ ($\alpha \notin \{0, 2\}$).
- `Papers.arxiv_2602_08419.LogPrimitive` (Sections 4.1–4.4, Appendix A.3):
  limit-stable log-primitive $\psi_{\log}(r; \mu)$, pointwise limit as $\mu \to 0$, smooth first
  and second radial derivatives across $\mu = 0$, quadratic Taylor remainder bound, linear
  independence of real powers and non-representability of $\log r$ as a finite power sum,
  cumulative-gap exponent parameterization via `Real.softplus`, RMN-Direct architecture
  ($2K + 3$ parameters), closed-form spatial gradient and Laplacian, and exact single-power,
  multi-power, and logarithmic representability.
- `Papers.arxiv_2602_08419.RadialMuntzSzasz` (Section 3.3):
  classical Müntz–Szász completeness on $C([0, 1], \mathbb{R})$, dense and non-dense exponent
  examples (including $x^{1/2}$ exclusion for squared exponents), closed radial
  $L^2_{\mathrm{rad}}(A_{a,b})$ subspace and radial Müntz space
  $\mathcal{M}_\Lambda^{\mathrm{rad}}(A_{a,b})$, polar-coordinate isometric isomorphism onto
  weighted $L^2([a, b], \omega_d r^{d-1}\,dr)$, bilateral and one-sided radial Müntz–Szász
  density theorems, logarithmic $L^2_{\mathrm{rad}}$ limit, and density of the cumulative-gap
  RMN-Direct hypothesis class in $L^2_{\mathrm{rad}}(A_{a,b})$.
- `Papers.arxiv_2602_08419.PuncturedCubePoisson` (Appendix D):
  3D cube $\Omega = [-1, 1]^3$ and punctured cube $\Omega_\varepsilon$, multi-charge Coulomb
  superposition and singular-smooth decomposition $u = u_{\mathrm{sing}} + v$, Gauss's law
  puncture sphere flux identity
  $\oint_{\partial B_\varepsilon(c_j)} \nabla u \cdot \mathbf{n}\,dS = -q_j$, closed-form
  single-center radial power flux, and empirical MSE and PINN losses and evaluation metrics.
- `Papers.arxiv_2602_08419.VariantsAndPoisson` (Sections 3.4, 4.4–4.6, 5.2, Appendix D.2):
  2D Fourier and 3D spherical harmonic mode counting, RMN-Angular (3D real tesseral harmonics
  with exact 3D dipole representation $z/\|x\|^3$, and 2D real/complex Fourier equivalence),
  RMN-Crack half-integer angular basis (with exact Mode I crack-tip representation
  $r^{1/2}\cos(\theta/2)$ and non-representability of half-integer modes by integer Fourier
  expansions), RMN-MC multi-center architecture (parameter counts, closed-form gradient and
  Laplacian, exact multi-source logarithmic and Coulomb representations, over-parameterization,
  and shared-exponent 3D PINN variant), and re-export of `PuncturedCubePoisson`.
- `Papers.arxiv_2602_08419.ErrataWitnesses` (Sections 3.3, 3.5, 4.4–4.5, Appendix D.1):
  formal counterexamples and arithmetic audits for the three source discrepancies documented in
  `README.md` (`## Formalization Notes`: `exists_bilateral_complete_not_bilateral_muntz`,
  `rmnMC_paramCount_ne_table3`, `rmnMC_paramCount_dim_step`,
  `unitSphereTesseral_dipole_ne_unnormalized`), quantitative uniform approximation error floor
  $\frac{1}{4}\log\frac{a^2+b^2}{2ab}$ for coordinate-separable and coordinate-wise MSN
  approximations to $\log\|x\|$ on $A_{a,b}$ (`msnCoord_log_norm_approx_floor`), and a
  non-degenerate $J = 2$ separated-centers singular-smooth witness
  (`singularSmooth_twoCharge_witness`).
- `Papers.arxiv_2602_08419` (this umbrella):
  re-exports all seven submodules and verifies joint satisfiability on concrete non-degenerate
  2D planar Green's function and 3D punctured-cube Coulomb benchmark instances
  (`intended_domain_joint_witness`) as well as counterexample and sharpness witnesses
  (`errata_and_sharpness_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_08419

open InnerProductSpace MeasureTheory Metric Set

/-- Concrete intended-domain joint witness on the 2D planar logarithmic Green's function
($\Omega_{0.01} = A_{0.01, 1} \subset \mathbb{R}^2$, $K = 12$, $27$ parameters) and the 3D
punctured-cube single-charge Coulomb problem ($\Omega = [-1, 1]^3$, $\varepsilon = 0.08$,
$J = 1$, $K = 6$, $13$ parameters):
1. `RMNDirectParams.planarGreenBenchmarkParams` has strictly ordered cumulative-gap exponents in
   $(-2, 4]$, evaluates identically to $-(2\pi)^{-1}\log\|x\|$ on $\mathbb{R}^2$, is harmonic on
   $\mathbb{R}^2 \setminus \{0\}$, has $L^2$-integrable target on the benchmark annulus
   $A_{0.01, 1}$, and cannot be matched on $\mathbb{R}^2 \setminus \{0\}$ by any coordinate-wise
   Müntz–Szász network.
2. `coulomb3DPINNBenchmarkParams` evaluates identically to the 3D Coulomb potential
   $1 / (4\pi \|x\|)$ on $\mathbb{R}^3$, is harmonic on the punctured cube
   $\Omega_{0.08} = [-1, 1]^3 \setminus B_{0.08}(0)$, and satisfies Gauss's law
   $\oint_{\partial B_{0.08}(0)} \nabla u \cdot \mathbf{n}\,dS = -1$. -/
theorem intended_domain_joint_witness :
    RMNDirectParams.paramCount 12 = 27 ∧
    StrictMono RMNDirectParams.planarGreenBenchmarkParams.exponents ∧
    (∀ k, (-2 : ℝ) < RMNDirectParams.planarGreenBenchmarkParams.exponents k ∧
      RMNDirectParams.planarGreenBenchmarkParams.exponents k ≤ 4) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      RMNDirectParams.planarGreenBenchmarkParams.eval x = -(2 * Real.pi)⁻¹ * Real.log ‖x‖) ∧
    InnerProductSpace.HarmonicOnNhd RMNDirectParams.planarGreenBenchmarkParams.eval
      ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) ∧
    MeasureTheory.MemLp RMNDirectParams.planarGreenBenchmarkParams.eval 2
      (MeasureTheory.volume.restrict (annulus 2 (1 / 100) 1)) ∧
    (∀ (K : ℕ) (a : Fin 2 → Fin K → ℝ) (μ : Fin K → ℝ),
      ¬ ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
        msnCoordEval 2 K a μ x = -(2 * Real.pi)⁻¹ * Real.log ‖x‖) ∧
    RMNMCSharedParams.paramCountFixedCenters 1 6 = 13 ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      coulomb3DPINNBenchmarkParams.eval x = coulombPotential3D 1 0 x) ∧
    InnerProductSpace.HarmonicOnNhd coulomb3DPINNBenchmarkParams.eval
      (puncturedCubeDomain 3 1 (fun _ ↦ 0) (2 / 25)) ∧
    sphereOutwardFlux 3 coulomb3DPINNBenchmarkParams.eval 0 (2 / 25) = -1 := by
  obtain ⟨hpc27, hmono, hrange, heval2, hlap2⟩ := RMNDirectParams.planarGreenBenchmarkParams_spec
  obtain ⟨hpc13, heval3, hflux3⟩ := coulomb3DPINNBenchmarkParams_spec
  have heval2_fn : RMNDirectParams.planarGreenBenchmarkParams.eval =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi)⁻¹ * Real.log ‖x‖ := funext heval2
  have hharm_log : InnerProductSpace.HarmonicOnNhd
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi)⁻¹ * Real.log ‖x‖)
      ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) := by
    have hsmul : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi)⁻¹ * Real.log ‖x‖) =
        (-(2 * Real.pi)⁻¹ : ℝ) • fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x‖ := rfl
    rw [hsmul]
    exact fun x hx ↦ (harmonicOnNhd_log_norm_compl_zero_finTwo x hx).const_smul
  have hharm2 : InnerProductSpace.HarmonicOnNhd RMNDirectParams.planarGreenBenchmarkParams.eval
      ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) := by
    rw [heval2_fn]
    exact hharm_log
  have hmemlp2 : MeasureTheory.MemLp RMNDirectParams.planarGreenBenchmarkParams.eval 2
      (MeasureTheory.volume.restrict (annulus 2 (1 / 100) 1)) := by
    rw [heval2_fn]
    exact (memLp_log_norm_annulus (by norm_num : (0 : ℝ) < 1 / 100) 2).const_mul (-(2 * Real.pi)⁻¹)
  have hmsn_no : ∀ (K : ℕ) (a : Fin 2 → Fin K → ℝ) (μ : Fin K → ℝ),
      ¬ ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
        msnCoordEval 2 K a μ x = -(2 * Real.pi)⁻¹ * Real.log ‖x‖ := by
    intro K a μ hcontra
    apply msnCoord_ne_log_norm (d := 2) (K := K) le_rfl (fun i k ↦ -(2 * Real.pi) * a i k) μ
    intro x hx
    have hx_eq := hcontra x hx
    rw [msnCoordEval_apply] at hx_eq ⊢
    calc ∑ i : Fin 2, ∑ k : Fin K, -(2 * Real.pi) * a i k * |x i| ^ μ k
        = -(2 * Real.pi) * ∑ i : Fin 2, ∑ k : Fin K, a i k * |x i| ^ μ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = -(2 * Real.pi) * (-(2 * Real.pi)⁻¹ * Real.log ‖x‖) := by rw [hx_eq]
      _ = Real.log ‖x‖ := by field_simp [Real.pi_ne_zero]
  have heval3_fn : coulomb3DPINNBenchmarkParams.eval = coulombPotential3D 1 0 := funext heval3
  have hharm3 : InnerProductSpace.HarmonicOnNhd coulomb3DPINNBenchmarkParams.eval
      (puncturedCubeDomain 3 1 (fun _ ↦ 0) (2 / 25)) := by
    rw [heval3_fn]
    have hsup : coulombPotential3D 1 0 = coulombSuperposition (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) := by
      ext x
      simp [coulombSuperposition_def]
    rw [hsup]
    exact harmonicOnNhd_coulombSuperposition_puncturedCube (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0)
      (by norm_num : (0 : ℝ) < 2 / 25)
  exact ⟨hpc27, hmono, hrange, heval2, hharm2, hmemlp2, hmsn_no, hpc13, heval3, hharm3,
    hflux3 (2 / 25) (by norm_num)⟩

/-- Joint witness exercising the formal errata counterexamples, RMN-MC parameter count audits,
spherical harmonic normalization check, quantitative coordinate-wise MSN error floor on
$A_{0.01, 1}$, and non-degenerate $J = 2$ separated-centers singular-smooth Gauss flux witness. -/
theorem errata_and_sharpness_witness :
    (∀ K : ℕ, RMNMCParams.paramCount 2 2 K ≠ 41 ∧ RMNMCParams.paramCount 3 2 K ≠ 47 ∧
      RMNMCParams.paramCount 2 3 K ≠ 61 ∧ RMNMCParams.paramCount 3 3 K ≠ 70) ∧
    (∃ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 ∧
      ‖x‖ ^ (-2 : ℝ) * unitSphereTesseral 1 0 (‖x‖⁻¹ • x) ≠ x 2 / ‖x‖ ^ 3) ∧
    (∀ (K : ℕ) (w : Fin 2 → Fin K → ℝ) (μ : Fin K → ℝ),
      ∃ x ∈ annulus 2 (1 / 100) 1,
        (1 / 4 : ℝ) * Real.log (((1 / 100 : ℝ) ^ 2 + 1 ^ 2) / (2 * (1 / 100) * 1)) ≤
          |msnCoordEval 2 K w μ x - Real.log ‖x‖|) ∧
    (∃ (q : Fin 2 → ℝ) (c : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (v : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ i k : Fin 2, i ≠ k → (2 / 25 : ℝ) < ‖c i - c k‖) ∧
      InnerProductSpace.HarmonicOnNhd (fun x ↦ coulombSuperposition q c x + v x)
        (puncturedCubeDomain 3 2 c (2 / 25)) ∧
      sphereOutwardFlux 3 (fun x ↦ coulombSuperposition q c x + v x) (c 0) (2 / 25) = -1 ∧
      sphereOutwardFlux 3 (fun x ↦ coulombSuperposition q c x + v x) (c 1) (2 / 25) = 2) := by
  refine ⟨rmnMC_paramCount_ne_table3, unitSphereTesseral_dipole_ne_unnormalized, ?_, ?_⟩
  · intro K w μ
    exact (msnCoord_log_norm_approx_floor le_rfl (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num : (1 / 100 : ℝ) < 1) w μ).2
  · obtain ⟨q, c, v, hsep, hharm, hf0, hf1, _⟩ := singularSmooth_twoCharge_witness
    exact ⟨q, c, v, hsep, hharm, hf0, hf1⟩

end Papers.arxiv_2602_08419

end
