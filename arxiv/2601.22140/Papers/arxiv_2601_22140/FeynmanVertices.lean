module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FeynmanRulesCore
public import Papers.arxiv_2601_22140.FeynmanRules4A
public import Papers.arxiv_2601_22140.FeynmanRules4B
public import Papers.arxiv_2601_22140.NonLinearAction

/-!
# Perturbative Expansion, Free Propagators, Tree FDT, and Feynman Vertices

Formalizes the perturbative action expansion in Section 4.1 of
`arXiv:2601.22140v1` and re-exports the free propagators, tree FDT, and all three- and four-point
Feynman rules from `FeynmanRulesCore`, `FeynmanRules4A`, and `FeynmanRules4B`:

* `eqPressurePoly`, `eqSigmaPoly`, `eqPressureJet`, `eqSigmaJet`, `lagrangianS2`, `lagrangianS3`,
  `lagrangianL4`, `lagrangianS2_eq_freeQuantumLagrangian`, `commutator_term_order_one_two`,
  `quantumLagrangianExpand4_eq_S2_add_S3_add_L4`, `quantumLagrangian_eq_S2_S3_L4`,
  `coeff_quantumLagrangian_eq_S2_S3_L4`: Taylor jets (`eq (1093–1103)`) and all-orders
  specialization of `quantumLagrangian` to $S_2$, $S_3$ (`eq (1208–1217)`), and
  $\mathcal{L}_4$ (`eq (1340–1352)`).
* Re-exports `SKLegType`, propagators, tree FDT, and all 13 three-point rules (`FeynmanRulesCore`)
  and all 24 four-point rules (`FeynmanRules4A`, `FeynmanRules4B`).
-/

namespace Papers.arxiv_2601_22140

open Complex PowerSeries
open scoped Nat

public section

/-- Quartic equilibrium pressure polynomial around $\mu_0$ (`eq (1094–1098)`). -/
@[expose] noncomputable def eqPressurePoly (n₀ χ₀ χ₁ χ₂ : ℂ) : Polynomial ℂ :=
  Polynomial.C n₀ * Polynomial.X + Polynomial.C (χ₀ / 2) * Polynomial.X ^ 2 +
    Polynomial.C (χ₁ / 6) * Polynomial.X ^ 3 + Polynomial.C (χ₂ / 24) * Polynomial.X ^ 4

/-- Quadratic equilibrium conductivity polynomial around $\mu_0$ (`eq (1100–1102)`). -/
@[expose] noncomputable def eqSigmaPoly (σ₀ σ₁ σ₂ : ℂ) : Polynomial ℂ :=
  Polynomial.C σ₀ + Polynomial.C σ₁ * Polynomial.X + Polynomial.C (σ₂ / 2) * Polynomial.X ^ 2

/-- Equilibrium pressure Taylor jet evaluated at `δμ`. -/
@[expose] noncomputable def eqPressureJet {d : ℕ} (n₀ χ₀ χ₁ χ₂ : ℂ) (δμ : FormalField d) :
    FormalJet d :=
  polyJet (eqPressurePoly n₀ χ₀ χ₁ χ₂) δμ

/-- Equilibrium conductivity Taylor jet evaluated at `δμ`. -/
@[expose] noncomputable def eqSigmaJet {d : ℕ} (σ₀ σ₁ σ₂ : ℂ) (δμ : FormalField d) :
    FormalJet d :=
  polyJet (eqSigmaPoly σ₀ σ₁ σ₂) δμ

/-- Free quadratic Lagrangian integrand $L_2$ (`eq (1106–1112)`). -/
@[expose] noncomputable def lagrangianS2 {d : ℕ} (n₀ χ₀ σ₀ β : ℂ) (δμ : FormalField d)
    (s : FormalSKFields d) : FormalField d :=
  let bat := (formalBt s).a; let bi (i : Fin d) := formalBi s i
  n₀ • bat + χ₀ • (bat * δμ) - σ₀ • ∑ i : Fin d, (bi i).a * dtFormal (bi i).r +
    (Complex.I / β * σ₀) • ∑ i : Fin d, (bi i).a * D_op β (bi i).a

/-- Cubic interaction Lagrangian integrand $L_3$ (`eq (1208–1217)`). -/
@[expose] noncomputable def lagrangianS3 {d : ℕ} (χ₁ σ₁ β : ℂ) (δμ : FormalField d)
    (s : FormalSKFields d) : FormalField d :=
  let bat := (formalBt s).a; let bi (i : Fin d) := formalBi s i
  (χ₁ / 2) • (δμ ^ 2 * bat + (1 / 12 : ℂ) • (hbar d ^ 2 * bat ^ 3)) -
    σ₁ • (δμ * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r) -
    (σ₁ / 8) • (hbar d ^ 2 * dtFormal bat * ∑ i : Fin d, (bi i).a * (bi i).a) +
    (Complex.I * σ₁ / β) • (δμ * ∑ i : Fin d, (bi i).a * D_op β (bi i).a +
      ∑ i : Fin d, (bat * (bi i).r * D_op β (bi i).a - (bi i).r * (bi i).a * D_op β bat))

/-- Quartic interaction Lagrangian integrand $\mathcal{L}_4$ (`eq (1340–1352)`). -/
@[expose] noncomputable def lagrangianL4 {d : ℕ} (χ₂ σ₂ β : ℂ) (δμ : FormalField d)
    (s : FormalSKFields d) : FormalField d :=
  let bat := (formalBt s).a; let bi (i : Fin d) := formalBi s i
  (χ₂ / 6) • (δμ ^ 3 * bat + (1 / 4 : ℂ) • (hbar d ^ 2 * δμ * bat ^ 3)) -
    (σ₂ / 2) • (δμ ^ 2 * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r) -
    (σ₂ / 8) • (hbar d ^ 2 * bat ^ 2 * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r) -
    (σ₂ / 8) • (hbar d ^ 2 * dtFormal (bat * δμ) * ∑ i : Fin d, (bi i).a * (bi i).a) +
    (Complex.I * σ₂ / β) •
      ((1 / 2 : ℂ) • (δμ ^ 2 * ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
        (1 / 8 : ℂ) • (hbar d ^ 2 * bat ^ 2 * ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
        ∑ i : Fin d, (bat * δμ * (bi i).r * D_op β (bi i).a -
          (bi i).r * (bi i).a * D_op β (bat * δμ)))

/-! ### Definitional unfolding lemmas -/

theorem eqPressurePoly_def (n₀ χ₀ χ₁ χ₂ : ℂ) : eqPressurePoly n₀ χ₀ χ₁ χ₂ =
    Polynomial.C n₀ * Polynomial.X + Polynomial.C (χ₀ / 2) * Polynomial.X ^ 2 +
      Polynomial.C (χ₁ / 6) * Polynomial.X ^ 3 + Polynomial.C (χ₂ / 24) * Polynomial.X ^ 4 := rfl
theorem eqSigmaPoly_def (σ₀ σ₁ σ₂ : ℂ) : eqSigmaPoly σ₀ σ₁ σ₂ =
    Polynomial.C σ₀ + Polynomial.C σ₁ * Polynomial.X + Polynomial.C (σ₂ / 2) * Polynomial.X ^ 2 :=
  rfl
theorem eqPressureJet_def {d : ℕ} (n₀ χ₀ χ₁ χ₂ : ℂ) (δμ : FormalField d) :
    eqPressureJet n₀ χ₀ χ₁ χ₂ δμ = polyJet (eqPressurePoly n₀ χ₀ χ₁ χ₂) δμ := rfl
theorem eqSigmaJet_def {d : ℕ} (σ₀ σ₁ σ₂ : ℂ) (δμ : FormalField d) :
    eqSigmaJet σ₀ σ₁ σ₂ δμ = polyJet (eqSigmaPoly σ₀ σ₁ σ₂) δμ := rfl
theorem lagrangianS2_def {d : ℕ} (n₀ χ₀ σ₀ β : ℂ) (δμ : FormalField d) (s : FormalSKFields d) :
    lagrangianS2 n₀ χ₀ σ₀ β δμ s = n₀ • (formalBt s).a + χ₀ • ((formalBt s).a * δμ) -
      σ₀ • ∑ i : Fin d, (formalBi s i).a * dtFormal (formalBi s i).r +
      (Complex.I / β * σ₀) • ∑ i : Fin d, (formalBi s i).a * D_op β (formalBi s i).a := rfl
theorem lagrangianS3_def {d : ℕ} (χ₁ σ₁ β : ℂ) (δμ : FormalField d) (s : FormalSKFields d) :
    lagrangianS3 χ₁ σ₁ β δμ s =
      (χ₁ / 2) • (δμ ^ 2 * (formalBt s).a + (1 / 12 : ℂ) • (hbar d ^ 2 * (formalBt s).a ^ 3)) -
      σ₁ • (δμ * ∑ i : Fin d, (formalBi s i).a * dtFormal (formalBi s i).r) -
      (σ₁ / 8) • (hbar d ^ 2 * dtFormal (formalBt s).a *
        ∑ i : Fin d, (formalBi s i).a * (formalBi s i).a) +
      (Complex.I * σ₁ / β) • (δμ * ∑ i : Fin d, (formalBi s i).a * D_op β (formalBi s i).a +
        ∑ i : Fin d, ((formalBt s).a * (formalBi s i).r * D_op β (formalBi s i).a -
          (formalBi s i).r * (formalBi s i).a * D_op β (formalBt s).a)) := rfl
theorem lagrangianL4_def {d : ℕ} (χ₂ σ₂ β : ℂ) (δμ : FormalField d) (s : FormalSKFields d) :
    lagrangianL4 χ₂ σ₂ β δμ s =
      (χ₂ / 6) • (δμ ^ 3 * (formalBt s).a +
          (1 / 4 : ℂ) • (hbar d ^ 2 * δμ * (formalBt s).a ^ 3)) -
      (σ₂ / 2) • (δμ ^ 2 * ∑ i : Fin d, (formalBi s i).a * dtFormal (formalBi s i).r) -
      (σ₂ / 8) • (hbar d ^ 2 * (formalBt s).a ^ 2 *
        ∑ i : Fin d, (formalBi s i).a * dtFormal (formalBi s i).r) -
      (σ₂ / 8) • (hbar d ^ 2 * dtFormal ((formalBt s).a * δμ) *
        ∑ i : Fin d, (formalBi s i).a * (formalBi s i).a) +
      (Complex.I * σ₂ / β) •
        ((1 / 2 : ℂ) • (δμ ^ 2 * ∑ i : Fin d, (formalBi s i).a * D_op β (formalBi s i).a) +
          (1 / 8 : ℂ) • (hbar d ^ 2 * (formalBt s).a ^ 2 *
            ∑ i : Fin d, (formalBi s i).a * D_op β (formalBi s i).a) +
          ∑ i : Fin d, ((formalBt s).a * δμ * (formalBi s i).r * D_op β (formalBi s i).a -
            (formalBi s i).r * (formalBi s i).a * D_op β ((formalBt s).a * δμ))) := rfl

/-! ### Action expansion link (`eq (1106–1112)`, `eq (1208–1217)`, `eq (1340–1352)`) -/

private lemma deriv_eqPressurePoly_1 (n₀ χ₀ χ₁ χ₂ : ℂ) :
    Polynomial.derivative (eqPressurePoly n₀ χ₀ χ₁ χ₂) = Polynomial.C n₀ +
      Polynomial.C χ₀ * Polynomial.X + Polynomial.C (χ₁ / 2) * Polynomial.X ^ 2 +
      Polynomial.C (χ₂ / 6) * Polynomial.X ^ 3 := by
  rw [eqPressurePoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
    Polynomial.derivative_X_pow, mul_one, Nat.cast_ofNat, ← mul_assoc, ← Polynomial.C_mul]
  rw [show (2 - 1 : ℕ) = 1 from rfl, show (3 - 1 : ℕ) = 2 from rfl,
    show (4 - 1 : ℕ) = 3 from rfl, pow_one, show χ₀ / 2 * 2 = χ₀ by ring,
    show χ₁ / 6 * 3 = χ₁ / 2 by ring, show χ₂ / 24 * 4 = χ₂ / 6 by ring]

private lemma deriv_eqPressurePoly_3 (n₀ χ₀ χ₁ χ₂ : ℂ) :
    Polynomial.derivative^[3] (eqPressurePoly n₀ χ₀ χ₁ χ₂) =
      Polynomial.C χ₁ + Polynomial.C χ₂ * Polynomial.X := by
  rw [Function.iterate_succ, Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    Function.comp_apply, deriv_eqPressurePoly_1]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_add, mul_one, Nat.cast_ofNat,
    ← mul_assoc, ← Polynomial.C_mul]
  rw [show (3 - 1 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
    show (1 - 1 : ℕ) = 0 from rfl, pow_zero, pow_one, mul_one, Nat.cast_one, Nat.cast_ofNat,
    show χ₁ / 2 * 2 * 1 = χ₁ by ring, show χ₂ / 6 * 3 * 2 = χ₂ by ring]

private lemma deriv_eqSigmaPoly_1 (σ₀ σ₁ σ₂ : ℂ) :
    Polynomial.derivative (eqSigmaPoly σ₀ σ₁ σ₂) =
      Polynomial.C σ₁ + Polynomial.C σ₂ * Polynomial.X := by
  rw [eqSigmaPoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_add, mul_one, Nat.cast_ofNat,
    ← mul_assoc, ← Polynomial.C_mul]
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, show σ₂ / 2 * 2 = σ₂ by ring]

private lemma deriv_eqSigmaPoly_2 (σ₀ σ₁ σ₂ : ℂ) :
    Polynomial.derivative^[2] (eqSigmaPoly σ₀ σ₁ σ₂) = Polynomial.C σ₂ := by
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, deriv_eqSigmaPoly_1]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, zero_add, mul_one]

private lemma eqPressureJet_apply {d : ℕ} (n₀ χ₀ χ₁ χ₂ : ℂ) (δμ : FormalField d) (k : ℕ) :
    eqPressureJet n₀ χ₀ χ₁ χ₂ δμ k =
      Polynomial.aeval δμ (Polynomial.derivative^[k] (eqPressurePoly n₀ χ₀ χ₁ χ₂)) := rfl

private lemma eqSigmaJet_apply {d : ℕ} (σ₀ σ₁ σ₂ : ℂ) (δμ : FormalField d) (k : ℕ) :
    eqSigmaJet σ₀ σ₁ σ₂ δμ k =
      Polynomial.aeval δμ (Polynomial.derivative^[k] (eqSigmaPoly σ₀ σ₁ σ₂)) := rfl

private lemma quantumLagrangianExpand4_apply {d : ℕ} (β : ℂ) (pJet sJet : FormalJet d)
    (s : FormalSKFields d) :
    quantumLagrangianExpand4 β pJet sJet s =
      let bat := (formalBt s).a; let bi (i : Fin d) := formalBi s i
      bat * pJet 1 - sJet 0 * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r +
        (Complex.I / β) • (sJet 0 * ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
        (Complex.I / β) • ∑ i : Fin d, (bi i).r *
          (bat * sJet 1 * D_op β (bi i).a - (bi i).a * D_op β (bat * sJet 1)) +
        (1 / 24 : ℂ) • (hbar d ^ 2 * bat ^ 3 * pJet 3) -
        (1 / 8 : ℂ) • (hbar d ^ 2 * sJet 2 * bat ^ 2 * ∑ i : Fin d, (bi i).a * dtFormal (bi i).r) -
        (1 / 8 : ℂ) • (hbar d ^ 2 * dtFormal (sJet 1 * bat) * ∑ i : Fin d, (bi i).a * (bi i).a) +
        (Complex.I / (8 * β)) • (hbar d ^ 2 * sJet 2 * bat ^ 2 *
          ∑ i : Fin d, (bi i).a * D_op β (bi i).a) +
        (Complex.I / (24 * β)) • (hbar d ^ 2 * ∑ i : Fin d, (bi i).r *
          (bat ^ 3 * sJet 3 * D_op β (bi i).a - (bi i).a * D_op β (bat ^ 3 * sJet 3))) := rfl

/-- At $\mu_0 = 0$ ($\delta\mu = B_{rt}$), `lagrangianS2` reduces to `freeQuantumLagrangian`. -/
theorem lagrangianS2_eq_freeQuantumLagrangian {d : ℕ} (n₀ χ₀ σ₀ β : ℂ) (s : FormalSKFields d) :
    lagrangianS2 n₀ χ₀ σ₀ β (formalBt s).r s = freeQuantumLagrangian n₀ χ₀ σ₀ β s := by
  rw [lagrangianS2_def, freeQuantumLagrangian_def, mul_comm (formalBt s).a (formalBt s).r]

/-- Explicit $\mathcal{O}(\delta\mu)$ and $\mathcal{O}(\delta\mu^2)$ decomposition of the
`eq (1022–1024)` commutator-like term into the $S_3$ and $\mathcal{L}_4$ shift pieces. -/
theorem commutator_term_order_one_two {d : ℕ} (σ₁ σ₂ β : ℂ) (δμ : FormalField d)
    (s : FormalSKFields d) :
    (Complex.I / β) • ∑ i : Fin d, (formalBi s i).r *
        ((formalBt s).a * (algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ) *
            D_op β (formalBi s i).a -
          (formalBi s i).a *
            D_op β ((formalBt s).a * (algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ))) =
      (Complex.I * σ₁ / β) • ∑ i : Fin d,
          ((formalBt s).a * (formalBi s i).r * D_op β (formalBi s i).a -
            (formalBi s i).r * (formalBi s i).a * D_op β (formalBt s).a) +
        (Complex.I * σ₂ / β) • ∑ i : Fin d,
          ((formalBt s).a * δμ * (formalBi s i).r * D_op β (formalBi s i).a -
            (formalBi s i).r * (formalBi s i).a * D_op β ((formalBt s).a * δμ)) := by
  have hterm : ∀ i : Fin d, (formalBi s i).r *
      ((formalBt s).a * (algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ) * D_op β (formalBi s i).a -
        (formalBi s i).a * D_op β ((formalBt s).a * (algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ))) =
      σ₁ • ((formalBt s).a * (formalBi s i).r * D_op β (formalBi s i).a -
        (formalBi s i).r * (formalBi s i).a * D_op β (formalBt s).a) +
      σ₂ • ((formalBt s).a * δμ * (formalBi s i).r * D_op β (formalBi s i).a -
        (formalBi s i).r * (formalBi s i).a * D_op β ((formalBt s).a * δμ)) := fun i ↦ by
    rw [show (formalBt s).a * (algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ) =
        σ₁ • (formalBt s).a + σ₂ • ((formalBt s).a * δμ) by simp only [Algebra.smul_def]; ring,
      map_add, map_smul, map_smul]; simp only [Algebra.smul_def]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul]
  rw [show (Complex.I / β) * σ₁ = Complex.I * σ₁ / β by ring,
    show (Complex.I / β) * σ₂ = Complex.I * σ₂ / β by ring]

/-- Evaluating `quantumLagrangianExpand4` on `eqPressureJet` and `eqSigmaJet` yields
`lagrangianS2 + lagrangianS3 + lagrangianL4`. -/
theorem quantumLagrangianExpand4_eq_S2_add_S3_add_L4 {d : ℕ}
    (n₀ χ₀ χ₁ χ₂ σ₀ σ₁ σ₂ β : ℂ) (δμ : FormalField d) (s : FormalSKFields d) :
    quantumLagrangianExpand4 β (eqPressureJet n₀ χ₀ χ₁ χ₂ δμ) (eqSigmaJet σ₀ σ₁ σ₂ δμ) s =
      lagrangianS2 n₀ χ₀ σ₀ β δμ s + lagrangianS3 χ₁ σ₁ β δμ s +
        lagrangianL4 χ₂ σ₂ β δμ s := by
  have hp1 : eqPressureJet n₀ χ₀ χ₁ χ₂ δμ 1 = algebraMap ℂ (FormalField d) n₀ + χ₀ • δμ +
      (χ₁ / 2) • δμ ^ 2 + (χ₂ / 6) • δμ ^ 3 := by
    rw [eqPressureJet_apply, Function.iterate_one, deriv_eqPressurePoly_1]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  have hp3 : eqPressureJet n₀ χ₀ χ₁ χ₂ δμ 3 = algebraMap ℂ (FormalField d) χ₁ + χ₂ • δμ := by
    rw [eqPressureJet_apply, deriv_eqPressurePoly_3]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  have hs0 : eqSigmaJet σ₀ σ₁ σ₂ δμ 0 =
      algebraMap ℂ (FormalField d) σ₀ + σ₁ • δμ + (σ₂ / 2) • δμ ^ 2 := by
    rw [eqSigmaJet_apply, Function.iterate_zero, id_eq, eqSigmaPoly_def]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  have hs1 : eqSigmaJet σ₀ σ₁ σ₂ δμ 1 = algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ := by
    rw [eqSigmaJet_apply, Function.iterate_one, deriv_eqSigmaPoly_1]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  have hs2 : eqSigmaJet σ₀ σ₁ σ₂ δμ 2 = algebraMap ℂ (FormalField d) σ₂ := by
    rw [eqSigmaJet_apply, deriv_eqSigmaPoly_2, Polynomial.aeval_C]
  have hs3 : eqSigmaJet σ₀ σ₁ σ₂ δμ 3 = 0 := by
    rw [eqSigmaJet_apply, Function.iterate_succ', Function.comp_apply, deriv_eqSigmaPoly_2,
      Polynomial.derivative_C, map_zero]
  rw [quantumLagrangianExpand4_apply, hp1, hp3, hs0, hs1, hs2, hs3, lagrangianS2_def,
    lagrangianS3_def, lagrangianL4_def]
  have hdt : dtFormal ((algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ) * (formalBt s).a) =
      σ₁ • dtFormal (formalBt s).a + σ₂ • dtFormal ((formalBt s).a * δμ) := by
    rw [show (algebraMap ℂ (FormalField d) σ₁ + σ₂ • δμ) * (formalBt s).a =
        σ₁ • (formalBt s).a + σ₂ • ((formalBt s).a * δμ) by simp only [Algebra.smul_def]; ring,
      map_add, map_smul, map_smul]
  have hzero : (Complex.I / (24 * β)) • (hbar d ^ 2 * ∑ i : Fin d, (formalBi s i).r *
      ((formalBt s).a ^ 3 * 0 * D_op β (formalBi s i).a -
        (formalBi s i).a * D_op β ((formalBt s).a ^ 3 * 0))) = 0 := by simp
  dsimp only; rw [hzero, add_zero, hdt, commutator_term_order_one_two σ₁ σ₂ β δμ s]
  have h4 : (4 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by norm_num
  have h6 : (6 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (3 : ℂ)⁻¹ := by norm_num
  have h8 : (8 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by norm_num
  have h12 : (12 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (3 : ℂ)⁻¹ := by norm_num
  have h24 : (24 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (3 : ℂ)⁻¹ := by norm_num
  have h8b : (8 * β)⁻¹ = β⁻¹ * (8 : ℂ)⁻¹ := by rw [mul_inv, mul_comm]
  simp only [Algebra.smul_def, div_eq_mul_inv, h8b, h4, h6, h8, h12, h24, map_mul, map_one]; ring

private lemma iterate_derivative_zero (n : ℕ) :
    Polynomial.derivative^[n] (0 : Polynomial ℂ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]

private lemma eqPressureJet_vanish_of_five_le {d : ℕ} (n₀ χ₀ χ₁ χ₂ : ℂ) (δμ : FormalField d)
    {k : ℕ} (hk : 5 ≤ k) : eqPressureJet n₀ χ₀ χ₁ χ₂ δμ k = 0 := by
  have hk' : k = (k - 5) + 2 + 3 := by omega
  rw [eqPressureJet_apply, hk', Function.iterate_add_apply, Function.iterate_add_apply,
    deriv_eqPressurePoly_3, Function.iterate_succ_apply', Function.iterate_one]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, zero_add, mul_one, iterate_derivative_zero, map_zero]

private lemma eqSigmaJet_vanish_of_three_le {d : ℕ} (σ₀ σ₁ σ₂ : ℂ) (δμ : FormalField d)
    {k : ℕ} (hk : 3 ≤ k) : eqSigmaJet σ₀ σ₁ σ₂ δμ k = 0 := by
  have hk' : k = (k - 3) + 1 + 2 := by omega
  rw [eqSigmaJet_apply, hk', Function.iterate_add_apply, Function.iterate_add_apply,
    deriv_eqSigmaPoly_2, Function.iterate_one, Polynomial.derivative_C,
    iterate_derivative_zero, map_zero]

/-- Exact all-orders equality between `quantumLagrangian` and
`lagrangianS2 + lagrangianS3 + lagrangianL4` for the quartic equilibrium pressure jet
`eqPressureJet` and quadratic equilibrium conductivity jet `eqSigmaJet`. -/
theorem quantumLagrangian_eq_S2_S3_L4 {d : ℕ}
    (n₀ χ₀ χ₁ χ₂ σ₀ σ₁ σ₂ β : ℂ) (hβ : β ≠ 0) (δμ : FormalField d) (s : FormalSKFields d) :
    quantumLagrangian β (eqPressureJet n₀ χ₀ χ₁ χ₂ δμ) (eqSigmaJet σ₀ σ₁ σ₂ δμ) s =
      lagrangianS2 n₀ χ₀ σ₀ β δμ s + lagrangianS3 χ₁ σ₁ β δμ s +
        lagrangianL4 χ₂ σ₂ β δμ s := by
  rw [quantumLagrangian_eq_expand4 hβ
      (fun _ hk ↦ eqPressureJet_vanish_of_five_le n₀ χ₀ χ₁ χ₂ δμ hk)
      (fun _ hk ↦ eqSigmaJet_vanish_of_three_le σ₀ σ₁ σ₂ δμ hk) s,
    quantumLagrangianExpand4_eq_S2_add_S3_add_L4]

/-- Exact $\hbar^n$ coefficient match for all $n \in \mathbb{N}$ between `quantumLagrangian` and
`lagrangianS2 + lagrangianS3 + lagrangianL4`. -/
theorem coeff_quantumLagrangian_eq_S2_S3_L4 {d : ℕ}
    (n₀ χ₀ χ₁ χ₂ σ₀ σ₁ σ₂ β : ℂ) (hβ : β ≠ 0) (δμ : FormalField d) (s : FormalSKFields d)
    (n : ℕ) : PowerSeries.coeff n
      (quantumLagrangian β (eqPressureJet n₀ χ₀ χ₁ χ₂ δμ) (eqSigmaJet σ₀ σ₁ σ₂ δμ) s) =
    PowerSeries.coeff n
      (lagrangianS2 n₀ χ₀ σ₀ β δμ s + lagrangianS3 χ₁ σ₁ β δμ s + lagrangianL4 χ₂ σ₂ β δμ s) := by
  rw [quantumLagrangian_eq_S2_S3_L4 n₀ χ₀ χ₁ χ₂ σ₀ σ₁ σ₂ β hβ δμ s]

end

end Papers.arxiv_2601_22140
