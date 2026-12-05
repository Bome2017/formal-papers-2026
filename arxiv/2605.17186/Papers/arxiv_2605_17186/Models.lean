module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Papers.arxiv_2605_17186.Defs

/-!
# Concrete Models, Multi-Type Hierarchies, and Telegraph Generators

Concrete model specializations and matrix/multivariate structures from Joshua C. Chang, *"Solving
linear-rate ODE hierarchies (like master equations) using closures and operator splitting"*
(`arXiv:2605.17186`): binary birth-death Riccati closure and Parker–Sochacki Taylor recursion,
multi-type linear-rate hierarchies and cyclic cross-production BDI, matrix-valued telegraph and G/R
elongation models, M/M/∞ queues, Schlögl, coagulation-branching, pairwise annihilation, and cyclic
predator-prey reaction networks (`ODE.MassActionNetwork`).

## Main declarations

- **Binary birth-death & Parker–Sochacki Taylor coefficients**:
  `Papers.arxiv_2605_17186.bdPolyA`, `Papers.arxiv_2605_17186.bdRiccatiField`,
  `Papers.arxiv_2605_17186.bdTaylorCoeff`.
- **Multi-type linear-rate hierarchies**:
  `Papers.arxiv_2605_17186.MultitypeLinearRate`,
  `Papers.arxiv_2605_17186.multitypeLinearRateOp`,
  `Papers.arxiv_2605_17186.multitypePredBox`,
  `Papers.arxiv_2605_17186.multitypeLinearRateAction`,
  `Papers.arxiv_2605_17186.cyclicBDIMultitype`.
- **Matrix-valued telegraph & G/R elongation models**:
  `Papers.arxiv_2605_17186.TelegraphMatrices`,
  `Papers.arxiv_2605_17186.IsConservativeTelegraph`,
  `Papers.arxiv_2605_17186.telegraphSubDiag`, `Papers.arxiv_2605_17186.telegraphDiag`,
  `Papers.arxiv_2605_17186.telegraphSupDiag`,
  `Papers.arxiv_2605_17186.peccoudYcartTelegraph`,
  `Papers.arxiv_2605_17186.grElongationTelegraph`.
- **Concrete master-equation & CRNT network instantiations**:
  `Papers.arxiv_2605_17186.mmInfPolyA`, `Papers.arxiv_2605_17186.mmInfPolyB`,
  `Papers.arxiv_2605_17186.schloglNetwork`,
  `Papers.arxiv_2605_17186.coagulationBranchingNetwork`,
  `Papers.arxiv_2605_17186.pairwiseAnnihilationNetwork`,
  `Papers.arxiv_2605_17186.cyclicPredatorPreyNetwork`,
  `Papers.arxiv_2605_17186.schloglNonAffineOp`,
  `Papers.arxiv_2605_17186.annihilationOp`,
  `Papers.arxiv_2605_17186.cyclicPredationOp`.

## Source correspondence

Corresponds to `paper2_merged.tex`:
- `\label{eq:bd_riccati}`, `\label{app:taylor}`:
  `bdPolyA`, `bdRiccatiField`, `bdTaylorCoeff`.
- `\label{sec:scalar_multitype}`: `MultitypeLinearRate`, `multitypeLinearRateOp`,
  `multitypeLinearRateAction`, `cyclicBDIMultitype`.
- `\label{sec:matrix}`, `\label{app:steady_recurrence}`: `TelegraphMatrices`,
  `IsConservativeTelegraph`, `telegraphSubDiag`, `telegraphDiag`, `telegraphSupDiag`,
  `peccoudYcartTelegraph`, `grElongationTelegraph`.
- `\label{sec:splitting_scope}`, `\label{sec:extensions}`: `mmInfPolyA`, `mmInfPolyB`,
  `schloglNetwork`, `coagulationBranchingNetwork`, `pairwiseAnnihilationNetwork`,
  `cyclicPredatorPreyNetwork`, `schloglNonAffineOp`, `annihilationOp`, `cyclicPredationOp`.

## Formalization Notes

None in model definitions.
-/

public section

namespace Papers.arxiv_2605_17186

open Finset

/-! ### 1. Binary Birth–Death Specialization and Taylor Recursion -/

section BinaryBirthDeath

/-- Binary birth-death characteristic polynomial `A(z) = λ z^2 - (λ + μ) z + μ`. -/
noncomputable def bdPolyA (lam mu : ℝ) : Polynomial ℝ :=
  Polynomial.C mu - Polynomial.C (lam + mu) * Polynomial.X + Polynomial.C lam * Polynomial.X ^ 2

/-- Definitional expansion of `bdPolyA`. -/
theorem bdPolyA_def (lam mu : ℝ) :
    bdPolyA lam mu =
      Polynomial.C mu - Polynomial.C (lam + mu) * Polynomial.X +
        Polynomial.C lam * Polynomial.X ^ 2 := (rfl)

/-- Pointwise evaluation of `bdPolyA lam mu`. -/
@[simp, grind =]
theorem bdPolyA_eval (lam mu z : ℝ) :
    (bdPolyA lam mu).eval z = lam * z ^ 2 - (lam + mu) * z + mu := by
  rw [bdPolyA_def]
  simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
  ring

/-- Coefficients of `bdPolyA lam mu`: `α_{-1} = μ`, `α_0 = -(λ + μ)`, `α_1 = λ`, and `0` above. -/
@[simp, grind =]
theorem bdPolyA_coeff (lam mu : ℝ) (k : ℕ) :
    (bdPolyA lam mu).coeff k =
      if k = 0 then mu else if k = 1 then -(lam + mu) else if k = 2 then lam else 0 := by
  rw [bdPolyA_def]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rcases k with _ | _ | _ | k <;> simp

/-- Finite-window Riccati closure vector field for binary birth-death on `Fin (N + 1) → ℝ`:
`(F(p))_n = -(λ + μ) p_n + μ δ_{n,0} + λ ∑_{k=0}^n p_k p_{n-k}`. -/
def bdRiccatiField (lam mu : ℝ) (N : ℕ) (p : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦ -(lam + mu) * p n + (if (n : ℕ) = 0 then mu else 0) +
    lam * ∑ k ∈ Finset.range ((n : ℕ) + 1),
      extendFin N p k * extendFin N p ((n : ℕ) - k)

/-- Definitional expansion of `bdRiccatiField`. -/
theorem bdRiccatiField_def (lam mu : ℝ) (N : ℕ) (p : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    bdRiccatiField lam mu N p n =
      -(lam + mu) * p n + (if (n : ℕ) = 0 then mu else 0) +
        lam * ∑ k ∈ Finset.range ((n : ℕ) + 1),
          extendFin N p k * extendFin N p ((n : ℕ) - k) := (rfl)

/-- Recursive Parker–Sochacki / Leibniz Taylor derivatives `p^{(k)}` of the binary birth-death
closure: `p^{(0)} = p₀`, `p^{(1)} = bdRiccatiField lam mu N p₀`, and for `k ≥ 1`,
`p^{(k+1)}_n = -(λ+μ) p^{(k)}_n + λ ∑_{j=0}^k \binom{k}{j} (p^{(j)} ⋆ p^{(k-j)})_n`. -/
noncomputable def bdTaylorCoeff (lam mu : ℝ) (N : ℕ) (p₀ : Fin (N + 1) → ℝ) :
    ℕ → (Fin (N + 1) → ℝ)
  | 0 => p₀
  | 1 => bdRiccatiField lam mu N p₀
  | k + 2 =>
    fun n ↦ -(lam + mu) * bdTaylorCoeff lam mu N p₀ (k + 1) n +
      lam * ∑ j ∈ (Finset.range (k + 2)).attach,
        (Nat.choose (k + 1) j.1 : ℝ) *
          ∑ i ∈ Finset.range ((n : ℕ) + 1),
            extendFin N (bdTaylorCoeff lam mu N p₀ j.1) i *
              extendFin N (bdTaylorCoeff lam mu N p₀ (k + 1 - j.1)) ((n : ℕ) - i)
termination_by k => k
decreasing_by
  · omega
  · have hj := Finset.mem_range.mp j.2
    omega
  · omega

/-- Base case `k = 0` of `bdTaylorCoeff`. -/
@[simp, grind =]
theorem bdTaylorCoeff_zero (lam mu : ℝ) (N : ℕ) (p₀ : Fin (N + 1) → ℝ) :
    bdTaylorCoeff lam mu N p₀ 0 = p₀ := by
  rw [bdTaylorCoeff]

/-- First derivative case `k = 1` of `bdTaylorCoeff`. -/
@[simp, grind =]
theorem bdTaylorCoeff_one (lam mu : ℝ) (N : ℕ) (p₀ : Fin (N + 1) → ℝ) :
    bdTaylorCoeff lam mu N p₀ 1 = bdRiccatiField lam mu N p₀ := by
  rw [bdTaylorCoeff]

/-- Higher derivative Leibniz recurrence `k + 2` (`k ≥ 0`) of `bdTaylorCoeff`. -/
theorem bdTaylorCoeff_add_two (lam mu : ℝ) (N : ℕ) (p₀ : Fin (N + 1) → ℝ) (k : ℕ)
    (n : Fin (N + 1)) :
    bdTaylorCoeff lam mu N p₀ (k + 2) n =
      -(lam + mu) * bdTaylorCoeff lam mu N p₀ (k + 1) n +
        lam * ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) *
            ∑ i ∈ Finset.range ((n : ℕ) + 1),
              extendFin N (bdTaylorCoeff lam mu N p₀ j) i *
                extendFin N (bdTaylorCoeff lam mu N p₀ (k + 1 - j)) ((n : ℕ) - i) := by
  rw [bdTaylorCoeff]
  have hsum :
      (∑ j ∈ (Finset.range (k + 2)).attach,
        (Nat.choose (k + 1) j.1 : ℝ) *
          ∑ i ∈ Finset.range ((n : ℕ) + 1),
            extendFin N (bdTaylorCoeff lam mu N p₀ j.1) i *
              extendFin N (bdTaylorCoeff lam mu N p₀ (k + 1 - j.1)) ((n : ℕ) - i)) =
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) *
            ∑ i ∈ Finset.range ((n : ℕ) + 1),
              extendFin N (bdTaylorCoeff lam mu N p₀ j) i *
                extendFin N (bdTaylorCoeff lam mu N p₀ (k + 1 - j)) ((n : ℕ) - i) :=
    Finset.sum_attach (Finset.range (k + 2)) fun j ↦
      (Nat.choose (k + 1) j : ℝ) *
        ∑ i ∈ Finset.range ((n : ℕ) + 1),
          extendFin N (bdTaylorCoeff lam mu N p₀ j) i *
            extendFin N (bdTaylorCoeff lam mu N p₀ (k + 1 - j)) ((n : ℕ) - i)
  dsimp only
  rw [hsum]

end BinaryBirthDeath

/-! ### 2. Multi-Type Linear-Rate Hierarchies -/

section MultitypeLinearRateSection

/-- Polynomial data `({A_i}_{i < K}, B)` of a `K`-type linear-rate hierarchy, giving the
multivariate PDE `∂_t F = ∑_i A_i(z) ∂_{z_i} F + B(z) F`. -/
@[ext]
structure MultitypeLinearRate (K : ℕ) where
  /-- Per-type branching polynomial `A_i(z) = ∑_r α^{(i)}_r z_i z^r`. -/
  polyA : Fin K → MvPolynomial (Fin K) ℝ
  /-- Type-blind immigration polynomial `B(z) = ∑_r β_r z^r`. -/
  polyB : MvPolynomial (Fin K) ℝ

/-- Matrix entry `L_{m, n}` of the `K`-type linear-rate hierarchy at multi-indices
`m, n : Fin K →₀ ℕ`, satisfying `L_{n+r, n} = ∑_i α^{(i)}_r n_i + β_r`. -/
noncomputable def multitypeLinearRateOp {K : ℕ} (G : MultitypeLinearRate K)
    (m n : Fin K →₀ ℕ) : ℝ :=
  (∑ i : Fin K,
    if 1 ≤ n i ∧ n ≤ m + Finsupp.single i 1 then
      (n i : ℝ) * (G.polyA i).coeff (m + Finsupp.single i 1 - n)
    else 0) +
  (if n ≤ m then G.polyB.coeff (m - n) else 0)

/-- Definitional expansion of `multitypeLinearRateOp`. -/
theorem multitypeLinearRateOp_def {K : ℕ} (G : MultitypeLinearRate K) (m n : Fin K →₀ ℕ) :
    multitypeLinearRateOp G m n =
      (∑ i : Fin K,
        if 1 ≤ n i ∧ n ≤ m + Finsupp.single i 1 then
          (n i : ℝ) * (G.polyA i).coeff (m + Finsupp.single i 1 - n)
        else 0) +
      (if n ≤ m then G.polyB.coeff (m - n) else 0) := (rfl)

/-- Finite support box `[0, m + 1]^K` as a `Finset (Fin K →₀ ℕ)` containing all column indices `n`
coupled into row `m`. -/
noncomputable def multitypePredBox {K : ℕ} (m : Fin K →₀ ℕ) : Finset (Fin K →₀ ℕ) :=
  ((Finset.univ : Finset (Fin K)).pi fun i ↦ Finset.range (m i + 2)).image
    fun f ↦ Finsupp.equivFunOnFinite.symm fun i ↦ f i (Finset.mem_univ i)

/-- Membership criterion for `multitypePredBox`. -/
theorem mem_multitypePredBox_iff {K : ℕ} {m n : Fin K →₀ ℕ} :
    n ∈ multitypePredBox m ↔ ∀ i : Fin K, n i ≤ m i + 1 := by
  classical
  simp only [multitypePredBox, Finset.mem_image, Finset.mem_pi, Finset.mem_univ,
    Finset.mem_range, forall_true_left]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    simpa [Nat.lt_succ_iff] using hf i
  · intro hn
    refine ⟨fun i _ ↦ n i, fun i ↦ Nat.lt_succ_of_le (hn i), ?_⟩
    ext i
    simp

/-- `multitypeLinearRateOp G m n = 0` outside `multitypePredBox m`. -/
theorem multitypeLinearRateOp_eq_zero_of_notMem {K : ℕ} (G : MultitypeLinearRate K)
    {m n : Fin K →₀ ℕ} (hn : n ∉ multitypePredBox m) :
    multitypeLinearRateOp G m n = 0 := by
  rw [mem_multitypePredBox_iff] at hn
  push Not at hn
  rcases hn with ⟨i₀, hi₀⟩
  rw [multitypeLinearRateOp_def]
  have hB : ¬ n ≤ m := fun h ↦ by have := h i₀; omega
  have hA : ∀ i : Fin K, ¬ (1 ≤ n i ∧ n ≤ m + Finsupp.single i 1) := by
    intro i ⟨_, hle⟩
    have h1 := hle i₀
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    split_ifs at h1 <;> omega
  simp [hB, hA]

/-- Forward action `(L x)_m = ∑_{n ∈ multitypePredBox m} L_{m, n} x_n` of a `K`-type
linear-rate generator. -/
noncomputable def multitypeLinearRateAction {K : ℕ} (G : MultitypeLinearRate K)
    (x : (Fin K →₀ ℕ) → ℝ) (m : Fin K →₀ ℕ) : ℝ :=
  ∑ n ∈ multitypePredBox m, multitypeLinearRateOp G m n * x n

/-- Definitional expansion of `multitypeLinearRateAction`. -/
theorem multitypeLinearRateAction_def {K : ℕ} (G : MultitypeLinearRate K)
    (x : (Fin K →₀ ℕ) → ℝ) (m : Fin K →₀ ℕ) :
    multitypeLinearRateAction G x m =
      ∑ n ∈ multitypePredBox m, multitypeLinearRateOp G m n * x n := (rfl)

/-- `K`-type cyclic cross-production BDI model from `sec:exp_affine` and `app:bdi_multitype`
(`K ≥ 1`): per-type birth `X_i → 2 X_i` (`λ_i`), death `X_i → ∅` (`μ_i`), immigration
`∅ → X_i` (`ν_i`), and cyclic cross-fission `X_i → X_i + X_{(i+1) mod K}` (`α_i`). -/
noncomputable def cyclicBDIMultitype {K : ℕ} (hK : 0 < K) (lam mu alpha nu : Fin K → ℝ) :
    MultitypeLinearRate K where
  polyA i :=
    let j : Fin K := ⟨((i : ℕ) + 1) % K, Nat.mod_lt _ hK⟩
    MvPolynomial.C (mu i) - MvPolynomial.C (lam i + mu i + alpha i) * MvPolynomial.X i +
      MvPolynomial.C (lam i) * MvPolynomial.X i ^ 2 +
      MvPolynomial.C (alpha i) * MvPolynomial.X i * MvPolynomial.X j
  polyB := ∑ i : Fin K, MvPolynomial.C (nu i) * (MvPolynomial.X i - 1)

/-- Definitional evaluation of `cyclicBDIMultitype` component `polyA`. -/
@[simp, grind =]
theorem cyclicBDIMultitype_polyA {K : ℕ} (hK : 0 < K) (lam mu alpha nu : Fin K → ℝ) (i : Fin K) :
    (cyclicBDIMultitype hK lam mu alpha nu).polyA i =
      MvPolynomial.C (mu i) - MvPolynomial.C (lam i + mu i + alpha i) * MvPolynomial.X i +
        MvPolynomial.C (lam i) * MvPolynomial.X i ^ 2 +
        MvPolynomial.C (alpha i) * MvPolynomial.X i *
          MvPolynomial.X ⟨((i : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ := (rfl)

/-- Definitional evaluation of `cyclicBDIMultitype` component `polyB`. -/
@[simp, grind =]
theorem cyclicBDIMultitype_polyB {K : ℕ} (hK : 0 < K) (lam mu alpha nu : Fin K → ℝ) :
    (cyclicBDIMultitype hK lam mu alpha nu).polyB =
      ∑ i : Fin K, MvPolynomial.C (nu i) * (MvPolynomial.X i - 1) := (rfl)

end MultitypeLinearRateSection

/-! ### 3. Matrix-Valued Telegraph and G/R Elongation Models -/

section TelegraphSection

/-- Matrix-valued telegraph / elongation-chain hidden-state generator `(A, B, μ)` on hidden states
`ι`, with transcript-free transitions `A`, transcript-producing transitions `B`, and scalar mRNA
degradation rate `μ`. -/
@[ext]
structure TelegraphMatrices (ι : Type*) where
  /-- Transcript-free hidden-state transition matrix `A`. -/
  matA : Matrix ι ι ℝ
  /-- Transcript-producing hidden-state transition matrix `B`. -/
  matB : Matrix ι ι ℝ
  /-- Shared per-mRNA degradation rate `μ`. -/
  mu : ℝ

/-- Conservative Markov condition on `TelegraphMatrices ι`: `0 < μ`, off-diagonals of `A` and all
entries of `B` are nonnegative, and `A + B` has zero column sums. -/
def IsConservativeTelegraph {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι) : Prop :=
  0 < G.mu ∧ (∀ i j, i ≠ j → 0 ≤ G.matA i j) ∧ (∀ i j, 0 ≤ G.matB i j) ∧
    (∀ j, ∑ i, (G.matA i j + G.matB i j) = 0)

/-- Definitional expansion of `IsConservativeTelegraph`. -/
theorem isConservativeTelegraph_def {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι) :
    IsConservativeTelegraph G =
      (0 < G.mu ∧ (∀ i j, i ≠ j → 0 ≤ G.matA i j) ∧ (∀ i j, 0 ≤ G.matB i j) ∧
        (∀ j, ∑ i, (G.matA i j + G.matB i j) = 0)) := (rfl)

/-- Characterization of `IsConservativeTelegraph`. -/
@[simp, grind =]
theorem isConservativeTelegraph_iff {ι : Type*} [Fintype ι] (G : TelegraphMatrices ι) :
    IsConservativeTelegraph G ↔
      0 < G.mu ∧ (∀ i j, i ≠ j → 0 ≤ G.matA i j) ∧ (∀ i j, 0 ≤ G.matB i j) ∧
        (∀ j, ∑ i, (G.matA i j + G.matB i j) = 0) := (Iff.rfl)

/-- Subdiagonal block sequence `B_m = B` for the stationary telegraph block-tridiagonal system. -/
def telegraphSubDiag {ι : Type*} (G : TelegraphMatrices ι) (_ : ℕ) : Matrix ι ι ℝ := G.matB

/-- Diagonal block sequence `A_m = A - m μ I` for the stationary telegraph system. -/
def telegraphDiag {ι : Type*} [DecidableEq ι] (G : TelegraphMatrices ι) (m : ℕ) :
    Matrix ι ι ℝ :=
  G.matA - ((m : ℝ) * G.mu) • (1 : Matrix ι ι ℝ)

/-- Superdiagonal block sequence `C_m = (m + 1) μ I` for the stationary telegraph system. -/
def telegraphSupDiag {ι : Type*} [DecidableEq ι] (G : TelegraphMatrices ι) (m : ℕ) :
    Matrix ι ι ℝ :=
  (((m + 1 : ℕ) : ℝ) * G.mu) • (1 : Matrix ι ι ℝ)

@[simp, grind =]
theorem telegraphSubDiag_apply {ι : Type*} (G : TelegraphMatrices ι) (m : ℕ) :
    telegraphSubDiag G m = G.matB := (rfl)

@[simp, grind =]
theorem telegraphDiag_apply {ι : Type*} [DecidableEq ι] (G : TelegraphMatrices ι) (m : ℕ) :
    telegraphDiag G m = G.matA - ((m : ℝ) * G.mu) • (1 : Matrix ι ι ℝ) := (rfl)

@[simp, grind =]
theorem telegraphSupDiag_apply {ι : Type*} [DecidableEq ι] (G : TelegraphMatrices ι) (m : ℕ) :
    telegraphSupDiag G m = (((m + 1 : ℕ) : ℝ) * G.mu) • (1 : Matrix ι ι ℝ) := (rfl)

/-- Two-state Peccoud–Ycart promoter telegraph model (`0 = off`, `1 = on`) with switching rates
`k_on`, `k_off`, transcription rate `ν` in state `1`, and degradation rate `μ`. -/
def peccoudYcartTelegraph (kon koff nu mu : ℝ) : TelegraphMatrices (Fin 2) where
  matA := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -kon else koff)
    else (if j = 0 then kon else -koff - nu)
  matB := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then nu else 0
  mu := mu

/-- Entrywise evaluation of `peccoudYcartTelegraph` matrix `A`. -/
@[simp, grind =]
theorem peccoudYcartTelegraph_matA_apply (kon koff nu mu : ℝ) (i j : Fin 2) :
    (peccoudYcartTelegraph kon koff nu mu).matA i j =
      if i = 0 then (if j = 0 then -kon else koff)
      else (if j = 0 then kon else -koff - nu) := (rfl)

/-- Entrywise evaluation of `peccoudYcartTelegraph` matrix `B`. -/
@[simp, grind =]
theorem peccoudYcartTelegraph_matB_apply (kon koff nu mu : ℝ) (i j : Fin 2) :
    (peccoudYcartTelegraph kon koff nu mu).matB i j = if i = 1 ∧ j = 1 then nu else 0 := (rfl)

/-- Degradation rate evaluation for `peccoudYcartTelegraph`. -/
@[simp, grind =]
theorem peccoudYcartTelegraph_mu (kon koff nu mu : ℝ) :
    (peccoudYcartTelegraph kon koff nu mu).mu = mu := (rfl)

/-- `peccoudYcartTelegraph` is conservative whenever `0 < μ` and `0 ≤ k_on, k_off, ν`. -/
theorem isConservativeTelegraph_peccoudYcart {kon koff nu mu : ℝ} (hmu : 0 < mu)
    (hkon : 0 ≤ kon) (hkoff : 0 ≤ koff) (hnu : 0 ≤ nu) :
    IsConservativeTelegraph (peccoudYcartTelegraph kon koff nu mu) := by
  refine ⟨hmu, ?_, ?_, ?_⟩
  · intro i j hne; fin_cases i <;> fin_cases j <;> simp_all
  · intro i j; fin_cases i <;> fin_cases j <;> simp_all
  · intro j; fin_cases j <;> simp [Fin.sum_univ_two]

/-- Multi-state telegraph G/R elongation chain with `nR + 2` hidden states (`0 = G_off`, `1 = G_on`,
and `2..nR+1 = R_1..R_{nR}` for `nR ≥ 1`): off-diagonal transcript-producing chain transitions
`1 → 2 → ⋯ → nR + 1 → 1` at rate `kchain`, gating `0 ↔ 1`, and mRNA degradation `μ`. -/
def grElongationTelegraph (nR : ℕ) (kon koff kchain mu : ℝ) :
    TelegraphMatrices (Fin (nR + 2)) where
  matA := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then -kon else if i = 1 then kon else 0)
    else if j = 1 then (if i = 0 then koff else if i = 1 then -koff - kchain else 0)
    else if i = j then -kchain else 0
  matB := Matrix.of fun i j ↦
    if (j : ℕ) = 0 then 0
    else if (j : ℕ) < nR + 1 then (if (i : ℕ) = (j : ℕ) + 1 then kchain else 0)
    else (if (i : ℕ) = 1 then kchain else 0)
  mu := mu

/-- Entrywise evaluation of `grElongationTelegraph` matrix `A`. -/
@[simp, grind =]
theorem grElongationTelegraph_matA_apply (nR : ℕ) (kon koff kchain mu : ℝ)
    (i j : Fin (nR + 2)) :
    (grElongationTelegraph nR kon koff kchain mu).matA i j =
      if j = 0 then (if i = 0 then -kon else if i = 1 then kon else 0)
      else if j = 1 then (if i = 0 then koff else if i = 1 then -koff - kchain else 0)
      else if i = j then -kchain else 0 := (rfl)

/-- Entrywise evaluation of `grElongationTelegraph` matrix `B`. -/
@[simp, grind =]
theorem grElongationTelegraph_matB_apply (nR : ℕ) (kon koff kchain mu : ℝ)
    (i j : Fin (nR + 2)) :
    (grElongationTelegraph nR kon koff kchain mu).matB i j =
      if (j : ℕ) = 0 then 0
      else if (j : ℕ) < nR + 1 then (if (i : ℕ) = (j : ℕ) + 1 then kchain else 0)
      else (if (i : ℕ) = 1 then kchain else 0) := (rfl)

/-- Degradation rate evaluation for `grElongationTelegraph`. -/
@[simp, grind =]
theorem grElongationTelegraph_mu (nR : ℕ) (kon koff kchain mu : ℝ) :
    (grElongationTelegraph nR kon koff kchain mu).mu = mu := (rfl)

/-- When `1 ≤ nR`, `grElongationTelegraph` has strictly off-diagonal production `B`. -/
theorem grElongationTelegraph_matB_diag_eq_zero {nR : ℕ} (hnR : 1 ≤ nR)
    (kon koff kchain mu : ℝ) (i : Fin (nR + 2)) :
    (grElongationTelegraph nR kon koff kchain mu).matB i i = 0 := by
  rw [grElongationTelegraph_matB_apply]
  have hi : (i : ℕ) < nR + 2 := i.isLt
  split_ifs with h0 h1 h2 h3
  · rfl
  · omega
  · rfl
  · omega
  · rfl

/-- When `1 ≤ nR`, `0 < μ`, and `0 ≤ k_on, k_off, k_chain`, `grElongationTelegraph` is conservative.
-/
theorem isConservativeTelegraph_grElongation {nR : ℕ} (hnR : 1 ≤ nR) {kon koff kchain mu : ℝ}
    (hmu : 0 < mu) (hkon : 0 ≤ kon) (hkoff : 0 ≤ koff) (hkc : 0 ≤ kchain) :
    IsConservativeTelegraph (grElongationTelegraph nR kon koff kchain mu) := by
  refine ⟨hmu, ?_, ?_, ?_⟩
  · intro i j hne
    rw [grElongationTelegraph_matA_apply]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hi0 : i = 0
      · exact absurd hi0 hne
      · by_cases hi1 : i = 1 <;> simp [hi0, hi1, hkon]
    · by_cases hj1 : j = 1
      · subst hj1
        by_cases hi0 : i = 0
        · simp [hj0, hi0, hkoff]
        · by_cases hi1 : i = 1
          · exact absurd hi1 hne
          · simp [hj0, hi0, hi1]
      · simp [hj0, hj1, hne]
  · intro i j
    rw [grElongationTelegraph_matB_apply]
    split_ifs <;> linarith
  · intro j
    have hj01 : (0 : Fin (nR + 2)) ≠ 1 := by simp
    have hsumA :
        (∑ i : Fin (nR + 2), (grElongationTelegraph nR kon koff kchain mu).matA i j) =
          if (j : ℕ) = 0 then 0 else -kchain := by
      have h0c : (Finset.univ.filter fun x : Fin (nR + 2) ↦ x = 0).card = 1 := by
        rw [Finset.filter_eq']; simp
      have h1c :
          ((Finset.univ.filter fun x : Fin (nR + 2) ↦ ¬x = 0).filter
            fun x : Fin (nR + 2) ↦ x = 1).card = 1 := by
        have hs : (Finset.univ.filter fun x : Fin (nR + 2) ↦ ¬x = 0).filter
            (fun x : Fin (nR + 2) ↦ x = 1) = {1} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj01.symm, h⟩⟩
        rw [hs, Finset.card_singleton]
      by_cases hjz : j = 0
      · subst hjz
        have heq : ∀ i : Fin (nR + 2),
            (grElongationTelegraph nR kon koff kchain mu).matA i 0 =
              (if i = 0 then -kon else if i = 1 then kon else 0) :=
          fun i ↦ by rw [grElongationTelegraph_matA_apply]; simp
        simp only [heq, Fin.val_zero, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_ite]
        simp only [Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul]
        rw [h0c, h1c]
        ring
      · by_cases hjo : j = 1
        · subst hjo
          have heq : ∀ i : Fin (nR + 2),
              (grElongationTelegraph nR kon koff kchain mu).matA i 1 =
                (if i = 0 then koff else if i = 1 then -koff - kchain else 0) :=
            fun i ↦ by rw [grElongationTelegraph_matA_apply]; simp [hj01.symm]
          simp only [heq, Fin.val_one, one_ne_zero, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_ite]
          simp only [Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul]
          rw [h0c, h1c]
          ring
        · have hjval : (j : ℕ) ≠ 0 := fun h ↦ hjz (Fin.ext h)
          have heq : ∀ i : Fin (nR + 2),
              (grElongationTelegraph nR kon koff kchain mu).matA i j =
                if i = j then -kchain else 0 :=
            fun i ↦ by rw [grElongationTelegraph_matA_apply]; simp [hjz, hjo]
          simp only [heq, hjval, ↓reduceIte]
          simp
    have hsumB :
        (∑ i : Fin (nR + 2), (grElongationTelegraph nR kon koff kchain mu).matB i j) =
          if (j : ℕ) = 0 then 0 else kchain := by
      simp_rw [grElongationTelegraph_matB_apply]
      by_cases hjz : (j : ℕ) = 0
      · simp [hjz]
      · by_cases hjt : (j : ℕ) < nR + 1
        · simp only [hjz, ↓reduceIte, hjt]
          let target : Fin (nR + 2) := ⟨(j : ℕ) + 1, by omega⟩
          rw [Finset.sum_eq_single target]
          · simp [target]
          · intro i _ hi
            have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hi (Fin.ext h)
            simp [hne]
          · simp
        · simp only [hjz, ↓reduceIte, hjt]
          let target : Fin (nR + 2) := ⟨1, by omega⟩
          rw [Finset.sum_eq_single target]
          · simp [target]
          · intro i _ hi
            have hne : (i : ℕ) ≠ 1 := fun h ↦ hi (Fin.ext h)
            simp [hne]
          · simp
    rw [Finset.sum_add_distrib, hsumA, hsumB]
    split_ifs <;> ring

end TelegraphSection

/-! ### 4. Concrete Scalar, Master-Equation, and CRNT Network Instantiations -/

section ConcreteModels

/-- `M/M/∞` drift polynomial `A(z) = μ (1 - z)`. -/
noncomputable def mmInfPolyA (mu : ℝ) : Polynomial ℝ := Polynomial.C mu * (1 - Polynomial.X)

/-- `M/M/∞` immigration polynomial `B(z) = ν (z - 1)`. -/
noncomputable def mmInfPolyB (nu : ℝ) : Polynomial ℝ := Polynomial.C nu * (Polynomial.X - 1)

/-- Definitional expansion of `mmInfPolyA`. -/
theorem mmInfPolyA_def (mu : ℝ) : mmInfPolyA mu = Polynomial.C mu * (1 - Polynomial.X) := (rfl)

/-- Definitional expansion of `mmInfPolyB`. -/
theorem mmInfPolyB_def (nu : ℝ) : mmInfPolyB nu = Polynomial.C nu * (Polynomial.X - 1) := (rfl)

@[simp, grind =]
theorem mmInfPolyA_eval (mu z : ℝ) : (mmInfPolyA mu).eval z = mu * (1 - z) := by
  simp [mmInfPolyA]

@[simp, grind =]
theorem mmInfPolyB_eval (nu z : ℝ) : (mmInfPolyB nu).eval z = nu * (z - 1) := by
  simp [mmInfPolyB]

@[simp, grind =]
theorem mmInfPolyA_coeff (mu : ℝ) (k : ℕ) :
    (mmInfPolyA mu).coeff k = if k = 0 then mu else if k = 1 then -mu else 0 := by
  rw [mmInfPolyA, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X]
  rcases k with _ | _ | k <;> simp [sub_eq_add_neg]

@[simp, grind =]
theorem mmInfPolyB_coeff (nu : ℝ) (k : ℕ) :
    (mmInfPolyB nu).coeff k = if k = 0 then -nu else if k = 1 then nu else 0 := by
  rw [mmInfPolyB, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  rcases k with _ | _ | k <;> simp [sub_eq_add_neg]

/-- `M/M/∞` satisfies `IsMarkovLinearRate` whenever `0 ≤ μ` and `0 ≤ ν`. -/
theorem isMarkovLinearRate_mmInf {mu nu : ℝ} (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) :
    IsMarkovLinearRate (mmInfPolyA mu) (mmInfPolyB nu) := by
  rw [isMarkovLinearRate_iff]
  refine ⟨fun k hk ↦ ?_, by simp, fun k hk ↦ ?_, by simp⟩
  · rw [mmInfPolyA_coeff]
    by_cases h0 : k = 0
    · simp [h0, hmu]
    · simp [h0, hk]
  · rw [mmInfPolyB_coeff]
    by_cases h1 : k = 1
    · simp [h1, hnu]
    · simp [h1, hk]

/-- Binary birth-death satisfies `IsMarkovLinearRate` whenever `0 ≤ λ` and `0 ≤ μ`. -/
theorem isMarkovLinearRate_bd {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    IsMarkovLinearRate (bdPolyA lam mu) 0 := by
  rw [isMarkovLinearRate_iff]
  refine ⟨fun k hk ↦ ?_, by simp, fun k _ ↦ by simp, by simp⟩
  rw [bdPolyA_coeff]
  by_cases h0 : k = 0
  · simp [h0, hmu]
  · by_cases h2 : k = 2
    · simp [h2, hlam]
    · simp [h0, hk, h2]

/-- Schlögl bistable chemical reaction network (`B ⇌ X`, `A + 2X ⇌ 3X` with absorbed reservoirs
`A, B`) represented canonically via `ODE.MassActionNetwork`: species `0 = X`, complexes
`0 = ∅`, `1 = X`, `2 = 2X`, `3 = 3X`, reactions `0: 2X → 3X`, `1: 3X → 2X`, `2: ∅ → X`,
`3: X → ∅`. -/
def schloglNetwork (k1 km1 k2 km2 : ℝ) : ODE.MassActionNetwork (Fin 1) (Fin 4) (Fin 4) ℝ where
  complexMatrix := Matrix.of fun _ j ↦ (j : ℕ)
  sourceComplex := ![2, 3, 0, 1]
  targetComplex := ![3, 2, 1, 0]
  rate := ![k1, km1, k2, km2]

theorem schloglNetwork_def (k1 km1 k2 km2 : ℝ) :
    schloglNetwork k1 km1 k2 km2 =
      { complexMatrix := Matrix.of fun _ j ↦ (j : ℕ)
        sourceComplex := ![2, 3, 0, 1]
        targetComplex := ![3, 2, 1, 0]
        rate := ![k1, km1, k2, km2] } := (rfl)

/-- Schlögl network has nonnegative rates when `0 ≤ k1, km1, k2, km2`. -/
theorem hasNonnegRates_schloglNetwork {k1 km1 k2 km2 : ℝ}
    (h1 : 0 ≤ k1) (h2 : 0 ≤ km1) (h3 : 0 ≤ k2) (h4 : 0 ≤ km2) :
    (schloglNetwork k1 km1 k2 km2).HasNonnegRates := by
  intro j; fin_cases j <;> assumption

/-- Coagulation–branching chemical reaction network (`∅ → X`, `X → ∅`, `X → 2X`, `2X → X`)
represented via `ODE.MassActionNetwork`: complexes `0 = ∅`, `1 = X`, `2 = 2X`. -/
def coagulationBranchingNetwork (nu mu lam gamma : ℝ) :
    ODE.MassActionNetwork (Fin 1) (Fin 3) (Fin 4) ℝ where
  complexMatrix := Matrix.of fun _ j ↦ (j : ℕ)
  sourceComplex := ![0, 1, 1, 2]
  targetComplex := ![1, 0, 2, 1]
  rate := ![nu, mu, lam, gamma]

theorem coagulationBranchingNetwork_def (nu mu lam gamma : ℝ) :
    coagulationBranchingNetwork nu mu lam gamma =
      { complexMatrix := Matrix.of fun _ j ↦ (j : ℕ)
        sourceComplex := ![0, 1, 1, 2]
        targetComplex := ![1, 0, 2, 1]
        rate := ![nu, mu, lam, gamma] } := (rfl)

/-- Coagulation–branching network has nonnegative rates when `0 ≤ ν, μ, λ, γ`. -/
theorem hasNonnegRates_coagulationBranchingNetwork {nu mu lam gamma : ℝ}
    (hnu : 0 ≤ nu) (hmu : 0 ≤ mu) (hlam : 0 ≤ lam) (hgam : 0 ≤ gamma) :
    (coagulationBranchingNetwork nu mu lam gamma).HasNonnegRates := by
  intro j; fin_cases j <;> assumption

/-- Pure pairwise annihilation chemical reaction network (`2X → ∅`) via `ODE.MassActionNetwork`. -/
def pairwiseAnnihilationNetwork (gamma : ℝ) :
    ODE.MassActionNetwork (Fin 1) (Fin 2) (Fin 1) ℝ where
  complexMatrix := Matrix.of fun _ j ↦ if j = 0 then 0 else 2
  sourceComplex := ![1]
  targetComplex := ![0]
  rate := ![gamma]

/-- Pairwise annihilation network has nonnegative rates when `0 ≤ γ`. -/
theorem hasNonnegRates_pairwiseAnnihilationNetwork {gamma : ℝ} (hgam : 0 ≤ gamma) :
    (pairwiseAnnihilationNetwork gamma).HasNonnegRates := by
  intro j; fin_cases j; exact hgam

/-- Non-affine quadratic `2X ⇌ 3X` Schlögl remainder forward master-equation operator on `ℕ → ℝ`
at forward rate `c1` (`n(n-1)/2` propensity) and reverse rate `c2` (`n(n-1)(n-2)/6` propensity).
-/
noncomputable def schloglNonAffineOp (c1 c2 : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if 1 ≤ n then c1 * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 2 * p (n - 1) else 0) -
    c1 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 * p n +
    c2 * ((n + 1 : ℕ) : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 6 * p (n + 1) -
    c2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 6 * p n

/-- Pure pairwise annihilation (`2X → ∅` at propensity `γ n (n - 1) / 2`) forward master-equation
operator on `ℕ → ℝ`. -/
noncomputable def annihilationOp (gamma : ℝ) (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  gamma * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * p (n + 2) -
    gamma * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2) * p n

/-- Definitional expansion of `annihilationOp`. -/
theorem annihilationOp_def (gamma : ℝ) (p : ℕ → ℝ) (n : ℕ) :
    annihilationOp gamma p n =
      gamma * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * p (n + 2) -
        gamma * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2) * p n := (rfl)

/-- Cyclic `K`-species predator-prey chemical reaction network (`∅ → X_i`, `X_i → ∅`, and cyclic
predation `X_i + X_{(i+1) mod K} → 2 X_{(i+1) mod K}`) via `ODE.MassActionNetwork` for `0 < K`. -/
def cyclicPredatorPreyNetwork {K : ℕ} (hK : 0 < K) (nu mu : Fin K → ℝ) (gamma : ℝ) :
    ODE.MassActionNetwork (Fin K) (Fin (1 + 3 * K)) (Fin (3 * K)) ℝ where
  complexMatrix := Matrix.of fun s u ↦
    if (u : ℕ) = 0 then 0
    else if (u : ℕ) < 1 + K then
      if (s : ℕ) = (u : ℕ) - 1 then 1 else 0
    else if (u : ℕ) < 1 + 2 * K then
      let i : ℕ := (u : ℕ) - (1 + K)
      let j : ℕ := (i + 1) % K
      (if (s : ℕ) = i then 1 else 0) + (if (s : ℕ) = j then 1 else 0)
    else
      let i : ℕ := (u : ℕ) - (1 + 2 * K)
      let j : ℕ := (i + 1) % K
      if (s : ℕ) = j then 2 else 0
  sourceComplex r :=
    if (r : ℕ) < K then ⟨0, by omega⟩
    else if (r : ℕ) < 2 * K then ⟨1 + ((r : ℕ) - K), by omega⟩
    else ⟨1 + K + ((r : ℕ) - 2 * K), by omega⟩
  targetComplex r :=
    if (r : ℕ) < K then ⟨1 + (r : ℕ), by omega⟩
    else if (r : ℕ) < 2 * K then ⟨0, by omega⟩
    else ⟨1 + 2 * K + ((r : ℕ) - 2 * K), by omega⟩
  rate r :=
    if h1 : (r : ℕ) < K then nu ⟨(r : ℕ), h1⟩
    else if h2 : (r : ℕ) < 2 * K then mu ⟨(r : ℕ) - K, by omega⟩
    else gamma

/-- Complex matrix evaluation of `cyclicPredatorPreyNetwork`. -/
@[simp, grind =]
theorem cyclicPredatorPreyNetwork_complexMatrix {K : ℕ} (hK : 0 < K) (nu mu : Fin K → ℝ)
    (gamma : ℝ) :
    (cyclicPredatorPreyNetwork hK nu mu gamma).complexMatrix =
      Matrix.of fun (s : Fin K) (u : Fin (1 + 3 * K)) ↦
        if (u : ℕ) = 0 then 0
        else if (u : ℕ) < 1 + K then
          if (s : ℕ) = (u : ℕ) - 1 then 1 else 0
        else if (u : ℕ) < 1 + 2 * K then
          let i : ℕ := (u : ℕ) - (1 + K)
          let j : ℕ := (i + 1) % K
          (if (s : ℕ) = i then 1 else 0) + (if (s : ℕ) = j then 1 else 0)
        else
          let i : ℕ := (u : ℕ) - (1 + 2 * K)
          let j : ℕ := (i + 1) % K
          if (s : ℕ) = j then 2 else 0 := (rfl)

/-- Source complex evaluation of `cyclicPredatorPreyNetwork`. -/
@[simp, grind =]
theorem cyclicPredatorPreyNetwork_sourceComplex {K : ℕ} (hK : 0 < K) (nu mu : Fin K → ℝ)
    (gamma : ℝ) (r : Fin (3 * K)) :
    (cyclicPredatorPreyNetwork hK nu mu gamma).sourceComplex r =
      if (r : ℕ) < K then ⟨0, by omega⟩
      else if (r : ℕ) < 2 * K then ⟨1 + ((r : ℕ) - K), by omega⟩
      else ⟨1 + K + ((r : ℕ) - 2 * K), by omega⟩ := (rfl)

/-- Target complex evaluation of `cyclicPredatorPreyNetwork`. -/
@[simp, grind =]
theorem cyclicPredatorPreyNetwork_targetComplex {K : ℕ} (hK : 0 < K) (nu mu : Fin K → ℝ)
    (gamma : ℝ) (r : Fin (3 * K)) :
    (cyclicPredatorPreyNetwork hK nu mu gamma).targetComplex r =
      if (r : ℕ) < K then ⟨1 + (r : ℕ), by omega⟩
      else if (r : ℕ) < 2 * K then ⟨0, by omega⟩
      else ⟨1 + 2 * K + ((r : ℕ) - 2 * K), by omega⟩ := (rfl)

/-- Definitional rate evaluation of `cyclicPredatorPreyNetwork`. -/
@[simp, grind =]
theorem cyclicPredatorPreyNetwork_rate {K : ℕ} (hK : 0 < K) (nu mu : Fin K → ℝ) (gamma : ℝ)
    (r : Fin (3 * K)) :
    (cyclicPredatorPreyNetwork hK nu mu gamma).rate r =
      if h1 : (r : ℕ) < K then nu ⟨(r : ℕ), h1⟩
      else if h2 : (r : ℕ) < 2 * K then mu ⟨(r : ℕ) - K, by omega⟩
      else gamma := (rfl)

/-- Cyclic predator–prey network has nonnegative rates when `0 ≤ ν_i, μ_i` and `0 ≤ γ`. -/
theorem hasNonnegRates_cyclicPredatorPreyNetwork {K : ℕ} (hK : 0 < K) {nu mu : Fin K → ℝ}
    {gamma : ℝ} (hnu : ∀ i, 0 ≤ nu i) (hmu : ∀ i, 0 ≤ mu i) (hgam : 0 ≤ gamma) :
    (cyclicPredatorPreyNetwork hK nu mu gamma).HasNonnegRates := by
  intro r
  rw [cyclicPredatorPreyNetwork_rate]
  split_ifs
  · exact hnu _
  · exact hmu _
  · exact hgam

/-- Bilinear cyclic predation remainder operator on `(Fin K → ℕ) → ℝ` at rate `γ`, sending
state `x` with `x_i ≥ 1, x_j ≥ 1` (`j = (i + 1) mod K`, `i ≠ j`) to `x - e_i + e_j` with
propensity `γ x_i x_j`. -/
def cyclicPredationOp {K : ℕ} (hK : 0 < K) (gamma : ℝ) (p : (Fin K → ℕ) → ℝ)
    (x : Fin K → ℕ) : ℝ :=
  ∑ i : Fin K,
    let j : Fin K := ⟨((i : ℕ) + 1) % K, Nat.mod_lt _ hK⟩
    let prev : Fin K → ℕ := fun k ↦ if k = i then x i + 1 else if k = j then x j - 1 else x k
    if i ≠ j then
      (if 1 ≤ x j then
        gamma * ((x i + 1 : ℕ) : ℝ) * ((x j - 1 : ℕ) : ℝ) * p prev
      else 0) - gamma * (x i : ℝ) * (x j : ℝ) * p x
    else 0

/-- Definitional expansion of `cyclicPredationOp`. -/
theorem cyclicPredationOp_def {K : ℕ} (hK : 0 < K) (gamma : ℝ) (p : (Fin K → ℕ) → ℝ)
    (x : Fin K → ℕ) :
    cyclicPredationOp hK gamma p x =
      ∑ i : Fin K,
        let j : Fin K := ⟨((i : ℕ) + 1) % K, Nat.mod_lt _ hK⟩
        let prev : Fin K → ℕ :=
          fun k ↦ if k = i then x i + 1 else if k = j then x j - 1 else x k
        if i ≠ j then
          (if 1 ≤ x j then
            gamma * ((x i + 1 : ℕ) : ℝ) * ((x j - 1 : ℕ) : ℝ) * p prev
          else 0) - gamma * (x i : ℝ) * (x j : ℝ) * p x
        else 0 := (rfl)

end ConcreteModels
end Papers.arxiv_2605_17186
end
