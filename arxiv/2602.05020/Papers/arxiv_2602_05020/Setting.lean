module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lars Grüne and Mario Sperl,
"Decaying Sensitivity of the Zero Solution for a Class of Nonlinear Optimal Control Problems",
arXiv:2602.05020 (v2), https://arxiv.org/abs/2602.05020.
Original paper copyright (c) 2026 Lars Grüne and Mario Sperl, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2602.05020/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Setting: Interconnected Subsystems, Aggregated Norms, Costs, and Coupling Graph

This module formalizes the mathematical setting for infinite-horizon nonlinear optimal control
problems with decoupled subsystem dynamics and graph-structured quadratic costs:

1. **Subsystem and aggregated coordinates**: flattening linear equivalence `flatEquiv`, dimension
   identity `card_sigma_fin`, zero-extension `extendSubvec`, subsystem splicing `spliceSubvec`, and
   matrix block extraction `subblock` with `dotProduct_mulVec_flatEquiv`.
2. **Subsystem seminorms and $\ell_2$ / $L_2([0, \infty))$ norms**: `IsSeparatedSeminormFamily`,
   `euclideanSubsysNorm`, `continuous_seminorm_fin`, `subvecNorm`, `aggNorm`, `l2SubvecENNormSq`,
   `l2SubvecNorm`, `l2AggENNormSq`, and `l2AggNorm` with componentwise/disjoint-union decomposition
   and index-set monotonicity.
3. **Decoupled nonlinear dynamics, admissible controls, and forward completeness**: Carathéodory
   solutions `IsSubsysSol`, `IsSubsysSetSol`, `IsSystemSol`, right-derivative bridge
   `isSubsysSol_of_hasDerivWithinAt`, splicing `isSystemSol_spliceSubvec`, admissible controls
   `IsSubsysAdmissibleControl` and `IsAdmissibleControl`, and `IsForwardComplete`.
4. **Quadratic costs, optimality, and Euclidean operator-norm bounds**: `stateCost`, `controlCost`,
   `stageCost`, `trajCost`, `IsOptimalProcess`, `isOptimalProcess_zero`, and
   `abs_dotProduct_mulVec_le_of_euclidean_opNorm`.
5. **Coupling graph, graph distance, and asymptotic controllability**: `couplingGraph`, `graphDist`,
   `graphDistToSet`, `enatPow`, and `IsAsymptoticallyControllable`.

## Main declarations

* `Papers.«arxiv-2602.05020».flatEquiv`, `Papers.«arxiv-2602.05020».card_sigma_fin`,
  `Papers.«arxiv-2602.05020».extendSubvec`, `Papers.«arxiv-2602.05020».spliceSubvec`,
  `Papers.«arxiv-2602.05020».subblock`, `Papers.«arxiv-2602.05020».dotProduct_mulVec_flatEquiv`.
* `Papers.«arxiv-2602.05020».IsSeparatedSeminormFamily`,
  `Papers.«arxiv-2602.05020».euclideanSubsysNorm`,
  `Papers.«arxiv-2602.05020».continuous_seminorm_fin`, `Papers.«arxiv-2602.05020».subvecNorm`,
  `Papers.«arxiv-2602.05020».aggNorm`, `Papers.«arxiv-2602.05020».subvecNorm_mono`,
  `Papers.«arxiv-2602.05020».l2SubvecENNormSq`, `Papers.«arxiv-2602.05020».l2SubvecNorm`,
  `Papers.«arxiv-2602.05020».l2AggENNormSq`, `Papers.«arxiv-2602.05020».l2AggNorm`,
  `Papers.«arxiv-2602.05020».l2SubvecENNormSq_eq_sum`,
  `Papers.«arxiv-2602.05020».l2SubvecENNormSq_biUnion`,
  `Papers.«arxiv-2602.05020».l2SubvecNorm_sq_biUnion`,
  `Papers.«arxiv-2602.05020».l2SubvecNorm_mono`.
* `Papers.«arxiv-2602.05020».IsSubsysSol`, `Papers.«arxiv-2602.05020».IsSubsysSetSol`,
  `Papers.«arxiv-2602.05020».IsSystemSol`,
  `Papers.«arxiv-2602.05020».isSubsysSol_of_hasDerivWithinAt`,
  `Papers.«arxiv-2602.05020».isSystemSol_spliceSubvec`,
  `Papers.«arxiv-2602.05020».IsSubsysAdmissibleControl`,
  `Papers.«arxiv-2602.05020».IsAdmissibleControl`, `Papers.«arxiv-2602.05020».IsForwardComplete`,
  `Papers.«arxiv-2602.05020».IsForwardComplete.subsysSet_exists_unique`.
* `Papers.«arxiv-2602.05020».stateCost`, `Papers.«arxiv-2602.05020».controlCost`,
  `Papers.«arxiv-2602.05020».stageCost`, `Papers.«arxiv-2602.05020».trajCost`,
  `Papers.«arxiv-2602.05020».IsOptimalProcess`, `Papers.«arxiv-2602.05020».isOptimalProcess_zero`,
  `Papers.«arxiv-2602.05020».abs_dotProduct_mulVec_le_of_euclidean_opNorm`,
  `Papers.«arxiv-2602.05020».stateCost_le_of_euclidean_opNorm`,
  `Papers.«arxiv-2602.05020».controlCost_le_of_euclidean_opNorm`.
* `Papers.«arxiv-2602.05020».couplingGraph`, `Papers.«arxiv-2602.05020».graphDist`,
  `Papers.«arxiv-2602.05020».two_le_graphDist_iff_subblock_eq_zero`,
  `Papers.«arxiv-2602.05020».graphDistToSet`, `Papers.«arxiv-2602.05020».enatPow`,
  `Papers.«arxiv-2602.05020».IsAsymptoticallyControllable`.

## Source correspondence

* Section 2 (`\label{sec:setting}`), Subsection 2.1 (`\eqref{eq:sysi}`, norm conventions, $L_2$
  decomposition, and monotonicity): `flatEquiv`, `card_sigma_fin`, `subvecNorm`, `aggNorm`,
  `subvecNorm_mono`, `l2SubvecNorm`, `l2AggNorm`, `l2SubvecENNormSq_eq_sum`, `l2AggNorm_sq_eq_sum`,
  `l2SubvecNorm_mono`, `IsSubsysSol`, `IsSystemSol`, `IsAdmissibleControl`, `IsForwardComplete`.
* Subsection 2.2 (`\eqref{eq:ell}`, `\eqref{eq:Q_R_bounds}`, `\eqref{eq:J}`, coupling graph
  $\mathcal{G}$ and distances $\mathrm{d}_{\mathcal{G}}$): `stateCost`, `controlCost`, `stageCost`,
  `trajCost`, `IsOptimalProcess`, `abs_dotProduct_mulVec_le_of_euclidean_opNorm`, `couplingGraph`,
  `graphDist`, `two_le_graphDist_iff_subblock_eq_zero`, `graphDistToSet`, `enatPow`.
* Subsection 2.3 (zero-solution optimality): `isOptimalProcess_zero`.
* Section 3, Assumption (`\label{asm:expstab}`, `\eqref{eq:asumm_null_contr}`):
  `IsAsymptoticallyControllable`.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2602_05020

/-! ### 1. Subsystem and Aggregated Coordinates -/

section Coordinates

variable {s : ℕ}

/-- Linear equivalence flattening `x : ∀ i : Fin s, Fin (d i) → ℝ` into `(Σ i, Fin (d i)) → ℝ`. -/
def flatEquiv (d : Fin s → ℕ) :
    (∀ i : Fin s, Fin (d i) → ℝ) ≃ₗ[ℝ] ((Σ i : Fin s, Fin (d i)) → ℝ) where
  toFun x p := x p.1 p.2
  invFun y i a := y ⟨i, a⟩
  left_inv _ := rfl
  right_inv y := by ext ⟨_, _⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem flatEquiv_apply (d : Fin s → ℕ) (x : ∀ i : Fin s, Fin (d i) → ℝ)
    (p : Σ i : Fin s, Fin (d i)) : flatEquiv d x p = x p.1 p.2 := rfl

@[simp, grind =] theorem flatEquiv_symm_apply (d : Fin s → ℕ) (y : (Σ i : Fin s, Fin (d i)) → ℝ)
    (i : Fin s) (a : Fin (d i)) : (flatEquiv d).symm y i a = y ⟨i, a⟩ := rfl

/-- Total dimension identity $|\Sigma_{i=1}^s \mathrm{Fin}(d_i)| = \sum_{i=1}^s d_i$. -/
theorem card_sigma_fin (d : Fin s → ℕ) :
    Fintype.card (Σ i : Fin s, Fin (d i)) = ∑ i : Fin s, d i := by simp

/-- Zero-extension of a subsystem family outside `I : Finset (Fin s)`. -/
def extendSubvec (d : Fin s → ℕ) (I : Finset (Fin s))
    (x : ∀ i : Fin s, Fin (d i) → ℝ) : ∀ i : Fin s, Fin (d i) → ℝ :=
  fun i ↦ if i ∈ I then x i else 0

/-- Componentwise splicing of two subsystem families along `I : Finset (Fin s)`. -/
def spliceSubvec (d : Fin s → ℕ) (I : Finset (Fin s))
    (x y : ∀ i : Fin s, Fin (d i) → ℝ) : ∀ i : Fin s, Fin (d i) → ℝ :=
  fun i ↦ if i ∈ I then x i else y i

section ExtendSpliceAPI

variable (d : Fin s → ℕ)

theorem extendSubvec_def (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    extendSubvec d I x = fun i ↦ if i ∈ I then x i else 0 := rfl

@[grind =] theorem extendSubvec_apply (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d i) → ℝ)
    (i : Fin s) : extendSubvec d I x i = if i ∈ I then x i else 0 := rfl

@[simp, grind =] theorem extendSubvec_of_mem {I : Finset (Fin s)} (x : ∀ i : Fin s, Fin (d i) → ℝ)
    {i : Fin s} (hi : i ∈ I) : extendSubvec d I x i = x i := by simp [extendSubvec, hi]

@[simp, grind =] theorem extendSubvec_of_notMem {I : Finset (Fin s)}
    (x : ∀ i : Fin s, Fin (d i) → ℝ) {i : Fin s} (hi : i ∉ I) :
    extendSubvec d I x i = 0 := by simp [extendSubvec, hi]

@[simp, grind =] theorem extendSubvec_univ (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    extendSubvec d Finset.univ x = x := by ext i a; simp

@[simp, grind =] theorem extendSubvec_empty (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    extendSubvec d ∅ x = 0 := by ext i a; simp

@[simp, grind =] theorem extendSubvec_zero (I : Finset (Fin s)) : extendSubvec d I 0 = 0 := by
  ext i a; by_cases hi : i ∈ I <;> simp [hi]

@[simp, grind =] theorem extendSubvec_extendSubvec (I J : Finset (Fin s))
    (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    extendSubvec d I (extendSubvec d J x) = extendSubvec d (I ∩ J) x := by
  ext i a; by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp [hi, hj]

@[simp, grind =] theorem extendSubvec_add (I : Finset (Fin s))
    (x y : ∀ i : Fin s, Fin (d i) → ℝ) :
    extendSubvec d I (x + y) = extendSubvec d I x + extendSubvec d I y := by
  ext i a; by_cases hi : i ∈ I <;> simp [hi]

@[simp, grind =] theorem extendSubvec_smul (I : Finset (Fin s)) (c : ℝ)
    (x : ∀ i : Fin s, Fin (d i) → ℝ) : extendSubvec d I (c • x) = c • extendSubvec d I x := by
  ext i a; by_cases hi : i ∈ I <;> simp [hi]

theorem spliceSubvec_def (I : Finset (Fin s)) (x y : ∀ i : Fin s, Fin (d i) → ℝ) :
    spliceSubvec d I x y = fun i ↦ if i ∈ I then x i else y i := rfl

@[grind =] theorem spliceSubvec_apply (I : Finset (Fin s)) (x y : ∀ i : Fin s, Fin (d i) → ℝ)
    (i : Fin s) : spliceSubvec d I x y i = if i ∈ I then x i else y i := rfl

@[simp, grind =] theorem spliceSubvec_of_mem {I : Finset (Fin s)}
    (x y : ∀ i : Fin s, Fin (d i) → ℝ) {i : Fin s} (hi : i ∈ I) :
    spliceSubvec d I x y i = x i := by simp [spliceSubvec, hi]

@[simp, grind =] theorem spliceSubvec_of_notMem {I : Finset (Fin s)}
    (x y : ∀ i : Fin s, Fin (d i) → ℝ) {i : Fin s} (hi : i ∉ I) :
    spliceSubvec d I x y i = y i := by simp [spliceSubvec, hi]

@[simp, grind =] theorem spliceSubvec_self (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    spliceSubvec d I x x = x := by ext i a; by_cases hi : i ∈ I <;> simp [hi]

@[simp, grind =] theorem spliceSubvec_univ (x y : ∀ i : Fin s, Fin (d i) → ℝ) :
    spliceSubvec d Finset.univ x y = x := by ext i a; simp

@[simp, grind =] theorem spliceSubvec_empty (x y : ∀ i : Fin s, Fin (d i) → ℝ) :
    spliceSubvec d ∅ x y = y := by ext i a; simp

@[simp, grind =] theorem spliceSubvec_zero_right (I : Finset (Fin s))
    (x : ∀ i : Fin s, Fin (d i) → ℝ) : spliceSubvec d I x 0 = extendSubvec d I x := rfl

/-- Decomposition of `spliceSubvec` into zero-extended components on `I` and `Iᶜ`. -/
theorem spliceSubvec_eq_add_extendSubvec (I : Finset (Fin s)) (x y : ∀ i : Fin s, Fin (d i) → ℝ) :
    spliceSubvec d I x y = extendSubvec d I x + extendSubvec d Iᶜ y := by
  ext i a; by_cases hi : i ∈ I <;> simp [hi]

end ExtendSpliceAPI

/-- Extraction of the `(i, j)` matrix block of size `d₁ i × d₂ j` from a sigma-indexed matrix. -/
def subblock {d₁ d₂ : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (d₁ i)) (Σ j : Fin s, Fin (d₂ j)) ℝ)
    (i j : Fin s) : Matrix (Fin (d₁ i)) (Fin (d₂ j)) ℝ :=
  Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩

theorem subblock_def {d₁ d₂ : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (d₁ i)) (Σ j : Fin s, Fin (d₂ j)) ℝ) (i j : Fin s) :
    subblock M i j = Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩ := rfl

@[simp, grind =] theorem subblock_apply {d₁ d₂ : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (d₁ i)) (Σ j : Fin s, Fin (d₂ j)) ℝ)
    (i j : Fin s) (a : Fin (d₁ i)) (b : Fin (d₂ j)) : subblock M i j a b = M ⟨i, a⟩ ⟨j, b⟩ := rfl

@[simp, grind =] theorem subblock_transpose {d₁ d₂ : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (d₁ i)) (Σ j : Fin s, Fin (d₂ j)) ℝ) (i j : Fin s) :
    subblock Mᵀ i j = (subblock M j i)ᵀ := by ext a b; rfl

@[simp, grind =] theorem subblock_blockDiagonal'_self {d₁ d₂ : Fin s → ℕ}
    (R : ∀ k : Fin s, Matrix (Fin (d₁ k)) (Fin (d₂ k)) ℝ) (i : Fin s) :
    subblock (Matrix.blockDiagonal' R) i i = R i := by ext a b; simp

theorem subblock_blockDiagonal'_of_ne {d₁ d₂ : Fin s → ℕ}
    (R : ∀ k : Fin s, Matrix (Fin (d₁ k)) (Fin (d₂ k)) ℝ) {i j : Fin s} (hij : i ≠ j) :
    subblock (Matrix.blockDiagonal' R) i j = 0 := by
  ext a b; exact Matrix.blockDiagonal'_apply_ne R a b hij

/-- Block-sum expansion of `(flatEquiv d₁ x)ᵀ M (flatEquiv d₂ y)` over subsystem pairs `(i, j)`. -/
theorem dotProduct_mulVec_flatEquiv {d₁ d₂ : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (d₁ i)) (Σ j : Fin s, Fin (d₂ j)) ℝ)
    (x : ∀ i : Fin s, Fin (d₁ i) → ℝ) (y : ∀ j : Fin s, Fin (d₂ j) → ℝ) :
    dotProduct (flatEquiv d₁ x) (M *ᵥ flatEquiv d₂ y) =
      ∑ i : Fin s, ∑ j : Fin s, dotProduct (x i) (subblock M i j *ᵥ y j) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, flatEquiv_apply, subblock_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- Block-sum expansion of `dotProduct (flatEquiv d₁ (extendSubvec d₁ I x))
(M *ᵥ flatEquiv d₂ (extendSubvec d₂ J y))` restricted to index sets `I` and `J`. -/
theorem dotProduct_mulVec_flatEquiv_extendSubvec {d₁ d₂ : Fin s → ℕ}
    (M : Matrix (Σ i : Fin s, Fin (d₁ i)) (Σ j : Fin s, Fin (d₂ j)) ℝ)
    (I J : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d₁ i) → ℝ) (y : ∀ j : Fin s, Fin (d₂ j) → ℝ) :
    dotProduct (flatEquiv d₁ (extendSubvec d₁ I x))
      (M *ᵥ flatEquiv d₂ (extendSubvec d₂ J y)) =
      ∑ i ∈ I, ∑ j ∈ J, dotProduct (x i) (subblock M i j *ᵥ y j) := by
  rw [dotProduct_mulVec_flatEquiv, ← Finset.sum_subset (Finset.subset_univ I)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [extendSubvec_of_mem _ _ hi, ← Finset.sum_subset (Finset.subset_univ J)]
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [extendSubvec_of_mem _ _ hj]
    · intro j _ hj; simp [hj]
  · intro i _ hi; simp [hi]

end Coordinates

/-! ### 2. Subsystem Norms and Aggregated $\ell_2$ / $L_2([0, \infty))$ Norms -/

section SeminormBasics

variable {s : ℕ} {d : Fin s → ℕ}

/-- Separation predicate stating that each subsystem seminorm `normF i` vanishes only at `0`. -/
def IsSeparatedSeminormFamily (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ)) : Prop :=
  ∀ i v, normF i v = 0 → v = 0

theorem isSeparatedSeminormFamily_def (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ)) :
    IsSeparatedSeminormFamily normF = ∀ i v, normF i v = 0 → v = 0 := rfl

@[simp, grind =] theorem isSeparatedSeminormFamily_iff
    (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ)) :
    IsSeparatedSeminormFamily normF ↔ ∀ i v, normF i v = 0 → v = 0 := Iff.rfl

/-- Canonical Euclidean norm on `Fin k → ℝ` packaged as a `Seminorm ℝ (Fin k → ℝ)`. -/
noncomputable def euclideanSubsysNorm (k : ℕ) : Seminorm ℝ (Fin k → ℝ) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin k))).comp
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearMap

theorem euclideanSubsysNorm_def (k : ℕ) :
    euclideanSubsysNorm k = (normSeminorm ℝ (EuclideanSpace ℝ (Fin k))).comp
      (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearMap := rfl

@[simp, grind =] theorem euclideanSubsysNorm_apply (k : ℕ) (v : Fin k → ℝ) :
    euclideanSubsysNorm k v = Real.sqrt (∑ a : Fin k, (v a) ^ 2) := by
  simp [euclideanSubsysNorm, EuclideanSpace.norm_eq]

/-- The squared Euclidean subsystem norm equals `dotProduct v v`. -/
theorem euclideanSubsysNorm_sq (k : ℕ) (v : Fin k → ℝ) :
    (euclideanSubsysNorm k v) ^ 2 = dotProduct v v := by
  rw [euclideanSubsysNorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ sq_nonneg (v a))]
  simp [dotProduct, sq]

/-- The Euclidean subsystem norm family is separated on all subsystem dimensions. -/
theorem isSeparatedSeminormFamily_euclideanSubsysNorm (d : Fin s → ℕ) :
    IsSeparatedSeminormFamily (fun i : Fin s ↦ euclideanSubsysNorm (d i)) := by
  intro i v hv
  change ‖(EuclideanSpace.equiv (Fin (d i)) ℝ).symm v‖ = 0 at hv
  exact (EuclideanSpace.equiv (Fin (d i)) ℝ).symm.injective (norm_eq_zero.mp hv)

/-- Every real seminorm on the finite-dimensional coordinate space `Fin k → ℝ` is continuous. -/
theorem continuous_seminorm_fin {k : ℕ} (p : Seminorm ℝ (Fin k → ℝ)) : Continuous p := by
  have hsum_le : ∀ (S : Finset (Fin k)) (g : Fin k → Fin k → ℝ),
      p (∑ a ∈ S, g a) ≤ ∑ a ∈ S, p (g a) := fun S g ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [map_add_le_add p (g a) (∑ x ∈ S, g x), ih]
  let C : ℝ := ∑ a : Fin k, p (Pi.single a 1)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun a _ ↦ apply_nonneg p _
  have hp_bound : ∀ v : Fin k → ℝ, p v ≤ C * ‖v‖ := fun v ↦ by
    have hv : v = ∑ a : Fin k, v a • Pi.single a (1 : ℝ) := by ext b; simp [Pi.single_apply]
    calc
      p v = p (∑ a : Fin k, v a • Pi.single a (1 : ℝ)) := congrArg p hv
      _ ≤ ∑ a : Fin k, p (v a • Pi.single a (1 : ℝ)) := hsum_le Finset.univ _
      _ = ∑ a : Fin k, ‖v a‖ * p (Pi.single a (1 : ℝ)) :=
        Finset.sum_congr rfl fun a _ ↦ map_smul_eq_mul p (v a) _
      _ ≤ ∑ a : Fin k, ‖v‖ * p (Pi.single a (1 : ℝ)) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (norm_le_pi_norm v a) (apply_nonneg p _)
      _ = C * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x y ↦ ?_).continuous
  rw [Real.coe_toNNReal C hC_nonneg, Real.dist_eq, dist_eq_norm]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · linarith [show p x ≤ p (x - y) + p y by simpa [sub_add_cancel] using map_add_le_add p (x - y) y,
      hp_bound (x - y)]
  · have hsymm : p (y - x) = p (x - y) := by rw [← neg_sub x y, map_neg_eq_map]
    linarith [show p y ≤ p (y - x) + p x by simpa [sub_add_cancel] using map_add_le_add p (y - x) x,
      hp_bound (x - y)]

/-- Aggregated $\ell_2$ subvector norm $\|x_I\| = \bigl(\sum_{i \in I} |x_i|^2\bigr)^{1/2}$. -/
noncomputable def subvecNorm (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))
    (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d i) → ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ I, (normF i (x i)) ^ 2)

/-- Global $\ell_2$-aggregated norm $\|x\| = \bigl(\sum_{i=1}^s |x_i|^2\bigr)^{1/2}$. -/
noncomputable def aggNorm (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))
    (x : ∀ i : Fin s, Fin (d i) → ℝ) : ℝ :=
  subvecNorm normF Finset.univ x

/-- Extended $L_2([0, \infty))$ squared norm of the subvector trajectory `x` on `I`. -/
noncomputable def l2SubvecENNormSq (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))
    (I : Finset (Fin s)) (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal ((subvecNorm normF I (x t)) ^ 2)

/-- Real $L_2([0, \infty))$ norm $\|x_I\|_{L_2}$ of the subvector trajectory `x` on `I`. -/
noncomputable def l2SubvecNorm (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))
    (I : Finset (Fin s)) (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) : ℝ :=
  Real.sqrt (l2SubvecENNormSq normF I x).toReal

/-- Extended $L_2([0, \infty))$ squared norm of the full system trajectory `x`. -/
noncomputable def l2AggENNormSq (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))
    (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) : ℝ≥0∞ :=
  l2SubvecENNormSq normF Finset.univ x

/-- Real $L_2([0, \infty))$ norm $\|x\|_{L_2}$ of the full system trajectory `x`. -/
noncomputable def l2AggNorm (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))
    (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) : ℝ :=
  l2SubvecNorm normF Finset.univ x

end SeminormBasics

section NormsAPI

variable {s : ℕ} {d : Fin s → ℕ} (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d i) → ℝ))

theorem subvecNorm_def (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    subvecNorm normF I x = Real.sqrt (∑ i ∈ I, (normF i (x i)) ^ 2) := rfl

theorem aggNorm_def (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    aggNorm normF x = subvecNorm normF Finset.univ x := rfl

theorem subvecNorm_nonneg (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    0 ≤ subvecNorm normF I x := Real.sqrt_nonneg _

theorem aggNorm_nonneg (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    0 ≤ aggNorm normF x := subvecNorm_nonneg normF Finset.univ x

theorem subvecNorm_sq (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    (subvecNorm normF I x) ^ 2 = ∑ i ∈ I, (normF i (x i)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (normF i (x i)))

theorem aggNorm_sq (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    (aggNorm normF x) ^ 2 = ∑ i : Fin s, (normF i (x i)) ^ 2 :=
  subvecNorm_sq normF Finset.univ x

@[simp, grind =] theorem subvecNorm_zero (I : Finset (Fin s)) : subvecNorm normF I 0 = 0 := by
  simp [subvecNorm]

@[simp, grind =] theorem aggNorm_zero : aggNorm normF 0 = 0 := subvecNorm_zero normF Finset.univ

@[simp, grind =] theorem subvecNorm_empty (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    subvecNorm normF ∅ x = 0 := by simp [subvecNorm]

@[simp, grind =] theorem subvecNorm_singleton (i : Fin s) (x : ∀ j : Fin s, Fin (d j) → ℝ) :
    subvecNorm normF {i} x = normF i (x i) := by
  rw [subvecNorm_def, Finset.sum_singleton, Real.sqrt_sq (apply_nonneg (normF i) (x i))]

/-- Scalar homogeneity $\|c \cdot x_I\| = |c| \, \|x_I\|$ of `subvecNorm`. -/
theorem subvecNorm_smul (I : Finset (Fin s)) (c : ℝ) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    subvecNorm normF I (c • x) = |c| * subvecNorm normF I x := by
  rw [subvecNorm_def, subvecNorm_def, ← Real.sqrt_sq (abs_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; rw [Finset.mul_sum, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Scalar homogeneity $\|c \cdot x\| = |c| \, \|x\|$ of `aggNorm`. -/
theorem aggNorm_smul (c : ℝ) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    aggNorm normF (c • x) = |c| * aggNorm normF x :=
  subvecNorm_smul normF Finset.univ c x

@[simp, grind =] theorem subvecNorm_extendSubvec (I J : Finset (Fin s))
    (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    subvecNorm normF I (extendSubvec d J x) = subvecNorm normF (I ∩ J) x := by
  rw [subvecNorm_def, subvecNorm_def]; congr 1
  rw [← Finset.sum_subset Finset.inter_subset_left]
  · exact Finset.sum_congr rfl fun i hi ↦ by rw [extendSubvec_of_mem _ _ (Finset.mem_inter.mp hi).2]
  · intro i hi hnot
    have hj : i ∉ J := fun hj ↦ hnot (Finset.mem_inter.mpr ⟨hi, hj⟩)
    simp [hj]

@[simp, grind =] theorem aggNorm_extendSubvec (I : Finset (Fin s))
    (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    aggNorm normF (extendSubvec d I x) = subvecNorm normF I x := by
  rw [aggNorm_def, subvecNorm_extendSubvec, Finset.univ_inter]

/-- If `x` vanishes outside `i_star`, `aggNorm normF x` reduces to `normF i_star (x i_star)`. -/
theorem aggNorm_eq_of_single_support {x : ∀ i : Fin s, Fin (d i) → ℝ} {i_star : Fin s}
    (hx : ∀ i : Fin s, i ≠ i_star → x i = 0) : aggNorm normF x = normF i_star (x i_star) := by
  have h_ext : extendSubvec d {i_star} x = x := by
    ext i a; by_cases hi : i = i_star
    · subst hi; simp
    · simp [hi, hx i hi]
  conv_lhs => rw [← h_ext]
  rw [aggNorm_extendSubvec, subvecNorm_singleton]

/-- Monotonicity of `subvecNorm` with respect to inclusion `I₁ ⊆ I₂`. -/
theorem subvecNorm_mono {I₁ I₂ : Finset (Fin s)} (h : I₁ ⊆ I₂) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    subvecNorm normF I₁ x ≤ subvecNorm normF I₂ x :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ sq_nonneg (normF i (x i)))

/-- Pairwise-disjoint `Finset.biUnion` additivity of `(subvecNorm normF ... x) ^ 2`. -/
theorem subvecNorm_sq_biUnion {α : Type*} {S : Finset α} {B : α → Finset (Fin s)}
    (hB : (S : Set α).PairwiseDisjoint B) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    (subvecNorm normF (S.biUnion B) x) ^ 2 = ∑ a ∈ S, (subvecNorm normF (B a) x) ^ 2 := by
  classical
  rw [subvecNorm_sq, Finset.sum_biUnion hB]
  exact Finset.sum_congr rfl fun a _ ↦ (subvecNorm_sq normF (B a) x).symm

/-- Strong a.e. measurability of `t ↦ subvecNorm normF I (x t)` from componentwise measurability. -/
theorem aestronglyMeasurable_subvecNorm {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {I : Finset (Fin s)} {x : α → ∀ i : Fin s, Fin (d i) → ℝ}
    (hx : ∀ i ∈ I, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i) μ) :
    MeasureTheory.AEStronglyMeasurable (fun t ↦ subvecNorm normF I (x t)) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum I fun i hi ↦
      (((continuous_seminorm_fin (normF i)).pow 2).comp_aestronglyMeasurable (hx i hi)))

theorem l2SubvecENNormSq_def (I : Finset (Fin s)) (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2SubvecENNormSq normF I x =
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal ((subvecNorm normF I (x t)) ^ 2) := rfl

theorem l2SubvecNorm_def (I : Finset (Fin s)) (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2SubvecNorm normF I x = Real.sqrt (l2SubvecENNormSq normF I x).toReal := rfl

theorem l2AggENNormSq_def (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2AggENNormSq normF x = l2SubvecENNormSq normF Finset.univ x := rfl

theorem l2AggNorm_def (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2AggNorm normF x = l2SubvecNorm normF Finset.univ x := rfl

@[simp, grind =] theorem l2AggENNormSq_eq_subvecENNormSq_univ
    (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2AggENNormSq normF x = l2SubvecENNormSq normF Finset.univ x := rfl

@[simp, grind =] theorem l2AggNorm_eq_subvecNorm_univ (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2AggNorm normF x = l2SubvecNorm normF Finset.univ x := rfl

theorem l2SubvecNorm_nonneg (I : Finset (Fin s)) (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    0 ≤ l2SubvecNorm normF I x := Real.sqrt_nonneg _

theorem l2AggNorm_nonneg (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    0 ≤ l2AggNorm normF x := Real.sqrt_nonneg _

@[simp, grind =] theorem l2SubvecENNormSq_zero (I : Finset (Fin s)) :
    l2SubvecENNormSq normF I 0 = 0 := by simp [l2SubvecENNormSq]

@[simp, grind =] theorem l2SubvecNorm_zero (I : Finset (Fin s)) : l2SubvecNorm normF I 0 = 0 := by
  simp [l2SubvecNorm]

@[simp, grind =] theorem l2SubvecENNormSq_empty (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2SubvecENNormSq normF ∅ x = 0 := by simp [l2SubvecENNormSq]

@[simp, grind =] theorem l2SubvecNorm_empty (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2SubvecNorm normF ∅ x = 0 := by simp [l2SubvecNorm]

/-- Squaring `l2SubvecNorm` recovers `(l2SubvecENNormSq normF I x).toReal`. -/
theorem l2SubvecNorm_sq (I : Finset (Fin s)) (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    (l2SubvecNorm normF I x) ^ 2 = (l2SubvecENNormSq normF I x).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

/-- When `t ↦ (subvecNorm normF I (x t)) ^ 2` is integrable on `[0, ∞)`, its extended $L_2$ squared
norm is finite and `(l2SubvecNorm normF I x) ^ 2` equals the Bochner integral on `[0, ∞)`. -/
theorem l2SubvecNorm_eq_sqrt_integral {I : Finset (Fin s)} {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ}
    (hint : MeasureTheory.IntegrableOn (fun t ↦ (subvecNorm normF I (x t)) ^ 2) (Set.Ici 0)) :
    l2SubvecENNormSq normF I x ≠ ⊤ ∧
      (l2SubvecNorm normF I x) ^ 2 = ∫ t in Set.Ici (0 : ℝ), (subvecNorm normF I (x t)) ^ 2 := by
  have h_eq : ENNReal.ofReal (∫ t in Set.Ici (0 : ℝ), (subvecNorm normF I (x t)) ^ 2) =
      l2SubvecENNormSq normF I x :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  refine ⟨h_eq ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [l2SubvecNorm_sq, ← h_eq,
    ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Bochner integrability of `t ↦ (subvecNorm normF I (x t)) ^ 2` on `[0, ∞)` from componentwise
strong a.e. measurability and finiteness of `l2SubvecENNormSq normF I x`. -/
theorem integrableOn_subvecNorm_sq_of_ne_top {I : Finset (Fin s)}
    {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ}
    (hmeas : ∀ i ∈ I, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hfin : l2SubvecENNormSq normF I x ≠ ⊤) :
    MeasureTheory.IntegrableOn (fun t ↦ (subvecNorm normF I (x t)) ^ 2) (Set.Ici 0) := by
  refine ⟨(aestronglyMeasurable_subvecNorm normF hmeas).pow 2, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_eNorm]
  have h_en : (∫⁻ t in Set.Ici (0 : ℝ), ‖(subvecNorm normF I (x t)) ^ 2‖ₑ) =
      l2SubvecENNormSq normF I x :=
    MeasureTheory.lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
  exact h_en.symm ▸ hfin.lt_top

/-- Monotonicity of `l2SubvecENNormSq` with respect to index-set inclusion `I₁ ⊆ I₂`. -/
theorem l2SubvecENNormSq_mono {I₁ I₂ : Finset (Fin s)} (h : I₁ ⊆ I₂)
    (x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ) :
    l2SubvecENNormSq normF I₁ x ≤ l2SubvecENNormSq normF I₂ x :=
  MeasureTheory.lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (subvecNorm_nonneg normF I₁ (x t)) (subvecNorm_mono normF h (x t)) 2)

theorem l2SubvecENNormSq_ne_top_of_subset {I₁ I₂ : Finset (Fin s)} (h : I₁ ⊆ I₂)
    {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ} (hfin : l2SubvecENNormSq normF I₂ x ≠ ⊤) :
    l2SubvecENNormSq normF I₁ x ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (l2SubvecENNormSq_mono normF h x)

/-- Monotonicity of `l2SubvecNorm` under `I₁ ⊆ I₂` when `l2SubvecENNormSq normF I₂ x ≠ ⊤`. -/
theorem l2SubvecNorm_mono {I₁ I₂ : Finset (Fin s)} (h : I₁ ⊆ I₂)
    {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ} (hfin : l2SubvecENNormSq normF I₂ x ≠ ⊤) :
    l2SubvecNorm normF I₁ x ≤ l2SubvecNorm normF I₂ x :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin (l2SubvecENNormSq_mono normF h x))

/-- Pairwise-disjoint `Finset.biUnion` additivity of `l2SubvecENNormSq`. -/
theorem l2SubvecENNormSq_biUnion {α : Type*} {S : Finset α} {B : α → Finset (Fin s)}
    (hB : (S : Set α).PairwiseDisjoint B) {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ}
    (hmeas : ∀ i ∈ S.biUnion B, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0))) :
    l2SubvecENNormSq normF (S.biUnion B) x = ∑ a ∈ S, l2SubvecENNormSq normF (B a) x := by
  classical
  simp only [l2SubvecENNormSq_def]
  have h_pt : ∀ t : ℝ, ENNReal.ofReal ((subvecNorm normF (S.biUnion B) (x t)) ^ 2) =
      ∑ a ∈ S, ENNReal.ofReal ((subvecNorm normF (B a) (x t)) ^ 2) := fun t ↦ by
    rw [subvecNorm_sq_biUnion normF hB (x t), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp_rw [h_pt]
  refine MeasureTheory.lintegral_finsetSum' S fun a ha ↦ ?_
  have ha_m : ∀ i ∈ B a, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)) :=
    fun i hi ↦ hmeas i (Finset.mem_biUnion.mpr ⟨a, ha, hi⟩)
  exact (((aestronglyMeasurable_subvecNorm normF ha_m).pow 2).aemeasurable).ennreal_ofReal

/-- Componentwise decomposition of `l2SubvecENNormSq` over `I` into single-subsystem terms. -/
theorem l2SubvecENNormSq_eq_sum {I : Finset (Fin s)} {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ}
    (hmeas : ∀ i ∈ I, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0))) :
    l2SubvecENNormSq normF I x = ∑ i ∈ I, l2SubvecENNormSq normF {i} x := by
  have hdisj : (I : Set (Fin s)).PairwiseDisjoint (fun i : Fin s ↦ ({i} : Finset (Fin s))) :=
    fun _ _ _ _ hij ↦ Finset.disjoint_singleton.mpr hij
  have hbi : I.biUnion (fun i : Fin s ↦ ({i} : Finset (Fin s))) = I := by ext i; simp
  conv_lhs => rw [← hbi]
  exact l2SubvecENNormSq_biUnion normF hdisj fun i hi ↦ hmeas i (by simpa [hbi] using hi)

/-- Pairwise-disjoint `Finset.biUnion` additivity of `(l2SubvecNorm normF ... x) ^ 2`. -/
theorem l2SubvecNorm_sq_biUnion {α : Type*} {S : Finset α} {B : α → Finset (Fin s)}
    (hB : (S : Set α).PairwiseDisjoint B) {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ}
    (hmeas : ∀ i ∈ S.biUnion B, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hfin : l2SubvecENNormSq normF (S.biUnion B) x ≠ ⊤) :
    (l2SubvecNorm normF (S.biUnion B) x) ^ 2 = ∑ a ∈ S, (l2SubvecNorm normF (B a) x) ^ 2 := by
  classical
  rw [l2SubvecNorm_sq, l2SubvecENNormSq_biUnion normF hB hmeas, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun a _ ↦ (l2SubvecNorm_sq normF (B a) x).symm
  · exact fun a ha ↦
      l2SubvecENNormSq_ne_top_of_subset normF (Finset.subset_biUnion_of_mem B ha) hfin

/-- Componentwise decomposition $\|x\|_{L_2}^2 = \sum_{i=1}^s \|x_i\|_{L_2}^2$ of `l2AggNorm`. -/
theorem l2AggNorm_sq_eq_sum {x : ℝ → ∀ i : Fin s, Fin (d i) → ℝ}
    (hmeas : ∀ i : Fin s, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hfin : l2AggENNormSq normF x ≠ ⊤) :
    (l2AggNorm normF x) ^ 2 = ∑ i : Fin s, (l2SubvecNorm normF {i} x) ^ 2 := by
  rw [l2AggNorm_eq_subvecNorm_univ, l2SubvecNorm_sq,
    l2SubvecENNormSq_eq_sum normF (fun i _ ↦ hmeas i), ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ ↦ (l2SubvecNorm_sq normF {i} x).symm
  · exact fun i _ ↦ l2SubvecENNormSq_ne_top_of_subset normF (Finset.subset_univ {i}) hfin

end NormsAPI

/-- When every subsystem carries the Euclidean norm, `(aggNorm ... x) ^ 2` equals the flattened dot
product `(flatEquiv d x) ⬝ᵥ (flatEquiv d x)`. -/
theorem aggNorm_euclidean_sq {s : ℕ} (d : Fin s → ℕ) (x : ∀ i : Fin s, Fin (d i) → ℝ) :
    (aggNorm (fun i ↦ euclideanSubsysNorm (d i)) x) ^ 2 =
      dotProduct (flatEquiv d x) (flatEquiv d x) := by
  simp_rw [aggNorm_sq, euclideanSubsysNorm_sq]; simp [dotProduct, Fintype.sum_sigma]

/-- Bochner integrability on `[0, ∞)` of the product of two subvector trajectory norms via Young's
inequality when both trajectories are strongly a.e. measurable and $L_2$-finite. -/
theorem integrableOn_subvecNorm_mul_of_ne_top {s : ℕ} {d₁ d₂ : Fin s → ℕ}
    (normF : ∀ i : Fin s, Seminorm ℝ (Fin (d₁ i) → ℝ))
    (normG : ∀ j : Fin s, Seminorm ℝ (Fin (d₂ j) → ℝ)) {I J : Finset (Fin s)}
    {x : ℝ → ∀ i : Fin s, Fin (d₁ i) → ℝ} {y : ℝ → ∀ j : Fin s, Fin (d₂ j) → ℝ}
    (hx_meas : ∀ i ∈ I, MeasureTheory.AEStronglyMeasurable (fun t ↦ x t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hy_meas : ∀ j ∈ J, MeasureTheory.AEStronglyMeasurable (fun t ↦ y t j)
      (MeasureTheory.volume.restrict (Set.Ici 0)))
    (hx_fin : l2SubvecENNormSq normF I x ≠ ⊤) (hy_fin : l2SubvecENNormSq normG J y ≠ ⊤) :
    MeasureTheory.IntegrableOn
      (fun t ↦ subvecNorm normF I (x t) * subvecNorm normG J (y t)) (Set.Ici 0) := by
  refine ((integrableOn_subvecNorm_sq_of_ne_top normF hx_meas hx_fin).add
      (integrableOn_subvecNorm_sq_of_ne_top normG hy_meas hy_fin)).mono'
    ((aestronglyMeasurable_subvecNorm normF hx_meas).mul
      (aestronglyMeasurable_subvecNorm normG hy_meas))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (subvecNorm_nonneg normF I (x t))
    (subvecNorm_nonneg normG J (y t)))]
  nlinarith [sq_nonneg (subvecNorm normF I (x t) - subvecNorm normG J (y t))]

/-! ### 3. Decoupled Nonlinear Dynamics, Admissible Controls, and Forward Completeness -/

section SubsysSol

variable {k l : ℕ}

/-- Carathéodory integral solution on $[0, \infty)$ of a single subsystem
$\dot{x}_i = f_i(x_i, u_i)$ starting at `x₀_i` at `t = 0`. -/
def IsSubsysSol (f_i : (Fin k → ℝ) → (Fin l → ℝ) → (Fin k → ℝ))
    (x₀_i : Fin k → ℝ) (u_i : ℝ → Fin l → ℝ) (x_i : ℝ → Fin k → ℝ) : Prop :=
  ContinuousOn x_i (Set.Ici 0) ∧
    (∀ T : ℝ, 0 ≤ T → MeasureTheory.IntegrableOn (fun τ ↦ f_i (x_i τ) (u_i τ)) (Set.Icc 0 T)) ∧
    ∀ t : ℝ, 0 ≤ t → x_i t = x₀_i + ∫ τ in (0 : ℝ)..t, f_i (x_i τ) (u_i τ)

@[grind =] theorem isSubsysSol_iff (f_i : (Fin k → ℝ) → (Fin l → ℝ) → (Fin k → ℝ))
    (x₀_i : Fin k → ℝ) (u_i : ℝ → Fin l → ℝ) (x_i : ℝ → Fin k → ℝ) :
    IsSubsysSol f_i x₀_i u_i x_i ↔
      ContinuousOn x_i (Set.Ici 0) ∧
        (∀ T : ℝ, 0 ≤ T →
          MeasureTheory.IntegrableOn (fun τ ↦ f_i (x_i τ) (u_i τ)) (Set.Icc 0 T)) ∧
        ∀ t : ℝ, 0 ≤ t → x_i t = x₀_i + ∫ τ in (0 : ℝ)..t, f_i (x_i τ) (u_i τ) := Iff.rfl

section SubsysSolProps

variable {f_i : (Fin k → ℝ) → (Fin l → ℝ) → (Fin k → ℝ)}
  {x₀_i : Fin k → ℝ} {u_i u₁ u₂ : ℝ → Fin l → ℝ} {x_i x₁ x₂ : ℝ → Fin k → ℝ}

theorem IsSubsysSol.continuousOn (hx : IsSubsysSol f_i x₀_i u_i x_i) :
    ContinuousOn x_i (Set.Ici 0) := hx.1

theorem IsSubsysSol.aestronglyMeasurable (hx : IsSubsysSol f_i x₀_i u_i x_i) :
    MeasureTheory.AEStronglyMeasurable x_i (MeasureTheory.volume.restrict (Set.Ici 0)) :=
  hx.1.aestronglyMeasurable measurableSet_Ici

/-- Evaluation of a Carathéodory subsystem solution at `t = 0` yields `x₀_i`. -/
theorem IsSubsysSol.apply_zero (hx : IsSubsysSol f_i x₀_i u_i x_i) : x_i 0 = x₀_i := by
  simpa using hx.2.2 0 le_rfl

theorem IsSubsysSol.congr_eqOn (hsol : IsSubsysSol f_i x₀_i u₁ x₁)
    (hu : Set.EqOn u₁ u₂ (Set.Ici 0)) (hx : Set.EqOn x₁ x₂ (Set.Ici 0)) :
    IsSubsysSol f_i x₀_i u₂ x₂ := by
  refine ⟨hsol.1.congr hx.symm, fun T hT ↦ ?_, fun t ht ↦ ?_⟩
  · refine (hsol.2.1 T hT).congr_fun (fun τ hτ ↦ ?_) measurableSet_Icc
    dsimp only; rw [hx hτ.1, hu hτ.1]
  · rw [← hx ht, hsol.2.2 t ht]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [hx hτ.1, hu hτ.1]

/-- If `f_i 0 0 = 0`, the zero trajectory and zero control solve subsystem `i` from `0`. -/
theorem isSubsysSol_zero (hf : f_i 0 0 = 0) : IsSubsysSol f_i 0 0 0 :=
  ⟨continuousOn_const, fun _ _ ↦ by simp [hf], fun _ _ ↦ by simp [hf]⟩

/-- Every curve `x_i` on `[0, ∞)` with `x_i 0 = x₀_i`, continuous right-hand side on `[0, ∞)`, and
derivative within `[0, ∞)` equal to `f_i (x_i t) (u_i t)` for `t ≥ 0` satisfies `IsSubsysSol`. -/
theorem isSubsysSol_of_hasDerivWithinAt (hx0 : x_i 0 = x₀_i)
    (hrhs_cont : ContinuousOn (fun τ ↦ f_i (x_i τ) (u_i τ)) (Set.Ici 0))
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x_i (f_i (x_i t) (u_i t)) (Set.Ici 0) t) :
    IsSubsysSol f_i x₀_i u_i x_i := by
  have hx_cont : ContinuousOn x_i (Set.Ici 0) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hrhs_int : ∀ T : ℝ, 0 ≤ T →
      MeasureTheory.IntegrableOn (fun τ ↦ f_i (x_i τ) (u_i τ)) (Set.Icc 0 T) :=
    fun _ _ ↦ (hrhs_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  refine ⟨hx_cont, hrhs_int, fun t ht ↦ ?_⟩
  have hint_t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hrhs_int t ht)
  have hftc : ∫ τ in (0 : ℝ)..t, f_i (x_i τ) (u_i τ) = x_i t - x_i 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hx_cont.mono Set.Icc_subset_Ici_self)
      (fun τ hτ ↦ (hderiv τ hτ.1.le).mono fun _ hr ↦ hτ.1.le.trans hr.le) hint_t
  rw [hftc, hx0, add_sub_cancel]

end SubsysSolProps

end SubsysSol

section SystemDynamics

variable {s : ℕ} {n m : Fin s → ℕ}

/-- Decoupled Carathéodory solution property for all subsystems in `I : Finset (Fin s)`. -/
def IsSubsysSetSol (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (I : Finset (Fin s)) (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) : Prop :=
  ∀ i ∈ I, IsSubsysSol (f i) (x₀ i) (fun t ↦ u t i) (fun t ↦ x t i)

/-- Global Carathéodory solution property across all subsystems `i : Fin s`. -/
def IsSystemSol (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) : Prop :=
  ∀ i : Fin s, IsSubsysSol (f i) (x₀ i) (fun t ↦ u t i) (fun t ↦ x t i)

/-- Admissibility of a control trajectory on `I`: strong a.e. measurability, a.e. membership in
`U i`, and essential boundedness on `[0, ∞)`. -/
def IsSubsysAdmissibleControl (U : ∀ i : Fin s, Set (Fin (m i) → ℝ)) (I : Finset (Fin s))
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) : Prop :=
  (∀ i ∈ I, MeasureTheory.AEStronglyMeasurable (fun t ↦ u t i)
    (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
    (∀ i ∈ I, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), u t i ∈ U i) ∧
    ∃ B : ℝ, ∀ i ∈ I, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), ‖u t i‖ ≤ B

/-- Global control admissibility $\mathcal{U} = L_\infty([0, \infty), U)$ across all subsystems. -/
def IsAdmissibleControl (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) : Prop :=
  IsSubsysAdmissibleControl U Finset.univ u

/-- Forward completeness on `[0, ∞)` for initial states `x₀ ∈ Ω` and admissible controls `u`. -/
def IsForwardComplete (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)) (U : ∀ i : Fin s, Set (Fin (m i) → ℝ)) : Prop :=
  ∀ x₀ ∈ Ω, ∀ u, IsAdmissibleControl U u →
    (∃ x, IsSystemSol f x₀ u x) ∧
      ∀ x₁ x₂, IsSystemSol f x₀ u x₁ → IsSystemSol f x₀ u x₂ → Set.EqOn x₁ x₂ (Set.Ici 0)

section SystemSolAPI

variable (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))

@[grind =] theorem isSubsysSetSol_iff (I : Finset (Fin s)) (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) :
    IsSubsysSetSol f I x₀ u x ↔
      ∀ i ∈ I, IsSubsysSol (f i) (x₀ i) (fun t ↦ u t i) (fun t ↦ x t i) := Iff.rfl

@[grind =] theorem isSystemSol_iff (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) :
    IsSystemSol f x₀ u x ↔ ∀ i : Fin s, IsSubsysSol (f i) (x₀ i) (fun t ↦ u t i) (fun t ↦ x t i) :=
  Iff.rfl

theorem isSystemSol_iff_univ (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) :
    IsSystemSol f x₀ u x ↔ IsSubsysSetSol f Finset.univ x₀ u x := by
  simp [IsSystemSol, IsSubsysSetSol]

@[simp] theorem isSubsysSetSol_empty (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) :
    IsSubsysSetSol f ∅ x₀ u x := by simp [IsSubsysSetSol]

end SystemSolAPI

section SystemSolProps

variable {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
  {I : Finset (Fin s)} {x₀ y₀ : ∀ i : Fin s, Fin (n i) → ℝ}
  {u v : ℝ → ∀ i : Fin s, Fin (m i) → ℝ} {x y : ℝ → ∀ i : Fin s, Fin (n i) → ℝ}

/-- Evaluation of a global system solution at `t = 0` yields `x₀`. -/
theorem IsSystemSol.apply_zero (hx : IsSystemSol f x₀ u x) : x 0 = x₀ :=
  funext fun i ↦ (hx i).apply_zero

/-- Every global system solution is continuous on `[0, ∞)`. -/
theorem IsSystemSol.continuousOn (hx : IsSystemSol f x₀ u x) : ContinuousOn x (Set.Ici 0) :=
  continuousOn_pi.mpr fun i ↦ (hx i).continuousOn

/-- Strong a.e. measurability on `[0, ∞)` of every global system solution. -/
theorem IsSystemSol.aestronglyMeasurable (hx : IsSystemSol f x₀ u x) :
    MeasureTheory.AEStronglyMeasurable x (MeasureTheory.volume.restrict (Set.Ici 0)) :=
  hx.continuousOn.aestronglyMeasurable measurableSet_Ici

theorem IsSystemSol.subsysSet (hx : IsSystemSol f x₀ u x) (J : Finset (Fin s)) :
    IsSubsysSetSol f J x₀ u x := fun i _ ↦ hx i

theorem isSubsysSetSol_zero (hf : ∀ i ∈ I, f i 0 0 = 0) : IsSubsysSetSol f I 0 0 0 :=
  fun i hi ↦ isSubsysSol_zero (hf i hi)

theorem isSystemSol_zero (hf : ∀ i : Fin s, f i 0 0 = 0) : IsSystemSol f 0 0 0 :=
  fun i ↦ isSubsysSol_zero (hf i)

/-- Splicing a subsystem-set solution on `I` (initial state `x₀`) with a global solution (initial
state `y₀`) yields a global solution for `spliceSubvec n I x₀ y₀`. -/
theorem isSystemSol_spliceSubvec_init (hx : IsSubsysSetSol f I x₀ u x) (hy : IsSystemSol f y₀ v y) :
    IsSystemSol f (spliceSubvec n I x₀ y₀)
      (fun t ↦ spliceSubvec m I (u t) (v t)) (fun t ↦ spliceSubvec n I (x t) (y t)) := by
  intro i; by_cases hi : i ∈ I <;> [simpa [hi] using hx i hi; simpa [hi] using hy i]

/-- Splicing a subsystem-set solution on `I` with a global system solution sharing initial state
`x₀` yields a global system solution starting at `x₀`. -/
theorem isSystemSol_spliceSubvec (hx : IsSubsysSetSol f I x₀ u x) (hy : IsSystemSol f x₀ v y) :
    IsSystemSol f x₀
      (fun t ↦ spliceSubvec m I (u t) (v t)) (fun t ↦ spliceSubvec n I (x t) (y t)) := by
  simpa using isSystemSol_spliceSubvec_init hx hy

end SystemSolProps

@[grind =] theorem isSubsysAdmissibleControl_iff (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (I : Finset (Fin s)) (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) :
    IsSubsysAdmissibleControl U I u ↔
      (∀ i ∈ I, MeasureTheory.AEStronglyMeasurable (fun t ↦ u t i)
        (MeasureTheory.volume.restrict (Set.Ici 0))) ∧
        (∀ i ∈ I, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), u t i ∈ U i) ∧
        ∃ B : ℝ, ∀ i ∈ I, ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), ‖u t i‖ ≤ B := Iff.rfl

@[grind =] theorem isAdmissibleControl_iff (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ) :
    IsAdmissibleControl U u ↔ IsSubsysAdmissibleControl U Finset.univ u := Iff.rfl

section AdmissibleControlProps

variable {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)} {I I₁ I₂ : Finset (Fin s)}
  {u v : ℝ → ∀ i : Fin s, Fin (m i) → ℝ}

theorem IsAdmissibleControl.aestronglyMeasurable (hu : IsAdmissibleControl U u) (i : Fin s) :
    MeasureTheory.AEStronglyMeasurable (fun t ↦ u t i)
      (MeasureTheory.volume.restrict (Set.Ici 0)) :=
  hu.1 i (Finset.mem_univ i)

theorem isSubsysAdmissibleControl_zero (h0 : ∀ i ∈ I, (0 : Fin (m i) → ℝ) ∈ U i) :
    IsSubsysAdmissibleControl U I 0 :=
  ⟨fun _ _ ↦ MeasureTheory.aestronglyMeasurable_const,
    fun i hi ↦ Filter.Eventually.of_forall fun _ ↦ h0 i hi,
    0, fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp⟩

theorem isAdmissibleControl_zero (h0 : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i) :
    IsAdmissibleControl U 0 := isSubsysAdmissibleControl_zero fun i _ ↦ h0 i

theorem IsSubsysAdmissibleControl.mono (h : I₁ ⊆ I₂) (hu : IsSubsysAdmissibleControl U I₂ u) :
    IsSubsysAdmissibleControl U I₁ u := by
  rcases hu with ⟨hm, hU, B, hB⟩
  exact ⟨fun i hi ↦ hm i (h hi), fun i hi ↦ hU i (h hi), B, fun i hi ↦ hB i (h hi)⟩

theorem IsAdmissibleControl.subsys (hu : IsAdmissibleControl U u) (J : Finset (Fin s)) :
    IsSubsysAdmissibleControl U J u := hu.mono (Finset.subset_univ J)

/-- Splicing a subsystem-admissible control on `I` with a globally admissible control yields a
globally admissible control. -/
theorem isAdmissibleControl_spliceSubvec (hu : IsSubsysAdmissibleControl U I u)
    (hv : IsAdmissibleControl U v) :
    IsAdmissibleControl U (fun t ↦ spliceSubvec m I (u t) (v t)) := by
  rcases hu with ⟨hum, huU, Bu, hBu⟩; rcases hv with ⟨hvm, hvU, Bv, hBv⟩
  refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_, max Bu Bv, fun i _ ↦ ?_⟩
  · by_cases hi : i ∈ I <;> [simpa [hi] using hum i hi; simpa [hi] using hvm i (Finset.mem_univ i)]
  · by_cases hi : i ∈ I <;> [simpa [hi] using huU i hi; simpa [hi] using hvU i (Finset.mem_univ i)]
  · by_cases hi : i ∈ I
    · exact (hBu i hi).mono fun t ht ↦ by simpa [hi] using ht.trans (le_max_left Bu Bv)
    · exact (hBv i (Finset.mem_univ i)).mono fun t ht ↦ by
        simpa [hi] using ht.trans (le_max_right Bu Bv)

theorem isAdmissibleControl_extendSubvec (h0 : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i)
    (hu : IsSubsysAdmissibleControl U I u) :
    IsAdmissibleControl U (fun t ↦ extendSubvec m I (u t)) := by
  simpa using isAdmissibleControl_spliceSubvec hu (isAdmissibleControl_zero h0)

end AdmissibleControlProps

@[grind =] theorem isForwardComplete_iff
    (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)) (U : ∀ i : Fin s, Set (Fin (m i) → ℝ)) :
    IsForwardComplete f Ω U ↔
      ∀ x₀ ∈ Ω, ∀ u, IsAdmissibleControl U u →
        (∃ x, IsSystemSol f x₀ u x) ∧
          ∀ x₁ x₂, IsSystemSol f x₀ u x₁ → IsSystemSol f x₀ u x₂ → Set.EqOn x₁ x₂ (Set.Ici 0) :=
  Iff.rfl

/-- Reduced subsystem-set existence and uniqueness on `I` derived from global `IsForwardComplete`
by zero-extending the control outside `I` and splicing candidate solutions. -/
theorem IsForwardComplete.subsysSet_exists_unique
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)} {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    (hfc : IsForwardComplete f Ω U) (h0 : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i)
    {x₀ : ∀ i : Fin s, Fin (n i) → ℝ} (hx₀ : x₀ ∈ Ω)
    {I : Finset (Fin s)} {u : ℝ → ∀ i : Fin s, Fin (m i) → ℝ}
    (hu : IsSubsysAdmissibleControl U I u) :
    (∃ x, IsSubsysSetSol f I x₀ u x) ∧
      ∀ x₁ x₂, IsSubsysSetSol f I x₀ u x₁ → IsSubsysSetSol f I x₀ u x₂ →
        ∀ i ∈ I, Set.EqOn (fun t ↦ x₁ t i) (fun t ↦ x₂ t i) (Set.Ici 0) := by
  let u_ext : ℝ → ∀ i : Fin s, Fin (m i) → ℝ := fun t ↦ extendSubvec m I (u t)
  obtain ⟨⟨y, hy⟩, huniq⟩ := hfc x₀ hx₀ u_ext (isAdmissibleControl_extendSubvec h0 hu)
  refine ⟨⟨y, fun i hi ↦ ?_⟩, fun x₁ x₂ hx₁ hx₂ i hi t ht ↦ ?_⟩
  · exact (hy i).congr_eqOn (fun τ _ ↦ extendSubvec_of_mem m (u τ) hi) (fun _ _ ↦ rfl)
  · have hx₁_e : IsSubsysSetSol f I x₀ u_ext x₁ := fun j hj ↦
      (hx₁ j hj).congr_eqOn (fun τ _ ↦ (extendSubvec_of_mem m (u τ) hj).symm) (fun _ _ ↦ rfl)
    have hx₂_e : IsSubsysSetSol f I x₀ u_ext x₂ := fun j hj ↦
      (hx₂ j hj).congr_eqOn (fun τ _ ↦ (extendSubvec_of_mem m (u τ) hj).symm) (fun _ _ ↦ rfl)
    have hz₁ : IsSystemSol f x₀ u_ext (fun τ ↦ spliceSubvec n I (x₁ τ) (y τ)) := by
      simpa using isSystemSol_spliceSubvec hx₁_e hy
    have hz₂ : IsSystemSol f x₀ u_ext (fun τ ↦ spliceSubvec n I (x₂ τ) (y τ)) := by
      simpa using isSystemSol_spliceSubvec hx₂_e hy
    simpa [hi] using congrFun (huniq _ _ hz₁ hz₂ ht) i

end SystemDynamics

/-! ### 4. Quadratic Costs, Matrix Bounds, and Optimality -/

section Costs

variable {s : ℕ} {n m : Fin s → ℕ}

/-- Quadratic state cost $x^T Q x$ evaluated via `flatEquiv n x`. -/
def stateCost (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (x : ∀ i : Fin s, Fin (n i) → ℝ) : ℝ :=
  dotProduct (flatEquiv n x) (Q *ᵥ flatEquiv n x)

/-- Block-diagonal quadratic control cost $\sum_{k=1}^s u_k^T R_k u_k$. -/
def controlCost (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (u : ∀ k : Fin s, Fin (m k) → ℝ) : ℝ :=
  ∑ k : Fin s, dotProduct (u k) (R k *ᵥ u k)

/-- Quadratic stage cost $\ell(x, u) = x^T Q x + u^T R u$. -/
def stageCost (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (x : ∀ i : Fin s, Fin (n i) → ℝ) (u : ∀ k : Fin s, Fin (m k) → ℝ) : ℝ :=
  stateCost Q x + controlCost R u

/-- Infinite-horizon trajectory cost functional
$\int_{[0, \infty)} \mathrm{ofReal}(\ell(x(t), u(t)))\,dt \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def trajCost (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) (u : ℝ → ∀ k : Fin s, Fin (m k) → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stageCost Q R (x t) (u t))

/-- Global optimality of `(x_star, u_star)` from initial state `x₀` over admissible processes. -/
def IsOptimalProcess
    (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ)
    (u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ) : Prop :=
  IsAdmissibleControl U u_star ∧ IsSystemSol f x₀ u_star x_star ∧
    ∀ u x, IsAdmissibleControl U u → IsSystemSol f x₀ u x →
      trajCost Q R x_star u_star ≤ trajCost Q R x u

section CostAPI

variable (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
  (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ)

theorem stateCost_def (x : ∀ i : Fin s, Fin (n i) → ℝ) :
    stateCost Q x = dotProduct (flatEquiv n x) (Q *ᵥ flatEquiv n x) := rfl

/-- Expansion of `stateCost Q x` into $\sum_{i, j=1}^s x_i^T Q_{ij} x_j$. -/
theorem stateCost_eq_sum_subblock (x : ∀ i : Fin s, Fin (n i) → ℝ) :
    stateCost Q x = ∑ i : Fin s, ∑ j : Fin s, dotProduct (x i) (subblock Q i j *ᵥ x j) :=
  dotProduct_mulVec_flatEquiv Q x x

theorem stateCost_extendSubvec (I : Finset (Fin s)) (x : ∀ i : Fin s, Fin (n i) → ℝ) :
    stateCost Q (extendSubvec n I x) =
      ∑ i ∈ I, ∑ j ∈ I, dotProduct (x i) (subblock Q i j *ᵥ x j) :=
  dotProduct_mulVec_flatEquiv_extendSubvec Q I I x x

@[simp, grind =] theorem stateCost_zero : stateCost Q 0 = 0 := by simp [stateCost]

theorem controlCost_def (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    controlCost R u = ∑ k : Fin s, dotProduct (u k) (R k *ᵥ u k) := rfl

/-- Representation of `controlCost R u` via `Matrix.blockDiagonal' R`. -/
theorem controlCost_eq_blockDiagonal' (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    controlCost R u = dotProduct (flatEquiv m u) (Matrix.blockDiagonal' R *ᵥ flatEquiv m u) := by
  rw [dotProduct_mulVec_flatEquiv, controlCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; rw [subblock_blockDiagonal'_of_ne R hjk.symm]; simp
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem controlCost_extendSubvec (I : Finset (Fin s)) (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    controlCost R (extendSubvec m I u) = ∑ k ∈ I, dotProduct (u k) (R k *ᵥ u k) := by
  rw [controlCost_def, ← Finset.sum_subset (Finset.subset_univ I)]
  · exact Finset.sum_congr rfl fun k hk ↦ by rw [extendSubvec_of_mem _ _ hk]
  · intro k _ hk; simp [hk]

@[simp, grind =] theorem controlCost_zero : controlCost R 0 = 0 := by simp [controlCost]

theorem stageCost_def (x : ∀ i : Fin s, Fin (n i) → ℝ) (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    stageCost Q R x u = stateCost Q x + controlCost R u := rfl

@[simp, grind =] theorem stageCost_zero : stageCost Q R 0 0 = 0 := by simp [stageCost]

theorem trajCost_def (x : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) (u : ℝ → ∀ k : Fin s, Fin (m k) → ℝ) :
    trajCost Q R x u = ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (stageCost Q R (x t) (u t)) := rfl

@[simp, grind =] theorem trajCost_zero : trajCost Q R 0 0 = 0 := by simp [trajCost]

/-- Congruence of `trajCost` when states agree on `[0, ∞)` and controls agree a.e. on `[0, ∞)`. -/
theorem trajCost_congr_eqOn {x₁ x₂ : ℝ → ∀ i : Fin s, Fin (n i) → ℝ}
    {u₁ u₂ : ℝ → ∀ k : Fin s, Fin (m k) → ℝ}
    (hx : Set.EqOn x₁ x₂ (Set.Ici 0))
    (hu : u₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ici 0)] u₂) :
    trajCost Q R x₁ u₁ = trajCost Q R x₂ u₂ := by
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici, hu] with t ht hut
  rw [hx ht, hut]

end CostAPI

theorem stateCost_nonneg_of_posSemidef
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    (hQ : Q.PosSemidef) (x : ∀ i : Fin s, Fin (n i) → ℝ) : 0 ≤ stateCost Q x := by
  simpa [stateCost] using hQ.dotProduct_mulVec_nonneg (flatEquiv n x)

theorem stateCost_nonneg_of_posDef
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    (hQ : Q.PosDef) (x : ∀ i : Fin s, Fin (n i) → ℝ) : 0 ≤ stateCost Q x :=
  stateCost_nonneg_of_posSemidef hQ.posSemidef x

theorem controlCost_nonneg_of_posSemidef {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    (hR : ∀ k : Fin s, (R k).PosSemidef) (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    0 ≤ controlCost R u :=
  Finset.sum_nonneg fun k _ ↦ by simpa using (hR k).dotProduct_mulVec_nonneg (u k)

theorem controlCost_nonneg_of_posDef {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ}
    (hR : ∀ k : Fin s, (R k).PosDef) (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    0 ≤ controlCost R u :=
  controlCost_nonneg_of_posSemidef (fun k ↦ (hR k).posSemidef) u

theorem stateCost_le_stageCost_of_posSemidef
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ} (hR : ∀ k : Fin s, (R k).PosSemidef)
    (x : ∀ i : Fin s, Fin (n i) → ℝ) (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    stateCost Q x ≤ stageCost Q R x u :=
  le_add_of_nonneg_right (controlCost_nonneg_of_posSemidef hR u)

@[grind =] theorem isOptimalProcess_iff
    (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ) (x₀ : ∀ i : Fin s, Fin (n i) → ℝ)
    (x_star : ℝ → ∀ i : Fin s, Fin (n i) → ℝ) (u_star : ℝ → ∀ k : Fin s, Fin (m k) → ℝ) :
    IsOptimalProcess f U Q R x₀ x_star u_star ↔
      IsAdmissibleControl U u_star ∧ IsSystemSol f x₀ u_star x_star ∧
        ∀ u x, IsAdmissibleControl U u → IsSystemSol f x₀ u x →
          trajCost Q R x_star u_star ≤ trajCost Q R x u := Iff.rfl

/-- When `f i 0 0 = 0` and `0 ∈ U i` for all `i`, `(0, 0)` is optimal from `x₀ = 0`. -/
theorem isOptimalProcess_zero
    {f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ)}
    {U : ∀ i : Fin s, Set (Fin (m i) → ℝ)}
    (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ)
    (hf : ∀ i : Fin s, f i 0 0 = 0) (hU : ∀ i : Fin s, (0 : Fin (m i) → ℝ) ∈ U i) :
    IsOptimalProcess f U Q R 0 0 0 :=
  ⟨isAdmissibleControl_zero hU, isSystemSol_zero hf, fun _ _ _ _ ↦ by simp⟩

/-- Euclidean Cauchy–Schwarz bilinear bound: if `M` has Euclidean operator-norm bound `M_op`, then
`|xᵀ M y| ≤ M_op ‖x‖₂ ‖y‖₂` for all aggregated vectors `x` and `y`. -/
theorem abs_dotProduct_mulVec_le_of_euclidean_opNorm {d : Fin s → ℕ}
    {M : Matrix (Σ i : Fin s, Fin (d i)) (Σ j : Fin s, Fin (d j)) ℝ} {M_op : ℝ}
    (hM : ∀ x : ∀ i : Fin s, Fin (d i) → ℝ,
      aggNorm (fun i ↦ euclideanSubsysNorm (d i)) ((flatEquiv d).symm (M *ᵥ flatEquiv d x)) ≤
        M_op * aggNorm (fun i ↦ euclideanSubsysNorm (d i)) x)
    (x y : ∀ i : Fin s, Fin (d i) → ℝ) :
    |dotProduct (flatEquiv d x) (M *ᵥ flatEquiv d y)| ≤
      M_op * aggNorm (fun i ↦ euclideanSubsysNorm (d i)) x *
        aggNorm (fun i ↦ euclideanSubsysNorm (d i)) y := by
  let e := (EuclideanSpace.equiv (Σ i : Fin s, Fin (d i)) ℝ).symm
  have hnorm : ∀ z : ∀ i : Fin s, Fin (d i) → ℝ,
      ‖e (flatEquiv d z)‖ = aggNorm (fun i ↦ euclideanSubsysNorm (d i)) z := fun z ↦ by
    have hsq : ‖e (flatEquiv d z)‖ ^ 2 = (aggNorm (fun i ↦ euclideanSubsysNorm (d i)) z) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, aggNorm_euclidean_sq]; simp [e, dotProduct, sq]
    nlinarith [norm_nonneg (e (flatEquiv d z)),
      aggNorm_nonneg (fun i ↦ euclideanSubsysNorm (d i)) z]
  have hinner : dotProduct (flatEquiv d x) (M *ᵥ flatEquiv d y) =
      @inner ℝ _ _ (e (flatEquiv d x)) (e (M *ᵥ flatEquiv d y)) := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hMy : e (M *ᵥ flatEquiv d y) =
      e (flatEquiv d ((flatEquiv d).symm (M *ᵥ flatEquiv d y))) := by simp
  calc
    |dotProduct (flatEquiv d x) (M *ᵥ flatEquiv d y)|
      = |@inner ℝ _ _ (e (flatEquiv d x)) (e (M *ᵥ flatEquiv d y))| := by rw [hinner]
    _ ≤ ‖e (flatEquiv d x)‖ * ‖e (M *ᵥ flatEquiv d y)‖ := abs_real_inner_le_norm _ _
    _ = aggNorm (fun i ↦ euclideanSubsysNorm (d i)) x *
          aggNorm (fun i ↦ euclideanSubsysNorm (d i))
            ((flatEquiv d).symm (M *ᵥ flatEquiv d y)) := by rw [hnorm x, hMy, hnorm]
    _ ≤ aggNorm (fun i ↦ euclideanSubsysNorm (d i)) x *
          (M_op * aggNorm (fun i ↦ euclideanSubsysNorm (d i)) y) :=
      mul_le_mul_of_nonneg_left (hM y) (aggNorm_nonneg _ x)
    _ = M_op * aggNorm (fun i ↦ euclideanSubsysNorm (d i)) x *
          aggNorm (fun i ↦ euclideanSubsysNorm (d i)) y := by ring

/-- Quadratic upper bound `stateCost Q x ≤ M_Q * ‖x‖₂^2` from Euclidean operator-norm bound. -/
theorem stateCost_le_of_euclidean_opNorm
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ} {M_Q : ℝ}
    (hQ : ∀ x : ∀ i : Fin s, Fin (n i) → ℝ,
      aggNorm (fun i ↦ euclideanSubsysNorm (n i)) ((flatEquiv n).symm (Q *ᵥ flatEquiv n x)) ≤
        M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x)
    (x : ∀ i : Fin s, Fin (n i) → ℝ) :
    stateCost Q x ≤ M_Q * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 := by
  have h := abs_dotProduct_mulVec_le_of_euclidean_opNorm hQ x x
  rw [stateCost_def]
  linarith [le_abs_self (dotProduct (flatEquiv n x) (Q *ᵥ flatEquiv n x)),
    show M_Q * aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x *
        aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x =
      M_Q * (aggNorm (fun i ↦ euclideanSubsysNorm (n i)) x) ^ 2 by ring]

/-- Quadratic upper bound `controlCost R u ≤ M_R * ‖u‖₂^2` from Euclidean operator-norm bound. -/
theorem controlCost_le_of_euclidean_opNorm
    {R : ∀ k : Fin s, Matrix (Fin (m k)) (Fin (m k)) ℝ} {M_R : ℝ}
    (hR : ∀ u : ∀ k : Fin s, Fin (m k) → ℝ,
      aggNorm (fun k ↦ euclideanSubsysNorm (m k))
          ((flatEquiv m).symm (Matrix.blockDiagonal' R *ᵥ flatEquiv m u)) ≤
        M_R * aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u)
    (u : ∀ k : Fin s, Fin (m k) → ℝ) :
    controlCost R u ≤ M_R * (aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u) ^ 2 := by
  have h := abs_dotProduct_mulVec_le_of_euclidean_opNorm hR u u
  rw [controlCost_eq_blockDiagonal']
  linarith [le_abs_self (dotProduct (flatEquiv m u) (Matrix.blockDiagonal' R *ᵥ flatEquiv m u)),
    show M_R * aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u *
        aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u =
      M_R * (aggNorm (fun k ↦ euclideanSubsysNorm (m k)) u) ^ 2 by ring]

end Costs

/-! ### 5. Coupling Graph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ and Graph Distance -/

section Graph

variable {s : ℕ} {n : Fin s → ℕ}

/-- Undirected subsystem coupling graph on `Fin s` induced by off-diagonal blocks of `Q`. -/
def couplingGraph (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ) :
    SimpleGraph (Fin s) where
  Adj i j := i ≠ j ∧ (subblock Q i j ≠ 0 ∨ subblock Q j i ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Extended shortest-walk distance $\mathrm{d}_{\mathcal{G}}(i, j) \in \mathbb{N}_\infty$ in
`couplingGraph Q`. -/
noncomputable def graphDist (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i j : Fin s) : ℕ∞ :=
  (couplingGraph Q).edist i j

/-- Extended graph distance $\inf_{j \in W} \mathrm{d}_{\mathcal{G}}(i, j)$ from `i` to `W`. -/
noncomputable def graphDistToSet (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)
    (i : Fin s) (W : Finset (Fin s)) : ℕ∞ :=
  ⨅ j ∈ W, graphDist Q i j

section GraphAPI

variable (Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ)

theorem couplingGraph_adj (i j : Fin s) :
    (couplingGraph Q).Adj i j ↔ i ≠ j ∧ (subblock Q i j ≠ 0 ∨ subblock Q j i ≠ 0) := Iff.rfl

theorem graphDist_def (i j : Fin s) : graphDist Q i j = (couplingGraph Q).edist i j := rfl

@[simp, grind =] theorem graphDist_self (i : Fin s) : graphDist Q i i = 0 := SimpleGraph.edist_self

theorem graphDist_comm (i j : Fin s) : graphDist Q i j = graphDist Q j i := SimpleGraph.edist_comm

theorem graphDist_triangle (i j k : Fin s) :
    graphDist Q i k ≤ graphDist Q i j + graphDist Q j k := SimpleGraph.edist_triangle

@[simp, grind =] theorem graphDist_eq_zero_iff (i j : Fin s) : graphDist Q i j = 0 ↔ i = j :=
  SimpleGraph.edist_eq_zero_iff

@[simp, grind =] theorem graphDist_eq_one_iff (i j : Fin s) :
    graphDist Q i j = 1 ↔ (couplingGraph Q).Adj i j := SimpleGraph.edist_eq_one_iff_adj

theorem graphDistToSet_def (i : Fin s) (W : Finset (Fin s)) :
    graphDistToSet Q i W = ⨅ j ∈ W, graphDist Q i j := rfl

@[simp, grind =] theorem graphDistToSet_empty (i : Fin s) : graphDistToSet Q i ∅ = ⊤ := by
  simp [graphDistToSet]

@[simp, grind =] theorem graphDistToSet_singleton (i j : Fin s) :
    graphDistToSet Q i {j} = graphDist Q i j := by simp [graphDistToSet]

theorem graphDistToSet_le_of_mem (i : Fin s) {W : Finset (Fin s)} {j : Fin s} (hj : j ∈ W) :
    graphDistToSet Q i W ≤ graphDist Q i j := iInf₂_le j hj

theorem le_graphDistToSet_iff (i : Fin s) (W : Finset (Fin s)) (k : ℕ∞) :
    k ≤ graphDistToSet Q i W ↔ ∀ j ∈ W, k ≤ graphDist Q i j := le_iInf₂_iff

/-- For every nonempty `W`, `graphDistToSet Q i W` is attained by some `j ∈ W`. -/
theorem exists_mem_graphDist_eq_graphDistToSet (i : Fin s) {W : Finset (Fin s)}
    (hW : W.Nonempty) : ∃ j ∈ W, graphDist Q i j = graphDistToSet Q i W := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image W (graphDist Q i) hW
  exact ⟨j, hj, le_antisymm (graphDistToSet_le_of_mem Q i hj) (le_iInf₂ hmin) |>.symm⟩

@[simp, grind =] theorem graphDistToSet_eq_zero_iff (i : Fin s) (W : Finset (Fin s)) :
    graphDistToSet Q i W = 0 ↔ i ∈ W := by
  refine ⟨fun h ↦ ?_, fun hi ↦ nonpos_iff_eq_zero.mp ?_⟩
  · have hW : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at h
    obtain ⟨j, hj, hdist⟩ := exists_mem_graphDist_eq_graphDistToSet Q i hW
    rw [h, graphDist_eq_zero_iff] at hdist; rwa [hdist]
  · simpa using graphDistToSet_le_of_mem Q i hi

/-- The distance from `j` to `I` equals `1` iff `j ∉ I` and `j` has a neighbor in `I`. -/
theorem graphDistToSet_eq_one_iff (j : Fin s) (I : Finset (Fin s)) :
    graphDistToSet Q j I = 1 ↔ j ∉ I ∧ ∃ i ∈ I, (couplingGraph Q).Adj j i := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hj, i, hi, hadj⟩ ↦ ?_⟩
  · intro hj
    have h0 : graphDistToSet Q j I = 0 := (graphDistToSet_eq_zero_iff Q j I).mpr hj
    rw [h0] at h; exact absurd h (by decide)
  · have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at h
    obtain ⟨i, hi, hdist⟩ := exists_mem_graphDist_eq_graphDistToSet Q j hI
    rw [h, graphDist_eq_one_iff] at hdist; exact ⟨i, hi, hdist⟩
  · refine le_antisymm ?_ ?_
    · simpa [(graphDist_eq_one_iff Q j i).mpr hadj] using graphDistToSet_le_of_mem Q j hi
    · have hne0 : graphDistToSet Q j I ≠ 0 := (graphDistToSet_eq_zero_iff Q j I).not.mpr hj
      generalize hd : graphDistToSet Q j I = d at hne0
      induction d using ENat.recTopCoe with
      | top => exact le_top
      | coe k =>
        have hk0 : k ≠ 0 := fun hk ↦ hne0 (by simp [hk])
        exact_mod_cast (by omega : 1 ≤ k)

theorem two_le_graphDistToSet_of_notMem {k : Fin s} {I : Finset (Fin s)}
    (hkI : k ∉ I) (hk1 : graphDistToSet Q k I ≠ 1) : 2 ≤ graphDistToSet Q k I := by
  have hk0 : graphDistToSet Q k I ≠ 0 := (graphDistToSet_eq_zero_iff Q k I).not.mpr hkI
  generalize hd : graphDistToSet Q k I = d at hk0 hk1
  induction d using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    have hm0 : m ≠ 0 := fun hm ↦ hk0 (by simp [hm])
    have hm1 : m ≠ 1 := fun hm ↦ hk1 (by simp [hm])
    exact_mod_cast (by omega : 2 ≤ m)

end GraphAPI

@[simp, grind =] theorem couplingGraph_adj_of_isSymm
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    (hQ : Q.IsSymm) (i j : Fin s) :
    (couplingGraph Q).Adj i j ↔ i ≠ j ∧ subblock Q i j ≠ 0 := by
  rw [couplingGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
  rintro (hij | hji)
  · exact hij
  · intro hij0; apply hji
    rw [← hQ.eq, subblock_transpose, hij0, Matrix.transpose_zero]

/-- Whenever `2 ≤ graphDist Q i j`, both off-diagonal blocks `Q_{ij}` and `Q_{ji}` vanish. -/
theorem subblock_eq_zero_of_two_le_graphDist
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    {i j : Fin s} (h : 2 ≤ graphDist Q i j) : subblock Q i j = 0 ∧ subblock Q j i = 0 := by
  have hij : i ≠ j := by rintro rfl; simp at h
  have hnot_adj : ¬ (couplingGraph Q).Adj i j := by
    rw [← graphDist_eq_one_iff]; intro h1; rw [h1] at h; exact absurd h (by decide)
  rw [couplingGraph_adj, not_and, not_or, not_not, not_not] at hnot_adj
  exact hnot_adj hij

/-- For symmetric `Q` and distinct nodes `i ≠ j`, `2 ≤ graphDist Q i j ↔ subblock Q i j = 0`. -/
theorem two_le_graphDist_iff_subblock_eq_zero
    {Q : Matrix (Σ i : Fin s, Fin (n i)) (Σ j : Fin s, Fin (n j)) ℝ}
    (hQ : Q.IsSymm) {i j : Fin s} (hij : i ≠ j) :
    2 ≤ graphDist Q i j ↔ subblock Q i j = 0 := by
  refine ⟨fun h ↦ (subblock_eq_zero_of_two_le_graphDist h).1, fun hzero ↦ ?_⟩
  have hne0 : graphDist Q i j ≠ 0 := (graphDist_eq_zero_iff Q i j).not.mpr hij
  have hne1 : graphDist Q i j ≠ 1 := fun h1 ↦ by
    rw [graphDist_eq_one_iff, couplingGraph_adj_of_isSymm hQ] at h1; exact h1.2 hzero
  generalize hd : graphDist Q i j = d at hne0 hne1
  induction d using ENat.recTopCoe with
  | top => exact le_top
  | coe k =>
    have hk0 : k ≠ 0 := fun hk ↦ hne0 (by simp [hk])
    have hk1 : k ≠ 1 := fun hk ↦ hne1 (by simp [hk])
    exact_mod_cast (by omega : 2 ≤ k)

/-- Extended natural-number power $\rho^d$ for $d \in \mathbb{N}_\infty$, mapping `⊤` to `0`. -/
def enatPow (ρ : ℝ) (d : ℕ∞) : ℝ :=
  ENat.recTopCoe 0 (fun k : ℕ ↦ ρ ^ k) d

theorem enatPow_def (ρ : ℝ) (d : ℕ∞) : enatPow ρ d = ENat.recTopCoe 0 (fun k : ℕ ↦ ρ ^ k) d := rfl

@[simp, grind =] theorem enatPow_coe (ρ : ℝ) (k : ℕ) : enatPow ρ (k : ℕ∞) = ρ ^ k :=
  ENat.recTopCoe_natCast (C := fun _ ↦ ℝ) 0 (fun m : ℕ ↦ ρ ^ m) k

@[simp, grind =] theorem enatPow_top (ρ : ℝ) : enatPow ρ ⊤ = 0 :=
  ENat.recTopCoe_top (C := fun _ ↦ ℝ) 0 (fun m : ℕ ↦ ρ ^ m)

@[simp, grind =] theorem enatPow_zero (ρ : ℝ) : enatPow ρ 0 = 1 := by
  simp [enatPow, ENat.recTopCoe_zero]

theorem enatPow_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℕ∞) : 0 ≤ enatPow ρ d := by
  induction d using ENat.recTopCoe with
  | top => simp
  | coe k => rw [enatPow_coe]; exact pow_nonneg hρ k

/-- Antitonicity of `enatPow ρ` on `ℕ∞` whenever `0 ≤ ρ ≤ 1`. -/
theorem enatPow_antitone {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : Antitone (enatPow ρ) := by
  intro a b hab
  induction a using ENat.recTopCoe with
  | top => rw [top_le_iff] at hab; subst hab; exact le_rfl
  | coe k =>
    induction b using ENat.recTopCoe with
    | top => simp only [enatPow_top, enatPow_coe]; exact pow_nonneg hρ₀ k
    | coe l => simp only [enatPow_coe]; exact pow_le_pow_of_le_one hρ₀ hρ₁ (Nat.cast_le.mp hab)

end Graph

/-! ### 6. Asymptotic Controllability to the Origin -/

section Controllability

variable {s : ℕ} {n m : Fin s → ℕ}

/-- Exponential asymptotic controllability to the origin: for every `x₀ ∈ Ω` there exist an
admissible control `u` and system solution `x` with `‖x(t)‖ ≤ C e^{-σ t} ‖x₀‖` and
`‖u(t)‖ ≤ C e^{-σ t} ‖x₀‖` for all `t ≥ 0`. -/
def IsAsymptoticallyControllable
    (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)) (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (normX : ∀ i : Fin s, Seminorm ℝ (Fin (n i) → ℝ))
    (normU : ∀ k : Fin s, Seminorm ℝ (Fin (m k) → ℝ)) (C σ : ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∃ u x, IsAdmissibleControl U u ∧ IsSystemSol f x₀ u x ∧
    ∀ t : ℝ, 0 ≤ t →
      aggNorm normX (x t) ≤ C * Real.exp (-σ * t) * aggNorm normX x₀ ∧
        aggNorm normU (u t) ≤ C * Real.exp (-σ * t) * aggNorm normX x₀

theorem isAsymptoticallyControllable_def
    (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)) (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (normX : ∀ i : Fin s, Seminorm ℝ (Fin (n i) → ℝ))
    (normU : ∀ k : Fin s, Seminorm ℝ (Fin (m k) → ℝ)) (C σ : ℝ) :
    IsAsymptoticallyControllable f Ω U normX normU C σ =
      ∀ x₀ ∈ Ω, ∃ u x, IsAdmissibleControl U u ∧ IsSystemSol f x₀ u x ∧
        ∀ t : ℝ, 0 ≤ t →
          aggNorm normX (x t) ≤ C * Real.exp (-σ * t) * aggNorm normX x₀ ∧
            aggNorm normU (u t) ≤ C * Real.exp (-σ * t) * aggNorm normX x₀ := rfl

@[simp, grind =] theorem isAsymptoticallyControllable_iff
    (f : ∀ i : Fin s, (Fin (n i) → ℝ) → (Fin (m i) → ℝ) → (Fin (n i) → ℝ))
    (Ω : Set (∀ i : Fin s, Fin (n i) → ℝ)) (U : ∀ i : Fin s, Set (Fin (m i) → ℝ))
    (normX : ∀ i : Fin s, Seminorm ℝ (Fin (n i) → ℝ))
    (normU : ∀ k : Fin s, Seminorm ℝ (Fin (m k) → ℝ)) (C σ : ℝ) :
    IsAsymptoticallyControllable f Ω U normX normU C σ ↔
      ∀ x₀ ∈ Ω, ∃ u x, IsAdmissibleControl U u ∧ IsSystemSol f x₀ u x ∧
        ∀ t : ℝ, 0 ≤ t →
          aggNorm normX (x t) ≤ C * Real.exp (-σ * t) * aggNorm normX x₀ ∧
            aggNorm normU (u t) ≤ C * Real.exp (-σ * t) * aggNorm normX x₀ := Iff.rfl

end Controllability

end Papers.arxiv_2602_05020
