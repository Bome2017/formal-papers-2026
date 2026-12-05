module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.StateAffine

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Generating Series, Bounded SASs, and Finite Hankel Submatrices

Formalizes $\psi$-bounded and bilinear state-affine systems (`SAS.IsPsiBounded`, `SAS.IsBilinear`),
generating series evaluation (`evalGenSeries`, `evalGenSeriesLin`), Sontag's boundedness of type
$\psi$ (`IsBoundedOfType`, `genSeries`), finite Hankel submatrices (`hankelSubmatrix`,
`FiniteHankelMatrixRank`), dual-weight extraction from linearly independent basis families, and
the Hankel rank equivalence between `genSeries ψ H` and `assocΨ H`.

## Main declarations

- `Papers.arxiv_2607_03849.SAS.IsPsiBounded`, `Papers.arxiv_2607_03849.bilinearBasis`,
  `Papers.arxiv_2607_03849.SAS.IsBilinear`: $\psi$-bounded and bilinear SASs.
- `Papers.arxiv_2607_03849.evalGenSeries`, `Papers.arxiv_2607_03849.evalGenSeriesLin`,
  `Papers.arxiv_2607_03849.evalGenSeries_zero`,
  `Papers.arxiv_2607_03849.evalGenSeries_injective`: generating series evaluation and injectivity.
- `Papers.arxiv_2607_03849.IsBoundedOfType`, `Papers.arxiv_2607_03849.genSeries`,
  `Papers.arxiv_2607_03849.hankelSubmatrix`,
  `Papers.arxiv_2607_03849.FiniteHankelMatrixRank`: Sontag boundedness and Hankel rank.
- `Papers.arxiv_2607_03849.exists_dual_weights_of_linearIndependent`,
  `Papers.arxiv_2607_03849.dual_weights_sum_eq`: coordinate extraction via dual weights.
- `Papers.arxiv_2607_03849.map_hankelSpace_genSeries`,
  `Papers.arxiv_2607_03849.finiteHankelMatrixRank_iff_bounded_and_finite_hankelSpace`:
  Hankel space isomorphism and finite Hankel rank characterization.

## Source correspondence

Corresponds to Section 4.1 of `arXiv:2607.03849` and `\cite[Def 1.15, 2.7]{Son:Real}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. Bounded SASs and Bilinear Basis -/

section GeneratingSeries

variable {U : Type*} {n ny : ℕ}

/-- A SAS `S` is `ψ`-bounded for `0 < np` and linearly independent `ψ`. -/
def SAS.IsPsiBounded {np : ℕ} (ψ : Fin (np + 1) → U → ℝ) (S : SAS U n ny) : Prop :=
  0 < np ∧ LinearIndependent ℝ ψ ∧
    ∃ (A_q : Fin (np + 1) → Matrix (Fin n) (Fin n) ℝ) (b_q : Fin (np + 1) → (Fin n → ℝ)),
      ∀ (x : Fin n → ℝ) (u : U),
        S.A u *ᵥ x + S.b u = ∑ q : Fin (np + 1), ψ q u • (A_q q *ᵥ x + b_q q)

/-- Unfolded definition of `SAS.IsPsiBounded`. -/
theorem SAS.isPsiBounded_def {np : ℕ} (ψ : Fin (np + 1) → U → ℝ) (S : SAS U n ny) :
    S.IsPsiBounded ψ ↔ 0 < np ∧ LinearIndependent ℝ ψ ∧
      ∃ (A_q : Fin (np + 1) → Matrix (Fin n) (Fin n) ℝ) (b_q : Fin (np + 1) → (Fin n → ℝ)),
        ∀ (x : Fin n → ℝ) (u : U),
          S.A u *ᵥ x + S.b u = ∑ q : Fin (np + 1), ψ q u • (A_q q *ᵥ x + b_q q) := Iff.rfl

/-- Linear independence of `ψ : Fin (np + 1) → U → ℝ` forces `U` to be nonempty. -/
theorem nonempty_of_linearIndependent {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    (hli : LinearIndependent ℝ ψ) : Nonempty U := by
  by_contra hempty; exact hli.ne_zero 0 (funext fun u ↦ False.elim (hempty ⟨u⟩))

/-- Extract `S.A u = ∑ q, ψ q u • A_q q` and `S.b u = ∑ q, ψ q u • b_q q` from `IsPsiBounded`. -/
theorem SAS.IsPsiBounded.exists_decomp {np : ℕ} {ψ : Fin (np + 1) → U → ℝ} {S : SAS U n ny}
    (h : S.IsPsiBounded ψ) :
    ∃ (A_q : Fin (np + 1) → Matrix (Fin n) (Fin n) ℝ) (b_q : Fin (np + 1) → (Fin n → ℝ)),
      (∀ u, S.A u = ∑ q, ψ q u • A_q q) ∧ (∀ u, S.b u = ∑ q, ψ q u • b_q q) := by
  obtain ⟨_, _, A_q, b_q, hfg⟩ := h; refine ⟨A_q, b_q, fun u ↦ ?_, fun u ↦ by simpa using hfg 0 u⟩
  ext i j; have h1 := congrFun (hfg (Pi.single j 1) u) i; have h0 := congrFun (hfg 0 u) i
  simp only [Matrix.mulVec_zero, zero_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h0 h1
  have hsub : (S.A u *ᵥ Pi.single j 1) i =
      ((S.A u *ᵥ Pi.single j 1) i + S.b u i) - ((0 : Fin n → ℝ) i + S.b u i) := by simp
  rw [h1, h0] at hsub
  have hsum : (∑ q : Fin (np + 1), ψ q u * ((A_q q *ᵥ Pi.single j 1) i + b_q q i)) -
      ∑ q : Fin (np + 1), ψ q u * b_q q i =
      ∑ q : Fin (np + 1), ψ q u * (A_q q *ᵥ Pi.single j 1) i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum] at hsub; simpa [Matrix.mulVec_single, Matrix.sum_apply] using hsub

/-- Basis functions `ψ₀ = 1`, `ψ_i(u) = u_i` (`1 ≤ i ≤ m`) on `U = ℝ^m` for bilinear systems. -/
def bilinearBasis (m : ℕ) : Fin (m + 1) → (Fin m → ℝ) → ℝ :=
  Fin.cases (fun _ ↦ 1) (fun i u ↦ u i)

@[simp, grind =] theorem bilinearBasis_zero (m : ℕ) (u : Fin m → ℝ) :
    bilinearBasis m 0 u = 1 := by rfl

@[simp, grind =] theorem bilinearBasis_succ (m : ℕ) (i : Fin m) (u : Fin m → ℝ) :
    bilinearBasis m i.succ u = u i := by rfl

/-- The affine coordinate basis `bilinearBasis m` is linearly independent over `ℝ`. -/
theorem bilinearBasis_linearIndependent (m : ℕ) : LinearIndependent ℝ (bilinearBasis m) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 : c 0 = 0 := by
    have hval := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_succ,
      bilinearBasis_zero, mul_one, bilinearBasis_succ, mul_zero, Finset.sum_const_zero,
      add_zero] at hval
    exact hval
  refine Fin.cases h0 fun i ↦ ?_; have hval := congrFun hc (Pi.single i 1)
  have hsum : ∑ k : Fin m, c k.succ * (Pi.single i (1 : ℝ) : Fin m → ℝ) k = c i.succ := by
    simp [Pi.single_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_succ,
    bilinearBasis_zero, mul_one, bilinearBasis_succ, h0, zero_add, hsum] at hval
  exact hval

/-- The constant function `1` lies in the span of `bilinearBasis m`. -/
theorem bilinearBasis_one_mem_span (m : ℕ) :
    (fun _ : Fin m → ℝ ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range (bilinearBasis m)) :=
  Submodule.subset_span ⟨0, by ext; simp⟩

/-- A SAS over `ℝ^m` is bilinear if `0 < m`, `d = 0`, and it is `bilinearBasis m`-bounded
with `b₀ = 0`. -/
def SAS.IsBilinear {m : ℕ} (S : SAS (Fin m → ℝ) n ny) : Prop :=
  0 < m ∧ S.d = 0 ∧
    ∃ (A_q : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b_q : Fin (m + 1) → (Fin n → ℝ)),
      b_q 0 = 0 ∧ ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        S.A u *ᵥ x + S.b u = ∑ q : Fin (m + 1), bilinearBasis m q u • (A_q q *ᵥ x + b_q q)

/-- Unfolded definition of `SAS.IsBilinear`. -/
theorem SAS.isBilinear_def {m : ℕ} (S : SAS (Fin m → ℝ) n ny) :
    S.IsBilinear ↔ 0 < m ∧ S.d = 0 ∧
      ∃ (A_q : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b_q : Fin (m + 1) → (Fin n → ℝ)),
        b_q 0 = 0 ∧ ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
          S.A u *ᵥ x + S.b u = ∑ q, bilinearBasis m q u • (A_q q *ᵥ x + b_q q) := Iff.rfl

/-- Every bilinear system is `bilinearBasis m`-bounded. -/
theorem SAS.IsBilinear.isPsiBounded {m : ℕ} {S : SAS (Fin m → ℝ) n ny} (h : S.IsBilinear) :
    S.IsPsiBounded (bilinearBasis m) :=
  let ⟨hm, _, A_q, b_q, _, hfg⟩ := h; ⟨hm, bilinearBasis_linearIndependent m, A_q, b_q, hfg⟩

/-! ### 2. Formal Generating Series Evaluation and Injectivity -/

/-- Evaluate a formal generating series `S_0` on input word `w` with respect to `ψ`. -/
def evalGenSeries {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S_0 : List (Fin (np + 1)) → Fin ny → ℝ) : List U → Fin ny → ℝ
  | [] => S_0 []
  | u :: w => ∑ q : Fin (np + 1), ψ q u • evalGenSeries ψ (fun α ↦ S_0 (q :: α)) w

@[simp, grind =] theorem evalGenSeries_nil {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S_0 : List (Fin (np + 1)) → Fin ny → ℝ) : evalGenSeries ψ S_0 [] = S_0 [] := by rfl

@[simp, grind =] theorem evalGenSeries_cons {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S_0 : List (Fin (np + 1)) → Fin ny → ℝ) (u : U) (w : List U) :
    evalGenSeries ψ S_0 (u :: w) =
      ∑ q : Fin (np + 1), ψ q u • evalGenSeries ψ (fun α ↦ S_0 (q :: α)) w := by rfl

/-- Evaluating the zero generating series yields the zero response map. -/
@[simp, grind =]
theorem evalGenSeries_zero {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ) :
    evalGenSeries (ny := ny) ψ 0 = 0 := by
  ext w i; induction w with
  | nil => rfl
  | cons _ _ ih =>
    have h0 : (fun _ : List (Fin (np + 1)) ↦ (0 : Fin ny → ℝ)) = 0 := rfl
    simp [evalGenSeries_cons, h0, ih]

/-- Additivity of `evalGenSeries`. -/
theorem evalGenSeries_add {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S₁ S₂ : List (Fin (np + 1)) → Fin ny → ℝ) :
    evalGenSeries ψ (S₁ + S₂) = evalGenSeries ψ S₁ + evalGenSeries ψ S₂ := by
  ext w i; induction w generalizing S₁ S₂ with
  | nil => rfl
  | cons u w ih =>
    simp only [evalGenSeries_cons, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans Finset.sum_add_distrib
    have heq : (fun α ↦ S₁ (q :: α) + S₂ (q :: α)) =
        (fun α ↦ S₁ (q :: α)) + (fun α ↦ S₂ (q :: α)) := rfl
    rw [heq, ih]; simp only [Pi.add_apply, mul_add]

/-- Scalar homogeneity of `evalGenSeries`. -/
theorem evalGenSeries_smul {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ) (c : ℝ)
    (S_0 : List (Fin (np + 1)) → Fin ny → ℝ) :
    evalGenSeries ψ (c • S_0) = c • evalGenSeries ψ S_0 := by
  ext w i; induction w generalizing S_0 with
  | nil => rfl
  | cons u w ih =>
    simp only [evalGenSeries_cons, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have heq : (fun α ↦ c • S_0 (q :: α)) = c • (fun α ↦ S_0 (q :: α)) := rfl
    rw [heq, ih]; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `evalGenSeries ψ` as an `ℝ`-linear map. -/
def evalGenSeriesLin {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ) :
    (List (Fin (np + 1)) → Fin ny → ℝ) →ₗ[ℝ] (List U → Fin ny → ℝ) where
  toFun := evalGenSeries ψ; map_add' := evalGenSeries_add ψ; map_smul' := evalGenSeries_smul ψ

@[simp, grind =] theorem evalGenSeriesLin_apply {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S_0 : List (Fin (np + 1)) → Fin ny → ℝ) :
    evalGenSeriesLin ψ S_0 = evalGenSeries ψ S_0 := by rfl

/-- Interaction of `evalGenSeries` with single-letter left-shift `shift [u]`. -/
theorem shift_singleton_evalGenSeries {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S_0 : List (Fin (np + 1)) → Fin ny → ℝ) (u : U) :
    shift [u] (evalGenSeries ψ S_0) =
      ∑ q : Fin (np + 1), ψ q u • evalGenSeries ψ (shift [q] S_0) := by
  have hq : ∀ q : Fin (np + 1), (fun α ↦ S_0 (q :: α)) = shift [q] S_0 :=
    fun q ↦ funext fun α ↦ by simp
  ext w i; simp only [shift_apply, List.singleton_append, evalGenSeries_cons, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hq q]

/-- Evaluating `α ↦ C *ᵥ (wordProd A_q α *ᵥ b)` recovers
`C *ᵥ (wordProd (fun u ↦ ∑ q, ψ q u • A_q q) w *ᵥ b)`. -/
theorem evalGenSeries_wordProd {np ny : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (A_q : Fin (np + 1) → Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin ny) (Fin n) ℝ) (b : Fin n → ℝ) (w : List U) :
    evalGenSeries ψ (fun α ↦ C *ᵥ (wordProd A_q α *ᵥ b)) w =
      C *ᵥ (wordProd (fun u ↦ ∑ q, ψ q u • A_q q) w *ᵥ b) := by
  induction w generalizing b with
  | nil => simp [wordProd_nil]
  | cons u w ih =>
    rw [evalGenSeries_cons]
    have hstep : ∀ q : Fin (np + 1),
        evalGenSeries ψ (fun α ↦ C *ᵥ (wordProd A_q (q :: α) *ᵥ b)) w =
          C *ᵥ (wordProd (fun v ↦ ∑ q', ψ q' v • A_q q') w *ᵥ (A_q q *ᵥ b)) := fun q ↦ by
      have heq : (fun α ↦ C *ᵥ (wordProd A_q (q :: α) *ᵥ b)) =
          (fun α ↦ C *ᵥ (wordProd A_q α *ᵥ (A_q q *ᵥ b))) := by
        ext α i; rw [wordProd_cons, ← Matrix.mulVec_mulVec]
      rw [heq]; exact ih (A_q q *ᵥ b)
    simp_rw [hstep]; rw [wordProd_cons, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- When `ψ` is linearly independent, `evalGenSeries ψ` is injective. -/
theorem evalGenSeries_injective {np ny : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    (hli : LinearIndependent ℝ ψ) : Function.Injective (evalGenSeries (ny := ny) ψ) := by
  change Function.Injective (evalGenSeriesLin (ny := ny) ψ)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro S_0 hS
  rw [LinearMap.mem_ker] at hS; change evalGenSeries ψ S_0 = 0 at hS
  have hzero : ∀ α : List (Fin (np + 1)), ∀ S' : List (Fin (np + 1)) → Fin ny → ℝ,
      evalGenSeries ψ S' = 0 → S' α = 0 := by
    intro α; induction α with
    | nil => intro S' hS'; simpa using congrFun hS' []
    | cons q₀ α ih =>
      intro S' hS'
      have hq : ∀ q, evalGenSeries ψ (fun β ↦ S' (q :: β)) = 0 := by
        have hw : ∀ w i, ∑ q, evalGenSeries ψ (fun β ↦ S' (q :: β)) w i • ψ q = 0 := fun w i ↦ by
          ext u; simpa [evalGenSeries_cons, mul_comm] using congrFun (congrFun hS' (u :: w)) i
        exact fun q ↦ funext fun w ↦ funext fun i ↦
          (Fintype.linearIndependent_iff.mp hli) _ (hw w i) q
      exact ih (fun β ↦ S' (q₀ :: β)) (hq q₀)
  ext α i; exact congrFun (hzero α S_0 hS) i

/-! ### 3. Boundedness of Type `ψ`, Generating Series, and Hankel Rank -/

/-- Sontag's boundedness of type `ψ` for an SO response map `H`. -/
def IsBoundedOfType {np : ℕ} (ψ : Fin (np + 1) → U → ℝ) (H : List U → Fin ny → ℝ) : Prop :=
  0 < np ∧ LinearIndependent ℝ ψ ∧ ∃ S_q : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ,
    ∀ (u : U) (w : List U), assocΨ H u w = ∑ q : Fin (np + 1), ψ q u • evalGenSeries ψ (S_q q) w

/-- Unfolded definition of `IsBoundedOfType`. -/
theorem isBoundedOfType_def {np : ℕ} (ψ : Fin (np + 1) → U → ℝ) (H : List U → Fin ny → ℝ) :
    IsBoundedOfType ψ H ↔ 0 < np ∧ LinearIndependent ℝ ψ ∧
      ∃ S_q : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ,
        ∀ (u : U) (w : List U),
          assocΨ H u w = ∑ q : Fin (np + 1), ψ q u • evalGenSeries ψ (S_q q) w := Iff.rfl

/-- Uniqueness of the generating series of a `ψ`-bounded response map. -/
theorem isBoundedOfType_unique {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {H : List U → Fin ny → ℝ} (hli : LinearIndependent ℝ ψ)
    {S₁ S₂ : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ}
    (h₁ : ∀ u w, assocΨ H u w = ∑ q, ψ q u • evalGenSeries ψ (S₁ q) w)
    (h₂ : ∀ u w, assocΨ H u w = ∑ q, ψ q u • evalGenSeries ψ (S₂ q) w) : S₁ = S₂ := by
  funext q; apply evalGenSeries_injective hli; ext w i
  have hsum : ∑ q' : Fin (np + 1),
      (evalGenSeries ψ (S₁ q') w i - evalGenSeries ψ (S₂ q') w i) • ψ q' = 0 := by
    ext u; have hu1 := congrFun (h₁ u w) i; have hu2 := congrFun (h₂ u w) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero] at hu1 hu2 ⊢
    simp_rw [mul_comm (evalGenSeries ψ _ w i)]; exact hu1.symm.trans hu2
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli) _ hsum q)

/-- Canonical generating series family `genSeries ψ H` (and `0` outside `IsBoundedOfType`). -/
def genSeries {np : ℕ} (ψ : Fin (np + 1) → U → ℝ) (H : List U → Fin ny → ℝ) :
    Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ := by
  classical
  exact if h : IsBoundedOfType ψ H then h.2.2.choose else 0

/-- Specification of `genSeries ψ H` when `H` is bounded of type `ψ`. -/
theorem genSeries_spec {np : ℕ} {ψ : Fin (np + 1) → U → ℝ} {H : List U → Fin ny → ℝ}
    (hbd : IsBoundedOfType ψ H) (u : U) (w : List U) :
    assocΨ H u w = ∑ q : Fin (np + 1), ψ q u • evalGenSeries ψ (genSeries ψ H q) w := by
  classical
  rw [genSeries]; split_ifs; exact hbd.2.2.choose_spec u w

/-- Uniqueness characterization of `genSeries ψ H`. -/
theorem genSeries_eq_of {np : ℕ} {ψ : Fin (np + 1) → U → ℝ} {H : List U → Fin ny → ℝ}
    (hbd : IsBoundedOfType ψ H) {S_q : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ}
    (hS : ∀ u w, assocΨ H u w = ∑ q, ψ q u • evalGenSeries ψ (S_q q) w) :
    genSeries ψ H = S_q := isBoundedOfType_unique hbd.2.1 (genSeries_spec hbd) hS

/-- Finite Hankel submatrix `hankelSubmatrix G rowIdx colIdx` with `(i, j)`-entry
`G q_j (β_j ++ α_i) r_i`. -/
def hankelSubmatrix {np ny : ℕ} (G : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ)
    {k₁ k₂ : ℕ} (rowIdx : Fin k₁ → List (Fin (np + 1)) × Fin ny)
    (colIdx : Fin k₂ → List (Fin (np + 1)) × Fin (np + 1)) : Matrix (Fin k₁) (Fin k₂) ℝ :=
  Matrix.of fun i j ↦ G (colIdx j).2 ((colIdx j).1 ++ (rowIdx i).1) (rowIdx i).2

@[simp, grind =] theorem hankelSubmatrix_apply {np ny : ℕ}
    (G : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ)
    {k₁ k₂ : ℕ} (rowIdx : Fin k₁ → List (Fin (np + 1)) × Fin ny)
    (colIdx : Fin k₂ → List (Fin (np + 1)) × Fin (np + 1)) (i : Fin k₁) (j : Fin k₂) :
    hankelSubmatrix G rowIdx colIdx i j =
      G (colIdx j).2 ((colIdx j).1 ++ (rowIdx i).1) (rowIdx i).2 := by rfl

/-- Finite Hankel matrix rank condition: `H` is bounded of type `ψ` and all finite Hankel
submatrices of `genSeries ψ H` have uniformly bounded rank. -/
def FiniteHankelMatrixRank {np : ℕ} (ψ : Fin (np + 1) → U → ℝ) (H : List U → Fin ny → ℝ) : Prop :=
  IsBoundedOfType ψ H ∧ ∃ N : ℕ, ∀ (k₁ k₂ : ℕ) (rowIdx : Fin k₁ → List (Fin (np + 1)) × Fin ny)
    (colIdx : Fin k₂ → List (Fin (np + 1)) × Fin (np + 1)),
    (hankelSubmatrix (genSeries ψ H) rowIdx colIdx).rank ≤ N

/-- Unfolded definition of `FiniteHankelMatrixRank`. -/
theorem finiteHankelMatrixRank_def {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) :
    FiniteHankelMatrixRank ψ H ↔ IsBoundedOfType ψ H ∧
      ∃ N : ℕ, ∀ (k₁ k₂ : ℕ) (rowIdx : Fin k₁ → List (Fin (np + 1)) × Fin ny)
        (colIdx : Fin k₂ → List (Fin (np + 1)) × Fin (np + 1)),
        (hankelSubmatrix (genSeries ψ H) rowIdx colIdx).rank ≤ N := Iff.rfl

private lemma span_eq_top_of_dual_eq_zero {m : ℕ} (S : Set (Fin m → ℝ))
    (h : ∀ c : Fin m → ℝ, (∀ s ∈ S, ∑ j : Fin m, c j * s j = 0) → c = 0) :
    Submodule.span ℝ S = ⊤ := by
  by_contra hne
  obtain ⟨f, hf_ne, hf_ker⟩ :=
    (Submodule.span ℝ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  let c : Fin m → ℝ := fun j ↦ f (Pi.single j 1)
  have hc_ne : c ≠ 0 := fun hc0 ↦ hf_ne (LinearMap.ext fun y ↦ by
    have hy : y = ∑ j : Fin m, y j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hf0 : ∀ j, f (Pi.single j 1) = 0 := congrFun hc0
    conv_lhs => rw [hy]
    simp [map_sum, map_smul, hf0])
  refine hc_ne (h c fun s hs ↦ ?_)
  have hf0 : f s = 0 := LinearMap.mem_ker.mp (hf_ker (Submodule.subset_span hs))
  have hexp : s = ∑ j : Fin m, s j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hexp, map_sum] at hf0; simpa [c, map_smul, smul_eq_mul, mul_comm] using hf0

/-- Given a linearly independent family `ψ : Fin (np + 1) → U → ℝ` and an index `q₀`, there exist
finitely supported dual weights `c : U →₀ ℝ` extracting the `q₀`-th coordinate. -/
theorem exists_dual_weights_of_linearIndependent {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    (hli : LinearIndependent ℝ ψ) (q₀ : Fin (np + 1)) :
    ∃ c : U →₀ ℝ,
      ∀ q : Fin (np + 1), c.sum (fun u a ↦ a * ψ q u) = if q = q₀ then 1 else 0 := by
  let EvSet : Set (Fin (np + 1) → ℝ) := Set.range (fun u : U ↦ fun q ↦ ψ q u)
  have hspan : Submodule.span ℝ EvSet = ⊤ :=
    span_eq_top_of_dual_eq_zero EvSet fun d hd ↦ funext fun q ↦
      (Fintype.linearIndependent_iff.mp hli) d (by ext u; simpa
        [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hd (fun q ↦ ψ q u) ⟨u, rfl⟩) q
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan ▸ Submodule.mem_top)
  refine ⟨c, fun q ↦ ?_⟩; have hq := congrFun hc q
  simpa [Finsupp.sum, Pi.single_apply, eq_comm, mul_comm] using hq

/-- If `F u = ∑ q, ψ q u • G q` in a real vector space `V` for linearly independent `ψ`, then each
`G q₀` is a finite linear combination of `{F u}`. -/
theorem dual_weights_sum_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {np : ℕ} {ψ : Fin (np + 1) → U → ℝ} (hli : LinearIndependent ℝ ψ)
    (F : U → V) (G : Fin (np + 1) → V)
    (hF : ∀ u : U, F u = ∑ q : Fin (np + 1), ψ q u • G q) (q₀ : Fin (np + 1)) :
    ∃ c : U →₀ ℝ, c.sum (fun u a ↦ a • F u) = G q₀ := by
  obtain ⟨c, hc⟩ := exists_dual_weights_of_linearIndependent hli q₀; refine ⟨c, ?_⟩
  rw [Finsupp.sum]
  calc ∑ u ∈ c.support, c u • F u
      = ∑ u ∈ c.support, c u • ∑ q : Fin (np + 1), ψ q u • G q :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hF u]
    _ = ∑ u ∈ c.support, ∑ q : Fin (np + 1), (c u * ψ q u) • G q :=
        Finset.sum_congr rfl fun u _ ↦ by simp only [Finset.smul_sum, smul_smul]
    _ = ∑ q : Fin (np + 1), (∑ u ∈ c.support, c u * ψ q u) • G q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ by simp only [Finset.sum_smul]
    _ = ∑ q : Fin (np + 1), (if q = q₀ then (1 : ℝ) else 0) • G q :=
        Finset.sum_congr rfl fun q _ ↦ by
          have hcq : ∑ u ∈ c.support, c u * ψ q u = if q = q₀ then 1 else 0 := by
            simpa [Finsupp.sum] using hc q
          rw [hcq]
    _ = G q₀ := by simp

/-- Under `IsBoundedOfType ψ H`, `evalGenSeriesLin ψ` maps `hankelSpace (genSeries ψ H)`
isomorphically onto `hankelSpace (assocΨ H)`. -/
theorem map_hankelSpace_genSeries {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {H : List U → Fin ny → ℝ} (hbd : IsBoundedOfType ψ H) :
    Submodule.map (evalGenSeriesLin ψ) (hankelSpace (genSeries ψ H)) =
      hankelSpace (assocΨ H) := by
  have hG_mem : ∀ q₀, evalGenSeries ψ (genSeries ψ H q₀) ∈ hankelSpace (assocΨ H) := fun q₀ ↦ by
    obtain ⟨c, hc⟩ := dual_weights_sum_eq hbd.2.1 (assocΨ H)
      (fun q ↦ evalGenSeries ψ (genSeries ψ H q)) (fun u ↦ by
        ext w i
        simpa [Finset.sum_apply, Pi.smul_apply] using congrFun (genSeries_spec hbd u w) i) q₀
    rw [← hc, Finsupp.sum]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _
      (by simpa [shift_nil] using shift_mem_hankelSpace (assocΨ H) u [])
  have hshift_mem : ∀ ϕ, evalGenSeries ψ ϕ ∈ hankelSpace (assocΨ H) →
      ∀ q₀, evalGenSeries ψ (shift [q₀] ϕ) ∈ hankelSpace (assocΨ H) := fun ϕ hϕ q₀ ↦ by
    obtain ⟨c, hc⟩ := dual_weights_sum_eq hbd.2.1 (fun u ↦ shift [u] (evalGenSeries ψ ϕ))
      (fun q ↦ evalGenSeries ψ (shift [q] ϕ)) (shift_singleton_evalGenSeries ψ ϕ) q₀
    rw [← hc, Finsupp.sum]
    exact Submodule.sum_mem _ fun u _ ↦
      Submodule.smul_mem _ _ (shift_mem_hankelSpace_of_mem (assocΨ H) [u] hϕ)
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, hankelSpace_def, Submodule.span_le]
    rintro _ ⟨q, α, rfl⟩
    change evalGenSeries ψ (shift α (genSeries ψ H q)) ∈ hankelSpace (assocΨ H)
    induction α using List.reverseRecOn with
    | nil => simpa [shift_nil] using hG_mem q
    | append_singleton α q₀ ih => rw [← shift_append]; exact hshift_mem _ ih q₀
  · rw [hankelSpace_def, Submodule.span_le]
    rintro _ ⟨u, w, rfl⟩
    induction w using List.reverseRecOn with
    | nil =>
      rw [shift_nil]
      refine ⟨∑ q, ψ q u • genSeries ψ H q,
        Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (mem_hankelSpace _ q), ?_⟩
      ext w' i
      have heval : evalGenSeriesLin ψ (∑ q, ψ q u • genSeries ψ H q) =
          ∑ q, ψ q u • evalGenSeries ψ (genSeries ψ H q) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul]; rfl
      change (evalGenSeriesLin ψ (∑ q, ψ q u • genSeries ψ H q)) w' i = assocΨ H u w' i
      rw [heval]
      simpa [Finset.sum_apply, Pi.smul_apply] using congrFun (genSeries_spec hbd u w').symm i
    | append_singleton w v ih =>
      rw [← shift_append]; obtain ⟨ϕ, hϕ_mem, hϕ_eq⟩ := ih
      change evalGenSeries ψ ϕ = shift w (assocΨ H u) at hϕ_eq
      rw [← hϕ_eq, shift_singleton_evalGenSeries]
      refine ⟨∑ q, ψ q v • shift [q] ϕ, Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem _ _ (shift_mem_hankelSpace_of_mem _ [q] hϕ_mem), ?_⟩
      rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul]; rfl

private def hankelSpaceGenSeriesEquiv {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {H : List U → Fin ny → ℝ} (hbd : IsBoundedOfType ψ H) :
    hankelSpace (genSeries ψ H) ≃ₗ[ℝ] hankelSpace (assocΨ H) :=
  let hmap := map_hankelSpace_genSeries hbd
  let f : hankelSpace (genSeries ψ H) →ₗ[ℝ] hankelSpace (assocΨ H) :=
    (evalGenSeriesLin ψ).restrict fun _ hx ↦ hmap ▸ Submodule.mem_map_of_mem hx
  LinearEquiv.ofBijective f
    ⟨fun _ _ hxy ↦ Subtype.ext (evalGenSeries_injective hbd.2.1 (congrArg Subtype.val hxy)),
     fun ⟨_, hy⟩ ↦ by
       rw [← hmap, Submodule.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- Under `IsBoundedOfType ψ H`, `hankelRank (genSeries ψ H) = hankelRank (assocΨ H)`. -/
theorem hankelRank_genSeries_eq_assocΨ {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {H : List U → Fin ny → ℝ} (hbd : IsBoundedOfType ψ H) :
    hankelRank (genSeries ψ H) = hankelRank (assocΨ H) :=
  (hankelSpaceGenSeriesEquiv hbd).finrank_eq

/-- Under `IsBoundedOfType ψ H`, `hankelSpace (genSeries ψ H)` is finite-dimensional iff
`hankelSpace (assocΨ H)` is finite-dimensional. -/
theorem finite_hankelSpace_genSeries_iff {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {H : List U → Fin ny → ℝ} (hbd : IsBoundedOfType ψ H) :
    Module.Finite ℝ (hankelSpace (genSeries ψ H)) ↔
      Module.Finite ℝ (hankelSpace (assocΨ H)) :=
  let e := hankelSpaceGenSeriesEquiv hbd
  ⟨fun _ ↦ Module.Finite.equiv e, fun _ ↦ Module.Finite.equiv e.symm⟩

/-- Every finite Hankel submatrix of `G` has rank at most `hankelRank G`. -/
theorem hankelSubmatrix_rank_le_hankelRank {np ny : ℕ}
    (G : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ)
    [Module.Finite ℝ (hankelSpace G)] {k₁ k₂ : ℕ}
    (rowIdx : Fin k₁ → List (Fin (np + 1)) × Fin ny)
    (colIdx : Fin k₂ → List (Fin (np + 1)) × Fin (np + 1)) :
    (hankelSubmatrix G rowIdx colIdx).rank ≤ hankelRank G := by
  let ev : (List (Fin (np + 1)) → Fin ny → ℝ) →ₗ[ℝ] (Fin k₁ → ℝ) :=
    { toFun := fun ϕ i ↦ ϕ (rowIdx i).1 (rowIdx i).2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span ℝ (Set.range (hankelSubmatrix G rowIdx colIdx).col) ≤
      Submodule.map ev (hankelSpace G) := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact ⟨shift (colIdx j).1 (G (colIdx j).2), shift_mem_hankelSpace G _ _, rfl⟩
  calc (hankelSubmatrix G rowIdx colIdx).rank
      = Module.finrank ℝ (Submodule.span ℝ (Set.range (hankelSubmatrix G rowIdx colIdx).col)) :=
        Matrix.rank_eq_finrank_span_cols _
    _ ≤ Module.finrank ℝ (Submodule.map ev (hankelSpace G)) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ (hankelSpace G) := Submodule.finrank_map_le ev (hankelSpace G)

/-- Uniformly bounded rank of all finite Hankel submatrices of `G` implies `hankelSpace G` is
finite-dimensional with `hankelRank G ≤ N`. -/
theorem finite_hankelSpace_of_bdd_hankelSubmatrix {np ny : ℕ}
    (G : Fin (np + 1) → List (Fin (np + 1)) → Fin ny → ℝ) (N : ℕ)
    (hbd : ∀ (k₁ k₂ : ℕ) (rowIdx : Fin k₁ → List (Fin (np + 1)) × Fin ny)
      (colIdx : Fin k₂ → List (Fin (np + 1)) × Fin (np + 1)),
      (hankelSubmatrix G rowIdx colIdx).rank ≤ N) :
    Module.Finite ℝ (hankelSpace G) ∧ hankelRank G ≤ N := by
  classical
  let Gen : Set (List (Fin (np + 1)) → Fin ny → ℝ) :=
    {ϕ | ∃ (q : Fin (np + 1)) (β : List (Fin (np + 1))), ϕ = shift β (G q)}
  have hno : ¬ ∃ g : Fin (N + 1) → (List (Fin (np + 1)) → Fin ny → ℝ),
      (∀ j, g j ∈ Gen) ∧ LinearIndependent ℝ g := by
    rintro ⟨g, hg_mem, hg_li⟩; choose q β hqb using hg_mem
    let RowSet : Set (Fin (N + 1) → ℝ) :=
      {r | ∃ (α : List (Fin (np + 1))) (i : Fin ny), r = fun j ↦ g j α i}
    have hrow_span : Submodule.span ℝ RowSet = ⊤ :=
      span_eq_top_of_dual_eq_zero RowSet fun c hc ↦ funext fun j ↦
        (Fintype.linearIndependent_iff.mp hg_li) c (by
          ext α i
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
            hc (fun j ↦ g j α i) ⟨α, i, rfl⟩) j
    obtain ⟨s, hs_mem, hs_rank⟩ := exists_basis_rows_of_span_eq_top RowSet hrow_span
    choose α r hαr using hs_mem
    let rowIdx : Fin (N + 1) → List (Fin (np + 1)) × Fin ny := fun i ↦ (α i, r i)
    let colIdx : Fin (N + 1) → List (Fin (np + 1)) × Fin (np + 1) := fun j ↦ (β j, q j)
    have hM_eq : Matrix.of s = hankelSubmatrix G rowIdx colIdx := by
      ext i j; simp only [Matrix.of_apply, hankelSubmatrix_apply, rowIdx, colIdx]
      rw [hαr i]; dsimp only; rw [hqb j, shift_apply]
    have hlt := hbd (N + 1) (N + 1) rowIdx colIdx; rw [← hM_eq, hs_rank] at hlt; omega
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ Gen
  have hb_fin : Finite b := by
    by_contra hinf; rw [not_finite_iff_infinite] at hinf
    let emb : Fin (N + 1) ↪ b := Fin.valEmbedding.trans (Infinite.natEmbedding b)
    exact hno ⟨fun j ↦ (emb j : _), fun j ↦ hb_sub (emb j).2, hb_li.comp emb emb.injective⟩
  let := Fintype.ofFinite b
  have hb_card : Fintype.card b ≤ N := by
    by_contra hgt
    let e : Fin (N + 1) ↪ b := (Fin.castLEEmb (by omega : N + 1 ≤ Fintype.card b)).trans
      (Fintype.equivFin b).symm.toEmbedding
    exact hno ⟨fun j ↦ (e j : _), fun j ↦ hb_sub (e j).2, hb_li.comp e e.injective⟩
  have hsp_eq : hankelSpace G = Submodule.span ℝ b := by rw [hb_span, hankelSpace_def]
  have hfin : Module.Finite ℝ (hankelSpace G) := by
    rw [hsp_eq]; exact Module.Finite.span_of_finite ℝ (Set.toFinite b)
  have hrank : hankelRank G ≤ N := by
    change Module.finrank ℝ (hankelSpace G) ≤ N; rw [hsp_eq]
    exact (finrank_span_le_card b).trans ((Set.toFinset_card b) ▸ hb_card)
  exact ⟨hfin, hrank⟩

/-- Under `IsBoundedOfType ψ H`, Sontag's finite Hankel matrix rank condition holds iff
`hankelSpace (assocΨ H)` is finite-dimensional. -/
theorem finiteHankelMatrixRank_iff_finite_hankelSpace {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {H : List U → Fin ny → ℝ} (hbd : IsBoundedOfType ψ H) :
    FiniteHankelMatrixRank ψ H ↔ Module.Finite ℝ (hankelSpace (assocΨ H)) := by
  rw [finiteHankelMatrixRank_def, ← finite_hankelSpace_genSeries_iff hbd]
  exact ⟨fun ⟨_, N, hN⟩ ↦ (finite_hankelSpace_of_bdd_hankelSubmatrix (genSeries ψ H) N hN).1,
    fun hfin ↦ ⟨hbd, hankelRank (genSeries ψ H), fun _ _ rowIdx colIdx ↦
      hankelSubmatrix_rank_le_hankelRank (genSeries ψ H) rowIdx colIdx⟩⟩

/-- Characterization of `FiniteHankelMatrixRank` as `IsBoundedOfType` plus finite Hankel rank. -/
theorem finiteHankelMatrixRank_iff_bounded_and_finite_hankelSpace {np : ℕ}
    (ψ : Fin (np + 1) → U → ℝ) (H : List U → Fin ny → ℝ) :
    FiniteHankelMatrixRank ψ H ↔
      IsBoundedOfType ψ H ∧ Module.Finite ℝ (hankelSpace (assocΨ H)) :=
  ⟨fun h ↦ ⟨h.1, (finiteHankelMatrixRank_iff_finite_hankelSpace h.1).mp h⟩,
   fun ⟨hbd, hfin⟩ ↦ (finiteHankelMatrixRank_iff_finite_hankelSpace hbd).mpr hfin⟩

end GeneratingSeries

end

end Papers.arxiv_2607_03849
