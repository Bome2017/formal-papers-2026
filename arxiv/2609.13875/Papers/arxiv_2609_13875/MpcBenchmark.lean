module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Generation of
   Custom Solvers in Rust for Convex Optimization", arXiv:2609.13875v1,
   https://arxiv.org/abs/2609.13875v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2609_13875.ParameterizedConvex

/-!
# Model Predictive Control Benchmark Family and Exact Conic Canonicalizer

This module formalizes Benchmark 10 (Model Predictive Control, `article.tex` Appendix §5.4,
`\label{sec:bench_prob}`) of Hao Zhu and Joschka Boedecker, *Generation of Custom Solvers in Rust
for Convex Optimization*, `article.tex` (`arXiv:2609.13875v1`),
alongside the matrix square-root quadratic norm identity `Optimization.norm_cfcSqrt_mulVec_sq`:

1. **Finite-horizon linear-quadratic MPC**: objective `Optimization.mpcObj` using `CFC.sqrt Q`,
   `CFC.sqrt R`, and terminal penalty `0.03 * ‖x_H‖₂²`, feasible set
   `Optimization.mpcFeasibleSet` over `(x, u)`, causal linear state rollout
   `Optimization.mpcRollout` (`Optimization.eq_mpcRollout_iff`), rollout compactness
   `Optimization.isCompact_mpcFeasibleSet`, and attainment `Optimization.exists_isMinOn_mpc`.
2. **Exact error-variable Clarabel canonicalization**: `Optimization.mpcCone` and
   `Optimization.mpcCanonicalizer` lifting `(x, u)` to `(e, x, u)` with `e_t = x_t - r_t`,
   constant positive semidefinite `P` (`Optimization.posSemidef_mpcCanonicalizer_P`), `q = 0`,
   constant `A`, and `b(x̄₀, r)` affine in `(x̄₀, r)`, certified exact across all parameters in
   `Optimization.isExactFamily_mpcCanonicalizer`.
3. **Non-vacuous `H = 2` witness**: `Optimization.mpcWitness_feasible_and_optimal` with nonzero
   initial state `[0, 0, 5]ᵀ` exercising the unconstrained third state coordinate.

## Main declarations

- `Optimization.norm_cfcSqrt_mulVec_sq`.
- `Optimization.MpcDecisionSpace`, `Optimization.MpcParamSpace`, `Optimization.mpcObj`,
  `Optimization.mpcObj_def`, `Optimization.mpcObj_eq_dotProduct`, `Optimization.mpcFeasibleSet`,
  `Optimization.mpcFeasibleSet_def`, `Optimization.mem_mpcFeasibleSet_iff`.
- `Optimization.mpcRollout`, `Optimization.mpcRollout_zero`, `Optimization.mpcRollout_succ`,
  `Optimization.eq_mpcRollout_iff`, `Optimization.continuous_mpcRollout`,
  `Optimization.continuous_mpcObj`, `Optimization.isClosed_mpcFeasibleSet`,
  `Optimization.isCompact_mpcFeasibleSet`, `Optimization.exists_isMinOn_mpc`.
- `Optimization.MpcConeVarIdx`, `Optimization.MpcZeroIdx`, `Optimization.MpcPosIdx`,
  `Optimization.MpcConeSlackSpace`, `Optimization.mpcCone`, `Optimization.mpcCanonicalP`,
  `Optimization.posSemidef_mpcCanonicalP`, `Optimization.mpcCanonicalizer`,
  `Optimization.posSemidef_mpcCanonicalizer_P`, `Optimization.isExactFamily_mpcCanonicalizer`,
  `Optimization.mpcWitness_feasible_and_optimal`.

## Source correspondence

Formalizes Benchmark 10 (Model Predictive Control) in Appendix §5.4 (`\label{sec:bench_prob}`,
`article.tex`, `arXiv:2609.13875v1`) and its affine-solve-affine
canonicalization into `\label{prob:cone_qp}` (§2.1).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2609_13875

namespace Optimization

/-! ### Private Euclidean and matrix square-root helpers -/

section Helpers

private lemma withLp_prod_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 _).injective (Prod.ext h₁ h₂)

private lemma inner_euclidean_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_mulVec_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 = dotProduct v ((Mᵀ * M) *ᵥ v) := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_eq_dotProduct, WithLp.ofLp_toLp,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma isSymm_of_posSemidef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    P.IsSymm := by
  have h := hP.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma continuous_toLp_fun {ι : Type*} {X : Type*} [TopologicalSpace X]
    {f : X → ι → ℝ} (hf : ∀ i, Continuous fun x ↦ f x i) :
    Continuous fun x ↦ WithLp.toLp 2 (f x) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi hf)

private lemma isClosed_forall_eq {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (f g : ι → X → Y) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsClosed {x : X | ∀ i, f i x = g i x} := by
  rw [show {x : X | ∀ i, f i x = g i x} = ⋂ i, {x : X | f i x = g i x} by ext; simp]
  exact isClosed_iInter fun i ↦ isClosed_eq (hf i) (hg i)

private lemma continuous_mulVec_coord {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (i : m) :
    Continuous fun v : EuclideanSpace ℝ n ↦ (M *ᵥ v.ofLp) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) j)

private lemma continuous_mulVec_toLp {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    Continuous fun v : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (M *ᵥ v.ofLp) :=
  continuous_toLp_fun fun i ↦ continuous_mulVec_coord M i

end Helpers

/-! ### Benchmark 10 — Model Predictive Control -/

section ModelPredictiveControl

/-- Quadratic-form square-root norm identity for any real positive semidefinite `d × d` matrix
`M`: `‖WithLp.toLp 2 (CFC.sqrt M *ᵥ v)‖ ^ 2 = dotProduct v (M *ᵥ v)`. -/
theorem norm_cfcSqrt_mulVec_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (CFC.sqrt M *ᵥ v)‖ ^ 2 = dotProduct v (M *ᵥ v) := by
  have hsq : (CFC.sqrt M)ᵀ * CFC.sqrt M = M := by
    have hsym : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
    rw [hsym]
    exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  rw [norm_toLp_mulVec_sq, hsq]

/-- Decision variable space `(x, u)` for finite-horizon MPC of horizon `H`. -/
abbrev MpcDecisionSpace (H : ℕ) : Type :=
  WithLp 2 (PiLp 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3)) ×
    PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)))

/-- Parameter space `(x₀, r)` for finite-horizon MPC of horizon `H`. -/
abbrev MpcParamSpace (H : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin 3) × PiLp 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3)))

/-- MPC objective function (`article.tex` §5.4, line 364):
`∑ t : Fin (H + 1), ‖(CFC.sqrt Q) (x t - r t)‖₂² + ∑ t : Fin H, ‖(CFC.sqrt R) (u t)‖₂²`
`+ 0.03 * ‖x (Fin.last H)‖₂²`. -/
noncomputable def mpcObj {H : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : MpcParamSpace H) (z : MpcDecisionSpace H) : ℝ :=
  (∑ t : Fin (H + 1), ‖WithLp.toLp 2 (CFC.sqrt Q *ᵥ (z.fst t - ω.snd t).ofLp)‖ ^ 2) +
    (∑ t : Fin H, ‖WithLp.toLp 2 (CFC.sqrt R *ᵥ (z.snd t).ofLp)‖ ^ 2) +
    (3 / 100 : ℝ) * ‖z.fst (Fin.last H)‖ ^ 2

/-- Definitional formula for `Optimization.mpcObj`. -/
lemma mpcObj_def {H : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : MpcParamSpace H) (z : MpcDecisionSpace H) :
    mpcObj Q R ω z =
      (∑ t : Fin (H + 1), ‖WithLp.toLp 2 (CFC.sqrt Q *ᵥ (z.fst t - ω.snd t).ofLp)‖ ^ 2) +
        (∑ t : Fin H, ‖WithLp.toLp 2 (CFC.sqrt R *ᵥ (z.snd t).ofLp)‖ ^ 2) +
        (3 / 100 : ℝ) * ‖z.fst (Fin.last H)‖ ^ 2 := rfl

/-- When `Q` and `R` are positive semidefinite, `mpcObj Q R ω z` equals the explicit quadratic
form `∑ t, (x t - r t) ⬝ᵥ Q *ᵥ (x t - r t) + ∑ t, u t ⬝ᵥ R *ᵥ u t + 0.03 * ‖x H‖₂²`. -/
theorem mpcObj_eq_dotProduct {H : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (ω : MpcParamSpace H) (z : MpcDecisionSpace H) :
    mpcObj Q R ω z =
      (∑ t : Fin (H + 1), dotProduct (z.fst t - ω.snd t).ofLp (Q *ᵥ (z.fst t - ω.snd t).ofLp)) +
        (∑ t : Fin H, dotProduct (z.snd t).ofLp (R *ᵥ (z.snd t).ofLp)) +
        (3 / 100 : ℝ) * ‖z.fst (Fin.last H)‖ ^ 2 := by
  rw [mpcObj_def]
  simp only [norm_cfcSqrt_mulVec_sq hQ, norm_cfcSqrt_mulVec_sq hR]

/-- MPC feasible set (`article.tex` §5.4, lines 365–368): dynamics `x₀ = x̄₀` and
`x_{t+1} = A x_t + B u_t`, slew-rate bounds `|u_{t+1} - u_t| ≤ 0.35`, state bounds
`|x_{1,t}|, |x_{2,t}| ≤ 2.5`, and control bounds `|u_t| ≤ 1`. -/
def mpcFeasibleSet {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
    (ω : MpcParamSpace H) : Set (MpcDecisionSpace H) :=
  {z |
    z.fst 0 = ω.fst ∧
    (∀ t : Fin H,
      z.fst t.succ = WithLp.toLp 2 (A *ᵥ (z.fst t.castSucc).ofLp + B *ᵥ (z.snd t).ofLp)) ∧
    (∀ t₁ t₂ : Fin H, t₂.val = t₁.val + 1 → ∀ k : Fin 2, |z.snd t₂ k - z.snd t₁ k| ≤ 35 / 100) ∧
    (∀ t : Fin (H + 1), |z.fst t 0| ≤ 5 / 2 ∧ |z.fst t 1| ≤ 5 / 2) ∧
    (∀ t : Fin H, ∀ k : Fin 2, |z.snd t k| ≤ 1)}

/-- Definitional set equality for `Optimization.mpcFeasibleSet`. -/
lemma mpcFeasibleSet_def {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
    (ω : MpcParamSpace H) :
    mpcFeasibleSet A B ω =
      {z |
        z.fst 0 = ω.fst ∧
        (∀ t : Fin H,
          z.fst t.succ = WithLp.toLp 2 (A *ᵥ (z.fst t.castSucc).ofLp + B *ᵥ (z.snd t).ofLp)) ∧
        (∀ t₁ t₂ : Fin H, t₂.val = t₁.val + 1 → ∀ k : Fin 2,
          |z.snd t₂ k - z.snd t₁ k| ≤ 35 / 100) ∧
        (∀ t : Fin (H + 1), |z.fst t 0| ≤ 5 / 2 ∧ |z.fst t 1| ≤ 5 / 2) ∧
        (∀ t : Fin H, ∀ k : Fin 2, |z.snd t k| ≤ 1)} := rfl

@[simp, grind =] lemma mem_mpcFeasibleSet_iff {H : ℕ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {B : Matrix (Fin 3) (Fin 2) ℝ} {ω : MpcParamSpace H} {z : MpcDecisionSpace H} :
    z ∈ mpcFeasibleSet A B ω ↔
      z.fst 0 = ω.fst ∧
      (∀ t : Fin H,
        z.fst t.succ = WithLp.toLp 2 (A *ᵥ (z.fst t.castSucc).ofLp + B *ᵥ (z.snd t).ofLp)) ∧
      (∀ t₁ t₂ : Fin H, t₂.val = t₁.val + 1 → ∀ k : Fin 2,
        |z.snd t₂ k - z.snd t₁ k| ≤ 35 / 100) ∧
      (∀ t : Fin (H + 1), |z.fst t 0| ≤ 5 / 2 ∧ |z.fst t 1| ≤ 5 / 2) ∧
      (∀ t : Fin H, ∀ k : Fin 2, |z.snd t k| ≤ 1) := .rfl

/-- Causal finite-horizon linear state rollout `x : Fin (H + 1) → ℝ³` defined recursively from
`x₀` and control sequence `u : Fin H → ℝ²`. -/
def mpcRolloutAux {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2))) :
    ∀ k : ℕ, k ≤ H → EuclideanSpace ℝ (Fin 3)
  | 0, _ => x₀
  | k + 1, hk =>
      WithLp.toLp 2 (A *ᵥ (mpcRolloutAux A B x₀ u k (Nat.le_of_succ_le hk)).ofLp +
        B *ᵥ (u ⟨k, hk⟩).ofLp)

/-- Causal finite-horizon MPC state rollout `mpcRollout A B x₀ u : Fin (H + 1) → ℝ³`. -/
def mpcRollout {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2))) :
    PiLp 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 fun t : Fin (H + 1) ↦ mpcRolloutAux A B x₀ u t.val (Nat.lt_succ_iff.mp t.isLt)

/-- Initial-state identity `(mpcRollout A B x₀ u) 0 = x₀`. -/
@[simp, grind =] theorem mpcRollout_zero {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2))) :
    mpcRollout A B x₀ u 0 = x₀ := rfl

/-- One-step state transition identity for `Optimization.mpcRollout`. -/
@[simp, grind =] theorem mpcRollout_succ {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2))) (t : Fin H) :
    mpcRollout A B x₀ u t.succ =
      WithLp.toLp 2 (A *ᵥ (mpcRollout A B x₀ u t.castSucc).ofLp + B *ᵥ (u t).ofLp) := rfl

/-- Uniqueness of causal MPC state rollout: a state trajectory `x` satisfies `x 0 = x₀` and the
one-step linear dynamics `x t.succ = A x t.castSucc + B u t` iff `x = mpcRollout A B x₀ u`. -/
theorem eq_mpcRollout_iff {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)))
    (x : PiLp 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3))) :
    (x 0 = x₀ ∧ ∀ t : Fin H,
        x t.succ = WithLp.toLp 2 (A *ᵥ (x t.castSucc).ofLp + B *ᵥ (u t).ofLp)) ↔
      x = mpcRollout A B x₀ u := by
  refine ⟨fun ⟨hx₀, hstep⟩ ↦ ?_, fun h ↦ h ▸ ⟨mpcRollout_zero A B x₀ u, mpcRollout_succ A B x₀ u⟩⟩
  ext t j
  suffices hforall : ∀ k : ℕ, ∀ hk : k < H + 1,
      x ⟨k, hk⟩ = mpcRollout A B x₀ u ⟨k, hk⟩ from
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) (hforall t.val t.isLt)
  intro k
  induction k with
  | zero => intro hk; exact hx₀
  | succ k ih =>
    intro hk
    let t' : Fin H := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have hsucc := hstep t'
    have ht_succ : t'.succ = ⟨k + 1, hk⟩ := rfl
    have ht_cast : t'.castSucc = ⟨k, Nat.lt_succ_of_lt t'.isLt⟩ := rfl
    rw [ht_succ, ht_cast] at hsucc
    rw [hsucc, ih (Nat.lt_succ_of_lt t'.isLt)]
    exact (mpcRollout_succ A B x₀ u t').symm

private lemma continuous_mpcRolloutAux {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (hk : k ≤ H) :
    Continuous fun u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) ↦
      mpcRolloutAux A B x₀ u k hk := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hk' : k ≤ H := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hu : Continuous fun u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) ↦ u ⟨k, hk⟩ :=
      PiLp.continuous_apply 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) ⟨k, hk⟩
    refine continuous_toLp_fun fun i ↦ ?_
    change Continuous fun u ↦ (A *ᵥ (mpcRolloutAux A B x₀ u k hk').ofLp) i +
      (B *ᵥ (u ⟨k, hk⟩).ofLp) i
    exact ((continuous_mulVec_coord A i).comp hprev).add ((continuous_mulVec_coord B i).comp hu)

/-- Continuity of the causal MPC state rollout `u ↦ mpcRollout A B x₀ u`. -/
theorem continuous_mpcRollout {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (mpcRollout A B x₀ (H := H)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3))).comp
    (continuous_pi fun t ↦ continuous_mpcRolloutAux A B x₀ t.val (Nat.lt_succ_iff.mp t.isLt))

/-- Continuity of the MPC objective `z ↦ mpcObj Q R ω z`. -/
theorem continuous_mpcObj {H : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : MpcParamSpace H) : Continuous (mpcObj Q R ω) := by
  unfold mpcObj
  refine ((continuous_finsetSum _ fun t _ ↦ ?_).add
    (continuous_finsetSum _ fun t _ ↦ ?_)).add ?_
  · have hx : Continuous fun z : MpcDecisionSpace H ↦ z.fst t - ω.snd t :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3)) t).comp
        (WithLp.fstL 2 ℝ _ _).continuous).sub continuous_const
    exact ((continuous_mulVec_toLp (CFC.sqrt Q)).comp hx).norm.pow 2
  · have hu : Continuous fun z : MpcDecisionSpace H ↦ z.snd t :=
      (PiLp.continuous_apply 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) t).comp
        (WithLp.sndL 2 ℝ _ _).continuous
    exact ((continuous_mulVec_toLp (CFC.sqrt R)).comp hu).norm.pow 2
  · have hxH : Continuous fun z : MpcDecisionSpace H ↦ z.fst (Fin.last H) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3)) (Fin.last H)).comp
        (WithLp.fstL 2 ℝ _ _).continuous
    exact continuous_const.mul (hxH.norm.pow 2)

/-- The MPC feasible set `mpcFeasibleSet A B ω` is closed in `MpcDecisionSpace H`. -/
theorem isClosed_mpcFeasibleSet {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (ω : MpcParamSpace H) :
    IsClosed (mpcFeasibleSet A B ω) := by
  have hx : ∀ t : Fin (H + 1), Continuous fun z : MpcDecisionSpace H ↦ z.fst t := fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3)) t).comp
      (WithLp.fstL 2 ℝ _ _).continuous
  have hu : ∀ t : Fin H, Continuous fun z : MpcDecisionSpace H ↦ z.snd t := fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) t).comp
      (WithLp.sndL 2 ℝ _ _).continuous
  have hxc : ∀ t : Fin (H + 1), ∀ i : Fin 3, Continuous fun z : MpcDecisionSpace H ↦ z.fst t i :=
    fun t i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp (hx t)
  have huc : ∀ t : Fin H, ∀ k : Fin 2, Continuous fun z : MpcDecisionSpace H ↦ z.snd t k :=
    fun t k ↦ (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).comp (hu t)
  have h1 : IsClosed {z : MpcDecisionSpace H | z.fst 0 = ω.fst} :=
    isClosed_eq (hx 0) continuous_const
  have h2 : IsClosed {z : MpcDecisionSpace H | ∀ t : Fin H,
      z.fst t.succ = WithLp.toLp 2 (A *ᵥ (z.fst t.castSucc).ofLp + B *ᵥ (z.snd t).ofLp)} := by
    refine isClosed_forall_eq _ _ (fun t ↦ hx t.succ) fun t ↦ continuous_toLp_fun fun i ↦ ?_
    change Continuous fun z : MpcDecisionSpace H ↦
      (A *ᵥ (z.fst t.castSucc).ofLp) i + (B *ᵥ (z.snd t).ofLp) i
    exact ((continuous_mulVec_coord A i).comp (hx t.castSucc)).add
      ((continuous_mulVec_coord B i).comp (hu t))
  have h3 : IsClosed {z : MpcDecisionSpace H |
      ∀ t₁ t₂ : Fin H, t₂.val = t₁.val + 1 → ∀ k : Fin 2,
        |z.snd t₂ k - z.snd t₁ k| ≤ 35 / 100} := by
    rw [show {z : MpcDecisionSpace H |
        ∀ t₁ t₂ : Fin H, t₂.val = t₁.val + 1 → ∀ k : Fin 2,
          |z.snd t₂ k - z.snd t₁ k| ≤ 35 / 100} =
      ⋂ (t₁ : Fin H) (t₂ : Fin H) (_ : t₂.val = t₁.val + 1) (k : Fin 2),
        {z : MpcDecisionSpace H | |z.snd t₂ k - z.snd t₁ k| ≤ 35 / 100} by ext; simp]
    exact isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun k ↦ isClosed_le ((huc t₂ k).sub (huc t₁ k)).abs continuous_const
  have h4 : IsClosed {z : MpcDecisionSpace H |
      ∀ t : Fin (H + 1), |z.fst t 0| ≤ 5 / 2 ∧ |z.fst t 1| ≤ 5 / 2} := by
    rw [show {z : MpcDecisionSpace H |
        ∀ t : Fin (H + 1), |z.fst t 0| ≤ 5 / 2 ∧ |z.fst t 1| ≤ 5 / 2} =
      ⋂ t : Fin (H + 1),
        ({z : MpcDecisionSpace H | |z.fst t 0| ≤ 5 / 2} ∩
          {z : MpcDecisionSpace H | |z.fst t 1| ≤ 5 / 2}) by ext; simp]
    exact isClosed_iInter fun t ↦
      (isClosed_le (hxc t 0).abs continuous_const).inter
        (isClosed_le (hxc t 1).abs continuous_const)
  have h5 : IsClosed {z : MpcDecisionSpace H | ∀ t : Fin H, ∀ k : Fin 2, |z.snd t k| ≤ 1} := by
    rw [show {z : MpcDecisionSpace H | ∀ t : Fin H, ∀ k : Fin 2, |z.snd t k| ≤ 1} =
      ⋂ p : Fin H × Fin 2, {z : MpcDecisionSpace H | |z.snd p.1 p.2| ≤ 1} by ext; simp]
    exact isClosed_iInter fun ⟨t, k⟩ ↦ isClosed_le (huc t k).abs continuous_const
  have heq : mpcFeasibleSet A B ω =
      {z | z.fst 0 = ω.fst} ∩
      {z | ∀ t : Fin H,
        z.fst t.succ = WithLp.toLp 2 (A *ᵥ (z.fst t.castSucc).ofLp + B *ᵥ (z.snd t).ofLp)} ∩
      {z | ∀ t₁ t₂ : Fin H, t₂.val = t₁.val + 1 → ∀ k : Fin 2,
        |z.snd t₂ k - z.snd t₁ k| ≤ 35 / 100} ∩
      {z | ∀ t : Fin (H + 1), |z.fst t 0| ≤ 5 / 2 ∧ |z.fst t 1| ≤ 5 / 2} ∩
      {z | ∀ t : Fin H, ∀ k : Fin 2, |z.snd t k| ≤ 1} := by
    ext z; simp [mem_mpcFeasibleSet_iff, and_assoc]
  rw [heq]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma isCompact_mpcControlBox (H : ℕ) :
    IsCompact {u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) |
      ∀ t : Fin H, ∀ k : Fin 2, |u t k| ≤ 1} := by
  let e : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) ≃ₜ
      (Fin H → (Fin 2 → ℝ)) :=
    (PiLp.homeomorph 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2))).trans
      (Homeomorph.piCongrRight fun _ ↦ PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ))
  have himg : {u : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) |
      ∀ t : Fin H, ∀ k : Fin 2, |u t k| ≤ 1} =
      e.symm '' (Set.pi Set.univ fun _ : Fin H ↦
        Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Icc, ← abs_le]
    refine ⟨fun hu ↦ ⟨e u, hu, e.symm_apply_apply u⟩, fun ⟨v, hv, hvu⟩ t k ↦ ?_⟩
    rw [← hvu]; exact hv t k
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    e.symm.continuous

/-- The MPC feasible set `mpcFeasibleSet A B ω` is compact, since every feasible trajectory
is the continuous image `(mpcRollout A B ω.fst u, u)` of a control sequence in the compact box
`[-1, 1]^{H × 2}` even though the third state coordinate `x t 2` has no explicit box bound. -/
theorem isCompact_mpcFeasibleSet {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (ω : MpcParamSpace H) :
    IsCompact (mpcFeasibleSet A B ω) := by
  let liftRollout : PiLp 2 (fun _ : Fin H ↦ EuclideanSpace ℝ (Fin 2)) → MpcDecisionSpace H :=
    fun u ↦ WithLp.toLp 2 (mpcRollout A B ω.fst u, u)
  have hcont : Continuous liftRollout :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_mpcRollout A B ω.fst).prodMk continuous_id)
  have hsub : mpcFeasibleSet A B ω ⊆
      liftRollout '' {u | ∀ t : Fin H, ∀ k : Fin 2, |u t k| ≤ 1} := by
    intro z hz
    rw [mem_mpcFeasibleSet_iff] at hz
    have hroll : z.fst = mpcRollout A B ω.fst z.snd :=
      (eq_mpcRollout_iff A B ω.fst z.snd z.fst).mp ⟨hz.1, hz.2.1⟩
    exact ⟨z.snd, hz.2.2.2.2, withLp_prod_ext hroll.symm rfl⟩
  exact ((isCompact_mpcControlBox H).image hcont).of_isClosed_subset
    (isClosed_mpcFeasibleSet A B ω) hsub

/-- Every nonempty MPC feasible set attains a global minimizer of `mpcObj Q R ω`. -/
theorem exists_isMinOn_mpc {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (ω : MpcParamSpace H) (hne : (mpcFeasibleSet A B ω).Nonempty) :
    ∃ z ∈ mpcFeasibleSet A B ω, IsMinOn (mpcObj Q R ω) (mpcFeasibleSet A B ω) z :=
  (isCompact_mpcFeasibleSet A B ω).exists_isMinOn hne (continuous_mpcObj Q R ω).continuousOn

/-- Canonical variable index type for MPC: tracking error `e`, state `x`, and control `u`. -/
abbrev MpcConeVarIdx (H : ℕ) : Type :=
  (Fin (H + 1) × Fin 3) ⊕ ((Fin (H + 1) × Fin 3) ⊕ (Fin H × Fin 2))

/-- Zero-cone index type for MPC equality constraints. -/
abbrev MpcZeroIdx (H : ℕ) : Type :=
  (Fin (H + 1) × Fin 3) ⊕ (Fin 3 ⊕ (Fin H × Fin 3))

/-- Nonnegative-cone index type for MPC inequality constraints: slew-rate bounds
`±(u_{t+1} - u_t) ≤ 0.35`, state coordinate bounds `±x_{k,t} ≤ 2.5` (`k = 0, 1`), and
control bounds `±u_{t,k} ≤ 1`. -/
abbrev MpcPosIdx (H : ℕ) : Type :=
  (Fin H × Fin H × Fin 2 × Bool) ⊕
    ((Fin (H + 1) × Fin 2 × Bool) ⊕ (Fin H × Fin 2 × Bool))

/-- Slack space for the canonicalized MPC cone QP. -/
abbrev MpcConeSlackSpace (H : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (MpcZeroIdx H) × EuclideanSpace ℝ (MpcPosIdx H))

/-- Product proper cone `{0} × ℝ₊` for the canonicalized MPC cone QP. -/
noncomputable def mpcCone (H : ℕ) : ProperCone ℝ (MpcConeSlackSpace H) :=
  (⊥ : ProperCone ℝ (EuclideanSpace ℝ (MpcZeroIdx H))).prodLp
    (ProperCone.nonnegOrthant (MpcPosIdx H))

/-- Tracking-error quadratic block `diag(2Q)` of `mpcCanonicalP`. -/
def mpcCanonicalPE (H : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin (H + 1) × Fin 3) (Fin (H + 1) × Fin 3) ℝ :=
  Matrix.of fun x y ↦ if x.1 = y.1 then 2 * Q x.2 y.2 else 0

/-- Terminal-state quadratic block `2 · 0.03 · I₃` at `t = H` of `mpcCanonicalP`. -/
noncomputable def mpcCanonicalPX (H : ℕ) :
    Matrix (Fin (H + 1) × Fin 3) (Fin (H + 1) × Fin 3) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = Fin.last H ∧ y.1 = Fin.last H ∧ x.2 = y.2 then (6 / 100 : ℝ) else 0

/-- Control-effort quadratic block `diag(2R)` of `mpcCanonicalP`. -/
def mpcCanonicalPU (H : ℕ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin H × Fin 2) (Fin H × Fin 2) ℝ :=
  Matrix.of fun x y ↦ if x.1 = y.1 then 2 * R x.2 y.2 else 0

/-- Constant quadratic objective matrix `P` of the canonicalized MPC cone QP:
`diag(2Q, 2·0.03·e₃e₃ᵀ on x_H, 2R)` acting on `(e, x, u)`. -/
noncomputable def mpcCanonicalP (H : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (MpcConeVarIdx H) (MpcConeVarIdx H) ℝ :=
  Matrix.fromBlocks (mpcCanonicalPE H Q) 0 0
    (Matrix.fromBlocks (mpcCanonicalPX H) 0 0 (mpcCanonicalPU H R))

private lemma mpcCanonicalP_isSymm (H : ℕ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (mpcCanonicalP H Q R).IsSymm := by
  rw [mpcCanonicalP, Matrix.isSymm_fromBlocks_iff]
  refine ⟨?_, rfl, rfl, (Matrix.isSymm_fromBlocks_iff).mpr ⟨?_, rfl, rfl, ?_⟩⟩
  · ext ⟨t₁, a⟩ ⟨t₂, b⟩
    simp only [Matrix.transpose_apply, mpcCanonicalPE, Matrix.of_apply]
    by_cases ht : t₂ = t₁
    · subst ht; simp [hQ.apply a b]
    · simp [ht, Ne.symm ht]
  · ext ⟨t₁, a⟩ ⟨t₂, b⟩
    simp only [Matrix.transpose_apply, mpcCanonicalPX, Matrix.of_apply]
    by_cases h1 : t₁ = Fin.last H <;> by_cases h2 : t₂ = Fin.last H <;>
      by_cases hab : a = b <;> simp [h1, h2, hab, eq_comm]
  · ext ⟨t₁, a⟩ ⟨t₂, b⟩
    simp only [Matrix.transpose_apply, mpcCanonicalPU, Matrix.of_apply]
    by_cases ht : t₂ = t₁
    · subst ht; simp [hR.apply a b]
    · simp [ht, Ne.symm ht]

private lemma mpcCanonicalP_dotProduct_mulVec (H : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (v : MpcConeVarIdx H → ℝ) :
    dotProduct v (mpcCanonicalP H Q R *ᵥ v) =
      (∑ t : Fin (H + 1), 2 * dotProduct (fun a ↦ v (Sum.inl (t, a)))
        (Q *ᵥ fun a ↦ v (Sum.inl (t, a)))) +
      (6 / 100 : ℝ) * ∑ a : Fin 3, v (Sum.inr (Sum.inl (Fin.last H, a))) ^ 2 +
      (∑ t : Fin H, 2 * dotProduct (fun a ↦ v (Sum.inr (Sum.inr (t, a))))
        (R *ᵥ fun a ↦ v (Sum.inr (Sum.inr (t, a))))) := by
  rw [mpcCanonicalP, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hE : (∑ x : Fin (H + 1) × Fin 3, v (Sum.inl x) *
      (mpcCanonicalPE H Q *ᵥ (v ∘ Sum.inl)) x) =
      ∑ t : Fin (H + 1), 2 * dotProduct (fun a ↦ v (Sum.inl (t, a)))
        (Q *ᵥ fun a ↦ v (Sum.inl (t, a))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mpcCanonicalPE, Matrix.of_apply, Function.comp_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t₁]
    · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    · intro t₂ _ ht₂
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Ne.symm ht₂]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hX : (∑ x : Fin (H + 1) × Fin 3, v (Sum.inr (Sum.inl x)) *
      (mpcCanonicalPX H *ᵥ ((v ∘ Sum.inr) ∘ Sum.inl)) x) =
      (6 / 100 : ℝ) * ∑ a : Fin 3, v (Sum.inr (Sum.inl (Fin.last H, a))) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_eq_single (Fin.last H)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, mpcCanonicalPX, Matrix.of_apply, Function.comp_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (Fin.last H), Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hb; simp [hb.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro t₂ _ ht₂
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ht₂]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro t₁ _ ht₁
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [Matrix.mulVec, dotProduct, mpcCanonicalPX, ht₁]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hU : (∑ x : Fin H × Fin 2, v (Sum.inr (Sum.inr x)) *
      (mpcCanonicalPU H R *ᵥ ((v ∘ Sum.inr) ∘ Sum.inr)) x) =
      ∑ t : Fin H, 2 * dotProduct (fun a ↦ v (Sum.inr (Sum.inr (t, a))))
        (R *ᵥ fun a ↦ v (Sum.inr (Sum.inr (t, a)))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [mpcCanonicalPU, Matrix.of_apply, Function.comp_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t₁]
    · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    · intro t₂ _ ht₂
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Ne.symm ht₂]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hE, hX, hU]
  ring

/-- Positive semidefiniteness of `mpcCanonicalP H Q R` when `Q` and `R` are positive
semidefinite. -/
theorem posSemidef_mpcCanonicalP (H : ℕ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (mpcCanonicalP H Q R).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (mpcCanonicalP_isSymm H (isSymm_of_posSemidef hQ) (isSymm_of_posSemidef hR)))
    fun v ↦ ?_
  simp only [star_trivial, mpcCanonicalP_dotProduct_mulVec]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · refine Finset.sum_nonneg fun t _ ↦ mul_nonneg zero_le_two ?_
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (fun a ↦ v (Sum.inl (t, a)))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
  · refine Finset.sum_nonneg fun t _ ↦ mul_nonneg zero_le_two ?_
    simpa only [star_trivial] using
      hR.dotProduct_mulVec_nonneg (fun a ↦ v (Sum.inr (Sum.inr (t, a))))

/-- Constraint linear operator `A` of the canonicalized MPC cone QP. -/
noncomputable def mpcCanonicalA (H : ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) :
    EuclideanSpace ℝ (MpcConeVarIdx H) →L[ℝ] MpcConeSlackSpace H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun xt ↦
        WithLp.toLp 2
          (WithLp.toLp 2 fun idx : MpcZeroIdx H ↦ match idx with
            | Sum.inl (t, i) => xt.ofLp (Sum.inr (Sum.inl (t, i))) - xt.ofLp (Sum.inl (t, i))
            | Sum.inr (Sum.inl i) => xt.ofLp (Sum.inr (Sum.inl (0, i)))
            | Sum.inr (Sum.inr (t, i)) =>
                xt.ofLp (Sum.inr (Sum.inl (t.succ, i))) -
                  (∑ j : Fin 3, A i j * xt.ofLp (Sum.inr (Sum.inl (t.castSucc, j)))) -
                  (∑ k : Fin 2, B i k * xt.ofLp (Sum.inr (Sum.inr (t, k)))),
           WithLp.toLp 2 fun idx : MpcPosIdx H ↦ match idx with
            | Sum.inl (t₁, t₂, k, b) =>
                if t₂.val = t₁.val + 1 then
                  if b then xt.ofLp (Sum.inr (Sum.inr (t₂, k))) -
                      xt.ofLp (Sum.inr (Sum.inr (t₁, k)))
                  else xt.ofLp (Sum.inr (Sum.inr (t₁, k))) -
                      xt.ofLp (Sum.inr (Sum.inr (t₂, k)))
                else 0
            | Sum.inr (Sum.inl (t, k, b)) =>
                if b then xt.ofLp (Sum.inr (Sum.inl (t, Fin.castLT k (by omega))))
                else -xt.ofLp (Sum.inr (Sum.inl (t, Fin.castLT k (by omega))))
            | Sum.inr (Sum.inr (t, k, b)) =>
                if b then xt.ofLp (Sum.inr (Sum.inr (t, k)))
                else -xt.ofLp (Sum.inr (Sum.inr (t, k))))
      map_add' := fun u v ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp only [WithLp.add_fst, WithLp.toLp_fst, WithLp.ofLp_toLp, PiLp.add_apply]
          rcases idx with ⟨t, i⟩ | i | ⟨t, i⟩
          · ring
          · rfl
          · simp only [mul_add, Finset.sum_add_distrib]; ring
        · simp only [WithLp.add_snd, WithLp.toLp_snd, WithLp.ofLp_toLp, PiLp.add_apply]
          rcases idx with ⟨t₁, t₂, k, b⟩ | ⟨t, k, b⟩ | ⟨t, k, b⟩
          · by_cases h1 : t₂.val = t₁.val + 1 <;> cases b <;> simp [h1] <;> ring
          · cases b <;> simp; ring
          · cases b <;> simp; ring
      map_smul' := fun r u ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
          (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
        · simp only [WithLp.smul_fst, WithLp.toLp_fst, WithLp.ofLp_toLp, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          rcases idx with ⟨t, i⟩ | i | ⟨t, i⟩
          · ring
          · rfl
          · simp only [mul_left_comm, ← Finset.mul_sum]; ring
        · simp only [WithLp.smul_snd, WithLp.toLp_snd, WithLp.ofLp_toLp, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          rcases idx with ⟨t₁, t₂, k, b⟩ | ⟨t, k, b⟩ | ⟨t, k, b⟩
          · by_cases h1 : t₂.val = t₁.val + 1 <;> cases b <;> simp [h1] <;> ring
          · cases b <;> simp
          · cases b <;> simp }

/-- Parameter-affine right-hand side map `b(x̄₀, r)` of the canonicalized MPC cone QP. -/
noncomputable def mpcCanonicalB (H : ℕ) :
    MpcParamSpace H →ᵃ[ℝ] MpcConeSlackSpace H where
  toFun ω :=
    WithLp.toLp 2
      (WithLp.toLp 2 fun idx : MpcZeroIdx H ↦ match idx with
        | Sum.inl (t, i) => ω.snd t i
        | Sum.inr (Sum.inl i) => ω.fst i
        | Sum.inr (Sum.inr _) => 0,
       WithLp.toLp 2 fun idx : MpcPosIdx H ↦ match idx with
        | Sum.inl (t₁, t₂, _, _) => if t₂.val = t₁.val + 1 then (35 / 100 : ℝ) else 0
        | Sum.inr (Sum.inl _) => (5 / 2 : ℝ)
        | Sum.inr (Sum.inr _) => (1 : ℝ))
  linear :=
    { toFun := fun ω ↦
        WithLp.toLp 2
          (WithLp.toLp 2 fun idx : MpcZeroIdx H ↦ match idx with
            | Sum.inl (t, i) => ω.snd t i
            | Sum.inr (Sum.inl i) => ω.fst i
            | Sum.inr (Sum.inr _) => 0,
           0)
      map_add' := fun u v ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_)) (by simp)
        rcases idx with ⟨t, i⟩ | i | ⟨t, i⟩ <;> simp
      map_smul' := fun r u ↦ by
        refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_)) (by simp)
        rcases idx with ⟨t, i⟩ | i | ⟨t, i⟩ <;> simp }
  map_vadd' p v := by
    refine withLp_prod_ext (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
      (WithLp.ofLp_injective 2 (funext fun idx ↦ ?_))
    · rcases idx with ⟨t, i⟩ | i | ⟨t, i⟩ <;> simp
    · rcases idx with ⟨t₁, t₂, k, b⟩ | ⟨t, k, b⟩ | ⟨t, k, b⟩ <;> simp

/-- Affine extraction map `(e, x, u) ↦ (x, u)` for the canonicalized MPC cone QP. -/
noncomputable def mpcExtract (H : ℕ) :
    EuclideanSpace ℝ (MpcConeVarIdx H) →ᵃ[ℝ] MpcDecisionSpace H :=
  LinearMap.toAffineMap
    { toFun := fun xt ↦
        WithLp.toLp 2
          (WithLp.toLp 2 (fun t : Fin (H + 1) ↦
            WithLp.toLp 2 (fun i : Fin 3 ↦ xt.ofLp (Sum.inr (Sum.inl (t, i))))),
           WithLp.toLp 2 (fun t : Fin H ↦
            WithLp.toLp 2 (fun k : Fin 2 ↦ xt.ofLp (Sum.inr (Sum.inr (t, k))))))
      map_add' := fun u v ↦
        (WithLp.equiv 2 _).injective (Prod.ext (by ext t i; rfl) (by ext t k; rfl))
      map_smul' := fun r u ↦
        (WithLp.equiv 2 _).injective (Prod.ext (by ext t i; rfl) (by ext t k; rfl)) }

/-- Exact affine canonicalizer for Benchmark 10 (Model Predictive Control, `article.tex` §5.4)
with tracking-error lifting `e_t = x_t - r_t`, constant PSD `P`, `q = 0`, constant `A`, and
right-hand side `b(x̄₀, r)` affine in `(x̄₀, r)`. -/
noncomputable def mpcCanonicalizer (H : ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) :
    AffineCanonicalizer (MpcParamSpace H) (MpcDecisionSpace H)
      (MpcConeVarIdx H) (MpcConeSlackSpace H) where
  paramMap := QuadraticConeProgram.mkAffineMap
    (AffineMap.const ℝ _ (mpcCanonicalP H Q R))
    (AffineMap.const ℝ _ 0)
    (AffineMap.const ℝ _ (mpcCanonicalA H A B))
    (mpcCanonicalB H)
  extract := mpcExtract H
  lift ω z := WithLp.toLp 2 fun idx : MpcConeVarIdx H ↦ match idx with
    | Sum.inl (t, i) => (z.fst t - ω.snd t) i
    | Sum.inr (Sum.inl (t, i)) => z.fst t i
    | Sum.inr (Sum.inr (t, k)) => z.snd t k

/-- Positive semidefiniteness of the canonical `P` matrix in `Optimization.mpcCanonicalizer` when
`Q` and `R` are positive semidefinite. -/
theorem posSemidef_mpcCanonicalizer_P {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (ω : MpcParamSpace H) :
    ((mpcCanonicalizer H A B Q R).paramMap ω).P.PosSemidef :=
  posSemidef_mpcCanonicalP H hQ hR

private lemma evalObj_mpcCanonicalizer {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 2) (Fin 2) ℝ) (ω : MpcParamSpace H)
    (xt : EuclideanSpace ℝ (MpcConeVarIdx H)) :
    ((mpcCanonicalizer H A B Q R).paramMap ω).evalObj xt =
      (∑ t : Fin (H + 1), dotProduct (fun a ↦ xt.ofLp (Sum.inl (t, a)))
        (Q *ᵥ fun a ↦ xt.ofLp (Sum.inl (t, a)))) +
      (∑ t : Fin H, dotProduct (fun a ↦ xt.ofLp (Sum.inr (Sum.inr (t, a))))
        (R *ᵥ fun a ↦ xt.ofLp (Sum.inr (Sum.inr (t, a))))) +
      (3 / 100 : ℝ) * ∑ a : Fin 3, xt.ofLp (Sum.inr (Sum.inl (Fin.last H, a))) ^ 2 := by
  rw [QuadraticConeProgram.evalObj_eq_dotProduct]
  dsimp [mpcCanonicalizer]
  simp only [zero_dotProduct, add_zero, mpcCanonicalP_dotProduct_mulVec]
  have hhalf1 : (1 / 2 : ℝ) * ∑ t : Fin (H + 1), 2 * dotProduct
      (fun a ↦ xt.ofLp (Sum.inl (t, a))) (Q *ᵥ fun a ↦ xt.ofLp (Sum.inl (t, a))) =
      ∑ t : Fin (H + 1), dotProduct (fun a ↦ xt.ofLp (Sum.inl (t, a)))
        (Q *ᵥ fun a ↦ xt.ofLp (Sum.inl (t, a))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hhalf2 : (1 / 2 : ℝ) * ∑ t : Fin H, 2 * dotProduct
      (fun a ↦ xt.ofLp (Sum.inr (Sum.inr (t, a))))
      (R *ᵥ fun a ↦ xt.ofLp (Sum.inr (Sum.inr (t, a)))) =
      ∑ t : Fin H, dotProduct (fun a ↦ xt.ofLp (Sum.inr (Sum.inr (t, a))))
        (R *ᵥ fun a ↦ xt.ofLp (Sum.inr (Sum.inr (t, a)))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [mul_add, mul_add, hhalf1, hhalf2]
  ring

/-- `Optimization.mpcCanonicalizer` is an exact affine canonicalizer across the entire
parameter space `(x̄₀, r) : MpcParamSpace H` whenever `Q` and `R` are positive semidefinite. -/
theorem isExactFamily_mpcCanonicalizer {H : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 2) ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (mpcCanonicalizer H A B Q R).IsExactFamily (mpcCone H)
      (mpcFeasibleSet A B) (mpcObj Q R) := by
  intro ω
  rw [AffineCanonicalizer.isExactAt_iff, ConeQPReduction.isExact_iff]
  refine ⟨fun xt hxt ↦ ?_, fun z hz ↦ ?_⟩
  · rw [AffineCanonicalizer.toReduction_program, QuadraticConeProgram.mem_feasibleSet_iff,
      mpcCone, ProperCone.mem_prodLp_iff, ClosedSubmodule.mem_bot,
      ProperCone.mem_nonnegOrthant_iff] at hxt
    obtain ⟨heq_zero, hineq⟩ := hxt
    have hz_eq : ∀ idx : MpcZeroIdx H,
        ((mpcCanonicalB H ω).fst.ofLp idx - (mpcCanonicalA H A B xt).fst.ofLp idx) = 0 := by
      intro idx
      have hidx := congrArg (fun v : EuclideanSpace ℝ (MpcZeroIdx H) ↦ v.ofLp idx) heq_zero
      dsimp [mpcCanonicalizer] at hidx
      simpa [WithLp.sub_fst] using hidx
    have herr : ∀ t : Fin (H + 1), ∀ i : Fin 3,
        xt.ofLp (Sum.inl (t, i)) = xt.ofLp (Sum.inr (Sum.inl (t, i))) - ω.snd t i := by
      intro t i; have h0 := hz_eq (Sum.inl (t, i))
      dsimp [mpcCanonicalB, mpcCanonicalA] at h0; linarith
    have hx0 : ∀ i : Fin 3, xt.ofLp (Sum.inr (Sum.inl (0, i))) = ω.fst i := by
      intro i; have h0 := hz_eq (Sum.inr (Sum.inl i))
      dsimp [mpcCanonicalB, mpcCanonicalA] at h0; linarith
    have hdyn : ∀ t : Fin H, ∀ i : Fin 3,
        xt.ofLp (Sum.inr (Sum.inl (t.succ, i))) =
          (∑ j : Fin 3, A i j * xt.ofLp (Sum.inr (Sum.inl (t.castSucc, j)))) +
            (∑ k : Fin 2, B i k * xt.ofLp (Sum.inr (Sum.inr (t, k)))) := by
      intro t i; have h0 := hz_eq (Sum.inr (Sum.inr (t, i)))
      dsimp [mpcCanonicalB, mpcCanonicalA] at h0; linarith
    refine ⟨?_, ?_⟩
    · rw [AffineCanonicalizer.toReduction_extract, mem_mpcFeasibleSet_iff]
      dsimp [mpcCanonicalizer, mpcExtract]
      refine ⟨by ext i; exact hx0 i, fun t ↦ by ext i; exact hdyn t i,
        fun t₁ t₂ ht k ↦ ?_, fun t ↦ ⟨?_, ?_⟩, fun t k ↦ ?_⟩
      · have hp := hineq (Sum.inl (t₁, t₂, k, true))
        have hm := hineq (Sum.inl (t₁, t₂, k, false))
        simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hp hm
        dsimp [mpcCanonicalizer, mpcCanonicalB, mpcCanonicalA] at hp hm
        simp only [ht, ite_true] at hp hm
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · have hp := hineq (Sum.inr (Sum.inl (t, 0, true)))
        have hm := hineq (Sum.inr (Sum.inl (t, 0, false)))
        simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hp hm
        dsimp [mpcCanonicalizer, mpcCanonicalB, mpcCanonicalA] at hp hm
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · have hp := hineq (Sum.inr (Sum.inl (t, 1, true)))
        have hm := hineq (Sum.inr (Sum.inl (t, 1, false)))
        simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hp hm
        dsimp [mpcCanonicalizer, mpcCanonicalB, mpcCanonicalA] at hp hm
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · have hp := hineq (Sum.inr (Sum.inr (t, k, true)))
        have hm := hineq (Sum.inr (Sum.inr (t, k, false)))
        simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply] at hp hm
        dsimp [mpcCanonicalizer, mpcCanonicalB, mpcCanonicalA] at hp hm
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_program,
        mpcObj_eq_dotProduct hQ hR, evalObj_mpcCanonicalizer]
      have hx_err : ∀ t : Fin (H + 1),
          (((mpcCanonicalizer H A B Q R).extract xt).fst t - ω.snd t).ofLp =
            fun a ↦ xt.ofLp (Sum.inl (t, a)) := fun t ↦ by
        ext a; dsimp [mpcCanonicalizer, mpcExtract]; exact (herr t a).symm
      have hu_eq : ∀ t : Fin H,
          (((mpcCanonicalizer H A B Q R).extract xt).snd t).ofLp =
            fun a ↦ xt.ofLp (Sum.inr (Sum.inr (t, a))) := fun _ ↦ rfl
      have hlast_norm : ‖((mpcCanonicalizer H A B Q R).extract xt).fst (Fin.last H)‖ ^ 2 =
          ∑ a : Fin 3, xt.ofLp (Sum.inr (Sum.inl (Fin.last H, a))) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; rfl
      simp_rw [hx_err, hu_eq, hlast_norm]; exact le_rfl
  · rw [mem_mpcFeasibleSet_iff] at hz
    obtain ⟨hx0, hdyn, hslew, hxbox, hubox⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        QuadraticConeProgram.mem_feasibleSet_iff, mpcCone, ProperCone.mem_prodLp_iff,
        ClosedSubmodule.mem_bot, ProperCone.mem_nonnegOrthant_iff]
      refine ⟨?_, fun idx ↦ ?_⟩
      · ext idx
        simp only [WithLp.sub_fst, WithLp.ofLp_sub, Pi.sub_apply, PiLp.zero_apply]
        dsimp [mpcCanonicalizer, mpcCanonicalB, mpcCanonicalA]
        rcases idx with ⟨t, i⟩ | i | ⟨t, i⟩
        · ring
        · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hx0; linarith
        · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (hdyn t)
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hi
          linarith
      · simp only [WithLp.sub_snd, WithLp.ofLp_sub, Pi.sub_apply]
        dsimp [mpcCanonicalizer, mpcCanonicalB, mpcCanonicalA]
        rcases idx with ⟨t₁, t₂, k, b⟩ | ⟨t, k, b⟩ | ⟨t, k, b⟩
        · by_cases ht : t₂.val = t₁.val + 1
          · have hbd := abs_le.mp (hslew t₁ t₂ ht k)
            cases b <;> simp [ht] <;> linarith [hbd.1, hbd.2]
          · simp [ht]
        · fin_cases k
          · have hbd := abs_le.mp (hxbox t).1
            cases b <;> dsimp <;> linarith [hbd.1, hbd.2]
          · have hbd := abs_le.mp (hxbox t).2
            cases b <;> dsimp <;> linarith [hbd.1, hbd.2]
        · have hbd := abs_le.mp (hubox t k)
          cases b <;> dsimp <;> linarith [hbd.1, hbd.2]
    · rw [AffineCanonicalizer.toReduction_extract, AffineCanonicalizer.toReduction_lift]
      dsimp [mpcCanonicalizer, mpcExtract]
      exact withLp_prod_ext (by ext t i; rfl) (by ext t k; rfl)
    · rw [AffineCanonicalizer.toReduction_program, AffineCanonicalizer.toReduction_lift,
        evalObj_mpcCanonicalizer, mpcObj_eq_dotProduct hQ hR]
      rw [EuclideanSpace.real_norm_sq_eq]
      dsimp [mpcCanonicalizer]
      rfl

/-- Concrete `H = 2` Model Predictive Control witness with `A = I`, `B = [I₂; 0]`, `Q = I₃`,
`R = I₂`, nonzero initial state `x̄₀ = [0, 0, 5]ᵀ` (so the unconstrained third state coordinate
`x_{t,2} = 5 > 2.5` at all times), and reference `r ≡ x̄₀`, where `(x̄₀, 0)` is feasible and
globally optimal in both `mpcFeasibleSet` and the canonicalized cone QP. -/
theorem mpcWitness_feasible_and_optimal :
    let H : ℕ := 2
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i k ↦
      if i.val = k.val then 1 else 0
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 5]
    let r : PiLp 2 (fun _ : Fin (H + 1) ↦ EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 fun _ ↦ x₀
    let ω : MpcParamSpace H := WithLp.toLp 2 (x₀, r)
    let zStar : MpcDecisionSpace H := WithLp.toLp 2 (r, 0)
    zStar ∈ mpcFeasibleSet A B ω ∧
      IsMinOn (mpcObj Q R ω) (mpcFeasibleSet A B ω) zStar ∧
      ((mpcCanonicalizer H A B Q R).paramMap ω).IsOptimal (mpcCone H)
        ((mpcCanonicalizer H A B Q R).lift ω zStar) := by
  intro H A B Q R x₀ r ω zStar
  have hQ : Q.PosSemidef := Matrix.PosSemidef.one
  have hR : R.PosSemidef := Matrix.PosSemidef.one
  have hfeas : zStar ∈ mpcFeasibleSet A B ω := by
    rw [mem_mpcFeasibleSet_iff]
    refine ⟨rfl, fun t ↦ ?_, fun _ _ _ k ↦ by simp [zStar]; norm_num,
      fun t ↦ by simp [zStar, r, x₀]; norm_num, fun t k ↦ by simp [zStar]⟩
    ext i
    simp [zStar, r, x₀, A, B]
  have hmin : IsMinOn (mpcObj Q R ω) (mpcFeasibleSet A B ω) zStar := by
    intro y hy
    rw [mem_mpcFeasibleSet_iff] at hy
    have hz0 : y.fst 0 2 = 5 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hy.1
      simpa [ω, x₀] using h0
    have hz1 : y.fst 1 2 = 5 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (hy.2.1 0)
      simpa [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hz0] using h1
    have hz2 : y.fst (Fin.last H) 2 = 5 := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (hy.2.1 1)
      rw [show (Fin.last H : Fin 3) = 2 from rfl]
      simpa [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hz1] using h2
    change mpcObj Q R ω zStar ≤ mpcObj Q R ω y
    rw [mpcObj_eq_dotProduct hQ hR, mpcObj_eq_dotProduct hQ hR]
    have hstar : (∑ t : Fin (H + 1), dotProduct (zStar.fst t - ω.snd t).ofLp
          (Q *ᵥ (zStar.fst t - ω.snd t).ofLp)) +
        (∑ t : Fin H, dotProduct (zStar.snd t).ofLp (R *ᵥ (zStar.snd t).ofLp)) +
        (3 / 100 : ℝ) * ‖zStar.fst (Fin.last H)‖ ^ 2 =
        (3 / 100 : ℝ) * 25 := by
      simp only [zStar, ω, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, sub_self,
        WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero,
        PiLp.zero_apply, zero_add, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, r, x₀]
      norm_num
    rw [hstar]
    have hq_nn : 0 ≤ ∑ t : Fin (H + 1), dotProduct (y.fst t - ω.snd t).ofLp
        (Q *ᵥ (y.fst t - ω.snd t).ofLp) := Finset.sum_nonneg fun t _ ↦ by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (y.fst t - ω.snd t).ofLp
    have hr_nn : 0 ≤ ∑ t : Fin H, dotProduct (y.snd t).ofLp (R *ᵥ (y.snd t).ofLp) :=
      Finset.sum_nonneg fun t _ ↦ by
        simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (y.snd t).ofLp
    have hlast_ge : (25 : ℝ) ≤ ‖y.fst (Fin.last H)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hz2]
      nlinarith [sq_nonneg (y.fst (Fin.last H) 0), sq_nonneg (y.fst (Fin.last H) 1)]
    linarith
  exact ⟨hfeas, hmin,
    (isExactFamily_mpcCanonicalizer A B hQ hR).isOptimal_lift_of_isMinOn hfeas hmin⟩

end ModelPredictiveControl

end Optimization

end Papers.arxiv_2609_13875
