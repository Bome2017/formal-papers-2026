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

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2607_03849.Preliminaries

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# State-Space Representations, State-Linear Systems, and Realization Theory

Formalizes general discrete-time state-space representations (SSRs), state-output (SO) systems,
state-linear systems (SLSs), SSR/SLS isomorphisms, Hankel spaces and Hankel rank, and the minimal
realization and reachability/observability matrix rank results.

## Main declarations

- `Papers.arxiv_2607_03849.SSR`: general discrete-time state-space representation `(f, B, h)`
  with rollout `SSR.state`, response `SSR.output`, span-reachability, affine-reachability, and
  observability.
- `Papers.arxiv_2607_03849.SLS`: state-linear system `({A_u}, B, C)` with realization,
  minimality, and linear isomorphism.
- `Papers.arxiv_2607_03849.hankelSpace`, `Papers.arxiv_2607_03849.hankelRank`: shifted
  input-output Hankel space and its finite-dimensional rank.
- `Papers.arxiv_2607_03849.realizes_sls_iff_finite_hankelSpace`,
  `Papers.arxiv_2607_03849.minimal_sls_dim_eq_hankelRank`,
  `Papers.arxiv_2607_03849.minimal_sls_isomorphic`,
  `Papers.arxiv_2607_03849.isMinimal_sls_iff`: SLS realization and minimality characterization.
- `Papers.arxiv_2607_03849.exists_reachObs_matrices`: full-rank reachability and
  observability matrices `R` and `O` of a minimal SLS realization.

## Source correspondence

Corresponds to Section 2.1 and Section 2.2 (`\label{sect:real}`, Theorem 2.1
`\label{theo:real1}`, Lemma 2.2 `\label{theo:real2}`) of `arXiv:2607.03849`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. General State-Space Representations -/

/-- General discrete-time state-space representation `x(t+1) = f(x(t), u(t))`, `x(0) ∈ B`,
`y(t) = h(x(t), u(t))` over input alphabet `U`, state dimension `n`, output dimension `ny`, and
initial-state index type `J`. -/
@[ext]
structure SSR (U : Type*) (n ny : ℕ) (J : Type*) where
  /-- State-transition map `f : ℝ^n × U → ℝ^n`. -/
  f : (Fin n → ℝ) → U → (Fin n → ℝ)
  /-- Indexed family of initial states `{B_j}_{j ∈ J}`. -/
  B : J → (Fin n → ℝ)
  /-- Readout map `h : ℝ^n × U → ℝ^{n_y}`. -/
  h : (Fin n → ℝ) → U → (Fin ny → ℝ)

namespace SSR

variable {U : Type*} {n ny : ℕ} {J : Type*}

/-- State `x_Σ(x₀, w)` reached from `x₀` under input sequence `w = w[0] ⋯ w[t-1]`. -/
def state (S : SSR U n ny J) (x₀ : Fin n → ℝ) : List U → (Fin n → ℝ)
  | [] => x₀
  | u :: w => S.state (S.f x₀ u) w

@[simp, grind =]
theorem state_nil (S : SSR U n ny J) (x₀ : Fin n → ℝ) :
    S.state x₀ [] = x₀ := rfl

@[simp, grind =]
theorem state_cons (S : SSR U n ny J) (x₀ : Fin n → ℝ) (u : U) (w : List U) :
    S.state x₀ (u :: w) = S.state (S.f x₀ u) w := rfl

@[simp, grind =]
theorem state_append (S : SSR U n ny J) (x₀ : Fin n → ℝ) (v w : List U) :
    S.state x₀ (v ++ w) = S.state (S.state x₀ v) w := by
  induction v generalizing x₀ with
  | nil => rfl
  | cons u v ih => simpa [state_cons] using ih (S.f x₀ u)

/-- Output response `y_{S, x₀}(vσ) = h(x_Σ(x₀, v), σ)` on a nonempty input word decomposed as
prefix `v` followed by last symbol `σ`. -/
def output (S : SSR U n ny J) (x₀ : Fin n → ℝ) (v : List U) (σ : U) : Fin ny → ℝ :=
  S.h (S.state x₀ v) σ

/-- Unfolded definition of `SSR.output`. -/
theorem output_def (S : SSR U n ny J) (x₀ : Fin n → ℝ) (v : List U) (σ : U) :
    S.output x₀ v σ = S.h (S.state x₀ v) σ := rfl

/-- Span-reachability of an SSR: the linear span of all states reachable from `B` is `ℝ^n`. -/
def IsSpanReachable (S : SSR U n ny J) : Prop :=
  Submodule.span ℝ {x | ∃ j w, x = S.state (S.B j) w} = ⊤

/-- Unfolded definition of `SSR.IsSpanReachable`. -/
theorem isSpanReachable_def (S : SSR U n ny J) :
    S.IsSpanReachable ↔
      Submodule.span ℝ {x | ∃ j w, x = S.state (S.B j) w} = ⊤ :=
  Iff.rfl

/-- Affine-reachability of an SSR: the affine span of all states reachable from `B` is `ℝ^n`. -/
def IsAffineReachable (S : SSR U n ny J) : Prop :=
  affineSpan ℝ {x | ∃ j w, x = S.state (S.B j) w} = ⊤

/-- Unfolded definition of `SSR.IsAffineReachable`. -/
theorem isAffineReachable_def (S : SSR U n ny J) :
    S.IsAffineReachable ↔
      affineSpan ℝ {x | ∃ j w, x = S.state (S.B j) w} = ⊤ :=
  Iff.rfl

/-- Observability of an SSR: distinct initial states yield distinct output responses on some
nonempty input word `vσ`. -/
def IsObservable (S : SSR U n ny J) : Prop :=
  ∀ x₀ x₁ : Fin n → ℝ, x₀ ≠ x₁ → ∃ (v : List U) (σ : U), S.output x₀ v σ ≠ S.output x₁ v σ

/-- Unfolded definition of `SSR.IsObservable`. -/
theorem isObservable_def (S : SSR U n ny J) :
    S.IsObservable ↔
      ∀ x₀ x₁ : Fin n → ℝ, x₀ ≠ x₁ → ∃ (v : List U) (σ : U), S.output x₀ v σ ≠ S.output x₁ v σ :=
  Iff.rfl

/-- State-output (SO) property: the readout map `h(x, u)` does not depend on `u`. -/
def IsStateOutput (S : SSR U n ny J) : Prop :=
  ∀ x u₁ u₂, S.h x u₁ = S.h x u₂

/-- Unfolded definition of `SSR.IsStateOutput`. -/
theorem isStateOutput_def (S : SSR U n ny J) :
    S.IsStateOutput ↔ ∀ x u₁ u₂, S.h x u₁ = S.h x u₂ :=
  Iff.rfl

/-- Realization of a family of general response maps `{H_j : U⁺ → ℝ^{n_y}}_{j ∈ J}`. -/
def RealizesGen (S : SSR U n ny J) (Ψ : J → List U → U → Fin ny → ℝ) : Prop :=
  ∀ j v σ, Ψ j v σ = S.output (S.B j) v σ

/-- Unfolded definition of `SSR.RealizesGen`. -/
theorem realizesGen_def (S : SSR U n ny J) (Ψ : J → List U → U → Fin ny → ℝ) :
    S.RealizesGen Ψ ↔ ∀ j v σ, Ψ j v σ = S.output (S.B j) v σ :=
  Iff.rfl

/-- Realization of a family of SO response maps `{H_j : U* → ℝ^{n_y}}_{j ∈ J}`. -/
def RealizesSO (S : SSR U n ny J) (Ψ : J → List U → Fin ny → ℝ) : Prop :=
  S.IsStateOutput ∧ ∀ j w, ∃ u : U, Ψ j w = S.h (S.state (S.B j) w) u

/-- Unfolded definition of `SSR.RealizesSO`. -/
theorem realizesSO_def (S : SSR U n ny J) (Ψ : J → List U → Fin ny → ℝ) :
    S.RealizesSO Ψ ↔
      S.IsStateOutput ∧ ∀ j w, ∃ u : U, Ψ j w = S.h (S.state (S.B j) w) u :=
  Iff.rfl

end SSR

/-! ### 2. State-Linear Systems (SLSs) -/

/-- State-linear system (SLS) `x(t+1) = A_{u(t)} x(t)`, `x(0) ∈ B`, `y(t) = C x(t)`. -/
@[ext]
structure SLS (U : Type*) (n ny : ℕ) (J : Type*) where
  /-- State-transition matrix family `{A_u}_{u ∈ U}`. -/
  A : U → Matrix (Fin n) (Fin n) ℝ
  /-- Initial-state family `{B_j}_{j ∈ J}`. -/
  B : J → (Fin n → ℝ)
  /-- Readout matrix `C ∈ ℝ^{n_y × n}`. -/
  C : Matrix (Fin ny) (Fin n) ℝ

namespace SLS

variable {U : Type*} {n ny : ℕ} {J : Type*}

/-- View an SLS as an SSR with `f(x, u) = A_u x` and `h(x, u) = C x`. -/
def toSSR (S : SLS U n ny J) : SSR U n ny J where
  f x u := S.A u *ᵥ x
  B := S.B
  h x _ := S.C *ᵥ x

@[simp, grind =]
theorem toSSR_f (S : SLS U n ny J) (x : Fin n → ℝ) (u : U) :
    S.toSSR.f x u = S.A u *ᵥ x := rfl

@[simp, grind =]
theorem toSSR_B (S : SLS U n ny J) (j : J) :
    S.toSSR.B j = S.B j := rfl

@[simp, grind =]
theorem toSSR_h (S : SLS U n ny J) (x : Fin n → ℝ) (u : U) :
    S.toSSR.h x u = S.C *ᵥ x := rfl

/-- The SSR view of an SLS is always state-output. -/
theorem toSSR_isStateOutput (S : SLS U n ny J) : S.toSSR.IsStateOutput :=
  fun _ _ _ ↦ rfl

/-- The state reached by an SLS under word `w` from `x₀` is `A_w x₀`. -/
@[simp, grind =]
theorem toSSR_state (S : SLS U n ny J) (x₀ : Fin n → ℝ) (w : List U) :
    S.toSSR.state x₀ w = wordProd S.A w *ᵥ x₀ := by
  induction w generalizing x₀ with
  | nil => simp [wordProd_nil]
  | cons u w ih =>
    rw [SSR.state_cons, toSSR_f, ih, wordProd_cons, Matrix.mulVec_mulVec]

/-- Realization of a family of SO response maps `Ψ` by an SLS: `Ψ_j(w) = C A_w B_j`. -/
def Realizes (S : SLS U n ny J) (Ψ : J → List U → Fin ny → ℝ) : Prop :=
  ∀ j w, Ψ j w = S.C *ᵥ (wordProd S.A w *ᵥ S.B j)

/-- Unfolded definition of `SLS.Realizes`. -/
theorem realizes_def (S : SLS U n ny J) (Ψ : J → List U → Fin ny → ℝ) :
    S.Realizes Ψ ↔ ∀ j w, Ψ j w = S.C *ᵥ (wordProd S.A w *ᵥ S.B j) :=
  Iff.rfl

/-- An SLS realizes `Ψ` if and only if its SSR view SO-realizes `Ψ` (when `U` is nonempty). -/
theorem realizes_iff_toSSR_realizesSO [Nonempty U] (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) :
    S.Realizes Ψ ↔ S.toSSR.RealizesSO Ψ := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  constructor
  · intro h
    refine ⟨S.toSSR_isStateOutput, fun j w ↦ ⟨u₀, ?_⟩⟩
    simpa [toSSR_state] using h j w
  · rintro ⟨_, h⟩ j w
    obtain ⟨u, hu⟩ := h j w
    simpa [toSSR_state] using hu

/-- Span-reachability of an SLS matches span-reachability of its SSR view. -/
theorem isSpanReachable_iff (S : SLS U n ny J) :
    S.toSSR.IsSpanReachable ↔
      Submodule.span ℝ {x | ∃ j w, x = wordProd S.A w *ᵥ S.B j} = ⊤ := by
  simp [SSR.IsSpanReachable, toSSR_state]

/-- Observability of an SLS (for nonempty `U`): `∩_{w ∈ U*} ker(C A_w) = {0}`. -/
theorem isObservable_iff [Nonempty U] (S : SLS U n ny J) :
    S.toSSR.IsObservable ↔
      ∀ x : Fin n → ℝ, (∀ w : List U, S.C *ᵥ (wordProd S.A w *ᵥ x) = 0) → x = 0 := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  constructor
  · intro hobs x hx
    by_contra hx0
    obtain ⟨v, σ, hne⟩ := hobs x 0 hx0
    apply hne
    simp only [SSR.output_def, toSSR_h, toSSR_state, Matrix.mulVec_zero]
    exact hx v
  · intro hker x₀ x₁ hne
    have hdiff : x₀ - x₁ ≠ 0 := sub_ne_zero.mpr hne
    have hnot : ¬ ∀ w : List U, S.C *ᵥ (wordProd S.A w *ᵥ (x₀ - x₁)) = 0 :=
      fun h ↦ hdiff (hker (x₀ - x₁) h)
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    refine ⟨w, u₀, fun heq ↦ hw ?_⟩
    simp only [SSR.output_def, toSSR_h, toSSR_state] at heq
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, heq, sub_self]

/-- Minimality of an SLS realization `Σ` of `Ψ`: no SLS realization of `Ψ` has strictly smaller
state dimension. -/
def IsMinimal (S : SLS U n ny J) (Ψ : J → List U → Fin ny → ℝ) : Prop :=
  S.Realizes Ψ ∧ ∀ {n' : ℕ} (S' : SLS U n' ny J), S'.Realizes Ψ → n ≤ n'

/-- Unfolded definition of `SLS.IsMinimal`. -/
theorem isMinimal_def (S : SLS U n ny J) (Ψ : J → List U → Fin ny → ℝ) :
    S.IsMinimal Ψ ↔ S.Realizes Ψ ∧ ∀ {n' : ℕ} (S' : SLS U n' ny J), S'.Realizes Ψ → n ≤ n' :=
  Iff.rfl

/-- Linear isomorphism between two SLSs of the same dimension `n`: an invertible `n × n` matrix
`T` intertwining `A_u`, initial states `B_j`, and readout `C`. -/
def IsIsomorphic (S₁ S₂ : SLS U n ny J) : Prop :=
  ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T ∧
    (∀ u, T * S₁.A u = S₂.A u * T) ∧ (∀ j, T *ᵥ S₁.B j = S₂.B j) ∧ S₁.C = S₂.C * T

/-- Unfolded definition of `SLS.IsIsomorphic`. -/
theorem isIsomorphic_def (S₁ S₂ : SLS U n ny J) :
    S₁.IsIsomorphic S₂ ↔
      ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T ∧
        (∀ u, T * S₁.A u = S₂.A u * T) ∧ (∀ j, T *ᵥ S₁.B j = S₂.B j) ∧ S₁.C = S₂.C * T :=
  Iff.rfl

/-- Reflexivity of SLS isomorphism. -/
theorem isIsomorphic_refl (S : SLS U n ny J) : S.IsIsomorphic S :=
  ⟨1, isUnit_one, fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩

/-- Symmetry of SLS isomorphism. -/
theorem isIsomorphic_symm {S₁ S₂ : SLS U n ny J} (h : S₁.IsIsomorphic S₂) :
    S₂.IsIsomorphic S₁ := by
  obtain ⟨T, ⟨uT, rfl⟩, hA, hB, hC⟩ := h
  let M : Matrix (Fin n) (Fin n) ℝ := ↑uT
  let Minv : Matrix (Fin n) (Fin n) ℝ := ↑uT⁻¹
  have h1 : M * Minv = 1 := uT.mul_inv
  have h2 : Minv * M = 1 := uT.inv_mul
  refine ⟨Minv, uT⁻¹.isUnit, fun u ↦ ?_, fun j ↦ ?_, ?_⟩
  · calc Minv * S₂.A u = Minv * (S₂.A u * (M * Minv)) := by rw [h1, Matrix.mul_one]
      _ = Minv * ((S₂.A u * M) * Minv) := by simp only [Matrix.mul_assoc]
      _ = Minv * ((M * S₁.A u) * Minv) := by rw [← hA u]
      _ = ((Minv * M) * S₁.A u) * Minv := by simp only [Matrix.mul_assoc]
      _ = S₁.A u * Minv := by rw [h2, Matrix.one_mul]
  · calc Minv *ᵥ S₂.B j = Minv *ᵥ (M *ᵥ S₁.B j) := by rw [← hB j]
      _ = S₁.B j := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  · calc S₂.C = S₂.C * (M * Minv) := by rw [h1, Matrix.mul_one]
      _ = (S₂.C * M) * Minv := (Matrix.mul_assoc _ _ _).symm
      _ = S₁.C * Minv := by rw [← hC]

/-- Linear isomorphism of SLSs matches SSR linear isomorphism on `toSSR`. -/
theorem isIsomorphic_iff_linearEquiv [Nonempty U] (S₁ S₂ : SLS U n ny J) :
    S₁.IsIsomorphic S₂ ↔
      ∃ T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ),
        (∀ x u, T (S₁.toSSR.f x u) = S₂.toSSR.f (T x) u) ∧
        (∀ j, T (S₁.B j) = S₂.B j) ∧
        (∀ x u, S₁.toSSR.h x u = S₂.toSSR.h (T x) u) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  constructor
  · rintro ⟨T, hT, hA, hB, hC⟩
    let uT := hT.unit
    let E : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toLinearMap := T.mulVecLin
        invFun := fun y ↦ (↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y
        left_inv := fun x ↦ by
          change (↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ (T *ᵥ x) = x
          rw [Matrix.mulVec_mulVec]
          have hmul : (↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) * T = 1 := uT.inv_mul
          rw [hmul, Matrix.one_mulVec]
        right_inv := fun y ↦ by
          change T *ᵥ ((↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) = y
          rw [Matrix.mulVec_mulVec]
          have hmul : T * (↑uT⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 := uT.mul_inv
          rw [hmul, Matrix.one_mulVec] }
    refine ⟨E, fun x u ↦ ?_, fun j ↦ hB j, fun x _ ↦ ?_⟩
    · change T *ᵥ (S₁.A u *ᵥ x) = S₂.A u *ᵥ (T *ᵥ x)
      rw [Matrix.mulVec_mulVec, hA u, ← Matrix.mulVec_mulVec]
    · change S₁.C *ᵥ x = S₂.C *ᵥ (T *ᵥ x)
      rw [hC, Matrix.mulVec_mulVec]
  · rintro ⟨E, hf, hB, hh⟩
    let T : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' E.toLinearMap
    let S : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' E.symm.toLinearMap
    have hTmul : ∀ x, T *ᵥ x = E x := fun x ↦ by
      have h1 : T.mulVecLin = E.toLinearMap := Matrix.toLin'_toMatrix' E.toLinearMap
      exact DFunLike.congr_fun h1 x
    have hunit : IsUnit T := by
      refine ⟨⟨T, S, ?_, ?_⟩, rfl⟩
      · apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix',
          show Matrix.toLin' S = E.symm.toLinearMap from Matrix.toLin'_toMatrix' _]
        exact LinearMap.ext fun v ↦ E.apply_symm_apply v
      · apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one,
          show Matrix.toLin' S = E.symm.toLinearMap from Matrix.toLin'_toMatrix' _,
          Matrix.toLin'_toMatrix']
        exact LinearMap.ext fun v ↦ E.symm_apply_apply v
    refine ⟨T, hunit, fun u ↦ ?_, fun j ↦ ?_, ?_⟩
    · apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
      exact LinearMap.ext fun x ↦ by
        change T *ᵥ (S₁.A u *ᵥ x) = S₂.A u *ᵥ (T *ᵥ x)
        rw [hTmul, hTmul]
        exact hf x u
    · rw [hTmul]; exact hB j
    · apply (Matrix.toLin' : Matrix (Fin ny) (Fin n) ℝ ≃ₗ[ℝ] _).injective
      rw [Matrix.toLin'_mul]
      exact LinearMap.ext fun x ↦ by
        change S₁.C *ᵥ x = S₂.C *ᵥ (T *ᵥ x)
        rw [hTmul]
        exact hh x u₀

end SLS

/-! ### 3. Hankel Space and Realization Theory of SLSs -/

section HankelTheory

variable {U : Type*} {ny : ℕ} {J : Type*}

/-- Left-shift of an SO response map `H : U* → ℝ^{n_y}` by a prefix `v : List U`:
`(shift v H) w = H (v ++ w)`. -/
def shift (v : List U) (H : List U → Fin ny → ℝ) : List U → Fin ny → ℝ :=
  fun w ↦ H (v ++ w)

@[simp, grind =]
theorem shift_apply (v : List U) (H : List U → Fin ny → ℝ) (w : List U) :
    shift v H w = H (v ++ w) := rfl

@[simp, grind =]
theorem shift_nil (H : List U → Fin ny → ℝ) : shift ([] : List U) H = H := rfl

@[simp, grind =]
theorem shift_append (u v : List U) (H : List U → Fin ny → ℝ) :
    shift v (shift u H) = shift (u ++ v) H := by
  ext w i
  simp [List.append_assoc]

/-- Linear left-shift operator on SO response maps `U* → ℝ^{n_y}`. -/
def shiftLin (v : List U) : (List U → Fin ny → ℝ) →ₗ[ℝ] (List U → Fin ny → ℝ) where
  toFun := shift v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hankel space `W_Ψ = Span {v ∘ H_j | j ∈ J, v ∈ U*}` of a family `Ψ` of SO response
maps. -/
def hankelSpace (Ψ : J → List U → Fin ny → ℝ) : Submodule ℝ (List U → Fin ny → ℝ) :=
  Submodule.span ℝ {ϕ | ∃ j v, ϕ = shift v (Ψ j)}

/-- Unfolded definition of `hankelSpace`. -/
theorem hankelSpace_def (Ψ : J → List U → Fin ny → ℝ) :
    hankelSpace Ψ = Submodule.span ℝ {ϕ | ∃ j v, ϕ = shift v (Ψ j)} := rfl

/-- The Hankel rank of `Ψ`, defined as `Module.finrank ℝ (hankelSpace Ψ)`. -/
def hankelRank (Ψ : J → List U → Fin ny → ℝ) : ℕ :=
  Module.finrank ℝ (hankelSpace Ψ)

/-- Each generator `shift v (Ψ j)` belongs to `hankelSpace Ψ`. -/
theorem shift_mem_hankelSpace (Ψ : J → List U → Fin ny → ℝ) (j : J) (v : List U) :
    shift v (Ψ j) ∈ hankelSpace Ψ :=
  Submodule.subset_span ⟨j, v, rfl⟩

/-- `Ψ j` belongs to `hankelSpace Ψ`. -/
theorem mem_hankelSpace (Ψ : J → List U → Fin ny → ℝ) (j : J) :
    Ψ j ∈ hankelSpace Ψ :=
  shift_nil (Ψ j) ▸ shift_mem_hankelSpace Ψ j []

/-- `hankelSpace Ψ` is invariant under left-shift `shift v`. -/
theorem shift_mem_hankelSpace_of_mem (Ψ : J → List U → Fin ny → ℝ) (v : List U)
    {ϕ : List U → Fin ny → ℝ} (hϕ : ϕ ∈ hankelSpace Ψ) :
    shift v ϕ ∈ hankelSpace Ψ := by
  change shiftLin v ϕ ∈ hankelSpace Ψ
  have hmap : hankelSpace Ψ ≤ Submodule.comap (shiftLin v) (hankelSpace Ψ) := by
    rw [hankelSpace_def, Submodule.span_le]
    rintro _ ⟨j, u, rfl⟩
    change shift v (shift u (Ψ j)) ∈ hankelSpace Ψ
    rw [shift_append]
    exact shift_mem_hankelSpace Ψ j (u ++ v)
  exact hmap hϕ

/-- Observability map `Φ_Σ : ℝ^n →ₗ (U* → ℝ^{n_y})` sending `x` to `w ↦ C A_w x`. -/
private def obsMap {n : ℕ} (S : SLS U n ny J) :
    (Fin n → ℝ) →ₗ[ℝ] (List U → Fin ny → ℝ) where
  toFun x w := S.C *ᵥ (wordProd S.A w *ᵥ x)
  map_add' x y := by
    ext w i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext w i
    simp [Matrix.mulVec_smul]

private lemma obsMap_apply {n : ℕ} (S : SLS U n ny J) (x : Fin n → ℝ) (w : List U) :
    obsMap S x w = S.C *ᵥ (wordProd S.A w *ᵥ x) := rfl

private lemma obsMap_reach {n : ℕ} (S : SLS U n ny J) (Ψ : J → List U → Fin ny → ℝ)
    (hreal : S.Realizes Ψ) (j : J) (v : List U) :
    obsMap S (wordProd S.A v *ᵥ S.B j) = shift v (Ψ j) := by
  ext w i
  rw [obsMap_apply, shift_apply, hreal j (v ++ w), wordProd_append, ← Matrix.mulVec_mulVec]

private lemma hankelSpace_le_range_obsMap {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hreal : S.Realizes Ψ) :
    hankelSpace Ψ ≤ LinearMap.range (obsMap S) := by
  rw [hankelSpace_def, Submodule.span_le]
  rintro _ ⟨j, v, rfl⟩
  exact ⟨wordProd S.A v *ᵥ S.B j, obsMap_reach S Ψ hreal j v⟩

private def reachSubmodule {n : ℕ} (S : SLS U n ny J) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {x | ∃ j v, x = wordProd S.A v *ᵥ S.B j}

private lemma map_reachSubmodule_obsMap {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hreal : S.Realizes Ψ) :
    (reachSubmodule S).map (obsMap S) = hankelSpace Ψ := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, reachSubmodule, Submodule.span_le]
    rintro _ ⟨j, v, rfl⟩
    change obsMap S (wordProd S.A v *ᵥ S.B j) ∈ hankelSpace Ψ
    rw [obsMap_reach S Ψ hreal j v]
    exact shift_mem_hankelSpace Ψ j v
  · rw [hankelSpace_def, Submodule.span_le]
    rintro _ ⟨j, v, rfl⟩
    refine ⟨wordProd S.A v *ᵥ S.B j, Submodule.subset_span ⟨j, v, rfl⟩,
      obsMap_reach S Ψ hreal j v⟩

private noncomputable def canonicalSLS (Ψ : J → List U → Fin ny → ℝ)
    [Module.Finite ℝ (hankelSpace Ψ)] :
    SLS U (hankelRank Ψ) ny J :=
  let n := hankelRank Ψ
  let e : (Fin n → ℝ) ≃ₗ[ℝ] hankelSpace Ψ :=
    LinearEquiv.ofFinrankEq (Fin n → ℝ) (hankelSpace Ψ) (Module.finrank_fin_fun ℝ)
  let shiftEndo (u : U) : hankelSpace Ψ →ₗ[ℝ] hankelSpace Ψ :=
    { toFun := fun ϕ ↦ ⟨shift [u] ϕ.1, shift_mem_hankelSpace_of_mem Ψ [u] ϕ.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let evalNil : hankelSpace Ψ →ₗ[ℝ] (Fin ny → ℝ) :=
    { toFun := fun ϕ ↦ ϕ.1 []
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { A := fun u ↦ LinearMap.toMatrix' (e.symm.toLinearMap.comp (shiftEndo u |>.comp e.toLinearMap))
    B := fun j ↦ e.symm ⟨Ψ j, mem_hankelSpace Ψ j⟩
    C := LinearMap.toMatrix' (evalNil.comp e.toLinearMap) }

private lemma canonicalSLS_realizes (Ψ : J → List U → Fin ny → ℝ)
    [Module.Finite ℝ (hankelSpace Ψ)] :
    (canonicalSLS Ψ).Realizes Ψ := by
  let n := hankelRank Ψ
  let e : (Fin n → ℝ) ≃ₗ[ℝ] hankelSpace Ψ :=
    LinearEquiv.ofFinrankEq (Fin n → ℝ) (hankelSpace Ψ) (Module.finrank_fin_fun ℝ)
  let shiftEndo (u : U) : hankelSpace Ψ →ₗ[ℝ] hankelSpace Ψ :=
    { toFun := fun ϕ ↦ ⟨shift [u] ϕ.1, shift_mem_hankelSpace_of_mem Ψ [u] ϕ.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let evalNil : hankelSpace Ψ →ₗ[ℝ] (Fin ny → ℝ) :=
    { toFun := fun ϕ ↦ ϕ.1 []
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hA : ∀ u (x : Fin n → ℝ),
      e ((canonicalSLS Ψ).A u *ᵥ x) = shiftEndo u (e x) := fun u x ↦ by
    have hmul : ((canonicalSLS Ψ).A u).mulVecLin =
        e.symm.toLinearMap.comp ((shiftEndo u).comp e.toLinearMap) :=
      Matrix.toLin'_toMatrix' _
    have hx := DFunLike.congr_fun hmul x
    change e (((canonicalSLS Ψ).A u).mulVecLin x) = shiftEndo u (e x)
    rw [hx]
    simp
  have hAw : ∀ (w : List U) (x : Fin n → ℝ),
      (e (wordProd (canonicalSLS Ψ).A w *ᵥ x)).1 = shift w (e x).1 := by
    intro w
    induction w with
    | nil => intro x; simp [wordProd_nil]
    | cons u w ih =>
      intro x
      rw [wordProd_cons, ← Matrix.mulVec_mulVec, ih]
      have hu := congrArg Subtype.val (hA u x)
      change shift w ((e ((canonicalSLS Ψ).A u *ᵥ x)).1) = shift (u :: w) (e x).1
      rw [hu]
      change shift w (shift [u] (e x).1) = shift ([u] ++ w) (e x).1
      rw [shift_append]
  have hC : ∀ x : Fin n → ℝ, (canonicalSLS Ψ).C *ᵥ x = (e x).1 [] := fun x ↦ by
    have hmul : (canonicalSLS Ψ).C.mulVecLin = evalNil.comp e.toLinearMap :=
      Matrix.toLin'_toMatrix' _
    exact DFunLike.congr_fun hmul x
  intro j w
  rw [hC, hAw]
  have hBj : (e ((canonicalSLS Ψ).B j)).1 = Ψ j := by
    change (e (e.symm ⟨Ψ j, mem_hankelSpace Ψ j⟩)).1 = Ψ j
    simp
  rw [hBj, shift_apply, List.append_nil]

/-- `Ψ` admits a finite-dimensional SLS realization if and only if
`hankelSpace Ψ` is finite-dimensional over `ℝ`; in that case there exists an SLS realization of
dimension `hankelRank Ψ`, and every realization has dimension at least `hankelRank Ψ`. -/
theorem realizes_sls_iff_finite_hankelSpace (Ψ : J → List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SLS U n ny J), S.Realizes Ψ) ↔ Module.Finite ℝ (hankelSpace Ψ) := by
  constructor
  · rintro ⟨n, S, hreal⟩
    have hle := hankelSpace_le_range_obsMap S Ψ hreal
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · intro _
    exact ⟨hankelRank Ψ, canonicalSLS Ψ, canonicalSLS_realizes Ψ⟩

/-- Every SLS realization of `Ψ` has dimension at least `hankelRank Ψ`. -/
theorem hankelRank_le_of_realizes {n : ℕ} (S : SLS U n ny J) (Ψ : J → List U → Fin ny → ℝ)
    (hreal : S.Realizes Ψ) :
    hankelRank Ψ ≤ n := by
  have hfin : Module.Finite ℝ (LinearMap.range (obsMap S)) := inferInstance
  have hle1 : hankelRank Ψ ≤ Module.finrank ℝ (LinearMap.range (obsMap S)) :=
    Submodule.finrank_mono (hankelSpace_le_range_obsMap S Ψ hreal)
  have hle2 : Module.finrank ℝ (LinearMap.range (obsMap S)) ≤ n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le (obsMap S)
  exact hle1.trans hle2

/-- All minimal SLS realizations of `Ψ` have state dimension equal to
`hankelRank Ψ`. -/
theorem minimal_sls_dim_eq_hankelRank {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hmin : S.IsMinimal Ψ) :
    n = hankelRank Ψ := by
  have hreal : S.Realizes Ψ := hmin.1
  have hfin : Module.Finite ℝ (hankelSpace Ψ) :=
    (realizes_sls_iff_finite_hankelSpace Ψ).mp ⟨n, S, hreal⟩
  have hle : hankelRank Ψ ≤ n := hankelRank_le_of_realizes S Ψ hreal
  have hge : n ≤ hankelRank Ψ := hmin.2 (canonicalSLS Ψ) (canonicalSLS_realizes Ψ)
  exact le_antisymm hge hle

/-- An SLS realization `S` of `Ψ` is minimal if and only if `S` is
span-reachable and observable. -/
theorem isMinimal_sls_iff [Nonempty U] {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hreal : S.Realizes Ψ) :
    S.IsMinimal Ψ ↔ S.toSSR.IsSpanReachable ∧ S.toSSR.IsObservable := by
  have hfin : Module.Finite ℝ (hankelSpace Ψ) :=
    (realizes_sls_iff_finite_hankelSpace Ψ).mp ⟨n, S, hreal⟩
  constructor
  · intro hmin
    have hdim : n = hankelRank Ψ := minimal_sls_dim_eq_hankelRank S Ψ hmin
    have hmap := map_reachSubmodule_obsMap S Ψ hreal
    have hfin_map : hankelRank Ψ ≤ Module.finrank ℝ (reachSubmodule S) := by
      have h1 := Submodule.finrank_map_le (obsMap S) (reachSubmodule S)
      rwa [hmap] at h1
    have hreach_le : Module.finrank ℝ (reachSubmodule S) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (reachSubmodule S)
    have hreach_top : reachSubmodule S = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hrng_eq : hankelRank Ψ ≤ Module.finrank ℝ (LinearMap.range (obsMap S)) :=
      Submodule.finrank_mono (hankelSpace_le_range_obsMap S Ψ hreal)
    have hrng_le : Module.finrank ℝ (LinearMap.range (obsMap S)) ≤ n := by
      simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le (obsMap S)
    have hker : LinearMap.ker (obsMap S) = ⊥ := by
      have hnull := LinearMap.finrank_range_add_finrank_ker (obsMap S)
      rw [Module.finrank_fin_fun] at hnull
      exact Submodule.finrank_eq_zero.mp (by omega)
    refine ⟨(SLS.isSpanReachable_iff S).mpr hreach_top, (SLS.isObservable_iff S).mpr ?_⟩
    intro x hx
    have hxker : x ∈ LinearMap.ker (obsMap S) := by
      rw [LinearMap.mem_ker]
      ext w i
      exact congrFun (hx w) i
    rwa [hker, Submodule.mem_bot] at hxker
  · rintro ⟨hreach, hobs⟩
    have hreach_top : reachSubmodule S = ⊤ := (SLS.isSpanReachable_iff S).mp hreach
    have hker : LinearMap.ker (obsMap S) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      exact (SLS.isObservable_iff S).mp hobs x fun w ↦ congrFun hx w
    have hrange_eq : LinearMap.range (obsMap S) = hankelSpace Ψ := by
      rw [← map_reachSubmodule_obsMap S Ψ hreal, hreach_top, Submodule.map_top]
    have hdim_eq : n = hankelRank Ψ := by
      have hnull := LinearMap.finrank_range_add_finrank_ker (obsMap S)
      rw [hker, finrank_bot, add_zero, hrange_eq, Module.finrank_fin_fun] at hnull
      exact hnull.symm
    refine ⟨hreal, fun {n'} S' hreal' ↦ ?_⟩
    rw [hdim_eq]
    exact hankelRank_le_of_realizes S' Ψ hreal'

/-- Any two minimal SLS realizations of `Ψ` have the same state
dimension and are isomorphic as SLSs. -/
theorem minimal_sls_isomorphic [Nonempty U] {n₁ n₂ : ℕ}
    (S₁ : SLS U n₁ ny J) (S₂ : SLS U n₂ ny J)
    (Ψ : J → List U → Fin ny → ℝ) (h₁ : S₁.IsMinimal Ψ) (h₂ : S₂.IsMinimal Ψ) :
    ∃ hdim : n₁ = n₂, S₁.IsIsomorphic (hdim ▸ S₂) := by
  have hd1 : n₁ = hankelRank Ψ := minimal_sls_dim_eq_hankelRank S₁ Ψ h₁
  have hd2 : n₂ = hankelRank Ψ := minimal_sls_dim_eq_hankelRank S₂ Ψ h₂
  have hdim : n₁ = n₂ := hd1.trans hd2.symm
  subst hdim
  refine ⟨rfl, ?_⟩
  obtain ⟨hreach₁, hobs₁⟩ := (isMinimal_sls_iff S₁ Ψ h₁.1).mp h₁
  obtain ⟨hreach₂, hobs₂⟩ := (isMinimal_sls_iff S₂ Ψ h₂.1).mp h₂
  have hfin : Module.Finite ℝ (hankelSpace Ψ) :=
    (realizes_sls_iff_finite_hankelSpace Ψ).mp ⟨n₁, S₁, h₁.1⟩
  have htop₁ : reachSubmodule S₁ = ⊤ := (SLS.isSpanReachable_iff S₁).mp hreach₁
  have htop₂ : reachSubmodule S₂ = ⊤ := (SLS.isSpanReachable_iff S₂).mp hreach₂
  have hrng₁ : LinearMap.range (obsMap S₁) = hankelSpace Ψ := by
    rw [← map_reachSubmodule_obsMap S₁ Ψ h₁.1, htop₁, Submodule.map_top]
  have hrng₂ : LinearMap.range (obsMap S₂) = hankelSpace Ψ := by
    rw [← map_reachSubmodule_obsMap S₂ Ψ h₂.1, htop₂, Submodule.map_top]
  have hker₁ : LinearMap.ker (obsMap S₁) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact (SLS.isObservable_iff S₁).mp hobs₁ x fun w ↦ congrFun (LinearMap.mem_ker.mp hx) w
  have hker₂ : LinearMap.ker (obsMap S₂) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact (SLS.isObservable_iff S₂).mp hobs₂ x fun w ↦ congrFun (LinearMap.mem_ker.mp hx) w
  let E₁ : (Fin n₁ → ℝ) ≃ₗ[ℝ] hankelSpace Ψ :=
    LinearEquiv.ofBijective (obsMap S₁ |>.codRestrict (hankelSpace Ψ) (fun x ↦ by
      rw [← hrng₁]; exact LinearMap.mem_range_self _ x))
      ⟨fun x y hxy ↦ by
        have hsub : obsMap S₁ (x - y) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have hmem : x - y ∈ LinearMap.ker (obsMap S₁) := LinearMap.mem_ker.mpr hsub
        rw [hker₁, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem,
       fun ⟨ϕ, hϕ⟩ ↦ by
         rw [← hrng₁] at hϕ
         obtain ⟨x, hx⟩ := hϕ
         exact ⟨x, Subtype.ext hx⟩⟩
  let E₂ : (Fin n₁ → ℝ) ≃ₗ[ℝ] hankelSpace Ψ :=
    LinearEquiv.ofBijective (obsMap S₂ |>.codRestrict (hankelSpace Ψ) (fun x ↦ by
      rw [← hrng₂]; exact LinearMap.mem_range_self _ x))
      ⟨fun x y hxy ↦ by
        have hsub : obsMap S₂ (x - y) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have hmem : x - y ∈ LinearMap.ker (obsMap S₂) := LinearMap.mem_ker.mpr hsub
        rw [hker₂, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem,
       fun ⟨ϕ, hϕ⟩ ↦ by
         rw [← hrng₂] at hϕ
         obtain ⟨x, hx⟩ := hϕ
         exact ⟨x, Subtype.ext hx⟩⟩
  let E : (Fin n₁ → ℝ) ≃ₗ[ℝ] (Fin n₁ → ℝ) := E₁.trans E₂.symm
  have hE_obs : ∀ x, obsMap S₂ (E x) = obsMap S₁ x := fun x ↦ by
    have h := congrArg Subtype.val (E₂.apply_symm_apply (E₁ x))
    exact h
  rw [SLS.isIsomorphic_iff_linearEquiv]
  refine ⟨E, fun x u ↦ ?_, fun j ↦ ?_, fun x _ ↦ ?_⟩
  · apply E₂.injective
    apply Subtype.ext
    ext w i
    have hL : (E₂ (E (S₁.toSSR.f x u))).1 w i = (obsMap S₁ (S₁.A u *ᵥ x)) w i :=
      congrFun (congrFun (hE_obs (S₁.toSSR.f x u)) w) i
    have hR : (E₂ (S₂.toSSR.f (E x) u)).1 w i = (obsMap S₂ (S₂.A u *ᵥ E x)) w i := rfl
    rw [hL, hR, obsMap_apply, obsMap_apply, Matrix.mulVec_mulVec x,
      Matrix.mulVec_mulVec (E x), ← wordProd_cons, ← wordProd_cons]
    have hE := congrFun (congrFun (hE_obs x) (u :: w)) i
    simpa [obsMap_apply] using hE.symm
  · apply E₂.injective
    apply Subtype.ext
    change obsMap S₂ (E (S₁.B j)) = obsMap S₂ (S₂.B j)
    rw [hE_obs]
    ext w i
    rw [obsMap_apply, obsMap_apply, ← h₁.1 j w, ← h₂.1 j w]
  · change S₁.C *ᵥ x = S₂.C *ᵥ (E x)
    simpa [obsMap_apply] using (congrFun (hE_obs x) []).symm

/-! ### 4. Reachability and Observability Rank Extraction -/

/-- Reachability matrix `R = [A_{v₁} B_{j₁} ⋯ A_{v_n} B_{j_n}] ∈ ℝ^{n × n}`. -/
def reachMatrix {n : ℕ} (S : SLS U n ny J) (v : Fin n → List U) (j : Fin n → J) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r i ↦ (wordProd S.A (v i) *ᵥ S.B (j i)) r

@[simp, grind =]
theorem reachMatrix_apply {n : ℕ} (S : SLS U n ny J) (v : Fin n → List U) (j : Fin n → J)
    (r i : Fin n) :
    reachMatrix S v j r i = (wordProd S.A (v i) *ᵥ S.B (j i)) r := rfl

/-- Observability block matrix `O = [(C A_{w₁})^T ⋯ (C A_{w_n})^T]^T ∈ ℝ^{(n·n_y) × n}`. -/
def obsMatrix {n : ℕ} (S : SLS U n ny J) (w : Fin n → List U) :
    Matrix (Fin (n * ny)) (Fin n) ℝ :=
  Matrix.of fun row c ↦
    let p := finProdFinEquiv.symm row
    (S.C * wordProd S.A (w p.1)) p.2 c

@[simp, grind =]
theorem obsMatrix_apply {n : ℕ} (S : SLS U n ny J) (w : Fin n → List U)
    (row : Fin (n * ny)) (c : Fin n) :
    obsMatrix S w row c =
      (S.C * wordProd S.A (w (finProdFinEquiv.symm row).1)) (finProdFinEquiv.symm row).2 c :=
  rfl

/-- Indexed entry formula for `obsMatrix`. -/
@[grind =]
theorem obsMatrix_apply_pair {n : ℕ} (S : SLS U n ny J) (w : Fin n → List U)
    (l : Fin n) (r : Fin ny) (c : Fin n) :
    obsMatrix S w (finProdFinEquiv (l, r)) c = (S.C * wordProd S.A (w l)) r c := by
  rw [obsMatrix_apply, finProdFinEquiv.symm_apply_apply]

/-- For any minimal SLS realization `S` of `Ψ`, there exist words `{v_i, w_i}_{i=1}^n ⊆ U*` and
indices `{j_i}_{i=1}^n ⊆ J` such that `R` and `O` both have full rank `n`. -/
theorem exists_reachObs_matrices [Nonempty U] {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hmin : S.IsMinimal Ψ) :
    ∃ (v w : Fin n → List U) (j : Fin n → J),
      (reachMatrix S v j).rank = n ∧ (obsMatrix S w).rank = n := by
  obtain ⟨hreach, hobs⟩ := (isMinimal_sls_iff S Ψ hmin.1).mp hmin
  have hreach_span : Submodule.span ℝ {x | ∃ j w, x = wordProd S.A w *ᵥ S.B j} = ⊤ :=
    (SLS.isSpanReachable_iff S).mp hreach
  obtain ⟨s, hs_mem, hs_rank⟩ := exists_basis_cols_of_span_eq_top _ hreach_span
  choose j v hjv using fun i ↦ hs_mem i
  have hR_eq : reachMatrix S v j = Matrix.of fun r i ↦ s i r := by
    ext r i
    simp [reachMatrix, hjv i]
  have hR_rank : (reachMatrix S v j).rank = n := by rw [hR_eq, hs_rank]
  let RowSet : Set (Fin n → ℝ) :=
    {row | ∃ (w0 : List U) (r : Fin ny), row = fun c ↦ (S.C * wordProd S.A w0) r c}
  have hrow_span : Submodule.span ℝ RowSet = ⊤ := by
    by_contra hne
    obtain ⟨f, hf_ne, hf_ker⟩ :=
      (Submodule.span ℝ RowSet).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let x : Fin n → ℝ := fun c ↦ f (Pi.single c 1)
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hf_ne
      apply LinearMap.ext
      intro y
      have hy : y = ∑ c : Fin n, y c • Pi.single c (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hf0 : ∀ c, f (Pi.single c 1) = 0 := congrFun hx0
      conv_lhs => rw [hy]
      simp [map_sum, map_smul, hf0]
    have hx_obs : ∀ w0 : List U, S.C *ᵥ (wordProd S.A w0 *ᵥ x) = 0 := by
      intro w0
      ext r
      have hmem : (fun c ↦ (S.C * wordProd S.A w0) r c) ∈ Submodule.span ℝ RowSet :=
        Submodule.subset_span ⟨w0, r, rfl⟩
      have hf0 : f (fun c ↦ (S.C * wordProd S.A w0) r c) = 0 :=
        LinearMap.mem_ker.mp (hf_ker hmem)
      have hlin : f (fun c ↦ (S.C * wordProd S.A w0) r c) =
          ∑ c : Fin n, (S.C * wordProd S.A w0) r c * x c := by
        have hexp : (fun c ↦ (S.C * wordProd S.A w0) r c) =
            ∑ c : Fin n, (S.C * wordProd S.A w0) r c • Pi.single c (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hexp]
        simp [map_sum, map_smul, x, smul_eq_mul]
      rw [Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct, hlin] using hf0
    exact hx_ne ((SLS.isObservable_iff S).mp hobs x hx_obs)
  obtain ⟨t, ht_mem, ht_rank⟩ := exists_basis_rows_of_span_eq_top RowSet hrow_span
  choose w r hwr using fun i ↦ ht_mem i
  have hO_ker : LinearMap.ker (obsMatrix S w).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have htx : (Matrix.of t) *ᵥ x = 0 := by
      ext i
      have hrow := congrFun hx (finProdFinEquiv (i, r i))
      have hobs_row : ((obsMatrix S w) *ᵥ x) (finProdFinEquiv (i, r i)) =
          ((Matrix.of t) *ᵥ x) i := by
        simp only [Matrix.mulVec, dotProduct, obsMatrix, Matrix.of_apply,
          finProdFinEquiv.symm_apply_apply]
        congr 1; ext c
        rw [hwr i]
      simpa [hobs_row] using hrow
    have hM_unit : IsUnit (Matrix.of t) := isUnit_of_rank_eq ht_rank
    have hmul : (Matrix.of t).mulVecLin x = 0 := htx
    have hinj : LinearMap.ker (Matrix.of t).mulVecLin = ⊥ := by
      have hfr : Module.finrank ℝ (LinearMap.range (Matrix.of t).mulVecLin) = n := by
        rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, ht_rank]
      have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.of t).mulVecLin
      rw [hfr, Module.finrank_fin_fun] at hnull
      exact Submodule.finrank_eq_zero.mp (by omega)
    exact (LinearMap.ker_eq_bot.mp hinj) (by simpa using htx)
  have hO_rank : (obsMatrix S w).rank = n := by
    have hnull := LinearMap.finrank_range_add_finrank_ker (obsMatrix S w).mulVecLin
    rw [hO_ker, finrank_bot, add_zero, Module.finrank_fin_fun,
      Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols] at hnull
    exact hnull
  exact ⟨v, w, j, hR_rank, hO_rank⟩

end HankelTheory

end

end Papers.arxiv_2607_03849

