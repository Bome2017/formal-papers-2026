module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.FiniteType
public import Papers.arxiv_2602_05039.Defs
public import Papers.arxiv_2602_05039.LinearMonotiling
public import Papers.arxiv_2602_05039.LinearSoficApprox

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Main Theorem: Uniqueness of Linear Sofic Representations for Amenable Domains

This module formalizes Section 5 (`\label{sec:main}`, lines 636–745) and the main theorem
(`\label{thm:main}`, lines 125–129) of Benjamin Bachner, *Linear sofic representations of
amenable algebras* (`arXiv:2602.05039v3`):

1. **Dimension growth for infinite-dimensional algebras (`prop:FD`)**:
   - `finiteDimensional_of_isLinearSoficApprox_frequently_le`: if `(φ_k)` is a linear sofic
     representation of a finitely generated nontrivial algebra `A` and `n k ≤ N` holds frequently
     as `k → ∞`, then `A` is finite-dimensional over `K`.
   - `finiteDimensional_of_isLinearSoficApprox_bounded` and
     `tendsto_atTop_of_isLinearSoficApprox_of_infinite`: boundedness implies finite-dimensionality,
     and when `¬ FiniteDimensional K A`, `n k → ∞` as `k → ∞`.
2. **Pointwise conjugacy in finite-dimensional and large-dimension regimes**:
   - `exists_gl_exact_conj_of_finiteDimensional`: over a finite-dimensional domain `A` with
     `wordSubmodule K S r₀ = ⊤`, any two `d`-approximations (`d > max n₀ r₀`) into `n₀ × n₀`
     matrices lift to exact `K`-algebra homomorphisms and are conjugate by an invertible matrix
     `M ∈ GL (Fin n₀) K` via Artin–Wedderburn (`IsSimpleRing.nonempty_linearEquiv_of_finrank_eq`).
   - `exists_gl_approx_conj_of_large_dim`: over any finitely generated amenable domain `A` and
     `ε > 0`, there exist thresholds `N₀, d_B` such that for all `n₀ ≥ N₀`, any two
     `d_B`-approximations into `n₀ × n₀` matrices admit `M ∈ GL (Fin n₀) K` with
     `(φ₀ s - M.1 * ψ₀ s * M⁻¹.1).normRank < ε` for all `s ∈ S` via linear monotilings.
3. **Uniqueness and existence of linear sofic representations (`thm:main`)**:
   - `areUniformlyConjugate_of_isLinearSoficApprox` and
     `areUltraproductConjugate_of_isLinearSoficApprox`: any two linear sofic representations of a
     finitely generated amenable domain with the same dimension sequence `n` are uniformly
     asymptotically conjugate and conjugate in every free matrix ultraproduct (without assuming
     `n k` is bounded or tends to infinity).
   - `exists_and_unique_isLinearSoficApprox` and
     `exists_and_unique_isLinearSoficApprox_of_finiteType`:
     combined existence and uniqueness of the conjugacy class of linear sofic representations.
4. **Hyperfiniteness of linear sofic representations (`rem:hyperfinite`)**:
   - `IsHyperfiniteApprox`, `isHyperfiniteApprox_def`, `isHyperfiniteApprox_iff`, and
     `isHyperfiniteApprox_of_isLinearSoficApprox`: every linear sofic representation of a finitely
     generated amenable domain admits idempotents `p_k` of codimension at most `ε n_k` such that
     `p_k * φ_k(s) * p_k` splits into invariant subspaces of uniformly bounded dimension `≤ d_ε`.

All proofs rely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2602.05039».finiteDimensional_of_isLinearSoficApprox_frequently_le`,
  `Papers.«arxiv-2602.05039».finiteDimensional_of_isLinearSoficApprox_bounded`,
  `Papers.«arxiv-2602.05039».tendsto_atTop_of_isLinearSoficApprox_of_infinite`
- `Papers.«arxiv-2602.05039».exists_gl_exact_conj_of_finiteDimensional`,
  `Papers.«arxiv-2602.05039».exists_gl_approx_conj_of_large_dim`
- `Papers.«arxiv-2602.05039».areUniformlyConjugate_of_isLinearSoficApprox`,
  `Papers.«arxiv-2602.05039».areUltraproductConjugate_of_isLinearSoficApprox`,
  `Papers.«arxiv-2602.05039».exists_and_unique_isLinearSoficApprox`,
  `Papers.«arxiv-2602.05039».exists_and_unique_isLinearSoficApprox_of_finiteType`
- `Papers.«arxiv-2602.05039».IsHyperfiniteApprox`,
  `Papers.«arxiv-2602.05039».isHyperfiniteApprox_def`,
  `Papers.«arxiv-2602.05039».isHyperfiniteApprox_iff`,
  `Papers.«arxiv-2602.05039».isHyperfiniteApprox_of_isLinearSoficApprox`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Proposition `\label{prop:FD}` (lines 640–656):
  `finiteDimensional_of_isLinearSoficApprox_frequently_le`,
  `finiteDimensional_of_isLinearSoficApprox_bounded`,
  `tendsto_atTop_of_isLinearSoficApprox_of_infinite`.
- Proof of Theorem `\label{thm:main}` (lines 125–129, 658–727):
  `exists_gl_exact_conj_of_finiteDimensional`, `exists_gl_approx_conj_of_large_dim`,
  `areUniformlyConjugate_of_isLinearSoficApprox`,
  `areUltraproductConjugate_of_isLinearSoficApprox`, `exists_and_unique_isLinearSoficApprox`,
  `exists_and_unique_isLinearSoficApprox_of_finiteType`.
- Remark (lines 728–745): `IsHyperfiniteApprox`, `isHyperfiniteApprox_def`,
  `isHyperfiniteApprox_iff`, `isHyperfiniteApprox_of_isLinearSoficApprox`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix

/-! ### 1. Dimension Growth for Infinite-Dimensional Algebras (`prop:FD`) -/

section DimensionGrowth

/-- If `φ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K` is a `d`-approximation of a nontrivial algebra
with `n₀ + 2 ≤ d`, then `0 < n₀` and `finrank K (wordSubmodule K S d) ≤ n₀`. -/
private lemma pos_and_finrank_wordSubmodule_le_of_isDApprox {K A : Type*} [Field K] [Ring A]
    [Nontrivial A] [Algebra K A] {S : Finset A} {d n₀ : ℕ}
    {φ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K}
    (hφ₀ : IsDApprox K S d φ₀) (hd : n₀ + 2 ≤ d) :
    0 < n₀ ∧ Module.finrank K ↥(wordSubmodule K S d) ≤ n₀ := by
  obtain ⟨hd_pos, _, _, _, hrank⟩ := (isDApprox_iff K S d φ₀).mp hφ₀
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have h1d_le : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hd_ge2
  have hn₀_pos : 0 < n₀ := by
    by_contra hn0
    have hn0' : n₀ = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn0'
    have hr1 := hrank 1 (one_mem_wordSubmodule K S d) one_ne_zero
    rw [Matrix.normRank_of_zero] at hr1
    linarith
  let v : Fin n₀ → K := Pi.single ⟨0, hn₀_pos⟩ 1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrFun hv0 ⟨0, hn₀_pos⟩
    simp [v] at h0
  let f : wordSubmodule K S d →ₗ[K] (Fin n₀ → K) :=
    (evalAtVec φ₀ v).comp (wordSubmodule K S d).subtype
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, ha_mem⟩ ha_ker
    by_contra ha_ne
    have ha0 : a ≠ 0 := fun h ↦ ha_ne (Subtype.ext h)
    have hr := hrank a ha_mem ha0
    rw [Matrix.normRank_def, le_div_iff₀ (Nat.cast_pos.mpr hn₀_pos)] at hr
    have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hn₀_lt_d : (n₀ : ℝ) < (d : ℝ) := by exact_mod_cast (show n₀ < d by omega)
    have hdiv_lt : (n₀ : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos').mpr hn₀_lt_d
    have hident : (1 - 1 / (d : ℝ)) * (n₀ : ℝ) = (n₀ : ℝ) - (n₀ : ℝ) / (d : ℝ) := by ring
    have hrk_gt : (n₀ : ℝ) - 1 < ((φ₀ a).rank : ℝ) := by linarith
    have hrk_ge : n₀ ≤ (φ₀ a).rank := by
      by_contra hlt
      have hle : ((φ₀ a).rank : ℝ) + 1 ≤ (n₀ : ℝ) := by
        exact_mod_cast (show (φ₀ a).rank + 1 ≤ n₀ by omega)
      linarith
    have hrn := (φ₀ a).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hker0 : Module.finrank K ↥(LinearMap.ker (φ₀ a).mulVecLin) = 0 := by
      change (φ₀ a).rank + Module.finrank K ↥(LinearMap.ker (φ₀ a).mulVecLin) = n₀ at hrn
      omega
    have hker_bot : LinearMap.ker (φ₀ a).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hv_ker : v ∈ LinearMap.ker (φ₀ a).mulVecLin := by
      simpa [f, LinearMap.mem_ker, evalAtVec_apply] using LinearMap.mem_ker.mp ha_ker
    rw [hker_bot, Submodule.mem_bot] at hv_ker
    exact hv_ne hv_ker
  refine ⟨hn₀_pos, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hf_inj

/-- If a monotone sequence of finite-dimensional subspaces of `A` has uniformly bounded dimension
`≤ N`, then it stabilizes at some index `r₀`. -/
private lemma exists_wordSubmodule_top_of_finrank_le {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) (N : ℕ)
    (hbound : ∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ N) :
    FiniteDimensional K A := by
  suffices hstab : ∀ m : ℕ, (∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ m) →
      ∃ r₀ : ℕ, ∀ r : ℕ, wordSubmodule K S r ≤ wordSubmodule K S r₀ by
    obtain ⟨r₀, hr₀⟩ := hstab N hbound
    have htop : wordSubmodule K S r₀ = ⊤ :=
      top_unique ((iSup_wordSubmodule_eq_top K hS) ▸ iSup_le hr₀)
    have heq : (⊤ : Submodule K A) ≃ₗ[K] wordSubmodule K S r₀ :=
      LinearEquiv.ofEq ⊤ (wordSubmodule K S r₀) htop.symm
    exact Module.Finite.equiv (heq.symm.trans Submodule.topEquiv)
  intro m
  induction m with
  | zero =>
    intro h0
    refine ⟨0, fun r ↦ ?_⟩
    have hbot : wordSubmodule K S r = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (h0 r))
    rw [hbot]
    exact bot_le
  | succ m ih =>
    intro hm
    by_cases hle_m : ∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ m
    · exact ih hle_m
    · push Not at hle_m
      obtain ⟨r₁, hr₁⟩ := hle_m
      have hr₁_eq : Module.finrank K ↥(wordSubmodule K S r₁) = m + 1 :=
        le_antisymm (hm r₁) hr₁
      refine ⟨r₁, fun r ↦ ?_⟩
      have hsub1 : wordSubmodule K S r₁ ≤ wordSubmodule K S (max r₁ r) :=
        wordSubmodule_mono K S (le_max_left r₁ r)
      have hfin_eq : Module.finrank K ↥(wordSubmodule K S r₁) =
          Module.finrank K ↥(wordSubmodule K S (max r₁ r)) :=
        le_antisymm (Submodule.finrank_mono hsub1) (hr₁_eq ▸ hm (max r₁ r))
      have heq_max : wordSubmodule K S r₁ = wordSubmodule K S (max r₁ r) :=
        Submodule.eq_of_le_of_finrank_eq hsub1 hfin_eq
      rw [heq_max]
      exact wordSubmodule_mono K S (le_max_right r₁ r)

/-- **Finite-dimensionality under frequently bounded matrix dimensions (`prop:FD`)**:
if `φ k : A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` is a linear sofic approximation of a finitely
generated nontrivial `K`-algebra `A` and `n k ≤ N` holds frequently as `k → ∞`, then `A` is
finite-dimensional over `K`. -/
theorem finiteDimensional_of_isLinearSoficApprox_frequently_le
    {K A : Type*} [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) {N : ℕ}
    (hN : ∃ᶠ k in Filter.atTop, n k ≤ N) :
    FiniteDimensional K A := by
  by_contra hinf
  have hunbounded : ¬ ∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ N :=
    fun hbound ↦ hinf (exists_wordSubmodule_top_of_finrank_le hS N hbound)
  push Not at hunbounded
  obtain ⟨r, hr⟩ := hunbounded
  let d : ℕ := max (N + 2) r
  have hd_pos : 0 < d := by omega
  have hφ_ev : ∀ᶠ k in Filter.atTop, IsDApprox K S d (φ k) :=
    ((isLinearSoficApprox_iff K S φ).mp hφ) d hd_pos
  obtain ⟨k, hφk, hnk⟩ := (hφ_ev.and_frequently hN).exists
  have hle_nk := (pos_and_finrank_wordSubmodule_le_of_isDApprox hφk (by omega)).2
  have hr_le_d : Module.finrank K ↥(wordSubmodule K S r) ≤
      Module.finrank K ↥(wordSubmodule K S d) :=
    Submodule.finrank_mono (wordSubmodule_mono K S (le_max_right (N + 2) r))
  omega

/-- **Finite-dimensionality under uniformly bounded matrix dimensions (`prop:FD`)**:
if `φ k : A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` is a linear sofic approximation of a finitely
generated nontrivial `K`-algebra `A` and `∀ k, n k ≤ N`, then `A` is finite-dimensional over `K`.
-/
theorem finiteDimensional_of_isLinearSoficApprox_bounded
    {K A : Type*} [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) {N : ℕ} (hN : ∀ k, n k ≤ N) :
    FiniteDimensional K A :=
  finiteDimensional_of_isLinearSoficApprox_frequently_le hS hφ
    (Filter.Eventually.of_forall hN).frequently

/-- **Matrix dimensions tend to infinity for infinite-dimensional algebras**:
if `A` is a finitely generated nontrivial infinite-dimensional `K`-algebra and `(φ_k)` is a
linear sofic approximation into `Matrix (Fin (n k)) (Fin (n k)) K`, then `n k → ∞` as `k → ∞`.
-/
theorem tendsto_atTop_of_isLinearSoficApprox_of_infinite
    {K A : Type*} [Field K] [Ring A] [Nontrivial A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) (hinf : ¬ FiniteDimensional K A) :
    Filter.Tendsto n Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  cases b with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _
  | succ N =>
    by_contra hnot
    have hfreq : ∃ᶠ k in Filter.atTop, n k ≤ N := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono fun _ h ↦ by omega
    exact hinf (finiteDimensional_of_isLinearSoficApprox_frequently_le hS hφ hfreq)

end DimensionGrowth

/-! ### 2. Pointwise Conjugacy in Finite-Dimensional and Large-Dimension Regimes -/

section PointwiseConjugacy

/-- Convert a `K`-linear automorphism `f : (Fin n₀ → K) ≃ₗ[K] (Fin n₀ → K)` into an invertible
matrix `M : GL (Fin n₀) K` satisfying `M.1 *ᵥ x = f x` and `M⁻¹.1 *ᵥ x = f.symm x`. -/
private noncomputable def glOfLinearEquiv {K : Type*} [Field K] {n₀ : ℕ}
    (f : (Fin n₀ → K) ≃ₗ[K] (Fin n₀ → K)) : GL (Fin n₀) K where
  val := LinearMap.toMatrix' f.toLinearMap
  inv := LinearMap.toMatrix' f.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp
  inv_val := by
    rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_id]
    congr 1
    ext x
    simp

private lemma glOfLinearEquiv_mulVec {K : Type*} [Field K] {n₀ : ℕ}
    (f : (Fin n₀ → K) ≃ₗ[K] (Fin n₀ → K)) (x : Fin n₀ → K) :
    (glOfLinearEquiv f).1 *ᵥ x = f x :=
  LinearMap.toMatrix'_mulVec f.toLinearMap x

private lemma inv_glOfLinearEquiv_mulVec {K : Type*} [Field K] {n₀ : ℕ}
    (f : (Fin n₀ → K) ≃ₗ[K] (Fin n₀ → K)) (x : Fin n₀ → K) :
    (glOfLinearEquiv f)⁻¹.1 *ᵥ x = f.symm x :=
  LinearMap.toMatrix'_mulVec f.symm.toLinearMap x

/-- When `wordSubmodule K S d = ⊤` and `n₀ < d` over a nontrivial algebra `A`, any
`d`-approximation `φ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K` is an exact `K`-algebra
homomorphism. -/
private noncomputable def algHomOfIsDApprox {K A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] {S : Finset A} {d n₀ : ℕ} (hd_n : n₀ < d) (hd_top : wordSubmodule K S d = ⊤)
    {φ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K} (hφ₀ : IsDApprox K S d φ₀) :
    A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K := by
  cases n₀ with
  | zero =>
    exact AlgHom.ofLinearMap φ₀ (Subsingleton.elim _ _) fun _ _ ↦ Subsingleton.elim _ _
  | succ m =>
    let n₀ := m + 1
    have hn₀_pos : 0 < n₀ := Nat.succ_pos m
    have hD : 0 < d ∧ ∃ U : Submodule K (Fin n₀ → K),
        (∀ x ∈ wordSubmodule K S d, ∀ y ∈ wordSubmodule K S d, ∀ u ∈ U,
          φ₀ (x * y) *ᵥ u = (φ₀ x * φ₀ y) *ᵥ u) ∧
        (1 - 1 / (d : ℝ)) * (n₀ : ℝ) ≤ (Module.finrank K ↥U : ℝ) ∧
        ∀ a ∈ wordSubmodule K S d, a ≠ 0 → 1 - 1 / (d : ℝ) ≤ (φ₀ a).normRank :=
      (isDApprox_iff K S d φ₀).mp hφ₀
    have hd_pos : 0 < d := hD.1
    let U : Submodule K (Fin n₀ → K) := hD.2.choose
    have hU_spec := hD.2.choose_spec
    have hmul := hU_spec.1
    have hdim := hU_spec.2.1
    have hrank := hU_spec.2.2
    have hd_pos' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hn₀_lt_d : (n₀ : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd_n
    have hdiv_lt : (n₀ : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos').mpr hn₀_lt_d
    have hident : (1 - 1 / (d : ℝ)) * (n₀ : ℝ) = (n₀ : ℝ) - (n₀ : ℝ) / (d : ℝ) := by ring
    have hU_gt : (n₀ : ℝ) - 1 < (Module.finrank K ↥U : ℝ) := by linarith
    have hU_ge : n₀ ≤ Module.finrank K ↥U := by
      by_contra hlt
      have hle : (Module.finrank K ↥U : ℝ) + 1 ≤ (n₀ : ℝ) := by
        exact_mod_cast (show Module.finrank K ↥U + 1 ≤ n₀ by omega)
      linarith
    have hU_top : U = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le U) (by rw [Module.finrank_fin_fun]; exact hU_ge))
    have hφ_mul : ∀ x y : A, φ₀ (x * y) = φ₀ x * φ₀ y := by
      intro x y
      ext i j
      have hx : x ∈ wordSubmodule K S d := by rw [hd_top]; trivial
      have hy : y ∈ wordSubmodule K S d := by rw [hd_top]; trivial
      have hu : Pi.single j (1 : K) ∈ U := by rw [hU_top]; trivial
      have hvec := congrFun (hmul x hx y hy (Pi.single j 1) hu) i
      simpa using hvec
    have hr1 := hrank 1 (by rw [hd_top]; trivial) one_ne_zero
    rw [Matrix.normRank_def, le_div_iff₀ (Nat.cast_pos.mpr hn₀_pos)] at hr1
    have hrk_gt : (n₀ : ℝ) - 1 < ((φ₀ 1).rank : ℝ) := by linarith
    have hrk_ge : n₀ ≤ (φ₀ 1).rank := by
      by_contra hlt
      have hle : ((φ₀ 1).rank : ℝ) + 1 ≤ (n₀ : ℝ) := by
        exact_mod_cast (show (φ₀ 1).rank + 1 ≤ n₀ by omega)
      linarith
    have hrn := (φ₀ 1).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hker0 : Module.finrank K ↥(LinearMap.ker (φ₀ 1).mulVecLin) = 0 := by
      change (φ₀ 1).rank + Module.finrank K ↥(LinearMap.ker (φ₀ 1).mulVecLin) = n₀ at hrn
      omega
    have hker_bot : LinearMap.ker (φ₀ 1).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hφ_one : φ₀ 1 = 1 := by
      ext i j
      let u : Fin n₀ → K := Pi.single j 1
      have hdiff : φ₀ 1 *ᵥ u - u ∈ LinearMap.ker (φ₀ 1).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          ← hφ_mul 1 1, mul_one, sub_self]
      rw [hker_bot, Submodule.mem_bot] at hdiff
      have hvec := congrFun (sub_eq_zero.mp hdiff) i
      simpa [u, Matrix.one_apply, Pi.single_apply] using hvec
    exact AlgHom.ofLinearMap φ₀ hφ_one hφ_mul

/-- Left `A`-module structure on `Fin n₀ → K` induced by `Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K`.
-/
private structure VecRep {K A : Type*} [Field K] [Ring A] [Algebra K A] {n₀ : ℕ}
    (Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K) where
  toVec : Fin n₀ → K

private instance {K A : Type*} [Field K] [Ring A] [Algebra K A] {n₀ : ℕ}
    (Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K) : AddCommGroup (VecRep Φ) where
  add x y := ⟨x.toVec + y.toVec⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toVec⟩
  sub x y := ⟨x.toVec - y.toVec⟩
  nsmul n x := ⟨n • x.toVec⟩
  zsmul z x := ⟨z • x.toVec⟩
  add_assoc x y z := congrArg VecRep.mk (add_assoc x.toVec y.toVec z.toVec)
  zero_add x := congrArg VecRep.mk (zero_add x.toVec)
  add_zero x := congrArg VecRep.mk (add_zero x.toVec)
  nsmul_zero x := congrArg VecRep.mk (zero_nsmul x.toVec)
  nsmul_succ n x := congrArg VecRep.mk (succ_nsmul x.toVec n)
  zsmul_zero' x := congrArg VecRep.mk (zero_zsmul x.toVec)
  zsmul_succ' n x := congrArg VecRep.mk (SubNegMonoid.zsmul_succ' n x.toVec)
  zsmul_neg' n x := congrArg VecRep.mk (SubNegMonoid.zsmul_neg' n x.toVec)
  neg_add_cancel x := congrArg VecRep.mk (neg_add_cancel x.toVec)
  add_comm x y := congrArg VecRep.mk (add_comm x.toVec y.toVec)
  sub_eq_add_neg x y := congrArg VecRep.mk (sub_eq_add_neg x.toVec y.toVec)

private instance {K A : Type*} [Field K] [Ring A] [Algebra K A] {n₀ : ℕ}
    (Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K) : Module K (VecRep Φ) where
  smul c x := ⟨c • x.toVec⟩
  one_smul x := congrArg VecRep.mk (one_smul K x.toVec)
  mul_smul c₁ c₂ x := congrArg VecRep.mk (mul_smul c₁ c₂ x.toVec)
  smul_zero c := congrArg VecRep.mk (smul_zero c)
  smul_add c x y := congrArg VecRep.mk (smul_add c x.toVec y.toVec)
  add_smul c₁ c₂ x := congrArg VecRep.mk (add_smul c₁ c₂ x.toVec)
  zero_smul x := congrArg VecRep.mk (zero_smul K x.toVec)

private instance {K A : Type*} [Field K] [Ring A] [Algebra K A] {n₀ : ℕ}
    (Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K) : Module A (VecRep Φ) where
  smul a x := ⟨Φ a *ᵥ x.toVec⟩
  one_smul x := congrArg VecRep.mk (by rw [map_one, Matrix.one_mulVec])
  mul_smul a b x :=
    congrArg VecRep.mk (by change Φ (a * b) *ᵥ x.toVec = Φ a *ᵥ (Φ b *ᵥ x.toVec)
                           rw [map_mul, Matrix.mulVec_mulVec])
  smul_zero a := congrArg VecRep.mk (Matrix.mulVec_zero _)
  smul_add a x y := congrArg VecRep.mk (Matrix.mulVec_add _ x.toVec y.toVec)
  add_smul a b x :=
    congrArg VecRep.mk (by change Φ (a + b) *ᵥ x.toVec = Φ a *ᵥ x.toVec + Φ b *ᵥ x.toVec
                           rw [map_add, Matrix.add_mulVec])
  zero_smul x := congrArg VecRep.mk (by rw [map_zero, Matrix.zero_mulVec])

private instance {K A : Type*} [Field K] [Ring A] [Algebra K A] {n₀ : ℕ}
    (Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K) : IsScalarTower K A (VecRep Φ) where
  smul_assoc c a x :=
    congrArg VecRep.mk (by change Φ (c • a) *ᵥ x.toVec = c • (Φ a *ᵥ x.toVec)
                           rw [map_smul, Matrix.smul_mulVec])

private def vecRepEquivK {K A : Type*} [Field K] [Ring A] [Algebra K A] {n₀ : ℕ}
    (Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K) : VecRep Φ ≃ₗ[K] (Fin n₀ → K) where
  toFun := VecRep.toVec
  invFun := VecRep.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance {K A : Type*} [Field K] [Ring A] [Algebra K A] {n₀ : ℕ}
    (Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K) : FiniteDimensional K (VecRep Φ) :=
  Module.Finite.equiv (vecRepEquivK Φ).symm

/-- **Exact conjugacy for finite-dimensional domains**:
if `A` is a finite-dimensional `K`-algebra without zero divisors with `wordSubmodule K S r₀ = ⊤`,
then any two `d`-approximations `φ₀, ψ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K` with
`max n₀ r₀ < d` are exactly conjugate by some `M : GL (Fin n₀) K`. -/
theorem exists_gl_exact_conj_of_finiteDimensional
    {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A] [FiniteDimensional K A]
    {S : Finset A} {r₀ : ℕ} (hr₀ : wordSubmodule K S r₀ = ⊤)
    {n₀ d : ℕ} (hd : max n₀ r₀ < d)
    {φ₀ ψ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K}
    (hφ₀ : IsDApprox K S d φ₀) (hψ₀ : IsDApprox K S d ψ₀) :
    ∃ M : GL (Fin n₀) K, ∀ a : A, φ₀ a = M.1 * ψ₀ a * M⁻¹.1 := by
  have hd_top : wordSubmodule K S d = ⊤ :=
    top_unique (hr₀ ▸ wordSubmodule_mono K S (by omega))
  let Φ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K :=
    algHomOfIsDApprox (by omega) hd_top hφ₀
  let Ψ : A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K :=
    algHomOfIsDApprox (by omega) hd_top hψ₀
  let _instDiv : DivisionRing A := divisionRingOfFiniteDimensional K A
  have hfin_eq : Module.finrank K (VecRep Φ) = Module.finrank K (VecRep Ψ) := by
    rw [(vecRepEquivK Φ).finrank_eq, (vecRepEquivK Ψ).finrank_eq]
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (R := A) K hfin_eq
  let f : (Fin n₀ → K) ≃ₗ[K] (Fin n₀ → K) :=
    (vecRepEquivK Φ).symm.trans ((e.restrictScalars K).trans (vecRepEquivK Ψ))
  have hf_equiv : ∀ (a : A) (x : Fin n₀ → K), f (φ₀ a *ᵥ x) = ψ₀ a *ᵥ f x := by
    intro a x
    have ha_smul : (e ⟨Φ a *ᵥ x⟩).toVec = Ψ a *ᵥ (e ⟨x⟩).toVec :=
      congrArg VecRep.toVec (e.map_smul a (⟨x⟩ : VecRep Φ))
    dsimp [f, vecRepEquivK, Φ, Ψ] at ha_smul ⊢
    simp only [LinearEquiv.restrictScalars_apply]
    cases n₀ <;> exact ha_smul
  let M : GL (Fin n₀) K := glOfLinearEquiv f.symm
  refine ⟨M, fun a ↦ ?_⟩
  ext i j
  let u : Fin n₀ → K := Pi.single j 1
  have hvec : φ₀ a *ᵥ u = (M.1 * ψ₀ a * M⁻¹.1) *ᵥ u := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, inv_glOfLinearEquiv_mulVec,
      LinearEquiv.symm_symm, ← hf_equiv a u, glOfLinearEquiv_mulVec, LinearEquiv.symm_apply_apply]
  simpa [u] using congrFun hvec i

/-- Equivalence `↥A₁ × ↥B₁ ≃ₗ[K] ↥(A₁ ⊔ B₁)` for disjoint submodules `A₁, B₁ ≤ V`. -/
private noncomputable def prodEquivSupOfDisjoint {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (A₁ B₁ : Submodule K V) (hdisj : Disjoint A₁ B₁) :
    (↥A₁ × ↥B₁) ≃ₗ[K] ↥(A₁ ⊔ B₁) :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun _ _ ↦ by ext; simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext; simp }
    ⟨fun p q hpq ↦ by
      have hval : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
      have hsub : p.1.1 - q.1.1 = q.2.1 - p.2.1 :=
        sub_eq_sub_iff_add_eq_add.mpr (hval.trans (add_comm q.1.1 q.2.1))
      have hmem1 : p.1.1 - q.1.1 ∈ A₁ := A₁.sub_mem p.1.2 q.1.2
      have hmem2 : p.1.1 - q.1.1 ∈ B₁ := hsub ▸ B₁.sub_mem q.2.2 p.2.2
      have h0 : p.1.1 - q.1.1 = 0 :=
        (Submodule.mem_bot K).mp (hdisj.eq_bot ▸ Submodule.mem_inf.mpr ⟨hmem1, hmem2⟩)
      have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp h0)
      have h2 : p.2 = q.2 := Subtype.ext (sub_eq_zero.mp (hsub.symm.trans h0)).symm
      exact Prod.ext h1 h2,
     fun z ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.2
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩⟩

private lemma prodEquivSupOfDisjoint_apply {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (A₁ B₁ : Submodule K V) (hdisj : Disjoint A₁ B₁) (p : ↥A₁ × ↥B₁) :
    (prodEquivSupOfDisjoint A₁ B₁ hdisj p : V) = p.1.1 + p.2.1 :=
  rfl

private lemma linearEquivOfEq_apply_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P Q : Submodule K V} (h : P = Q) (x : P) (hxQ : (x : V) ∈ Q) :
    LinearEquiv.ofEq P Q h x = ⟨x.1, hxQ⟩ :=
  Subtype.ext rfl

/-- Disjointness of `⨆ j : Fin ℓ, P j.castSucc` and `P (Fin.last ℓ)` from `iSupIndep P`. -/
private lemma disjoint_iSup_castSucc_last {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ : ℕ} {P : Fin (ℓ + 1) → Submodule K V} (hP : iSupIndep P) :
    Disjoint (⨆ j : Fin ℓ, P j.castSucc) (P (Fin.last ℓ)) := by
  rw [disjoint_comm]
  refine (hP (Fin.last ℓ)).mono_right ?_
  refine iSup_le fun j ↦ ?_
  exact le_iSup₂_of_le j.castSucc (Fin.castSucc_ne_last j) le_rfl

/-- Splitting `⨆ j : Fin (ℓ + 1), P j` into `(⨆ j : Fin ℓ, P j.castSucc) ⊔ P (Fin.last ℓ)`. -/
private lemma iSup_fin_succ_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ : ℕ} (P : Fin (ℓ + 1) → Submodule K V) :
    (⨆ j : Fin (ℓ + 1), P j) = (⨆ j : Fin ℓ, P j.castSucc) ⊔ P (Fin.last ℓ) := by
  refine le_antisymm ?_
    (sup_le (iSup_le fun j ↦ le_iSup P j.castSucc) (le_iSup P (Fin.last ℓ)))
  refine iSup_le fun j ↦ ?_
  exact Fin.lastCases le_sup_right
    (fun i ↦ le_sup_of_le_left (le_iSup (fun r : Fin ℓ ↦ P r.castSucc) i)) j

/-- Combine componentwise `K`-linear equivalences `P j ≃ₗ[K] Q j` along two independent
`Fin ℓ`-indexed families of submodules into a linear equivalence `↥(⨆ j, P j) ≃ₗ[K] ↥(⨆ j, Q j)`.
-/
private noncomputable def linearEquivSupOfISupIndep {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ : ℕ} (P Q : Fin ℓ → Submodule K V) (hP : iSupIndep P) (hQ : iSupIndep Q)
    (e : ∀ j : Fin ℓ, P j ≃ₗ[K] Q j) :
    ↥(⨆ j, P j) ≃ₗ[K] ↥(⨆ j, Q j) := by
  induction ℓ with
  | zero =>
    have hP0 : (⨆ j : Fin 0, P j) = ⊥ := by simp
    have hQ0 : (⨆ j : Fin 0, Q j) = ⊥ := by simp
    exact (LinearEquiv.ofEq _ _ hP0).trans (LinearEquiv.ofEq _ _ hQ0).symm
  | succ ℓ ih =>
    let P₀ : Fin ℓ → Submodule K V := fun j ↦ P j.castSucc
    let Q₀ : Fin ℓ → Submodule K V := fun j ↦ Q j.castSucc
    have hP₀ : iSupIndep P₀ := hP.comp (Fin.castSucc_injective ℓ)
    have hQ₀ : iSupIndep Q₀ := hQ.comp (Fin.castSucc_injective ℓ)
    have ih' := ih P₀ Q₀ hP₀ hQ₀ (fun j ↦ e j.castSucc)
    have hdisjP := disjoint_iSup_castSucc_last hP
    have hdisjQ := disjoint_iSup_castSucc_last hQ
    exact (LinearEquiv.ofEq _ _ (iSup_fin_succ_eq P)).trans
      ((prodEquivSupOfDisjoint _ _ hdisjP).symm.trans
        ((ih'.prodCongr (e (Fin.last ℓ))).trans
          ((prodEquivSupOfDisjoint _ _ hdisjQ).trans
            (LinearEquiv.ofEq _ _ (iSup_fin_succ_eq Q)).symm)))

private lemma linearEquivSupOfISupIndep_succ {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ : ℕ} (P Q : Fin (ℓ + 1) → Submodule K V) (hP : iSupIndep P) (hQ : iSupIndep Q)
    (e : ∀ j : Fin (ℓ + 1), P j ≃ₗ[K] Q j) :
    linearEquivSupOfISupIndep P Q hP hQ e =
      (LinearEquiv.ofEq _ _ (iSup_fin_succ_eq P)).trans
        ((prodEquivSupOfDisjoint _ _ (disjoint_iSup_castSucc_last hP)).symm.trans
          (((linearEquivSupOfISupIndep (fun j ↦ P j.castSucc) (fun j ↦ Q j.castSucc)
              (hP.comp (Fin.castSucc_injective ℓ)) (hQ.comp (Fin.castSucc_injective ℓ))
              (fun j ↦ e j.castSucc)).prodCongr (e (Fin.last ℓ))).trans
            ((prodEquivSupOfDisjoint _ _ (disjoint_iSup_castSucc_last hQ)).trans
              (LinearEquiv.ofEq _ _ (iSup_fin_succ_eq Q)).symm))) :=
  rfl

/-- `linearEquivSupOfISupIndep` agrees with `e j` on each summand `P j`. -/
private lemma linearEquivSupOfISupIndep_apply_mem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ : ℕ} (P Q : Fin ℓ → Submodule K V) (hP : iSupIndep P) (hQ : iSupIndep Q)
    (e : ∀ j : Fin ℓ, P j ≃ₗ[K] Q j) (j : Fin ℓ) (x : P j) :
    (linearEquivSupOfISupIndep P Q hP hQ e ⟨x.1, le_iSup P j x.2⟩ : V) = (e j x : V) := by
  induction ℓ with
  | zero => exact Fin.elim0 j
  | succ ℓ ih =>
    let P₀ : Fin ℓ → Submodule K V := fun i ↦ P i.castSucc
    let Q₀ : Fin ℓ → Submodule K V := fun i ↦ Q i.castSucc
    have hP₀ : iSupIndep P₀ := hP.comp (Fin.castSucc_injective ℓ)
    have hQ₀ : iSupIndep Q₀ := hQ.comp (Fin.castSucc_injective ℓ)
    revert x
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · intro x
      have hx_sup : (x : V) ∈ (⨆ i : Fin ℓ, P₀ i) ⊔ P (Fin.last ℓ) :=
        Submodule.mem_sup_right x.2
      have hpre :
          (prodEquivSupOfDisjoint (⨆ i : Fin ℓ, P₀ i) (P (Fin.last ℓ))
            (disjoint_iSup_castSucc_last hP)).symm ⟨x.1, hx_sup⟩ = (0, x) := by
        apply (prodEquivSupOfDisjoint _ _ (disjoint_iSup_castSucc_last hP)).injective
        rw [LinearEquiv.apply_symm_apply]
        ext
        simp [prodEquivSupOfDisjoint_apply]
      rw [linearEquivSupOfISupIndep_succ]
      simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
      rw [linearEquivOfEq_apply_eq _ ⟨x.1, le_iSup P (Fin.last ℓ) x.2⟩ hx_sup, hpre]
      simp [prodEquivSupOfDisjoint_apply]
    · intro x
      have hx_sup : (x : V) ∈ (⨆ r : Fin ℓ, P₀ r) ⊔ P (Fin.last ℓ) :=
        Submodule.mem_sup_left (le_iSup P₀ i x.2)
      have hpre :
          (prodEquivSupOfDisjoint (⨆ r : Fin ℓ, P₀ r) (P (Fin.last ℓ))
            (disjoint_iSup_castSucc_last hP)).symm ⟨x.1, hx_sup⟩ =
            (⟨x.1, le_iSup P₀ i x.2⟩, 0) := by
        apply (prodEquivSupOfDisjoint _ _ (disjoint_iSup_castSucc_last hP)).injective
        rw [LinearEquiv.apply_symm_apply]
        ext
        simp [prodEquivSupOfDisjoint_apply]
      have hrec := ih P₀ Q₀ hP₀ hQ₀ (fun r ↦ e r.castSucc) i x
      rw [linearEquivSupOfISupIndep_succ]
      simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
      rw [linearEquivOfEq_apply_eq _ ⟨x.1, le_iSup P i.castSucc x.2⟩ hx_sup, hpre]
      simpa [prodEquivSupOfDisjoint_apply] using hrec

/-- Extend a linear equivalence `eSup : ↥E_P ≃ₗ[K] ↥E_Q` between equal-dimension subspaces of a
finite-dimensional `K`-vector space `V` to a full automorphism `V ≃ₗ[K] V`. -/
private noncomputable def extendLinearEquivOfEq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {E_P E_Q : Submodule K V}
    (eSup : E_P ≃ₗ[K] E_Q) : V ≃ₗ[K] V :=
  let C_P := (Submodule.exists_isCompl E_P).choose
  let hCP : IsCompl E_P C_P := (Submodule.exists_isCompl E_P).choose_spec
  let C_Q := (Submodule.exists_isCompl E_Q).choose
  let hCQ : IsCompl E_Q C_Q := (Submodule.exists_isCompl E_Q).choose_spec
  have hdim_E : Module.finrank K ↥E_P = Module.finrank K ↥E_Q := eSup.finrank_eq
  have hsum_P := Submodule.finrank_add_eq_of_isCompl hCP
  have hsum_Q := Submodule.finrank_add_eq_of_isCompl hCQ
  have hdim_C : Module.finrank K ↥C_P = Module.finrank K ↥C_Q := by omega
  let eComp : C_P ≃ₗ[K] C_Q := LinearEquiv.ofFinrankEq C_P C_Q hdim_C
  (Submodule.prodEquivOfIsCompl E_P C_P hCP).symm.trans
    ((eSup.prodCongr eComp).trans (Submodule.prodEquivOfIsCompl E_Q C_Q hCQ))

private lemma extendLinearEquivOfEq_apply_mem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {E_P E_Q : Submodule K V}
    (eSup : E_P ≃ₗ[K] E_Q) (x : E_P) :
    extendLinearEquivOfEq eSup (x : V) = (eSup x : V) := by
  dsimp [extendLinearEquivOfEq]
  set C_P := (Submodule.exists_isCompl E_P).choose
  have hCP : IsCompl E_P C_P := (Submodule.exists_isCompl E_P).choose_spec
  have hpre : (Submodule.prodEquivOfIsCompl E_P C_P hCP).symm (x : V) = (x, 0) := by
    apply (Submodule.prodEquivOfIsCompl E_P C_P hCP).injective
    simp
  rw [hpre]
  simp

/-- Dimension lower bound on `W ⊓ W.comap (LinearMap.mulLeft K s)` for `(V, δ)`-invariant `W`
over a domain `A` with `1 ∈ V` and `s ∈ V`. -/
private lemma le_finrank_inf_comap_mulLeft_of_inv {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {V W : Submodule K A} [Module.Finite K W] [Module.Finite K ↥(V * W)]
    (h1 : (1 : A) ∈ V) {δ : ℝ}
    (hinv : (Module.finrank K ↥(V * W) : ℝ) < (1 + δ) * (Module.finrank K ↥W : ℝ))
    (hδ_nonneg : 0 ≤ δ) {s : A} (hs : s ∈ V) :
    (1 - δ) * (Module.finrank K ↥W : ℝ) ≤
      (Module.finrank K ↥(W ⊓ W.comap (LinearMap.mulLeft K s)) : ℝ) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have hcomap : W.comap (LinearMap.mulLeft K (0 : A)) = ⊤ := by ext w; simp
    rw [hcomap, inf_top_eq]
    have hW_nonneg : (0 : ℝ) ≤ (Module.finrank K ↥W : ℝ) := Nat.cast_nonneg _
    nlinarith
  · let ms : A →ₗ[K] A := LinearMap.mulLeft K s
    have hms_inj : Function.Injective ms := mul_right_injective₀ hs0
    let sW : Submodule K A := W.map ms
    have hsW_fin : Module.Finite K ↥sW := Module.Finite.map W ms
    have hsW_dim : Module.finrank K ↥sW = Module.finrank K ↥W :=
      (Submodule.equivMapOfInjective ms hms_inj W).symm.finrank_eq
    have hsup_le : W ⊔ sW ≤ V * W := by
      refine sup_le ?_ ?_
      · intro w hw; simpa [one_mul] using Submodule.mul_mem_mul h1 hw
      · rintro _ ⟨w, hw, rfl⟩; exact Submodule.mul_mem_mul hs hw
    have hsup_dim : Module.finrank K ↥(W ⊔ sW) ≤ Module.finrank K ↥(V * W) :=
      Submodule.finrank_mono hsup_le
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W sW
    have hinf_eq : Module.finrank K ↥(W ⊓ W.comap ms) = Module.finrank K ↥(W ⊓ sW) := by
      have himg : Submodule.map ms (W ⊓ W.comap ms) = sW ⊓ W := by
        ext z
        simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, sW]
        constructor
        · rintro ⟨w, ⟨hw, hsw⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hsw⟩
        · rintro ⟨⟨w, hw, rfl⟩, hsw⟩; exact ⟨w, ⟨hw, hsw⟩, rfl⟩
      rw [(Submodule.equivMapOfInjective ms hms_inj (W ⊓ W.comap ms)).finrank_eq, himg, inf_comm]
    have hmod_real :
        (Module.finrank K ↥(W ⊔ sW) : ℝ) + (Module.finrank K ↥(W ⊓ sW) : ℝ) =
          (Module.finrank K ↥W : ℝ) + (Module.finrank K ↥sW : ℝ) := by exact_mod_cast hmod
    have hsup_real : (Module.finrank K ↥(W ⊔ sW) : ℝ) ≤ (Module.finrank K ↥(V * W) : ℝ) :=
      Nat.cast_le.mpr hsup_dim
    have hsW_real : (Module.finrank K ↥sW : ℝ) = (Module.finrank K ↥W : ℝ) :=
      Nat.cast_inj.mpr hsW_dim
    have hinf_real :
        (Module.finrank K ↥(W ⊓ W.comap ms) : ℝ) = (Module.finrank K ↥(W ⊓ sW) : ℝ) :=
      Nat.cast_inj.mpr hinf_eq
    linarith

/-- **Quantitative asymptotic conjugacy in large matrix dimensions**:
given a finitely generated amenable domain `A` and `ε > 0`, there exist thresholds `N₀, d_B : ℕ`
(`0 < d_B`) such that for every `n₀ ≥ N₀` and any two `d_B`-approximations
`φ₀, ψ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K`, there exists `M : GL (Fin n₀) K` with
`(φ₀ s - M.1 * ψ₀ s * M⁻¹.1).normRank < ε` for all `s ∈ S`. -/
theorem exists_gl_approx_conj_of_large_dim
    {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hA : IsAmenableAlgebra K A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₀ d_B : ℕ), 0 < d_B ∧
      ∀ {n₀ : ℕ} {φ₀ ψ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K},
        N₀ ≤ n₀ → IsDApprox K S d_B φ₀ → IsDApprox K S d_B ψ₀ →
          ∃ M : GL (Fin n₀) K, ∀ s ∈ S, (φ₀ s - M.1 * ψ₀ s * M⁻¹.1).normRank < ε := by
  by_cases hε_gt1 : 1 < ε
  · refine ⟨0, 1, Nat.one_pos, fun _ _ _ ↦ ⟨1, fun s _ ↦ ?_⟩⟩
    exact (Matrix.normRank_le_one _).trans_lt hε_gt1
  push Not at hε_gt1
  let V_S : Submodule K A := Submodule.span K (insert (1 : A) (S : Set A))
  have hVS_fin : Module.Finite K V_S :=
    FiniteDimensional.span_of_finite K ((S.finite_toSet).insert 1)
  have h1_VS : (1 : A) ∈ V_S := Submodule.subset_span (Set.mem_insert 1 _)
  have hs_VS : ∀ s ∈ S, s ∈ V_S :=
    fun s hs ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hs)
  obtain ⟨W, hW_inv⟩ := hA.exists_invariant V_S (by linarith : (0 : ℝ) < ε / 4)
  obtain ⟨hW_fin, hVSW_fin, hVSW_lt⟩ := (isSubspaceInvariant_iff K V_S (ε / 4) W).mp hW_inv
  have hW_ne : W ≠ ⊥ := hW_inv.ne_bot
  have hW_pos : 0 < Module.finrank K ↥W := hW_inv.finrank_pos
  obtain ⟨r_W, hr_W⟩ := exists_le_wordSubmodule_of_finite K hS W
  obtain ⟨d₀, hd₀⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 4)
  let d : ℕ := max (max r_W 1) (d₀ + 1)
  have hd_ge1 : 1 ≤ d := (le_max_right r_W 1).trans (le_max_left _ _)
  have hW_d : W ≤ wordSubmodule K S d :=
    hr_W.trans (wordSubmodule_mono K S ((le_max_left r_W 1).trans (le_max_left _ _)))
  have h1d_lt : (1 : ℝ) / (d : ℝ) < ε / 4 := by
    have hle : (1 : ℝ) / (d : ℝ) ≤ 1 / ((d₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right (max r_W 1) (d₀ + 1))
    exact hle.trans_lt (by simpa using hd₀)
  refine ⟨4 * d * Module.finrank K ↥W, 4 * d, by omega, ?_⟩
  intro n₀ φ₀ ψ₀ hn₀ hφ₀ hψ₀
  have hn₀_pos : 0 < n₀ := by
    have : 0 < 4 * d * Module.finrank K ↥W := Nat.mul_pos (by omega) hW_pos
    omega
  have hW_4d : W ≤ wordSubmodule K S (4 * d) :=
    hW_d.trans (wordSubmodule_mono K S (by omega))
  obtain ⟨v, hv_root, hv_indep, hv_dim, hv_lb⟩ := exists_monotiling hφ₀ hW_4d hW_ne
  obtain ⟨u, hu_root, hu_indep, _, _⟩ := exists_monotiling hψ₀ hW_4d hW_ne
  let ℓ := monotilingCount (4 * d) n₀ (Module.finrank K ↥W)
  let e_comp : ∀ j : Fin ℓ, rootImage φ₀ W (v j) ≃ₗ[K] rootImage ψ₀ W (u j) :=
    fun j ↦ (hv_root j).linearEquivRootImage.symm.trans (hu_root j).linearEquivRootImage
  let eSup : ↥(⨆ j : Fin ℓ, rootImage φ₀ W (v j)) ≃ₗ[K] ↥(⨆ j : Fin ℓ, rootImage ψ₀ W (u j)) :=
    linearEquivSupOfISupIndep (fun j ↦ rootImage φ₀ W (v j)) (fun j ↦ rootImage ψ₀ W (u j))
      hv_indep hu_indep e_comp
  let f : (Fin n₀ → K) ≃ₗ[K] (Fin n₀ → K) := extendLinearEquivOfEq eSup
  have hf_map : ∀ (j : Fin ℓ) (w : W), f (φ₀ w.1 *ᵥ v j) = ψ₀ w.1 *ᵥ u j := by
    intro j w
    have hmem : φ₀ w.1 *ᵥ v j ∈ rootImage φ₀ W (v j) := mem_rootImage_iff.mpr ⟨w.1, w.2, rfl⟩
    have h1 := extendLinearEquivOfEq_apply_mem eSup
      ⟨φ₀ w.1 *ᵥ v j, le_iSup (fun i : Fin ℓ ↦ rootImage φ₀ W (v i)) j hmem⟩
    have h2 := linearEquivSupOfISupIndep_apply_mem
      (fun i : Fin ℓ ↦ rootImage φ₀ W (v i)) (fun i : Fin ℓ ↦ rootImage ψ₀ W (u i))
      hv_indep hu_indep e_comp j ⟨φ₀ w.1 *ᵥ v j, hmem⟩
    have hsymm :
        (hv_root j).linearEquivRootImage.symm ⟨φ₀ w.1 *ᵥ v j, hmem⟩ = w :=
      (hv_root j).linearEquivRootImage.symm_apply_eq.mpr
        (Subtype.ext (IsRootVector.coe_linearEquivRootImage_apply (hv_root j) w).symm)
    have h3 :
        e_comp j ⟨φ₀ w.1 *ᵥ v j, hmem⟩ =
          ⟨ψ₀ w.1 *ᵥ u j, mem_rootImage_iff.mpr ⟨w.1, w.2, rfl⟩⟩ := by
      ext
      simp [e_comp, hsymm, IsRootVector.coe_linearEquivRootImage_apply]
    exact h1.trans (h2.trans (congrArg Subtype.val h3))
  let M : GL (Fin n₀) K := glOfLinearEquiv f.symm
  have hM_mul : ∀ (j : Fin ℓ) (w : W), M.1 *ᵥ (ψ₀ w.1 *ᵥ u j) = φ₀ w.1 *ᵥ v j := by
    intro j w
    rw [glOfLinearEquiv_mulVec]
    exact f.symm_apply_eq.mpr (hf_map j w).symm
  have hMinv_mul : ∀ (j : Fin ℓ) (w : W), M⁻¹.1 *ᵥ (φ₀ w.1 *ᵥ v j) = ψ₀ w.1 *ᵥ u j := by
    intro j w
    rw [inv_glOfLinearEquiv_mulVec, LinearEquiv.symm_symm, hf_map j w]
  refine ⟨M, fun s hs ↦ ?_⟩
  let W_s : Submodule K A := W ⊓ W.comap (LinearMap.mulLeft K s)
  have hs_4d : s ∈ wordSubmodule K S (4 * d) := mem_wordSubmodule_of_mem K S hs (by omega)
  let R_s : Submodule K (Fin n₀ → K) := ⨆ j : Fin ℓ, rootImage φ₀ W_s (v j)
  have hRs_ker : R_s ≤ LinearMap.ker (φ₀ s - M.1 * ψ₀ s * M⁻¹.1).mulVecLin := by
    refine iSup_le fun j _ hmem ↦ ?_
    obtain ⟨w, hw, rfl⟩ := mem_rootImage_iff.mp hmem
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 := (hv_root j).mul_apply hs_4d (hW_4d hw.1)
    have h2 := (hu_root j).mul_apply hs_4d (hW_4d hw.1)
    rw [← Matrix.mulVec_mulVec] at h1 h2
    rw [← h1, hMinv_mul j ⟨w, hw.1⟩, ← h2, hM_mul j ⟨s * w, hw.2⟩, sub_self]
  have hRs_indep : iSupIndep (fun j : Fin ℓ ↦ rootImage φ₀ W_s (v j)) :=
    hv_indep.mono (fun j ↦ rootImage_mono φ₀ inf_le_left (v j))
  have hWs_fin : Module.Finite K ↥W_s :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective inf_le_left)
  have hRs_term_fin : ∀ j : Fin ℓ, Module.Finite K ↥(rootImage φ₀ W_s (v j)) := fun _ ↦ by
    rw [rootImage_def]
    exact Module.Finite.map W_s _
  have hRs_dim : Module.finrank K ↥R_s = ℓ * Module.finrank K ↥W_s := by
    rw [finrank_iSup_of_iSupIndep _ hRs_indep]
    have hterm : ∀ j : Fin ℓ, Module.finrank K ↥(rootImage φ₀ W_s (v j)) = Module.finrank K ↥W_s :=
      fun j ↦ finrank_rootImage_of_isRootVector ((hv_root j).mono le_rfl inf_le_left)
    simp [hterm]
  have hWs_dim : (1 - ε / 4) * (Module.finrank K ↥W : ℝ) ≤ (Module.finrank K ↥W_s : ℝ) :=
    le_finrank_inf_comap_mulLeft_of_inv h1_VS hVSW_lt (by linarith) (hs_VS s hs)
  have hrn := (φ₀ s - M.1 * ψ₀ s * M⁻¹.1).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrn
  have hker_ge : ℓ * Module.finrank K ↥W_s ≤
      Module.finrank K ↥(LinearMap.ker (φ₀ s - M.1 * ψ₀ s * M⁻¹.1).mulVecLin) :=
    hRs_dim ▸ Submodule.finrank_mono hRs_ker
  have hrk_le : ((φ₀ s - M.1 * ψ₀ s * M⁻¹.1).rank : ℝ) ≤
      (n₀ : ℝ) - (ℓ : ℝ) * (Module.finrank K ↥W_s : ℝ) := by
    have hnat : (φ₀ s - M.1 * ψ₀ s * M⁻¹.1).rank + ℓ * Module.finrank K ↥W_s ≤ n₀ := by
      change Module.finrank K ↥(LinearMap.range (φ₀ s - M.1 * ψ₀ s * M⁻¹.1).mulVecLin) + _ ≤ n₀
      omega
    have hreal : ((φ₀ s - M.1 * ψ₀ s * M⁻¹.1).rank : ℝ) +
        (ℓ : ℝ) * (Module.finrank K ↥W_s : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hnat
    linarith
  have hdimW_le : (Module.finrank K ↥W : ℝ) ≤ (1 / ((4 * d : ℕ) : ℝ)) * (n₀ : ℝ) := by
    have hnat : (4 * d : ℝ) * (Module.finrank K ↥W : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    have h4d_pos : (0 : ℝ) < (4 * d : ℝ) := by positivity
    have hdiv : (Module.finrank K ↥W : ℝ) ≤ (n₀ : ℝ) / (4 * d : ℝ) :=
      (le_div_iff₀' h4d_pos).mpr hnat
    have heq : (n₀ : ℝ) / (4 * d : ℝ) = (1 / ((4 * d : ℕ) : ℝ)) * (n₀ : ℝ) := by push_cast; ring
    linarith
  have hℓW_ge : (1 - 3 / ((4 * d : ℕ) : ℝ)) * (n₀ : ℝ) ≤
      (ℓ : ℝ) * (Module.finrank K ↥W : ℝ) := by
    rw [hv_dim, Nat.cast_mul] at hv_lb
    norm_num at hv_lb
    change (1 - 2 / ((4 : ℝ) * (d : ℝ))) * (n₀ : ℝ) ≤
      (ℓ : ℝ) * (Module.finrank K ↥W : ℝ) + (Module.finrank K ↥W : ℝ) at hv_lb
    have h4d_cast : ((4 * d : ℕ) : ℝ) = (4 : ℝ) * (d : ℝ) := by push_cast; ring
    rw [h4d_cast] at hdimW_le ⊢
    have hident : (1 - 2 / ((4 : ℝ) * (d : ℝ))) * (n₀ : ℝ) -
        (1 / ((4 : ℝ) * (d : ℝ))) * (n₀ : ℝ) =
        (1 - 3 / ((4 : ℝ) * (d : ℝ))) * (n₀ : ℝ) := by ring
    linarith
  have h1ε4_nonneg : 0 ≤ 1 - ε / 4 := by linarith
  have h34d_lt : 3 / ((4 * d : ℕ) : ℝ) < 3 * ε / 16 := by
    have hrew : 3 / ((4 * d : ℕ) : ℝ) = (3 / 4) * ((1 : ℝ) / (d : ℝ)) := by push_cast; ring
    linarith
  have hprod_ge : (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) * (n₀ : ℝ) ≤
      (ℓ : ℝ) * (Module.finrank K ↥W_s : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hWs_dim (Nat.cast_nonneg (α := ℝ) ℓ)
    have h2 := mul_le_mul_of_nonneg_left hℓW_ge h1ε4_nonneg
    linarith [show (ℓ : ℝ) * ((1 - ε / 4) * (Module.finrank K ↥W : ℝ)) =
      (1 - ε / 4) * ((ℓ : ℝ) * (Module.finrank K ↥W : ℝ)) by ring,
      show (1 - ε / 4) * ((1 - 3 / ((4 * d : ℕ) : ℝ)) * (n₀ : ℝ)) =
      (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) * (n₀ : ℝ) by ring]
  have h1ε4_pos : 0 < 1 - ε / 4 := by linarith
  have hcoeff_gt : 1 - ε < (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) := by
    have hmul : (1 - ε / 4) * (1 - 3 * ε / 16) < (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) h1ε4_pos
    have hsq : 0 ≤ 3 * ε ^ 2 / 64 := by positivity
    linarith [show (1 - ε / 4) * (1 - 3 * ε / 16) = 1 - 7 * ε / 16 + 3 * ε ^ 2 / 64 by ring]
  have hn₀_real_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
  have hfin_lt : (1 - ε) * (n₀ : ℝ) < (ℓ : ℝ) * (Module.finrank K ↥W_s : ℝ) :=
    (mul_lt_mul_of_pos_right hcoeff_gt hn₀_real_pos).trans_le hprod_ge
  rw [Matrix.normRank_def, div_lt_iff₀ hn₀_real_pos]
  linarith

end PointwiseConjugacy

/-! ### 3. Main Theorem: Existence and Uniqueness of Linear Sofic Approximations (`thm:main`) -/

section MainTheorem

/-- **Uniqueness up to uniform asymptotic conjugacy (`thm:main`)**:
any two linear sofic approximations `φ, ψ` with the same dimension sequence `n : ℕ → ℕ` of a
finitely generated amenable `K`-algebra `A` without zero divisors are uniformly asymptotically
conjugate. -/
theorem areUniformlyConjugate_of_isLinearSoficApprox
    {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hA : IsAmenableAlgebra K A) {n : ℕ → ℕ}
    {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) (hψ : IsLinearSoficApprox K S ψ) :
    AreUniformlyConjugate n S φ ψ := by
  rw [areUniformlyConjugate_iff]
  intro ε hε
  obtain ⟨N₀, d_B, hd_B, hlarge⟩ := exists_gl_approx_conj_of_large_dim hS hA hε
  by_cases hFD : FiniteDimensional K A
  · obtain ⟨r₀, hr₀⟩ := exists_le_wordSubmodule_of_finite K hS (⊤ : Submodule K A)
    have hr₀_top : wordSubmodule K S r₀ = ⊤ := top_unique hr₀
    let d_A : ℕ := max N₀ r₀ + 1
    let d : ℕ := max d_A d_B
    have hd_pos : 0 < d := by omega
    have hφ_ev := ((isLinearSoficApprox_iff K S φ).mp hφ) d hd_pos
    have hψ_ev := ((isLinearSoficApprox_iff K S ψ).mp hψ) d hd_pos
    filter_upwards [hφ_ev, hψ_ev] with k hφk hψk
    by_cases hnk : n k < N₀
    · obtain ⟨M, hM⟩ :=
        exists_gl_exact_conj_of_finiteDimensional hr₀_top (by omega : max (n k) r₀ < d_A)
          (hφk.mono (by omega) (le_max_left d_A d_B))
          (hψk.mono (by omega) (le_max_left d_A d_B))
      refine ⟨M, fun s _ ↦ ?_⟩
      rw [hM s, sub_self, Matrix.normRank_zero]
      exact hε
    · exact hlarge (by omega)
        (hφk.mono hd_B (le_max_right d_A d_B))
        (hψk.mono hd_B (le_max_right d_A d_B))
  · have hnk_ev : ∀ᶠ k in Filter.atTop, N₀ ≤ n k :=
      (Filter.tendsto_atTop.mp (tendsto_atTop_of_isLinearSoficApprox_of_infinite hS hφ hFD)) N₀
    have hφ_ev := ((isLinearSoficApprox_iff K S φ).mp hφ) d_B hd_B
    have hψ_ev := ((isLinearSoficApprox_iff K S ψ).mp hψ) d_B hd_B
    filter_upwards [hnk_ev, hφ_ev, hψ_ev] with k hnk hφk hψk
    exact hlarge hnk hφk hψk

/-- **Uniqueness up to ultraproduct conjugacy (`thm:main`)**:
any two linear sofic approximations `φ, ψ` with the same dimension sequence `n : ℕ → ℕ` of a
finitely generated amenable `K`-algebra `A` without zero divisors are conjugate in
`Matrix.Ultraproduct ω n K` along every free ultrafilter `ω : Ultrafilter ℕ`. -/
theorem areUltraproductConjugate_of_isLinearSoficApprox
    {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hA : IsAmenableAlgebra K A) {n : ℕ → ℕ}
    {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) (hψ : IsLinearSoficApprox K S ψ)
    {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    AreUltraproductConjugate ω φ ψ :=
  (areUniformlyConjugate_of_isLinearSoficApprox hS hA hφ hψ).areUltraproductConjugate
    hS hω (hφ.isAsymptoticAlgHom hS hω) (hψ.isAsymptoticAlgHom hS hω)

/-- **Main theorem (`thm:main`)**:
let `K` be any field and `A` be a finitely generated amenable `K`-algebra without zero divisors
(`Algebra.adjoin K (S : Set A) = ⊤`). Then `A` admits a linear sofic approximation with
strictly positive matrix dimensions, and any two linear sofic approximations of `A` with the same
dimension sequence are uniformly conjugate (and conjugate in `Matrix.Ultraproduct ω n K` for every
free ultrafilter `ω`). -/
theorem exists_and_unique_isLinearSoficApprox
    (K A : Type*) [Field K] [Ring A] [IsDomain A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hA : IsAmenableAlgebra K A) :
    (∃ (n : ℕ → ℕ) (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
      (∀ k, 0 < n k) ∧ IsLinearSoficApprox K S φ) ∧
    (∀ {n : ℕ → ℕ} {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K},
      IsLinearSoficApprox K S φ → IsLinearSoficApprox K S ψ →
        AreUniformlyConjugate n S φ ψ ∧
          ∀ (ω : Ultrafilter ℕ), ω.IsFree → AreUltraproductConjugate ω φ ψ) :=
  ⟨exists_isLinearSoficApprox hA S, fun hφ hψ ↦
    ⟨areUniformlyConjugate_of_isLinearSoficApprox hS hA hφ hψ,
      fun _ hω ↦ areUltraproductConjugate_of_isLinearSoficApprox hS hA hφ hψ hω⟩⟩

/-- **Main theorem (`thm:main`, `[Algebra.FiniteType K A]` form)**:
every `[Algebra.FiniteType K A]` amenable `K`-algebra without zero divisors admits a finite
generating set `S` for which a linear sofic approximation exists and all linear sofic
approximations of the same dimension sequence are uniformly and ultraproduct conjugate. -/
theorem exists_and_unique_isLinearSoficApprox_of_finiteType
    (K A : Type*) [Field K] [Ring A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (hA : IsAmenableAlgebra K A) :
    ∃ (S : Finset A), Algebra.adjoin K (S : Set A) = ⊤ ∧
      (∃ (n : ℕ → ℕ) (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
        (∀ k, 0 < n k) ∧ IsLinearSoficApprox K S φ) ∧
      (∀ {n : ℕ → ℕ} {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K},
        IsLinearSoficApprox K S φ → IsLinearSoficApprox K S ψ →
          AreUniformlyConjugate n S φ ψ ∧
            ∀ (ω : Ultrafilter ℕ), ω.IsFree → AreUltraproductConjugate ω φ ψ) := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  exact ⟨S, hS, exists_and_unique_isLinearSoficApprox K A hS hA⟩

end MainTheorem

/-! ### 4. Hyperfiniteness of Linear Sofic Approximations (`rem:hyperfinite`) -/

section HyperfiniteApprox

/-- A sequence of `K`-linear maps `φ k : A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` is
*hyperfinite* with respect to `S : Finset A` if for every `ε > 0`, there is a uniform dimension
bound `d_ε : ℕ` such that for every `k : ℕ`, there exist an idempotent matrix `p` (`p * p = p`)
of codimension `(n k : ℝ) - (p.rank : ℝ) ≤ ε * (n k : ℝ)` and an independent family of subspaces
`V : Fin r → Submodule K (Fin (n k) → K)` spanning `LinearMap.range p.mulVecLin`, each of
dimension at most `d_ε` and invariant under `(p * φ k s * p).mulVecLin` for all `s ∈ S`. -/
def IsHyperfiniteApprox (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d_ε : ℕ, ∀ k : ℕ,
    ∃ (p : Matrix (Fin (n k)) (Fin (n k)) K) (r : ℕ)
      (V : Fin r → Submodule K (Fin (n k) → K)),
      p * p = p ∧
      (n k : ℝ) - (p.rank : ℝ) ≤ ε * (n k : ℝ) ∧
      iSupIndep V ∧
      (⨆ i, V i) = LinearMap.range p.mulVecLin ∧
      (∀ i, Module.finrank K ↥(V i) ≤ d_ε) ∧
      (∀ i, ∀ s ∈ S, Submodule.map (p * φ k s * p).mulVecLin (V i) ≤ V i)

/-- Definitional unfolding of `IsHyperfiniteApprox`. -/
theorem isHyperfiniteApprox_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsHyperfiniteApprox K S φ =
      (∀ ε : ℝ, 0 < ε → ∃ d_ε : ℕ, ∀ k : ℕ,
        ∃ (p : Matrix (Fin (n k)) (Fin (n k)) K) (r : ℕ)
          (V : Fin r → Submodule K (Fin (n k) → K)),
          p * p = p ∧
          (n k : ℝ) - (p.rank : ℝ) ≤ ε * (n k : ℝ) ∧
          iSupIndep V ∧
          (⨆ i, V i) = LinearMap.range p.mulVecLin ∧
          (∀ i, Module.finrank K ↥(V i) ≤ d_ε) ∧
          (∀ i, ∀ s ∈ S, Submodule.map (p * φ k s * p).mulVecLin (V i) ≤ V i)) :=
  (rfl)

/-- Logical characterization of `IsHyperfiniteApprox`. -/
@[simp]
theorem isHyperfiniteApprox_iff (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsHyperfiniteApprox K S φ ↔
      ∀ ε : ℝ, 0 < ε → ∃ d_ε : ℕ, ∀ k : ℕ,
        ∃ (p : Matrix (Fin (n k)) (Fin (n k)) K) (r : ℕ)
          (V : Fin r → Submodule K (Fin (n k) → K)),
          p * p = p ∧
          (n k : ℝ) - (p.rank : ℝ) ≤ ε * (n k : ℝ) ∧
          iSupIndep V ∧
          (⨆ i, V i) = LinearMap.range p.mulVecLin ∧
          (∀ i, Module.finrank K ↥(V i) ≤ d_ε) ∧
          (∀ i, ∀ s ∈ S, Submodule.map (p * φ k s * p).mulVecLin (V i) ≤ V i) :=
  Iff.rfl

/-- Idempotent matrix projecting onto `R` along a complementary submodule `C` (`IsCompl R C`). -/
private noncomputable def idempotentMatrixOfIsCompl {K : Type*} [Field K] {n : ℕ}
    {R C : Submodule K (Fin n → K)} (hRC : IsCompl R C) :
    Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix'
    (R.subtype.comp ((LinearMap.fst K R C).comp
      (Submodule.prodEquivOfIsCompl R C hRC).symm.toLinearMap))

private lemma idempotentMatrixOfIsCompl_mulVec_of_mem_left {K : Type*} [Field K] {n : ℕ}
    {R C : Submodule K (Fin n → K)} (hRC : IsCompl R C) {x : Fin n → K} (hx : x ∈ R) :
    idempotentMatrixOfIsCompl hRC *ᵥ x = x := by
  dsimp [idempotentMatrixOfIsCompl]
  rw [LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
  have hpre : (Submodule.prodEquivOfIsCompl R C hRC).symm x = (⟨x, hx⟩, 0) := by
    apply (Submodule.prodEquivOfIsCompl R C hRC).injective
    rw [LinearEquiv.apply_symm_apply]
    simp
  rw [hpre]
  simp

private lemma idempotentMatrixOfIsCompl_mulVec_of_mem_right {K : Type*} [Field K] {n : ℕ}
    {R C : Submodule K (Fin n → K)} (hRC : IsCompl R C) {y : Fin n → K} (hy : y ∈ C) :
    idempotentMatrixOfIsCompl hRC *ᵥ y = 0 := by
  dsimp [idempotentMatrixOfIsCompl]
  rw [LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
  have hpre : (Submodule.prodEquivOfIsCompl R C hRC).symm y = (0, ⟨y, hy⟩) := by
    apply (Submodule.prodEquivOfIsCompl R C hRC).injective
    rw [LinearEquiv.apply_symm_apply]
    simp
  rw [hpre]
  simp

private lemma idempotentMatrixOfIsCompl_idempotent {K : Type*} [Field K] {n : ℕ}
    {R C : Submodule K (Fin n → K)} (hRC : IsCompl R C) :
    idempotentMatrixOfIsCompl hRC * idempotentMatrixOfIsCompl hRC =
      idempotentMatrixOfIsCompl hRC := by
  have hcomp :
      (R.subtype.comp ((LinearMap.fst K R C).comp
        (Submodule.prodEquivOfIsCompl R C hRC).symm.toLinearMap)).comp
      (R.subtype.comp ((LinearMap.fst K R C).comp
        (Submodule.prodEquivOfIsCompl R C hRC).symm.toLinearMap)) =
      R.subtype.comp ((LinearMap.fst K R C).comp
        (Submodule.prodEquivOfIsCompl R C hRC).symm.toLinearMap) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
      LinearMap.fst_apply]
    have hmem : ((Submodule.prodEquivOfIsCompl R C hRC).symm x).1.1 ∈ R :=
      ((Submodule.prodEquivOfIsCompl R C hRC).symm x).1.2
    have hpre : (Submodule.prodEquivOfIsCompl R C hRC).symm
        ((Submodule.prodEquivOfIsCompl R C hRC).symm x).1.1 =
        (⟨((Submodule.prodEquivOfIsCompl R C hRC).symm x).1.1, hmem⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl R C hRC).injective
      rw [LinearEquiv.apply_symm_apply]
      simp
    rw [hpre]
  dsimp [idempotentMatrixOfIsCompl]
  rw [← LinearMap.toMatrix'_comp, hcomp]

private lemma range_idempotentMatrixOfIsCompl {K : Type*} [Field K] {n : ℕ}
    {R C : Submodule K (Fin n → K)} (hRC : IsCompl R C) :
    LinearMap.range (idempotentMatrixOfIsCompl hRC).mulVecLin = R := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply]
    dsimp [idempotentMatrixOfIsCompl]
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.coe_mem _
  · intro x hx
    exact ⟨x, idempotentMatrixOfIsCompl_mulVec_of_mem_left hRC hx⟩

/-- Disjointness of two suprema `⨆ j : Fin ℓ, V j` and `⨆ j : Fin ℓ, C' j` when `V j ≤ U j`,
`C' j ≤ U j`, `Disjoint (V j) (C' j)`, and `U` is `iSupIndep`. -/
private lemma disjoint_iSup_of_le_iSupIndep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ : ℕ} {U P Q : Fin ℓ → Submodule K V} (hU : iSupIndep U)
    (hPU : ∀ j, P j ≤ U j) (hQU : ∀ j, Q j ≤ U j) (hPQ : ∀ j, Disjoint (P j) (Q j)) :
    Disjoint (⨆ j, P j) (⨆ j, Q j) := by
  induction ℓ with
  | zero =>
    have h0 : (⨆ j : Fin 0, P j) = ⊥ := by simp
    rw [h0]
    exact disjoint_bot_left
  | succ ℓ ih =>
    let U₀ : Fin ℓ → Submodule K V := fun j ↦ U j.castSucc
    let P₀ : Fin ℓ → Submodule K V := fun j ↦ P j.castSucc
    let Q₀ : Fin ℓ → Submodule K V := fun j ↦ Q j.castSucc
    have ih' := ih (hU.comp (Fin.castSucc_injective ℓ))
      (fun j ↦ hPU j.castSucc) (fun j ↦ hQU j.castSucc) (fun j ↦ hPQ j.castSucc)
    have hdisjU := disjoint_iSup_castSucc_last hU
    have hP₀_le : (⨆ j, P₀ j) ≤ ⨆ j, U₀ j := iSup_mono fun j ↦ hPU j.castSucc
    have hQ₀_le : (⨆ j, Q₀ j) ≤ ⨆ j, U₀ j := iSup_mono fun j ↦ hQU j.castSucc
    rw [iSup_fin_succ_eq P, iSup_fin_succ_eq Q, disjoint_iff, eq_bot_iff]
    rintro x ⟨hxP, hxQ⟩
    obtain ⟨p₀, hp₀, pl, hpl, rfl⟩ := Submodule.mem_sup.mp hxP
    obtain ⟨q₀, hq₀, ql, hql, heq⟩ := Submodule.mem_sup.mp hxQ
    have hdiff_prev : p₀ - q₀ ∈ ⨆ j, U₀ j := (⨆ j, U₀ j).sub_mem (hP₀_le hp₀) (hQ₀_le hq₀)
    have hdiff_last : p₀ - q₀ ∈ U (Fin.last ℓ) := by
      have hsub : p₀ - q₀ = ql - pl :=
        sub_eq_sub_iff_add_eq_add.mpr (heq.symm.trans (add_comm q₀ ql))
      rw [hsub]
      exact (U (Fin.last ℓ)).sub_mem (hQU (Fin.last ℓ) hql) (hPU (Fin.last ℓ) hpl)
    have hp₀_eq : p₀ = q₀ :=
      sub_eq_zero.mp ((Submodule.mem_bot K).mp
        (hdisjU.eq_bot ▸ Submodule.mem_inf.mpr ⟨hdiff_prev, hdiff_last⟩))
    have hpl_eq : pl = ql := by
      subst hp₀_eq
      exact (add_left_cancel heq).symm
    have hp₀_0 : p₀ = 0 :=
      (Submodule.mem_bot K).mp (ih'.eq_bot ▸ Submodule.mem_inf.mpr ⟨hp₀, hp₀_eq ▸ hq₀⟩)
    have hpl_0 : pl = 0 :=
      (Submodule.mem_bot K).mp
        ((hPQ (Fin.last ℓ)).eq_bot ▸ Submodule.mem_inf.mpr ⟨hpl, hpl_eq ▸ hql⟩)
    simp [hp₀_0, hpl_0]

/-- Lower bound on the intersection `W ⊓ ⨅ s ∈ S, W.comap (LinearMap.mulLeft K s)` for a
`(V_S, δ)`-invariant subspace `W` over a domain `A`. -/
private lemma le_finrank_inf_biInf_comap_mulLeft {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {V W : Submodule K A} [Module.Finite K W] [Module.Finite K ↥(V * W)]
    (h1 : (1 : A) ∈ V) {δ : ℝ}
    (hinv : (Module.finrank K ↥(V * W) : ℝ) < (1 + δ) * (Module.finrank K ↥W : ℝ))
    (hδ_nonneg : 0 ≤ δ) (S : Finset A) (hS_V : ∀ s ∈ S, s ∈ V) :
    (1 - (S.card : ℝ) * δ) * (Module.finrank K ↥W : ℝ) ≤
      (Module.finrank K ↥(W ⊓ ⨅ s ∈ S, W.comap (LinearMap.mulLeft K s)) : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have htop : (⨅ s ∈ (∅ : Finset A), W.comap (LinearMap.mulLeft K s)) = ⊤ := by simp
    rw [htop, inf_top_eq]
    simp
  | insert a s ha ih =>
    have hsplit :
        W ⊓ (⨅ x ∈ insert a s, W.comap (LinearMap.mulLeft K x)) =
          (W ⊓ W.comap (LinearMap.mulLeft K a)) ⊓
            (W ⊓ ⨅ x ∈ s, W.comap (LinearMap.mulLeft K x)) := by
      ext z
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      exact ⟨fun ⟨hzW, hz⟩ ↦ ⟨⟨hzW, hz a (Or.inl rfl)⟩, ⟨hzW, fun x hx ↦ hz x (Or.inr hx)⟩⟩,
        fun ⟨⟨hzW, hza⟩, ⟨_, hzs⟩⟩ ↦ ⟨hzW, fun x hx ↦ hx.elim (fun h ↦ h ▸ hza) (hzs x)⟩⟩
    have hfin1 : Module.Finite K ↥(W ⊓ W.comap (LinearMap.mulLeft K a)) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    have hfin2 : Module.Finite K ↥(W ⊓ ⨅ x ∈ s, W.comap (LinearMap.mulLeft K x)) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    have hsup_dim :
        (Module.finrank K ↥((W ⊓ W.comap (LinearMap.mulLeft K a)) ⊔
          (W ⊓ ⨅ x ∈ s, W.comap (LinearMap.mulLeft K x))) : ℝ) ≤
          (Module.finrank K ↥W : ℝ) :=
      Nat.cast_le.mpr (Submodule.finrank_mono (sup_le inf_le_left inf_le_left))
    have hmod :
        (Module.finrank K ↥((W ⊓ W.comap (LinearMap.mulLeft K a)) ⊔
          (W ⊓ ⨅ x ∈ s, W.comap (LinearMap.mulLeft K x))) : ℝ) +
        (Module.finrank K ↥((W ⊓ W.comap (LinearMap.mulLeft K a)) ⊓
          (W ⊓ ⨅ x ∈ s, W.comap (LinearMap.mulLeft K x))) : ℝ) =
        (Module.finrank K ↥(W ⊓ W.comap (LinearMap.mulLeft K a)) : ℝ) +
          (Module.finrank K ↥(W ⊓ ⨅ x ∈ s, W.comap (LinearMap.mulLeft K x)) : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq
        (W ⊓ W.comap (LinearMap.mulLeft K a)) (W ⊓ ⨅ x ∈ s, W.comap (LinearMap.mulLeft K x))
    have ha_dim := le_finrank_inf_comap_mulLeft_of_inv h1 hinv hδ_nonneg
      (hS_V a (Finset.mem_insert_self a s))
    have hs_dim := ih (fun x hx ↦ hS_V x (Finset.mem_insert_of_mem hx))
    rw [hsplit, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hident :
        (1 - ((s.card : ℝ) + 1) * δ) * (Module.finrank K ↥W : ℝ) =
          (1 - δ) * (Module.finrank K ↥W : ℝ) +
            (1 - (s.card : ℝ) * δ) * (Module.finrank K ↥W : ℝ) -
            (Module.finrank K ↥W : ℝ) := by ring
    linarith

/-- **Hyperfiniteness of linear sofic approximations (`rem:hyperfinite`)**:
every linear sofic approximation `φ` of a finitely generated amenable `K`-algebra `A` without
zero divisors is hyperfinite. -/
theorem isHyperfiniteApprox_of_isLinearSoficApprox
    {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hA : IsAmenableAlgebra K A) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) :
    IsHyperfiniteApprox K S φ := by
  intro ε hε
  by_cases hε_gt1 : 1 < ε
  · refine ⟨0, fun k ↦ ⟨0, 0, Fin.elim0, by simp, ?_, iSupIndep_subsingleton _, ?_,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    · rw [Matrix.rank_zero, Nat.cast_zero, sub_zero]
      nlinarith [Nat.cast_nonneg (α := ℝ) (n k)]
    · simp
  push Not at hε_gt1
  let V_S : Submodule K A := Submodule.span K (insert (1 : A) (S : Set A))
  have hVS_fin : Module.Finite K V_S :=
    FiniteDimensional.span_of_finite K ((S.finite_toSet).insert 1)
  have h1_VS : (1 : A) ∈ V_S := Submodule.subset_span (Set.mem_insert 1 _)
  have hs_VS : ∀ s ∈ S, s ∈ V_S :=
    fun s hs ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hs)
  let δ : ℝ := ε / (4 * (max S.card 1 : ℕ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨W, hW_inv⟩ := hA.exists_invariant V_S hδ_pos
  obtain ⟨hW_fin, hVSW_fin, hVSW_lt⟩ := (isSubspaceInvariant_iff K V_S δ W).mp hW_inv
  have hW_ne : W ≠ ⊥ := hW_inv.ne_bot
  have hW_pos : 0 < Module.finrank K ↥W := hW_inv.finrank_pos
  obtain ⟨r_W, hr_W⟩ := exists_le_wordSubmodule_of_finite K hS W
  obtain ⟨d₀, hd₀⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 4)
  let d : ℕ := max (max r_W 1) (d₀ + 1)
  have hd_ge1 : 1 ≤ d := (le_max_right r_W 1).trans (le_max_left _ _)
  have hW_d : W ≤ wordSubmodule K S d :=
    hr_W.trans (wordSubmodule_mono K S ((le_max_left r_W 1).trans (le_max_left _ _)))
  have h1d_lt : (1 : ℝ) / (d : ℝ) < ε / 4 := by
    have hle : (1 : ℝ) / (d : ℝ) ≤ 1 / ((d₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right (max r_W 1) (d₀ + 1))
    exact hle.trans_lt (by simpa using hd₀)
  let N₀ : ℕ := 4 * d * Module.finrank K ↥W
  have hφ_ev := ((isLinearSoficApprox_iff K S φ).mp hφ) (4 * d) (by omega)
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hφ_ev
  let d_ε : ℕ := max (max (Module.finrank K ↥W) N₀) ((Finset.range K₁).sup n)
  refine ⟨d_ε, fun k ↦ ?_⟩
  by_cases hsmall : k < K₁ ∨ n k < N₀
  · have hnk_le : n k ≤ d_ε := by
      rcases hsmall with hk_lt | hnk_lt
      · exact (Finset.le_sup (Finset.mem_range.mpr hk_lt)).trans (le_max_right _ _)
      · exact (Nat.le_of_lt hnk_lt).trans ((le_max_right _ _).trans (le_max_left _ _))
    refine ⟨1, 1, fun _ ↦ ⊤, mul_one 1, ?_, iSupIndep_subsingleton _, ?_, fun _ ↦ ?_,
      fun _ _ _ ↦ le_top⟩
    · rw [Matrix.rank_one, Fintype.card_fin, sub_self]
      exact mul_nonneg hε.le (Nat.cast_nonneg _)
    · have htop1 : (⨆ _ : Fin 1, (⊤ : Submodule K (Fin (n k) → K))) = ⊤ := iSup_const
      have htop2 : LinearMap.range (1 : Matrix (Fin (n k)) (Fin (n k)) K).mulVecLin = ⊤ := by
        refine top_unique fun x _ ↦ ⟨x, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.one_mulVec]
      rw [htop1, htop2]
    · rw [finrank_top, Module.finrank_fin_fun]
      exact hnk_le
  · push Not at hsmall
    obtain ⟨hk_ge, hnk_ge⟩ := hsmall
    have hφk : IsDApprox K S (4 * d) (φ k) := hK₁ k hk_ge
    have hnk_pos : 0 < n k := by
      have : 0 < N₀ := Nat.mul_pos (by omega) hW_pos
      omega
    have hW_4d : W ≤ wordSubmodule K S (4 * d) :=
      hW_d.trans (wordSubmodule_mono K S (by omega))
    obtain ⟨v, hv_root, hv_indep, hv_dim, hv_lb⟩ := exists_monotiling hφk hW_4d hW_ne
    let ℓ := monotilingCount (4 * d) (n k) (Module.finrank K ↥W)
    let W_S : Submodule K A := W ⊓ ⨅ s ∈ S, W.comap (LinearMap.mulLeft K s)
    have hWS_le_W : W_S ≤ W := inf_le_left
    have hWS_fin : Module.Finite K ↥W_S :=
      Module.Finite.of_injective (Submodule.inclusion hWS_le_W)
        (Submodule.inclusion_injective hWS_le_W)
    have hVU : ∀ j : Fin ℓ, rootImage (φ k) W_S (v j) ≤ rootImage (φ k) W (v j) :=
      fun j ↦ rootImage_mono (φ k) hWS_le_W (v j)
    have hcomp_j : ∀ j : Fin ℓ, ∃ C'_j : Submodule K (Fin (n k) → K),
        C'_j ≤ rootImage (φ k) W (v j) ∧
        Disjoint (rootImage (φ k) W_S (v j)) C'_j ∧
        rootImage (φ k) W_S (v j) ⊔ C'_j = rootImage (φ k) W (v j) := by
      intro j
      let U_j := rootImage (φ k) W (v j)
      let V_j := rootImage (φ k) W_S (v j)
      let V_sub : Submodule K ↥U_j := V_j.comap U_j.subtype
      obtain ⟨C_sub, hC_sub⟩ := Submodule.exists_isCompl V_sub
      let C'_j : Submodule K (Fin (n k) → K) := Submodule.map U_j.subtype C_sub
      have hmap_V : Submodule.map U_j.subtype V_sub = V_j :=
        Submodule.map_comap_eq_self (U_j.range_subtype.symm ▸ hVU j)
      refine ⟨C'_j, Submodule.map_subtype_le U_j C_sub, ?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        rintro _ ⟨hxV, ⟨c, hcC, rfl⟩⟩
        change U_j.subtype c ∈ V_j at hxV
        rw [← hmap_V] at hxV
        obtain ⟨v', hv'V, hv'_eq⟩ := hxV
        have hvc : v' = c := Subtype.ext hv'_eq
        subst hvc
        have hv0 : v' = 0 :=
          (Submodule.mem_bot K).mp (hC_sub.disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hv'V, hcC⟩)
        simp [hv0]
      · change V_j ⊔ C'_j = U_j
        rw [← hmap_V, ← Submodule.map_sup, hC_sub.sup_eq_top, Submodule.map_top,
          Submodule.range_subtype]
    choose C' hC'_le hVC'_disj hVC'_sup using hcomp_j
    let R : Submodule K (Fin (n k) → K) := ⨆ j : Fin ℓ, rootImage (φ k) W_S (v j)
    let C_U : Submodule K (Fin (n k) → K) := ⨆ j : Fin ℓ, C' j
    have hRCU_sup : R ⊔ C_U = ⨆ j : Fin ℓ, rootImage (φ k) W (v j) := by
      rw [← iSup_sup_eq]
      exact iSup_congr hVC'_sup
    have hRCU_disj : Disjoint R C_U :=
      disjoint_iSup_of_le_iSupIndep hv_indep hVU hC'_le hVC'_disj
    obtain ⟨C_top, hC_top⟩ := Submodule.exists_isCompl (⨆ j : Fin ℓ, rootImage (φ k) W (v j))
    let C : Submodule K (Fin (n k) → K) := C_U ⊔ C_top
    have hRC : IsCompl R C := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        rintro x ⟨hxR, hxC⟩
        obtain ⟨y, hyCU, z, hztop, rfl⟩ := Submodule.mem_sup.mp hxC
        have hxU : y + z ∈ ⨆ j : Fin ℓ, rootImage (φ k) W (v j) :=
          hRCU_sup ▸ (le_sup_left : R ≤ R ⊔ C_U) hxR
        have hyU : y ∈ ⨆ j : Fin ℓ, rootImage (φ k) W (v j) :=
          hRCU_sup ▸ (le_sup_right : C_U ≤ R ⊔ C_U) hyCU
        have hzU : z ∈ ⨆ j : Fin ℓ, rootImage (φ k) W (v j) := by
          simpa using (⨆ j : Fin ℓ, rootImage (φ k) W (v j)).sub_mem hxU hyU
        have hz0 : z = 0 :=
          (Submodule.mem_bot K).mp (hC_top.disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hzU, hztop⟩)
        subst hz0
        rw [add_zero] at hxR ⊢
        exact (Submodule.mem_bot K).mp (hRCU_disj.eq_bot ▸ Submodule.mem_inf.mpr ⟨hxR, hyCU⟩)
      · rw [codisjoint_iff, ← sup_assoc, hRCU_sup, hC_top.sup_eq_top]
    let p : Matrix (Fin (n k)) (Fin (n k)) K := idempotentMatrixOfIsCompl hRC
    refine ⟨p, ℓ, fun j ↦ rootImage (φ k) W_S (v j), idempotentMatrixOfIsCompl_idempotent hRC, ?_,
      hv_indep.mono hVU, (range_idempotentMatrixOfIsCompl hRC).symm, ?_, ?_⟩
    · have hV_fin : ∀ j : Fin ℓ, Module.Finite K ↥(rootImage (φ k) W_S (v j)) := fun _ ↦ by
        rw [rootImage_def]
        exact Module.Finite.map W_S _
      have hrk_p : p.rank = ℓ * Module.finrank K ↥W_S := by
        change Module.finrank K ↥(LinearMap.range p.mulVecLin) = _
        rw [range_idempotentMatrixOfIsCompl hRC,
          finrank_iSup_of_iSupIndep (fun j : Fin ℓ ↦ rootImage (φ k) W_S (v j))
            (hv_indep.mono hVU)]
        have hterm : ∀ j : Fin ℓ,
            Module.finrank K ↥(rootImage (φ k) W_S (v j)) = Module.finrank K ↥W_S :=
          fun j ↦ finrank_rootImage_of_isRootVector ((hv_root j).mono le_rfl hWS_le_W)
        simp [hterm]
      have hWS_dim : (1 - (S.card : ℝ) * δ) * (Module.finrank K ↥W : ℝ) ≤
          (Module.finrank K ↥W_S : ℝ) :=
        le_finrank_inf_biInf_comap_mulLeft h1_VS hVSW_lt hδ_pos.le S hs_VS
      have hScard_le : (S.card : ℝ) * δ ≤ ε / 4 := by
        dsimp [δ]
        have hmax_pos : (0 : ℝ) < (max S.card 1 : ℕ) := by positivity
        have hScard_le_max : (S.card : ℝ) ≤ (max S.card 1 : ℕ) := by
          exact_mod_cast le_max_left S.card 1
        calc (S.card : ℝ) * (ε / (4 * (max S.card 1 : ℕ)))
            ≤ (max S.card 1 : ℕ) * (ε / (4 * (max S.card 1 : ℕ))) :=
              mul_le_mul_of_nonneg_right hScard_le_max (by positivity)
          _ = ε / 4 := by
              have hne : ((max S.card 1 : ℕ) : ℝ) ≠ 0 := hmax_pos.ne'
              field_simp [hne]
      have hWS_dim' : (1 - ε / 4) * (Module.finrank K ↥W : ℝ) ≤
          (Module.finrank K ↥W_S : ℝ) := by
        have hW_nonneg : (0 : ℝ) ≤ (Module.finrank K ↥W : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hdimW_le : (Module.finrank K ↥W : ℝ) ≤ (1 / ((4 * d : ℕ) : ℝ)) * (n k : ℝ) := by
        have hnat : (4 * d : ℝ) * (Module.finrank K ↥W : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hnk_ge
        have h4d_pos : (0 : ℝ) < (4 * d : ℝ) := by positivity
        have hdiv : (Module.finrank K ↥W : ℝ) ≤ (n k : ℝ) / (4 * d : ℝ) :=
          (le_div_iff₀' h4d_pos).mpr hnat
        have heq : (n k : ℝ) / (4 * d : ℝ) = (1 / ((4 * d : ℕ) : ℝ)) * (n k : ℝ) := by
          push_cast; ring
        linarith
      have hℓW_ge : (1 - 3 / ((4 * d : ℕ) : ℝ)) * (n k : ℝ) ≤
          (ℓ : ℝ) * (Module.finrank K ↥W : ℝ) := by
        rw [hv_dim, Nat.cast_mul] at hv_lb
        norm_num at hv_lb
        change (1 - 2 / ((4 : ℝ) * (d : ℝ))) * (n k : ℝ) ≤
          (ℓ : ℝ) * (Module.finrank K ↥W : ℝ) + (Module.finrank K ↥W : ℝ) at hv_lb
        have h4d_cast : ((4 * d : ℕ) : ℝ) = (4 : ℝ) * (d : ℝ) := by push_cast; ring
        rw [h4d_cast] at hdimW_le ⊢
        have hident : (1 - 2 / ((4 : ℝ) * (d : ℝ))) * (n k : ℝ) -
            (1 / ((4 : ℝ) * (d : ℝ))) * (n k : ℝ) =
            (1 - 3 / ((4 : ℝ) * (d : ℝ))) * (n k : ℝ) := by ring
        linarith
      have h1ε4_pos : 0 < 1 - ε / 4 := by linarith
      have h34d_lt : 3 / ((4 * d : ℕ) : ℝ) < 3 * ε / 16 := by
        have hrew : 3 / ((4 * d : ℕ) : ℝ) = (3 / 4) * ((1 : ℝ) / (d : ℝ)) := by push_cast; ring
        linarith
      have hprod_ge : (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) * (n k : ℝ) ≤
          (ℓ : ℝ) * (Module.finrank K ↥W_S : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hWS_dim' (Nat.cast_nonneg (α := ℝ) ℓ)
        have h2 := mul_le_mul_of_nonneg_left hℓW_ge h1ε4_pos.le
        linarith [show (ℓ : ℝ) * ((1 - ε / 4) * (Module.finrank K ↥W : ℝ)) =
          (1 - ε / 4) * ((ℓ : ℝ) * (Module.finrank K ↥W : ℝ)) by ring,
          show (1 - ε / 4) * ((1 - 3 / ((4 * d : ℕ) : ℝ)) * (n k : ℝ)) =
          (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) * (n k : ℝ) by ring]
      have hcoeff_gt : 1 - ε < (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) := by
        have hmul : (1 - ε / 4) * (1 - 3 * ε / 16) <
            (1 - ε / 4) * (1 - 3 / ((4 * d : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left (by linarith) h1ε4_pos
        have hsq : 0 ≤ 3 * ε ^ 2 / 64 := by positivity
        linarith [show (1 - ε / 4) * (1 - 3 * ε / 16) = 1 - 7 * ε / 16 + 3 * ε ^ 2 / 64 by ring]
      have hnk_real_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk_pos
      have hfin_lt : (1 - ε) * (n k : ℝ) < (ℓ : ℝ) * (Module.finrank K ↥W_S : ℝ) :=
        (mul_lt_mul_of_pos_right hcoeff_gt hnk_real_pos).trans_le hprod_ge
      rw [hrk_p, Nat.cast_mul]
      linarith
    · intro j
      rw [finrank_rootImage_of_isRootVector ((hv_root j).mono le_rfl hWS_le_W)]
      exact (Submodule.finrank_mono hWS_le_W).trans ((le_max_left _ _).trans (le_max_left _ _))
    · intro j s hs _ hmem
      obtain ⟨_, hmem', rfl⟩ := Submodule.mem_map.mp hmem
      obtain ⟨w, hwS, rfl⟩ := mem_rootImage_iff.mp hmem'
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hx_R : φ k w *ᵥ v j ∈ R :=
        le_iSup (fun i : Fin ℓ ↦ rootImage (φ k) W_S (v i)) j
          (mem_rootImage_iff.mpr ⟨w, hwS, rfl⟩)
      rw [idempotentMatrixOfIsCompl_mulVec_of_mem_left hRC hx_R]
      have hs_4d : s ∈ wordSubmodule K S (4 * d) := mem_wordSubmodule_of_mem K S hs (by omega)
      have hmul := (hv_root j).mul_apply hs_4d (hW_4d hwS.1)
      rw [← Matrix.mulVec_mulVec] at hmul
      rw [← hmul]
      have hsw_W : s * w ∈ W :=
        (iInf₂_le s hs : (⨅ i ∈ S, W.comap (LinearMap.mulLeft K i)) ≤ _) hwS.2
      have hsw_U : φ k (s * w) *ᵥ v j ∈ rootImage (φ k) W (v j) :=
        mem_rootImage_iff.mpr ⟨s * w, hsw_W, rfl⟩
      rw [← hVC'_sup j] at hsw_U
      obtain ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩ := Submodule.mem_sup.mp hsw_U
      rw [← hy_eq, Matrix.mulVec_add,
        idempotentMatrixOfIsCompl_mulVec_of_mem_left hRC
          (le_iSup (fun i : Fin ℓ ↦ rootImage (φ k) W_S (v i)) j hy₁),
        idempotentMatrixOfIsCompl_mulVec_of_mem_right hRC
          (Submodule.mem_sup_left (le_iSup C' j hy₂)),
        add_zero]
      exact hy₁

end HyperfiniteApprox

end Papers.arxiv_2602_05039
