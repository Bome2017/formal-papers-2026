module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Zaupa, Mikael Johansson, "An
   Adaptive Multi-Parameter ADMM Algorithm for Embedded MPC", arXiv:2609.12992 (v1),
   https://arxiv.org/abs/2609.12992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12992.ErrorRecursion

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Schur-Complement Block Elimination and One-Step Superlinear Error Contraction

This module formalizes the Schur-complement block elimination and one-step superlinear error
contraction in the proof of Theorem 1 (`\label{thm:superlinear_convergence}`, Eqs. `(24)`–`(29)`,
lines 482–557) from `arXiv:2609.12992v1`:

1. **Inactive Block Operator $P^{(k+1)}$ and Eq. `(24a)` (`\label{eq:solve_I}`)**:
   - Coercivity
     $\langle v_{\mathbb{I}}, P^{(k+1)} v_{\mathbb{I}} \rangle \ge m_{\min} \|v_{\mathbb{I}}\|^2$,
     invertibility on the inactive subspace $\mathbb{I}$, inverse norm bound
     $\|(P^{(k+1)})^{-1} w\| \le m_{\min}^{-1} \|w_{\mathbb{I}}\|$ (Eq. `(27b)`, lines 539–545),
     and explicit solution formula
     $e_{\mathbb{I}}^{(k+1)} = (P^{(k+1)})^{-1}
     (-H_{\mathbb{I},\mathbb{A}}^{(k+1)} e_{\mathbb{A}}^{(k+1)} +
     \rho_{\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)})$ (`\label{eq:solve_I}`).
2. **Schur Complement $S^{(k+1)}$, Coupling Operator $B^{(k+1)}$, and Eq. `(24b)`
   (`\label{eq:solve_A}`)**:
   - Elimination of $e_{\mathbb{I}}^{(k+1)}$ yielding $S^{(k+1)} e_{\mathbb{A}}^{(k+1)} =
     B^{(k+1)} e^{(k)}$ (`\label{eq:solve_A}`).
   - Uniform operator norm bound
     $\|B^{(k+1)} e^{(k)}\| \le M_{\max} (1 + \bar{\rho}_{\mathbb{I}} / m_{\min}) \|e^{(k)}\|$
     (line 503).
   - Schur-complement coercivity lower bound
     $\langle u_{\mathbb{A}}, S^{(k+1)} u_{\mathbb{A}} \rangle \ge
     (m_{\min} + \underline{\rho}_{\mathbb{A}}^{(k)}) \|u_{\mathbb{A}}\|^2 \ge
     c_0 \beta^k \|u_{\mathbb{A}}\|^2$ and inverse norm bound
     (`inner_schurComplementS_ge`, `\label{eq:lambda_min_bound}`, lines 506–524).
3. **Active, Inactive, and Combined One-Step Error Contraction (Eqs. `(26)`–`(29)`)**:
   - Active error bound $\|e_{\mathbb{A}}^{(k+1)}\| \le c_1 (1 / \beta)^k \|e^{(k)}\|$
     (`\label{eq:e_A_norm_bound}`, line 529).
   - Inactive error bound
     $\|e_{\mathbb{I}}^{(k+1)}\| \le (M_{\max} / m_{\min}) c_1 (1 / \beta)^k \|e^{(k)}\| +
     (\bar{\rho}_0 / m_{\min}) \gamma^k \|e_{\mathbb{I}}^{(k)}\|$
     (`\label{eq:e_I_norm_bound}`, line 550).
   - Combined superlinear contraction $\|e^{(k+1)}\| \le c_2 \bar{\gamma}^k \|e^{(k)}\|$ with
     $\bar{\gamma} = \max\{\gamma, 1 / \beta\} \in (0, 1)$ (`\label{eq:error_norm_bound}`,
     line 556).

## Main declarations

- `Papers.«arxiv-2609.12992».inactiveBlockP`, `Papers.«arxiv-2609.12992».inactiveBlockPInv`,
  `Papers.«arxiv-2609.12992».schurComplementS`, `Papers.«arxiv-2609.12992».schurRhsB`.
- `Papers.«arxiv-2609.12992».norm_inactiveBlockPInv_le`,
  `Papers.«arxiv-2609.12992».solve_I_eq`,
  `Papers.«arxiv-2609.12992».solve_A_eq`,
  `Papers.«arxiv-2609.12992».norm_schurRhsB_le`,
  `Papers.«arxiv-2609.12992».inner_schurComplementS_ge`,
  `Papers.«arxiv-2609.12992».norm_activeSlice_le_of_schurComplementS`.
- `Papers.«arxiv-2609.12992».active_error_norm_bound`,
  `Papers.«arxiv-2609.12992».inactive_error_norm_bound_step`,
  `Papers.«arxiv-2609.12992».inactive_error_norm_bound`,
  `Papers.«arxiv-2609.12992».combined_error_norm_bound`.

## Source correspondence

- `main.tex`, lines 482–504 (`\label{eq:solve_I}`,
  `\label{eq:solve_A}`): `inactiveBlockP`, `inactiveBlockPInv`, `schurComplementS`, `schurRhsB`,
  `solve_I_eq`, `solve_A_eq`, `norm_schurRhsB_le`.
- `main.tex`, lines 505–530 (`\label{eq:lambda_min_bound}`,
  `\label{eq:e_A_norm_bound}`): `inner_schurComplementS_ge`,
  `norm_activeSlice_le_of_schurComplementS`, `active_error_norm_bound`.
- `main.tex`, lines 531–557 (`\label{eq:e_I_norm_bound}`,
  `\label{eq:error_norm_bound}`): `norm_inactiveBlockPInv_le`, `inactive_error_norm_bound_step`,
  `inactive_error_norm_bound`, `combined_error_norm_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12992

open Matrix Set
open scoped InnerProductSpace

section SchurComplementAnalysis

variable {m : Type*}

/-! ### Inactive Block Operator $P^{(k+1)}$ and Inverse $(P^{(k+1)})^{-1}$ (Eq. `(24a)`) -/

/-- Inactive-block operator $P^{(k+1)} v = H_{\mathbb{I},\mathbb{I}}^{(k+1)} v +
\rho_{\mathbb{I}}^{(k)} v_{\mathbb{I}}$ (line 489). -/
noncomputable def inactiveBlockP (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  hessianBlockII yStar H v + inactiveSlice yStar (diagSmul ρ v)

theorem inactiveBlockP_def (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) :
    inactiveBlockP yStar H ρ v =
      hessianBlockII yStar H v + inactiveSlice yStar (diagSmul ρ v) :=
  rfl

@[simp, grind =]
theorem activeSlice_inactiveBlockP (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) :
    activeSlice yStar (inactiveBlockP yStar H ρ v) = 0 := by
  rw [inactiveBlockP_def, activeSlice_add, hessianBlockII_def, activeSlice_inactiveSlice,
    activeSlice_inactiveSlice, add_zero]

@[simp, grind =]
theorem inactiveSlice_inactiveBlockP (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) :
    inactiveSlice yStar (inactiveBlockP yStar H ρ v) = inactiveBlockP yStar H ρ v := by
  rw [inactiveBlockP_def, inactiveSlice_add, hessianBlockII_def, inactiveSlice_idem,
    inactiveSlice_idem]

@[simp, grind =]
theorem inactiveBlockP_inactiveSlice (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) :
    inactiveBlockP yStar H ρ (inactiveSlice yStar v) = inactiveBlockP yStar H ρ v := by
  rw [inactiveBlockP_def, inactiveBlockP_def, hessianBlockII_def, hessianBlockII_def,
    inactiveSlice_idem, ← inactiveSlice_diagSmul, inactiveSlice_idem, inactiveSlice_diagSmul]

theorem inactiveBlockP_add (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (u v : EuclideanSpace ℝ m) :
    inactiveBlockP yStar H ρ (u + v) =
      inactiveBlockP yStar H ρ u + inactiveBlockP yStar H ρ v := by
  ext i
  simp only [inactiveBlockP_def, hessianBlockII_def, PiLp.add_apply,
    inactiveSlice_add, map_add, inactiveSlice_apply]
  by_cases h : yStar i = 0
  · simp [h]; ring
  · simp [h]

theorem inactiveBlockP_neg (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) :
    inactiveBlockP yStar H ρ (-v) = -inactiveBlockP yStar H ρ v := by
  ext i
  simp only [inactiveBlockP_def, hessianBlockII_def, PiLp.add_apply, PiLp.neg_apply,
    inactiveSlice_apply]
  have hneg : inactiveSlice yStar (-v) = -inactiveSlice yStar v := by
    ext j; by_cases hj : yStar j = 0 <;> simp [hj]
  rw [hneg, map_neg]
  by_cases h : yStar i = 0
  · simp [h]; ring
  · simp [h]

theorem inactiveBlockP_sub (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (u v : EuclideanSpace ℝ m) :
    inactiveBlockP yStar H ρ (u - v) =
      inactiveBlockP yStar H ρ u - inactiveBlockP yStar H ρ v := by
  rw [sub_eq_add_neg, inactiveBlockP_add, inactiveBlockP_neg, sub_eq_add_neg]

/-- Nonnegativity of $\langle v_{\mathbb{I}}, \rho_{\mathbb{I}} v_{\mathbb{I}} \rangle$ when
$\rho_i \ge 0$ on $\mathbb{I}$. -/
theorem inner_inactiveSlice_diagSmul_nonneg [Fintype m]
    {yStar : EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i) (v : EuclideanSpace ℝ m) :
    0 ≤ ⟪inactiveSlice yStar v, inactiveSlice yStar (diagSmul ρ v)⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [inactiveSlice_apply, diagSmul_apply]
  by_cases h : yStar i = 0
  · simp only [h, ↓reduceIte]
    have hi : 0 ≤ ρ i := hρI i h
    have hsq : 0 ≤ v i * v i := mul_self_nonneg (v i)
    change 0 ≤ ρ i * v i * v i
    nlinarith
  · simp [h]

/-- Coercivity of $P^{(k+1)}$ on the inactive subspace $\mathbb{I}$ (Eq. `(27b)`, lines 539–545):
$\langle v_{\mathbb{I}}, P^{(k+1)} v_{\mathbb{I}} \rangle \ge
\langle v_{\mathbb{I}}, H^{(k+1)} v_{\mathbb{I}} \rangle \ge m_{\min} \|v_{\mathbb{I}}\|^2$. -/
theorem inner_inactiveBlockP_ge [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (v : EuclideanSpace ℝ m) :
    mMin * ‖inactiveSlice yStar v‖ ^ 2 ≤
      ⟪inactiveSlice yStar v, inactiveBlockP yStar H ρ v⟫_ℝ := by
  rw [inactiveBlockP_def, inner_add_right, hessianBlockII_def, ← inner_inactiveSlice_left]
  have h1 := hH_low (inactiveSlice yStar v)
  have h2 := inner_inactiveSlice_diagSmul_nonneg hρI v
  linarith

/-- Full-space linear extension $\widetilde{P}(v) = v_{\mathbb{A}} + P^{(k+1)} v_{\mathbb{I}}$ used
to invert $P^{(k+1)}$ on the inactive subspace $\mathbb{I}$. -/
private noncomputable def extendedBlockPLinearMap (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ) :
    EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ m where
  toFun v := activeSlice yStar v + inactiveBlockP yStar H ρ v
  map_add' u v := by
    rw [activeSlice_add, inactiveBlockP_add]
    abel
  map_smul' c v := by
    ext i
    simp only [RingHom.id_apply, PiLp.add_apply, PiLp.smul_apply, activeSlice_apply,
      inactiveBlockP_def, hessianBlockII_def, inactiveSlice_smul, map_smul,
      inactiveSlice_apply, diagSmul_apply, smul_eq_mul]
    by_cases h : yStar i = 0
    · simp [h]; ring
    · simp [h]

private lemma extendedBlockPLinearMap_bijective [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i) :
    Function.Bijective (extendedBlockPLinearMap yStar H ρ) := by
  have hinj : Function.Injective (extendedBlockPLinearMap yStar H ρ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : ⟪v, extendedBlockPLinearMap yStar H ρ v⟫_ℝ = 0 := by
      rw [LinearMap.mem_ker.mp hv, inner_zero_right]
    change ⟪v, activeSlice yStar v + inactiveBlockP yStar H ρ v⟫_ℝ = 0 at h0
    rw [inner_add_right, inner_activeSlice_right, real_inner_self_eq_norm_sq,
      ← inactiveSlice_inactiveBlockP, inner_inactiveSlice_right,
      inactiveSlice_inactiveBlockP] at h0
    have hge := inner_inactiveBlockP_ge hH_low hρI v
    have hA_nn : 0 ≤ ‖activeSlice yStar v‖ ^ 2 := sq_nonneg _
    have hI_nn : 0 ≤ ‖inactiveSlice yStar v‖ ^ 2 := sq_nonneg _
    have hA_zero : ‖activeSlice yStar v‖ ^ 2 = 0 := by nlinarith
    have hI_zero : ‖inactiveSlice yStar v‖ ^ 2 = 0 := by nlinarith
    have hv_sq : ‖v‖ ^ 2 = 0 := by
      rw [norm_sq_eq_activeSlice_add_inactiveSlice yStar v, hA_zero, hI_zero, add_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Inverse operator $(P^{(k+1)})^{-1}$ on the inactive subspace $\mathbb{I}$ in Eq. `(24a)`
(`\label{eq:solve_I}`, lines 484–489). -/
noncomputable def inactiveBlockPInv (yStar : EuclideanSpace ℝ m)
    (H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (w : EuclideanSpace ℝ m) : EuclideanSpace ℝ m := by
  classical
  exact if h : ∃ u, activeSlice yStar u = 0 ∧
      inactiveBlockP yStar H ρ u = inactiveSlice yStar w
    then Classical.choose h else 0

private lemma exists_unique_inactiveBlockP_eq [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (w : EuclideanSpace ℝ m) :
    (∃ u, activeSlice yStar u = 0 ∧ inactiveBlockP yStar H ρ u = inactiveSlice yStar w) ∧
    ∀ u₁ u₂,
      activeSlice yStar u₁ = 0 → inactiveBlockP yStar H ρ u₁ = inactiveSlice yStar w →
      activeSlice yStar u₂ = 0 → inactiveBlockP yStar H ρ u₂ = inactiveSlice yStar w →
      u₁ = u₂ := by
  have hbij := extendedBlockPLinearMap_bijective hmMin hH_low hρI
  refine ⟨?_, fun u₁ u₂ hA₁ hP₁ hA₂ hP₂ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hbij.2 (inactiveSlice yStar w)
    have hA : activeSlice yStar u = 0 := by
      have h1 := congrArg (activeSlice yStar) hu
      change activeSlice yStar (activeSlice yStar u + inactiveBlockP yStar H ρ u) =
        activeSlice yStar (inactiveSlice yStar w) at h1
      rwa [activeSlice_add, activeSlice_idem, activeSlice_inactiveBlockP, add_zero,
        activeSlice_inactiveSlice] at h1
    have hP : inactiveBlockP yStar H ρ u = inactiveSlice yStar w := by
      change activeSlice yStar u + inactiveBlockP yStar H ρ u = inactiveSlice yStar w at hu
      rwa [hA, zero_add] at hu
    exact ⟨u, hA, hP⟩
  · apply hbij.1
    change activeSlice yStar u₁ + inactiveBlockP yStar H ρ u₁ =
      activeSlice yStar u₂ + inactiveBlockP yStar H ρ u₂
    rw [hA₁, hP₁, hA₂, hP₂]

theorem activeSlice_inactiveBlockPInv [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (w : EuclideanSpace ℝ m) :
    activeSlice yStar (inactiveBlockPInv yStar H ρ w) = 0 := by
  classical
  have hex := (exists_unique_inactiveBlockP_eq hmMin hH_low hρI w).1
  simp only [inactiveBlockPInv, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

theorem inactiveSlice_inactiveBlockPInv [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (w : EuclideanSpace ℝ m) :
    inactiveSlice yStar (inactiveBlockPInv yStar H ρ w) =
      inactiveBlockPInv yStar H ρ w := by
  conv_rhs => rw [← activeSlice_add_inactiveSlice yStar (inactiveBlockPInv yStar H ρ w)]
  rw [activeSlice_inactiveBlockPInv hmMin hH_low hρI w, zero_add]

theorem inactiveBlockP_inactiveBlockPInv [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (w : EuclideanSpace ℝ m) :
    inactiveBlockP yStar H ρ (inactiveBlockPInv yStar H ρ w) =
      inactiveSlice yStar w := by
  classical
  have hex := (exists_unique_inactiveBlockP_eq hmMin hH_low hρI w).1
  simp only [inactiveBlockPInv, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

theorem inactiveBlockPInv_inactiveBlockP [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (v : EuclideanSpace ℝ m) :
    inactiveBlockPInv yStar H ρ (inactiveBlockP yStar H ρ v) =
      inactiveSlice yStar v := by
  have huniq := (exists_unique_inactiveBlockP_eq hmMin hH_low hρI
    (inactiveBlockP yStar H ρ v)).2
  refine huniq _ _
    (activeSlice_inactiveBlockPInv hmMin hH_low hρI _)
    (inactiveBlockP_inactiveBlockPInv hmMin hH_low hρI _)
    (activeSlice_inactiveSlice yStar v) ?_
  rw [inactiveBlockP_inactiveSlice, inactiveSlice_inactiveBlockP]

theorem inactiveBlockPInv_add [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (w₁ w₂ : EuclideanSpace ℝ m) :
    inactiveBlockPInv yStar H ρ (w₁ + w₂) =
      inactiveBlockPInv yStar H ρ w₁ + inactiveBlockPInv yStar H ρ w₂ := by
  have huniq := (exists_unique_inactiveBlockP_eq hmMin hH_low hρI (w₁ + w₂)).2
  refine huniq _ _
    (activeSlice_inactiveBlockPInv hmMin hH_low hρI _)
    (inactiveBlockP_inactiveBlockPInv hmMin hH_low hρI _) ?_ ?_
  · rw [activeSlice_add, activeSlice_inactiveBlockPInv hmMin hH_low hρI,
      activeSlice_inactiveBlockPInv hmMin hH_low hρI, add_zero]
  · rw [inactiveBlockP_add, inactiveBlockP_inactiveBlockPInv hmMin hH_low hρI,
      inactiveBlockP_inactiveBlockPInv hmMin hH_low hρI, ← inactiveSlice_add]

theorem inactiveBlockPInv_neg [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (w : EuclideanSpace ℝ m) :
    inactiveBlockPInv yStar H ρ (-w) = -inactiveBlockPInv yStar H ρ w := by
  have huniq := (exists_unique_inactiveBlockP_eq hmMin hH_low hρI (-w)).2
  refine huniq _ _
    (activeSlice_inactiveBlockPInv hmMin hH_low hρI _)
    (inactiveBlockP_inactiveBlockPInv hmMin hH_low hρI _) ?_ ?_
  · have hneg : activeSlice yStar (-inactiveBlockPInv yStar H ρ w) =
        -activeSlice yStar (inactiveBlockPInv yStar H ρ w) := by
      simpa using activeSlice_smul yStar (-1 : ℝ) (inactiveBlockPInv yStar H ρ w)
    rw [hneg, activeSlice_inactiveBlockPInv hmMin hH_low hρI, neg_zero]
  · rw [inactiveBlockP_neg, inactiveBlockP_inactiveBlockPInv hmMin hH_low hρI]
    ext i; by_cases h : yStar i = 0 <;> simp [h]

/-- **Eq. `(27b)` (lines 539–545)**: Inverse operator norm bound
$\|(P^{(k+1)})^{-1} w\| \le \frac{1}{m_{\min}} \|w_{\mathbb{I}}\|$. -/
theorem norm_inactiveBlockPInv_le [Fintype m]
    {yStar : EuclideanSpace ℝ m} {H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hH_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (w : EuclideanSpace ℝ m) :
    ‖inactiveBlockPInv yStar H ρ w‖ ≤ mMin⁻¹ * ‖inactiveSlice yStar w‖ := by
  set u := inactiveBlockPInv yStar H ρ w
  have huI : inactiveSlice yStar u = u := inactiveSlice_inactiveBlockPInv hmMin hH_low hρI w
  have hPu : inactiveBlockP yStar H ρ u = inactiveSlice yStar w :=
    inactiveBlockP_inactiveBlockPInv hmMin hH_low hρI w
  have hcoerc := inner_inactiveBlockP_ge hH_low hρI u
  rw [huI, hPu] at hcoerc
  have hcs : ⟪u, inactiveSlice yStar w⟫_ℝ ≤ ‖u‖ * ‖inactiveSlice yStar w‖ :=
    real_inner_le_norm u (inactiveSlice yStar w)
  have hsq : mMin * ‖u‖ ^ 2 ≤ ‖u‖ * ‖inactiveSlice yStar w‖ := hcoerc.trans hcs
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]
    exact mul_nonneg (inv_nonneg.mpr hmMin.le) (norm_nonneg _)
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hmul : ‖u‖ * (mMin * ‖u‖) ≤ ‖u‖ * ‖inactiveSlice yStar w‖ := by
      linarith [show mMin * ‖u‖ ^ 2 = ‖u‖ * (mMin * ‖u‖) by ring]
    have hle : mMin * ‖u‖ ≤ ‖inactiveSlice yStar w‖ := le_of_mul_le_mul_left hmul hu_pos
    calc
      ‖u‖ = mMin⁻¹ * (mMin * ‖u‖) := by rw [inv_mul_cancel_left₀ hmMin.ne']
      _ ≤ mMin⁻¹ * ‖inactiveSlice yStar w‖ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hmMin.le)

/-- **Eq. `(24a)` (`\label{eq:solve_I}`, lines 484–488)**: Solving the inactive error block for
$e_{\mathbb{I}}^{(k+1)}$ yields
$e_{\mathbb{I}}^{(k+1)} = (P^{(k+1)})^{-1}
(-H_{\mathbb{I},\mathbb{A}}^{(k+1)} e_{\mathbb{A}}^{(k+1)} +
\rho_{\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)})$. -/
theorem solve_I_eq [Fintype m]
    {yStar eNext e : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hrec : HNext eNext + diagSmul ρ eNext =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e +
        inactiveSlice yStar (diagSmul ρ e)) :
    inactiveSlice yStar eNext =
      inactiveBlockPInv yStar HNext ρ
        (-hessianBlockIA yStar HNext eNext + inactiveSlice yStar (diagSmul ρ e)) := by
  have hinact := admm_error_recursion_inactive hrec
  have hP_eq :
      inactiveBlockP yStar HNext ρ eNext =
        -hessianBlockIA yStar HNext eNext + inactiveSlice yStar (diagSmul ρ e) := by
    rw [inactiveBlockP_def]
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hinact
    simp only [PiLp.add_apply, PiLp.neg_apply] at hi ⊢
    linarith
  rw [← hP_eq, inactiveBlockPInv_inactiveBlockP hmMin hHNext_low hρI]

/-! ### Schur Complement $S^{(k+1)}$, Coupling Operator $B^{(k+1)}$, and Eqs. `(24b)`–`(25)` -/

/-- Schur complement operator
$S^{(k+1)} v = H_{\mathbb{A},\mathbb{A}}^{(k+1)} v + \rho_{\mathbb{A}}^{(k)} v_{\mathbb{A}} -
H_{\mathbb{A},\mathbb{I}}^{(k+1)} (P^{(k+1)})^{-1} H_{\mathbb{I},\mathbb{A}}^{(k+1)} v$
in Eq. `(24c)` (line 499). -/
noncomputable def schurComplementS (yStar : EuclideanSpace ℝ m)
    (HNext : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  hessianBlockAA yStar HNext v + activeSlice yStar (diagSmul ρ v) -
    hessianBlockAI yStar HNext (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext v))

theorem schurComplementS_def (yStar : EuclideanSpace ℝ m)
    (HNext : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) :
    schurComplementS yStar HNext ρ v =
      hessianBlockAA yStar HNext v + activeSlice yStar (diagSmul ρ v) -
        hessianBlockAI yStar HNext
          (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext v)) :=
  rfl

@[simp, grind =]
theorem schurComplementS_activeSlice (yStar : EuclideanSpace ℝ m)
    (HNext : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (v : EuclideanSpace ℝ m) :
    schurComplementS yStar HNext ρ (activeSlice yStar v) =
      schurComplementS yStar HNext ρ v := by
  rw [schurComplementS_def, schurComplementS_def, hessianBlockAA_def, hessianBlockAA_def,
    hessianBlockIA_def, hessianBlockIA_def, activeSlice_idem,
    ← activeSlice_diagSmul, activeSlice_idem, activeSlice_diagSmul]

/-- Coupling right-hand side operator
$B^{(k+1)} e^{(k)} = H_{\mathbb{A},\mathbb{A}}^{(k)} e_{\mathbb{A}}^{(k)} +
H_{\mathbb{A},\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)} -
H_{\mathbb{A},\mathbb{I}}^{(k+1)} (P^{(k+1)})^{-1} \rho_{\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)}$
in Eq. `(24c)` (line 500). -/
noncomputable def schurRhsB (yStar : EuclideanSpace ℝ m)
    (HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (e : EuclideanSpace ℝ m) : EuclideanSpace ℝ m :=
  hessianBlockAA yStar H e + hessianBlockAI yStar H e -
    hessianBlockAI yStar HNext
      (inactiveBlockPInv yStar HNext ρ (inactiveSlice yStar (diagSmul ρ e)))

theorem schurRhsB_def (yStar : EuclideanSpace ℝ m)
    (HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m) (ρ : m → ℝ)
    (e : EuclideanSpace ℝ m) :
    schurRhsB yStar HNext H ρ e =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e -
        hessianBlockAI yStar HNext
          (inactiveBlockPInv yStar HNext ρ (inactiveSlice yStar (diagSmul ρ e))) :=
  rfl

/-- **Eq. `(24b)` (`\label{eq:solve_A}`, lines 491–502)**: Substituting Eq. `(24a)` into the
active error block yields $S^{(k+1)} e_{\mathbb{A}}^{(k+1)} = B^{(k+1)} e^{(k)}$. -/
theorem solve_A_eq [Fintype m]
    {yStar eNext e : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin : ℝ} (hmMin : 0 < mMin) (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    {ρ : m → ℝ} (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hrec : HNext eNext + diagSmul ρ eNext =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e +
        inactiveSlice yStar (diagSmul ρ e)) :
    schurComplementS yStar HNext ρ (activeSlice yStar eNext) =
      schurRhsB yStar HNext H ρ e := by
  rw [schurComplementS_activeSlice]
  have hact := admm_error_recursion_active hrec
  have hI := solve_I_eq hmMin hHNext_low hρI hrec
  have hAI_eq :
      hessianBlockAI yStar HNext eNext =
        -hessianBlockAI yStar HNext
            (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext eNext)) +
          hessianBlockAI yStar HNext
            (inactiveBlockPInv yStar HNext ρ (inactiveSlice yStar (diagSmul ρ e))) := by
    rw [hessianBlockAI_def, hI, inactiveBlockPInv_add hmMin hHNext_low hρI,
      inactiveBlockPInv_neg hmMin hHNext_low hρI, map_add, activeSlice_add]
    congr 1
    · rw [map_neg, hessianBlockAI_def,
        inactiveSlice_inactiveBlockPInv hmMin hHNext_low hρI]
      simpa using activeSlice_smul yStar (-1 : ℝ)
        (HNext (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext eNext)))
    · rw [hessianBlockAI_def, inactiveSlice_inactiveBlockPInv hmMin hHNext_low hρI]
  rw [schurComplementS_def, schurRhsB_def]
  ext i
  have hact_i := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hact
  have hAI_i := congrArg (fun v : EuclideanSpace ℝ m ↦ v i) hAI_eq
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply] at hact_i hAI_i ⊢
  linarith

/-- Norm bound on $\rho_{\mathbb{I}} v_{\mathbb{I}}$: if $0 \le \rho_i \le \bar{\rho}_{\mathbb{I}}$
for all $i \in \mathbb{I}$, then
$\|\mathrm{inactiveSlice}\, y^\star (\mathrm{diagSmul}\, \rho v)\| \le
\bar{\rho}_{\mathbb{I}} \|v_{\mathbb{I}}\|$. -/
theorem norm_inactiveSlice_diagSmul_le [Fintype m]
    {yStar : EuclideanSpace ℝ m} {ρ : m → ℝ} {ρMaxI : ℝ} (hρMaxI : 0 ≤ ρMaxI)
    (hρI_low : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hρI_high : ∀ i ∈ inactiveSet yStar, ρ i ≤ ρMaxI)
    (v : EuclideanSpace ℝ m) :
    ‖inactiveSlice yStar (diagSmul ρ v)‖ ≤ ρMaxI * ‖inactiveSlice yStar v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg hρMaxI (norm_nonneg (inactiveSlice yStar v)))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [inactiveSlice_apply, diagSmul_apply, real_inner_self_eq_norm_mul_norm,
    Real.norm_eq_abs]
  by_cases h : yStar i = 0
  · simp only [h, ↓reduceIte]
    have h1 : |ρ i * v i| = ρ i * |v i| := by
      rw [abs_mul, abs_of_nonneg (hρI_low i h)]
    rw [h1]
    have h2 : ρ i * |v i| ≤ ρMaxI * |v i| :=
      mul_le_mul_of_nonneg_right (hρI_high i h) (abs_nonneg _)
    have h3 : (ρ i * |v i|) * (ρ i * |v i|) ≤ (ρMaxI * |v i|) * (ρMaxI * |v i|) :=
      mul_le_mul h2 h2 (mul_nonneg (hρI_low i h) (abs_nonneg _))
        (mul_nonneg hρMaxI (abs_nonneg _))
    linarith [show ρMaxI ^ 2 * (|v i| * |v i|) = (ρMaxI * |v i|) * (ρMaxI * |v i|) by ring]
  · simp [h]

/-- **Uniform norm bound on $B^{(k+1)}$ (line 503)**: When $\|H^{(k)} v\| \le M_{\max} \|v\|$,
$\|H^{(k+1)} v\| \le M_{\max} \|v\|$, $H^{(k+1)} \succeq m_{\min} I$, and
$0 \le \rho_i^{(k)} \le \bar{\rho}_{\mathbb{I}}$ on $\mathbb{I}$,
$\|B^{(k+1)} e^{(k)}\| \le M_{\max} (1 + \bar{\rho}_{\mathbb{I}} / m_{\min}) \|e^{(k)}\|$. -/
theorem norm_schurRhsB_le [Fintype m]
    {yStar : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin MMax ρMaxI : ℝ} (hmMin : 0 < mMin) (hMMax : 0 ≤ MMax) (hρMaxI : 0 ≤ ρMaxI)
    (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    (hHNext_norm : ∀ v, ‖HNext v‖ ≤ MMax * ‖v‖)
    (hH_norm : ∀ v, ‖H v‖ ≤ MMax * ‖v‖)
    {ρ : m → ℝ} (hρI_low : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hρI_high : ∀ i ∈ inactiveSet yStar, ρ i ≤ ρMaxI)
    (e : EuclideanSpace ℝ m) :
    ‖schurRhsB yStar HNext H ρ e‖ ≤ MMax * (1 + ρMaxI / mMin) * ‖e‖ := by
  rw [schurRhsB_def, ← activeSlice_map_eq_hessianBlockAA_add_AI]
  have h1 : ‖activeSlice yStar (H e)‖ ≤ MMax * ‖e‖ :=
    (norm_activeSlice_le yStar (H e)).trans (hH_norm e)
  set w := inactiveSlice yStar (diagSmul ρ e)
  set u := inactiveBlockPInv yStar HNext ρ w
  have h2 : ‖hessianBlockAI yStar HNext u‖ ≤ MMax * (ρMaxI / mMin) * ‖e‖ := by
    rw [hessianBlockAI_def]
    calc
      ‖activeSlice yStar (HNext (inactiveSlice yStar u))‖ ≤
          ‖HNext (inactiveSlice yStar u)‖ := norm_activeSlice_le yStar _
      _ ≤ MMax * ‖inactiveSlice yStar u‖ := hHNext_norm _
      _ ≤ MMax * ‖u‖ := mul_le_mul_of_nonneg_left (norm_inactiveSlice_le yStar u) hMMax
      _ ≤ MMax * (mMin⁻¹ * ‖inactiveSlice yStar w‖) :=
        mul_le_mul_of_nonneg_left (norm_inactiveBlockPInv_le hmMin hHNext_low hρI_low w) hMMax
      _ = MMax * mMin⁻¹ * ‖w‖ := by rw [inactiveSlice_idem, mul_assoc]
      _ ≤ MMax * mMin⁻¹ * (ρMaxI * ‖inactiveSlice yStar e‖) :=
        mul_le_mul_of_nonneg_left
          (norm_inactiveSlice_diagSmul_le hρMaxI hρI_low hρI_high e)
          (mul_nonneg hMMax (inv_nonneg.mpr hmMin.le))
      _ ≤ MMax * mMin⁻¹ * (ρMaxI * ‖e‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_inactiveSlice_le yStar e) hρMaxI)
          (mul_nonneg hMMax (inv_nonneg.mpr hmMin.le))
      _ = MMax * (ρMaxI / mMin) * ‖e‖ := by rw [div_eq_mul_inv]; ring
  calc
    ‖activeSlice yStar (H e) - hessianBlockAI yStar HNext u‖ ≤
        ‖activeSlice yStar (H e)‖ + ‖hessianBlockAI yStar HNext u‖ := norm_sub_le _ _
    _ ≤ MMax * ‖e‖ + MMax * (ρMaxI / mMin) * ‖e‖ := add_le_add h1 h2
    _ = MMax * (1 + ρMaxI / mMin) * ‖e‖ := by ring

/-- Lower bound on $\langle u_{\mathbb{A}}, \rho_{\mathbb{A}} u_{\mathbb{A}} \rangle$ when
$\rho_i \ge \underline{\rho}_{\mathbb{A}}$ for all $i \in \mathbb{A}$. -/
theorem inner_activeSlice_diagSmul_ge [Fintype m]
    {yStar : EuclideanSpace ℝ m} {ρ : m → ℝ} {ρMinA : ℝ}
    (hρA : ∀ i ∈ activeSet yStar, ρMinA ≤ ρ i) (u : EuclideanSpace ℝ m) :
    ρMinA * ‖activeSlice yStar u‖ ^ 2 ≤
      ⟪activeSlice yStar u, activeSlice yStar (diagSmul ρ u)⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [activeSlice_apply, diagSmul_apply]
  by_cases h : yStar i = 0
  · simp [h]
  · simp only [Ne, h, not_false_eq_true, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    have hi : ρMinA ≤ ρ i := hρA i h
    have hsq : 0 ≤ u i * u i := mul_self_nonneg (u i)
    nlinarith

/-- **Eq. `(25)` (`\label{eq:lambda_min_bound}`, lines 506–524)**: Schur-complement coercivity lower
bound $\langle u_{\mathbb{A}}, S^{(k+1)} u_{\mathbb{A}} \rangle \ge
(m_{\min} + \underline{\rho}_{\mathbb{A}}) \|u_{\mathbb{A}}\|^2$. -/
theorem inner_schurComplementS_ge [Fintype m]
    {yStar : EuclideanSpace ℝ m} {HNext : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin ρMinA : ℝ} (hmMin : 0 < mMin) (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    {ρ : m → ℝ} (hρA : ∀ i ∈ activeSet yStar, ρMinA ≤ ρ i)
    (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (u : EuclideanSpace ℝ m) :
    (mMin + ρMinA) * ‖activeSlice yStar u‖ ^ 2 ≤
      ⟪activeSlice yStar u, schurComplementS yStar HNext ρ (activeSlice yStar u)⟫_ℝ := by
  set uA := activeSlice yStar u
  set uI := -inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext uA)
  have huA_act : activeSlice yStar uA = uA := activeSlice_idem yStar u
  have huI_inact : inactiveSlice yStar uI = uI := by
    dsimp only [uI]
    have hneg :
        inactiveSlice yStar (-inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext uA)) =
          -inactiveSlice yStar
            (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext uA)) := by
      simpa using inactiveSlice_smul yStar (-1 : ℝ)
        (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext uA))
    rw [hneg, inactiveSlice_inactiveBlockPInv hmMin hHNext_low hρI]
  have hPuI :
      hessianBlockIA yStar HNext uA + inactiveBlockP yStar HNext ρ uI = 0 := by
    dsimp only [uI]
    rw [inactiveBlockP_neg, inactiveBlockP_inactiveBlockPInv hmMin hHNext_low hρI,
      hessianBlockIA_def, inactiveSlice_idem, add_neg_cancel]
  have hSuA :
      schurComplementS yStar HNext ρ uA =
        hessianBlockAA yStar HNext uA + activeSlice yStar (diagSmul ρ uA) +
          hessianBlockAI yStar HNext uI := by
    rw [schurComplementS_def, sub_eq_add_neg]
    congr 1
    change -hessianBlockAI yStar HNext
        (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext uA)) =
      activeSlice yStar (HNext (inactiveSlice yStar uI))
    rw [huI_inact, hessianBlockAI_def,
      inactiveSlice_inactiveBlockPInv hmMin hHNext_low hρI]
    dsimp only [uI]
    rw [map_neg]
    simpa using (activeSlice_smul yStar (-1 : ℝ)
      (HNext (inactiveBlockPInv yStar HNext ρ (hessianBlockIA yStar HNext uA)))).symm
  have hquad_ident :
      ⟪uA, schurComplementS yStar HNext ρ uA⟫_ℝ =
        ⟪uA + uI, HNext (uA + uI)⟫_ℝ +
          ⟪uI, inactiveSlice yStar (diagSmul ρ uI)⟫_ℝ +
          ⟪uA, activeSlice yStar (diagSmul ρ uA)⟫_ℝ := by
    rw [hSuA, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right]
    have hA1 : ⟪uA, hessianBlockAA yStar HNext uA⟫_ℝ = ⟪uA, HNext uA⟫_ℝ := by
      rw [hessianBlockAA_def, huA_act]
      exact (inner_activeSlice_left yStar u (HNext uA)).symm
    have hA2 : ⟪uA, hessianBlockAI yStar HNext uI⟫_ℝ = ⟪uA, HNext uI⟫_ℝ := by
      rw [hessianBlockAI_def, huI_inact]
      exact (inner_activeSlice_left yStar u (HNext uI)).symm
    have hI0 :
        ⟪uI, HNext uA⟫_ℝ + ⟪uI, HNext uI⟫_ℝ + ⟪uI, inactiveSlice yStar (diagSmul ρ uI)⟫_ℝ = 0 := by
      have hI1 : ⟪uI, HNext uA⟫_ℝ = ⟪uI, hessianBlockIA yStar HNext uA⟫_ℝ := by
        rw [hessianBlockIA_def, huA_act, ← huI_inact, inner_inactiveSlice_left]
      have hI2 : ⟪uI, HNext uI⟫_ℝ = ⟪uI, hessianBlockII yStar HNext uI⟫_ℝ := by
        rw [hessianBlockII_def, huI_inact, ← huI_inact, inner_inactiveSlice_left]
      rw [hI1, hI2, ← inner_add_right, ← inner_add_right,
        add_assoc (hessianBlockIA yStar HNext uA), ← inactiveBlockP_def, hPuI, inner_zero_right]
    linarith
  rw [hquad_ident]
  have hH_ge : mMin * ‖uA‖ ^ 2 ≤ ⟪uA + uI, HNext (uA + uI)⟫_ℝ := by
    have h1 := hHNext_low (uA + uI)
    have h2 : ‖uA‖ ^ 2 ≤ ‖uA + uI‖ ^ 2 := by
      have horth : ⟪uA, uI⟫_ℝ = 0 := by
        rw [← huA_act, ← huI_inact, inner_activeSlice_inactiveSlice]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖uI‖]
    exact (mul_le_mul_of_nonneg_left h2 hmMin.le).trans h1
  have hρI_nn : 0 ≤ ⟪uI, inactiveSlice yStar (diagSmul ρ uI)⟫_ℝ := by
    have h := inner_inactiveSlice_diagSmul_nonneg hρI uI
    rwa [huI_inact] at h
  have hρA_ge : ρMinA * ‖uA‖ ^ 2 ≤ ⟪uA, activeSlice yStar (diagSmul ρ uA)⟫_ℝ := by
    have h := inner_activeSlice_diagSmul_ge hρA uA
    rwa [huA_act] at h
  linarith

/-- **Eq. `(25b)` (lines 521–524)**: Inverse Schur-complement norm bound
$\|u_{\mathbb{A}}\| \le \frac{1}{m_{\min} + \underline{\rho}_{\mathbb{A}}}
\|S^{(k+1)} u_{\mathbb{A}}\|$. -/
theorem norm_activeSlice_le_of_schurComplementS [Fintype m]
    {yStar : EuclideanSpace ℝ m} {HNext : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin ρMinA : ℝ} (hmMin : 0 < mMin) (hρMinA : 0 ≤ ρMinA)
    (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    {ρ : m → ℝ} (hρA : ∀ i ∈ activeSet yStar, ρMinA ≤ ρ i)
    (hρI : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (u : EuclideanSpace ℝ m) :
    ‖activeSlice yStar u‖ ≤
      (mMin + ρMinA)⁻¹ * ‖schurComplementS yStar HNext ρ (activeSlice yStar u)‖ := by
  set uA := activeSlice yStar u
  have hcoerc := inner_schurComplementS_ge hmMin hHNext_low hρA hρI u
  have hcs :
      ⟪uA, schurComplementS yStar HNext ρ uA⟫_ℝ ≤
        ‖uA‖ * ‖schurComplementS yStar HNext ρ uA‖ :=
    real_inner_le_norm _ _
  have hsq : (mMin + ρMinA) * ‖uA‖ ^ 2 ≤ ‖uA‖ * ‖schurComplementS yStar HNext ρ uA‖ :=
    hcoerc.trans hcs
  have hpos : 0 < mMin + ρMinA := add_pos_of_pos_of_nonneg hmMin hρMinA
  by_cases hu0 : ‖uA‖ = 0
  · rw [hu0]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)
  · have hu_pos : 0 < ‖uA‖ := lt_of_le_of_ne (norm_nonneg uA) (Ne.symm hu0)
    have hmul : ‖uA‖ * ((mMin + ρMinA) * ‖uA‖) ≤ ‖uA‖ * ‖schurComplementS yStar HNext ρ uA‖ := by
      linarith [show (mMin + ρMinA) * ‖uA‖ ^ 2 = ‖uA‖ * ((mMin + ρMinA) * ‖uA‖) by ring]
    have hle : (mMin + ρMinA) * ‖uA‖ ≤ ‖schurComplementS yStar HNext ρ uA‖ :=
      le_of_mul_le_mul_left hmul hu_pos
    calc
      ‖uA‖ = (mMin + ρMinA)⁻¹ * ((mMin + ρMinA) * ‖uA‖) := by
        rw [inv_mul_cancel_left₀ hpos.ne']
      _ ≤ (mMin + ρMinA)⁻¹ * ‖schurComplementS yStar HNext ρ uA‖ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)

/-! ### Active, Inactive, and Combined One-Step Error Contraction (Eqs. `(26)`–`(29)`) -/

/-- **Eq. `(26)` (`\label{eq:e_A_norm_bound}`, lines 526–530)**: Active error norm bound
$\|e_{\mathbb{A}}^{(k+1)}\| \le c_1 (1 / \beta)^k \|e^{(k)}\|$ with
$c_1 = M_{\max} (1 + \bar{\rho}_0 / m_{\min}) / c_0$. -/
theorem active_error_norm_bound [Fintype m]
    {yStar eNext e : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin MMax c₀ ρMax₀ β : ℝ} {k : ℕ}
    (hmMin : 0 < mMin) (hMMax : 0 ≤ MMax) (hc₀ : 0 < c₀) (hρMax₀ : 0 ≤ ρMax₀) (hβ : 0 < β)
    (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    (hHNext_norm : ∀ v, ‖HNext v‖ ≤ MMax * ‖v‖)
    (hH_norm : ∀ v, ‖H v‖ ≤ MMax * ‖v‖)
    {ρ : m → ℝ}
    (hρA : ∀ i ∈ activeSet yStar, c₀ * β ^ k ≤ ρ i)
    (hρI_low : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hρI_high : ∀ i ∈ inactiveSet yStar, ρ i ≤ ρMax₀)
    (hrec : HNext eNext + diagSmul ρ eNext =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e +
        inactiveSlice yStar (diagSmul ρ e)) :
    ‖activeSlice yStar eNext‖ ≤
      (MMax * (1 + ρMax₀ / mMin) / c₀) * (1 / β) ^ k * ‖e‖ := by
  have hc₀β_pos : 0 < c₀ * β ^ k := mul_pos hc₀ (pow_pos hβ k)
  have hS_bound :=
    norm_activeSlice_le_of_schurComplementS hmMin hc₀β_pos.le hHNext_low hρA hρI_low eNext
  rw [solve_A_eq hmMin hHNext_low hρI_low hrec] at hS_bound
  have hB_bound :=
    norm_schurRhsB_le hmMin hMMax hρMax₀ hHNext_low hHNext_norm hH_norm hρI_low hρI_high e
  have hinv_le : (mMin + c₀ * β ^ k)⁻¹ ≤ (c₀ * β ^ k)⁻¹ :=
    inv_anti₀ hc₀β_pos (by linarith)
  calc
    ‖activeSlice yStar eNext‖ ≤
        (mMin + c₀ * β ^ k)⁻¹ * ‖schurRhsB yStar HNext H ρ e‖ := hS_bound
    _ ≤ (c₀ * β ^ k)⁻¹ * (MMax * (1 + ρMax₀ / mMin) * ‖e‖) :=
      mul_le_mul hinv_le hB_bound (norm_nonneg _) (inv_nonneg.mpr hc₀β_pos.le)
    _ = (MMax * (1 + ρMax₀ / mMin) / c₀) * (1 / β) ^ k * ‖e‖ := by
      rw [mul_inv, one_div, inv_pow, div_eq_mul_inv]
      ring

/-- **Eq. `(27a)` (lines 532–537)**: One-step inactive error bound
$\|e_{\mathbb{I}}^{(k+1)}\| \le \frac{1}{m_{\min}}
(\|H_{\mathbb{I},\mathbb{A}}^{(k+1)} e_{\mathbb{A}}^{(k+1)}\| +
\|\rho_{\mathbb{I}}^{(k)} e_{\mathbb{I}}^{(k)}\|) \le
\frac{M_{\max}}{m_{\min}} \|e_{\mathbb{A}}^{(k+1)}\| +
\frac{\bar{\rho}_{\mathbb{I}}}{m_{\min}} \|e_{\mathbb{I}}^{(k)}\|$. -/
theorem inactive_error_norm_bound_step [Fintype m]
    {yStar eNext e : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin MMax ρMaxI : ℝ}
    (hmMin : 0 < mMin) (hρMaxI : 0 ≤ ρMaxI)
    (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    (hHNext_norm : ∀ v, ‖HNext v‖ ≤ MMax * ‖v‖)
    {ρ : m → ℝ}
    (hρI_low : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hρI_high : ∀ i ∈ inactiveSet yStar, ρ i ≤ ρMaxI)
    (hrec : HNext eNext + diagSmul ρ eNext =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e +
        inactiveSlice yStar (diagSmul ρ e)) :
    ‖inactiveSlice yStar eNext‖ ≤
      (MMax / mMin) * ‖activeSlice yStar eNext‖ +
        (ρMaxI / mMin) * ‖inactiveSlice yStar e‖ := by
  rw [solve_I_eq hmMin hHNext_low hρI_low hrec]
  have hPinv :=
    norm_inactiveBlockPInv_le hmMin hHNext_low hρI_low
      (-hessianBlockIA yStar HNext eNext + inactiveSlice yStar (diagSmul ρ e))
  have hinact_sum :
      inactiveSlice yStar
        (-hessianBlockIA yStar HNext eNext + inactiveSlice yStar (diagSmul ρ e)) =
        -hessianBlockIA yStar HNext eNext + inactiveSlice yStar (diagSmul ρ e) := by
    rw [inactiveSlice_add, inactiveSlice_idem]
    congr 1
    have hneg :
        inactiveSlice yStar (-hessianBlockIA yStar HNext eNext) =
          -inactiveSlice yStar (hessianBlockIA yStar HNext eNext) := by
      simpa using inactiveSlice_smul yStar (-1 : ℝ) (hessianBlockIA yStar HNext eNext)
    rw [hneg, hessianBlockIA_def, inactiveSlice_idem]
  rw [hinact_sum] at hPinv
  have hIA : ‖hessianBlockIA yStar HNext eNext‖ ≤ MMax * ‖activeSlice yStar eNext‖ :=
    (norm_inactiveSlice_le yStar _).trans (hHNext_norm (activeSlice yStar eNext))
  have hρe : ‖inactiveSlice yStar (diagSmul ρ e)‖ ≤ ρMaxI * ‖inactiveSlice yStar e‖ :=
    norm_inactiveSlice_diagSmul_le hρMaxI hρI_low hρI_high e
  calc
    ‖inactiveBlockPInv yStar HNext ρ
        (-hessianBlockIA yStar HNext eNext + inactiveSlice yStar (diagSmul ρ e))‖ ≤
        mMin⁻¹ * ‖-hessianBlockIA yStar HNext eNext + inactiveSlice yStar (diagSmul ρ e)‖ :=
      hPinv
    _ ≤ mMin⁻¹ *
        (‖hessianBlockIA yStar HNext eNext‖ + ‖inactiveSlice yStar (diagSmul ρ e)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hmMin.le)
      simpa [norm_neg] using norm_add_le (-hessianBlockIA yStar HNext eNext)
        (inactiveSlice yStar (diagSmul ρ e))
    _ ≤ mMin⁻¹ * (MMax * ‖activeSlice yStar eNext‖ + ρMaxI * ‖inactiveSlice yStar e‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hIA hρe) (inv_nonneg.mpr hmMin.le)
    _ = (MMax / mMin) * ‖activeSlice yStar eNext‖ +
        (ρMaxI / mMin) * ‖inactiveSlice yStar e‖ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring

/-- **Eq. `(28)` (`\label{eq:e_I_norm_bound}`, lines 547–552)**: Inactive error norm bound
$\|e_{\mathbb{I}}^{(k+1)}\| \le \frac{M_{\max}}{m_{\min}} c_1 (1 / \beta)^k \|e^{(k)}\| +
\frac{\bar{\rho}_0}{m_{\min}} \gamma^k \|e_{\mathbb{I}}^{(k)}\|$. -/
theorem inactive_error_norm_bound [Fintype m]
    {yStar eNext e : EuclideanSpace ℝ m}
    {HNext H : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m}
    {mMin MMax c₁ ρMax₀ β γ : ℝ} {k : ℕ}
    (hmMin : 0 < mMin) (hMMax : 0 ≤ MMax) (hρMax₀ : 0 ≤ ρMax₀) (hγ : 0 ≤ γ)
    (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, HNext v⟫_ℝ)
    (hHNext_norm : ∀ v, ‖HNext v‖ ≤ MMax * ‖v‖)
    {ρ : m → ℝ}
    (hρI_low : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hρI_high : ∀ i ∈ inactiveSet yStar, ρ i ≤ γ ^ k * ρMax₀)
    (heA_bound : ‖activeSlice yStar eNext‖ ≤ c₁ * (1 / β) ^ k * ‖e‖)
    (hrec : HNext eNext + diagSmul ρ eNext =
      hessianBlockAA yStar H e + hessianBlockAI yStar H e +
        inactiveSlice yStar (diagSmul ρ e)) :
    ‖inactiveSlice yStar eNext‖ ≤
      (MMax / mMin) * c₁ * (1 / β) ^ k * ‖e‖ +
        (ρMax₀ / mMin) * γ ^ k * ‖inactiveSlice yStar e‖ := by
  have hstep :=
    inactive_error_norm_bound_step hmMin (mul_nonneg (pow_nonneg hγ k) hρMax₀)
      hHNext_low hHNext_norm hρI_low hρI_high hrec
  calc
    ‖inactiveSlice yStar eNext‖ ≤
        (MMax / mMin) * ‖activeSlice yStar eNext‖ +
          (γ ^ k * ρMax₀ / mMin) * ‖inactiveSlice yStar e‖ := hstep
    _ ≤ (MMax / mMin) * (c₁ * (1 / β) ^ k * ‖e‖) +
          (γ ^ k * ρMax₀ / mMin) * ‖inactiveSlice yStar e‖ :=
      add_le_add_left
        (mul_le_mul_of_nonneg_left heA_bound (div_nonneg hMMax hmMin.le)) _
    _ = (MMax / mMin) * c₁ * (1 / β) ^ k * ‖e‖ +
        (ρMax₀ / mMin) * γ ^ k * ‖inactiveSlice yStar e‖ := by
      ring

/-- **Eq. `(29)` (`\label{eq:error_norm_bound}`, lines 553–557)**: Combined one-step superlinear
error contraction $\|e^{(k+1)}\| \le c_2 \bar{\gamma}^k \|e^{(k)}\|$ where
$\bar{\gamma} = \max\{\gamma, 1 / \beta\}$ and
$c_2 = (1 + M_{\max} / m_{\min}) c_1 + \bar{\rho}_0 / m_{\min}$. -/
theorem combined_error_norm_bound [Fintype m]
    {yStar eNext e : EuclideanSpace ℝ m}
    {mMin MMax c₁ ρMax₀ β γ : ℝ} {k : ℕ}
    (hmMin : 0 < mMin) (hMMax : 0 ≤ MMax) (hc₁ : 0 ≤ c₁) (hρMax₀ : 0 ≤ ρMax₀)
    (hβ : 0 < β) (hγ : 0 ≤ γ)
    (heA : ‖activeSlice yStar eNext‖ ≤ c₁ * (1 / β) ^ k * ‖e‖)
    (heI : ‖inactiveSlice yStar eNext‖ ≤
      (MMax / mMin) * c₁ * (1 / β) ^ k * ‖e‖ +
        (ρMax₀ / mMin) * γ ^ k * ‖inactiveSlice yStar e‖) :
    let γBar := max γ (1 / β)
    let c₂ := (1 + MMax / mMin) * c₁ + ρMax₀ / mMin
    ‖eNext‖ ≤ c₂ * γBar ^ k * ‖e‖ := by
  intro γBar c₂
  have h1β_le : (1 / β) ^ k ≤ γBar ^ k :=
    pow_le_pow_left₀ (one_div_nonneg.mpr hβ.le) (le_max_right γ (1 / β)) k
  have hγ_le : γ ^ k ≤ γBar ^ k :=
    pow_le_pow_left₀ hγ (le_max_left γ (1 / β)) k
  have heI_le_e : ‖inactiveSlice yStar e‖ ≤ ‖e‖ := norm_inactiveSlice_le yStar e
  have heA' : ‖activeSlice yStar eNext‖ ≤ c₁ * γBar ^ k * ‖e‖ :=
    heA.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1β_le hc₁) (norm_nonneg e))
  have heI' :
      ‖inactiveSlice yStar eNext‖ ≤
        ((MMax / mMin) * c₁ + ρMax₀ / mMin) * γBar ^ k * ‖e‖ := by
    have hterm1 :
        (MMax / mMin) * c₁ * (1 / β) ^ k * ‖e‖ ≤
          (MMax / mMin) * c₁ * γBar ^ k * ‖e‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1β_le (mul_nonneg (div_nonneg hMMax hmMin.le) hc₁))
        (norm_nonneg e)
    have hterm2 :
        (ρMax₀ / mMin) * γ ^ k * ‖inactiveSlice yStar e‖ ≤
          (ρMax₀ / mMin) * γBar ^ k * ‖e‖ :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hγ_le (div_nonneg hρMax₀ hmMin.le))
        heI_le_e (norm_nonneg _)
        (mul_nonneg (div_nonneg hρMax₀ hmMin.le)
          (pow_nonneg (hγ.trans (le_max_left γ (1 / β))) k))
    calc
      ‖inactiveSlice yStar eNext‖ ≤
          (MMax / mMin) * c₁ * (1 / β) ^ k * ‖e‖ +
            (ρMax₀ / mMin) * γ ^ k * ‖inactiveSlice yStar e‖ := heI
      _ ≤ (MMax / mMin) * c₁ * γBar ^ k * ‖e‖ +
            (ρMax₀ / mMin) * γBar ^ k * ‖e‖ := add_le_add hterm1 hterm2
      _ = ((MMax / mMin) * c₁ + ρMax₀ / mMin) * γBar ^ k * ‖e‖ := by ring
  calc
    ‖eNext‖ ≤ ‖activeSlice yStar eNext‖ + ‖inactiveSlice yStar eNext‖ :=
      norm_le_activeSlice_add_inactiveSlice yStar eNext
    _ ≤ c₁ * γBar ^ k * ‖e‖ +
        ((MMax / mMin) * c₁ + ρMax₀ / mMin) * γBar ^ k * ‖e‖ := add_le_add heA' heI'
    _ = c₂ * γBar ^ k * ‖e‖ := by dsimp only [c₂]; ring

end SchurComplementAnalysis

end Papers.arxiv_2609_12992
