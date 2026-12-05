module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.BifurcationConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Linear Prefactor Transformations for Fold and Cusp Bifurcations

Formalization of Section 3.5 (*Applying linear mappings*, Proposition `\label{prop:prefactor}`) and
Appendix A.3 (*Applying linear mappings*, Claims 1–4) of Murad Banaji, *"On the computation of fold
and cusp bifurcations in mass action networks via dual equations"* (`arXiv:2609.07265`), under
standard Lean axioms inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `splitParamLeft`, `splitParamRight`, `joinParam`: parameter splitting and concatenation maps on
  `Fin (k + s) → ℝ`.
- `satisfiesB0_iff_of_stateJac_comp`, `satisfiesB2_iff_of_stateJac_comp`,
  `satisfiesB3By_iff_of_stateJac_comp`, `satisfiesB4_iff_of_stateJac_comp`,
  `satisfiesB5By_iff_of_stateJac_comp`: shared transport equivalences for Conditions B0 and B2–B5
  under post-composition of the state Jacobian by a continuous linear equivalence.
- `prefactorSlice_stateJac`, `prefactorSlice_quadForm_diag`, `prefactorSlice_paramPartial`,
  `prefactorSlice_quadForm_right`, `prefactorSlice_cubicForm_diag`, `prefactorSlice_cuspDiff`,
  `prefactorSlice_dirParamDeriv`, `prefactorSlice_cuspTransversality`,
  `prefactorSlice_satisfiesB0`–`prefactorSlice_satisfiesB5`: Taylor transport and B0/B2–B5
  invariance under an invertible linear prefactor at fixed $\gamma_0$.
- `prefactor_satisfiesB0`–`prefactor_satisfiesB5`, `prefactor_hasUnfoldedFoldByAt_left`,
  `prefactor_hasUnfoldedCuspByAt_left`, `prefactor_fold_cusp`, `scalarPrefactor_fold_cusp`: full
  $(\beta, \gamma)$ prefactor equivalences, $\gamma$-parameter unfolding obstructions, and scalar
  denominator-clearing corollary.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.5, Proposition
  `\label{prop:prefactor}` (lines 403–420), and Appendix A.3 (lines 1312–1330).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Set Topology
open scoped ContDiff

/-! ### Parameter Splitting and Concatenation -/

section ParamConcat

/-- Left projection $\mathbb{R}^{k+s} \to \mathbb{R}^k$ onto the first $k$ coordinates. -/
def splitParamLeft {k s : ℕ} (θ : Fin (k + s) → ℝ) : Fin k → ℝ := fun i ↦ θ (Fin.castAdd s i)
theorem splitParamLeft_def {k s : ℕ} (θ : Fin (k + s) → ℝ) :
    splitParamLeft θ = fun i ↦ θ (Fin.castAdd s i) := by rfl
@[simp, grind =] theorem splitParamLeft_apply {k s : ℕ} (θ : Fin (k + s) → ℝ) (i : Fin k) :
    splitParamLeft θ i = θ (Fin.castAdd s i) := by rfl

/-- Right projection $\mathbb{R}^{k+s} \to \mathbb{R}^s$ onto the last $s$ coordinates. -/
def splitParamRight {k s : ℕ} (θ : Fin (k + s) → ℝ) : Fin s → ℝ := fun j ↦ θ (Fin.natAdd k j)
theorem splitParamRight_def {k s : ℕ} (θ : Fin (k + s) → ℝ) :
    splitParamRight θ = fun j ↦ θ (Fin.natAdd k j) := by rfl
@[simp, grind =] theorem splitParamRight_apply {k s : ℕ} (θ : Fin (k + s) → ℝ) (j : Fin s) :
    splitParamRight θ j = θ (Fin.natAdd k j) := by rfl

/-- Concatenation $(\beta, \gamma) \mapsto (\beta, \gamma) \in \mathbb{R}^{k+s}$ of parameter
vectors $\beta \in \mathbb{R}^k$ and $\gamma \in \mathbb{R}^s$. -/
def joinParam {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ) : Fin (k + s) → ℝ := Fin.addCases β γ
theorem joinParam_def {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ) :
    joinParam β γ = Fin.addCases β γ := by rfl
@[simp, grind =] theorem joinParam_castAdd {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ)
    (i : Fin k) : joinParam β γ (Fin.castAdd s i) = β i := by simp [joinParam_def]
@[simp, grind =] theorem joinParam_natAdd {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ)
    (j : Fin s) : joinParam β γ (Fin.natAdd k j) = γ j := by simp [joinParam_def]
@[simp, grind =] theorem splitParamLeft_joinParam {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ) :
    splitParamLeft (joinParam β γ) = β := by ext i; simp
@[simp, grind =] theorem splitParamRight_joinParam {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ) :
    splitParamRight (joinParam β γ) = γ := by ext j; simp
@[simp, grind =] theorem joinParam_splitParam {k s : ℕ} (θ : Fin (k + s) → ℝ) :
    joinParam (splitParamLeft θ) (splitParamRight θ) = θ := by
  ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp

private lemma castAdd_ne_natAdd {k s : ℕ} (i : Fin k) (j : Fin s) :
    Fin.castAdd s i ≠ Fin.natAdd k j := fun h ↦ by
  have hv := congrArg Fin.val h; simp at hv; omega

/-- Adding a left standard basis vector shifts the $\beta$-component of `joinParam`. -/
@[grind =] theorem joinParam_add_single_left {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ)
    (i : Fin k) (c : ℝ) :
    joinParam β γ + Pi.single (Fin.castAdd s i) c = joinParam (β + Pi.single i c) γ := by
  ext idx; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) idx
  · simp [Pi.single_apply, Fin.castAdd_inj]
  · simp [Pi.single_eq_of_ne (castAdd_ne_natAdd i j').symm]

/-- Adding a right standard basis vector shifts the $\gamma$-component of `joinParam`. -/
@[grind =] theorem joinParam_add_single_right {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ)
    (j : Fin s) (c : ℝ) :
    joinParam β γ + Pi.single (Fin.natAdd k j) c = joinParam β (γ + Pi.single j c) := by
  ext idx; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) idx
  · simp [Pi.single_eq_of_ne (castAdd_ne_natAdd i' j)]
  · simp [Pi.single_apply, Fin.natAdd_inj]

/-- `splitParamLeft` is smooth of any order $n$. -/
theorem contDiff_splitParamLeft {k s : ℕ} {n : ℕ∞ω} : ContDiff ℝ n (@splitParamLeft k s) :=
  ((ContinuousLinearMap.pi fun i : Fin k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + s) ↦ ℝ) (Fin.castAdd s i)) :
    (Fin (k + s) → ℝ) →L[ℝ] (Fin k → ℝ)).contDiff

/-- `splitParamRight` is smooth of any order $n$. -/
theorem contDiff_splitParamRight {k s : ℕ} {n : ℕ∞ω} : ContDiff ℝ n (@splitParamRight k s) :=
  ((ContinuousLinearMap.pi fun j : Fin s ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + s) ↦ ℝ) (Fin.natAdd k j)) :
    (Fin (k + s) → ℝ) →L[ℝ] (Fin s → ℝ)).contDiff

private def joinParamLeftCLM (k s : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin (k + s) → ℝ) :=
  ContinuousLinearMap.pi fun idx ↦
    Fin.addCases (fun i ↦ ContinuousLinearMap.proj i) (fun _ ↦ 0) idx

private def joinParamRightCLM (k s : ℕ) : (Fin s → ℝ) →L[ℝ] (Fin (k + s) → ℝ) :=
  ContinuousLinearMap.pi fun idx ↦
    Fin.addCases (fun _ ↦ 0) (fun j ↦ ContinuousLinearMap.proj j) idx

private lemma joinParam_eq_clm {k s : ℕ} (β : Fin k → ℝ) (γ : Fin s → ℝ) :
    joinParam β γ = joinParamLeftCLM k s β + joinParamRightCLM k s γ := by
  ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;>
    simp [joinParamLeftCLM, joinParamRightCLM]

private lemma joinParamLeftCLM_single {k s : ℕ} (i : Fin k) (c : ℝ) :
    joinParamLeftCLM k s (Pi.single i c) = Pi.single (Fin.castAdd s i) c := by
  ext idx; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) idx
  · simp [joinParamLeftCLM, Pi.single_apply, Fin.castAdd_inj]
  · simp [joinParamLeftCLM, Pi.single_eq_of_ne (castAdd_ne_natAdd i j').symm]

private lemma joinParamRightCLM_single {k s : ℕ} (j : Fin s) (c : ℝ) :
    joinParamRightCLM k s (Pi.single j c) = Pi.single (Fin.natAdd k j) c := by
  ext idx; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) idx
  · simp [joinParamRightCLM, Pi.single_eq_of_ne (castAdd_ne_natAdd i' j)]
  · simp [joinParamRightCLM, Pi.single_apply, Fin.natAdd_inj]

private lemma hasFDerivAt_joinParam_left {k s : ℕ} (β₀ : Fin k → ℝ) (γ₀ : Fin s → ℝ) :
    HasFDerivAt (fun β ↦ joinParam β γ₀) (joinParamLeftCLM k s) β₀ := by
  simpa only [joinParam_eq_clm] using (joinParamLeftCLM k s).hasFDerivAt.add_const
    (joinParamRightCLM k s γ₀)

private lemma hasFDerivAt_joinParam_right {k s : ℕ} (β₀ : Fin k → ℝ) (γ₀ : Fin s → ℝ) :
    HasFDerivAt (fun γ ↦ joinParam β₀ γ) (joinParamRightCLM k s) γ₀ := by
  simpa only [joinParam_eq_clm] using (joinParamRightCLM k s).hasFDerivAt.const_add
    (joinParamLeftCLM k s β₀)

private lemma contDiff_joinParam_left {k s : ℕ} {n : ℕ∞ω} (γ₀ : Fin s → ℝ) :
    ContDiff ℝ n (fun β : Fin k → ℝ ↦ joinParam β γ₀) := by
  simpa only [joinParam_eq_clm] using (joinParamLeftCLM k s).contDiff.add contDiff_const

end ParamConcat

/-! ### Shared Linear-Algebraic and Calculus Helpers -/

section SharedHelpers

variable {E₁ P E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

private lemma ker_comp_equiv (J : E₁ →L[ℝ] E₂) (eM : E₂ ≃L[ℝ] E₃) :
    LinearMap.ker (eM.toContinuousLinearMap.comp J).toLinearMap =
      LinearMap.ker J.toLinearMap := by ext x; simp [LinearMap.mem_ker]

private lemma range_comp_equiv (J : E₁ →L[ℝ] E₂) (eM : E₂ ≃L[ℝ] E₃) :
    LinearMap.range (eM.toContinuousLinearMap.comp J).toLinearMap =
      (LinearMap.range J.toLinearMap).map eM.toLinearMap := by
  ext w; simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨J u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hw⟩ ↦ ⟨u, hw⟩⟩

private lemma map_mem_range_comp_equiv_iff (J : E₁ →L[ℝ] E₂) (eM : E₂ ≃L[ℝ] E₃) (y : E₂) :
    eM y ∈ LinearMap.range (eM.toContinuousLinearMap.comp J).toLinearMap ↔
      y ∈ LinearMap.range J.toLinearMap := by
  rw [range_comp_equiv, Submodule.mem_map]
  exact ⟨fun ⟨_, hz, heq⟩ ↦ eM.injective heq ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- Invariance of Condition B0 when the state Jacobian is post-composed with a continuous linear
equivalence. -/
theorem satisfiesB0_iff_of_stateJac_comp {m : ℕ}
    {f : E₁ × (Fin m → ℝ) → E₂} {f_hat : E₁ × (Fin m → ℝ) → E₃} {p₀ : E₁ × (Fin m → ℝ)}
    (eM : E₂ ≃L[ℝ] E₃) (hJ : stateJac f_hat p₀ = eM.toContinuousLinearMap.comp (stateJac f p₀)) :
    SatisfiesB0 f_hat p₀ ↔ SatisfiesB0 f p₀ := by
  rw [satisfiesB0_iff, satisfiesB0_iff, hJ, ker_comp_equiv]

/-- Invariance of Condition B2 when the state Jacobian and diagonal quadratic form on its kernel
are transported by a continuous linear equivalence. -/
theorem satisfiesB2_iff_of_stateJac_comp {m : ℕ}
    {f : E₁ × (Fin m → ℝ) → E₂} {f_hat : E₁ × (Fin m → ℝ) → E₃} {p₀ : E₁ × (Fin m → ℝ)}
    (eM : E₂ ≃L[ℝ] E₃) (hJ : stateJac f_hat p₀ = eM.toContinuousLinearMap.comp (stateJac f p₀))
    (hB : ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap,
      quadForm f_hat p₀ q q = eM (quadForm f p₀ q q)) :
    SatisfiesB2 f_hat p₀ ↔ SatisfiesB2 f p₀ := by
  rw [satisfiesB2_iff, satisfiesB2_iff, hJ, ker_comp_equiv]
  refine forall₃_congr fun q hq _ ↦ ?_; rw [hB q hq, map_mem_range_comp_equiv_iff]

/-- Invariance of `SatisfiesB3By` when the state Jacobian and parameter partial derivative are
transported by a continuous linear equivalence. -/
theorem satisfiesB3By_iff_of_stateJac_comp {m : ℕ}
    {f : E₁ × (Fin m → ℝ) → E₂} {f_hat : E₁ × (Fin m → ℝ) → E₃} {p₀ : E₁ × (Fin m → ℝ)}
    (eM : E₂ ≃L[ℝ] E₃) (hJ : stateJac f_hat p₀ = eM.toContinuousLinearMap.comp (stateJac f p₀))
    {i : Fin m} (hP : paramPartial f_hat p₀ i = eM (paramPartial f p₀ i)) :
    SatisfiesB3By f_hat p₀ i ↔ SatisfiesB3By f p₀ i := by
  rw [satisfiesB3By_iff, satisfiesB3By_iff, hP, hJ, map_mem_range_comp_equiv_iff]

/-- Invariance of Condition B4 when the state Jacobian, kernel quadratic form, and cusp
nondegeneracy combination are transported by a continuous linear equivalence. -/
theorem satisfiesB4_iff_of_stateJac_comp {m : ℕ}
    {f : E₁ × (Fin m → ℝ) → E₂} {f_hat : E₁ × (Fin m → ℝ) → E₃} {p₀ : E₁ × (Fin m → ℝ)}
    (eM : E₂ ≃L[ℝ] E₃) (hJ : stateJac f_hat p₀ = eM.toContinuousLinearMap.comp (stateJac f p₀))
    (hB : ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap,
      quadForm f_hat p₀ q q = eM (quadForm f p₀ q q))
    (hC : ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, ∀ h : E₁,
      stateJac f p₀ h = quadForm f p₀ q q →
        cubicForm f_hat p₀ q q q - 3 • quadForm f_hat p₀ q h =
          eM (cubicForm f p₀ q q q - 3 • quadForm f p₀ q h)) :
    SatisfiesB4 f_hat p₀ ↔ SatisfiesB4 f p₀ := by
  rw [satisfiesB4_iff, satisfiesB4_iff, hJ, ker_comp_equiv]
  refine forall₃_congr fun q hq _ ↦ forall_congr' fun h ↦ ?_
  rw [show (eM.toContinuousLinearMap.comp (stateJac f p₀)) h = quadForm f_hat p₀ q q ↔
    stateJac f p₀ h = quadForm f p₀ q q from by
    rw [hB q hq, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact eM.injective.eq_iff]
  refine imp_congr_right fun hh ↦ ?_; rw [hC q hq h hh, map_mem_range_comp_equiv_iff]

/-- Invariance of `SatisfiesB5By` when the state Jacobian, directional parameter derivative, and
cusp transversality combination are transported by a continuous linear equivalence. -/
theorem satisfiesB5By_iff_of_stateJac_comp {m : ℕ}
    {f : E₁ × (Fin m → ℝ) → E₂} {f_hat : E₁ × (Fin m → ℝ) → E₃} {p₀ : E₁ × (Fin m → ℝ)}
    (eM : E₂ ≃L[ℝ] E₃) (hJ : stateJac f_hat p₀ = eM.toContinuousLinearMap.comp (stateJac f p₀))
    {i j : Fin m}
    (hD : ∀ K₁ K₂ : ℝ, dirParamDeriv f_hat p₀ i j K₁ K₂ = eM (dirParamDeriv f p₀ i j K₁ K₂))
    (hT : ∀ K₁ K₂ : ℝ, ∀ q ∈ LinearMap.ker (stateJac f p₀).toLinearMap, ∀ h : E₁,
      stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ →
        dirParamStateJac f_hat p₀ i j K₁ K₂ q - quadForm f_hat p₀ q h =
          eM (dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h)) :
    SatisfiesB5By f_hat p₀ i j ↔ SatisfiesB5By f p₀ i j := by
  rw [satisfiesB5By_iff, satisfiesB5By_iff, hJ, ker_comp_equiv]
  refine forall₃_congr fun K₁ K₂ _ ↦ ?_; rw [hD K₁ K₂, map_mem_range_comp_equiv_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl <| forall₃_congr fun q hq _ ↦
    forall_congr' fun h ↦ ?_)
  rw [show (eM.toContinuousLinearMap.comp (stateJac f p₀)) h =
    eM (dirParamDeriv f p₀ i j K₁ K₂) ↔ stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂ from
    eM.injective.eq_iff]
  refine imp_congr_right fun hh ↦ ?_
  rw [hT K₁ K₂ q hq h hh, map_mem_range_comp_equiv_iff]

/-- Local equality on a product neighborhood implies eventual equality on the state slice, parameter
slice, and slice Fréchet derivatives. -/
theorem prod_slices_eventuallyEq {P' : Type*} [TopologicalSpace P'] {g₁ g₂ : E₁ × P' → E₂}
    {p₀ : E₁ × P'} (heq : ∀ᶠ p in 𝓝 p₀, g₁ p = g₂ p) :
    (fun y ↦ g₁ (y, p₀.2)) =ᶠ[𝓝 p₀.1] (fun y ↦ g₂ (y, p₀.2)) ∧
      (∀ᶠ β in 𝓝 p₀.2,
        fderiv ℝ (fun y ↦ g₁ (y, β)) p₀.1 = fderiv ℝ (fun y ↦ g₂ (y, β)) p₀.1) ∧
      (fun β ↦ g₁ (p₀.1, β)) =ᶠ[𝓝 p₀.2] (fun β ↦ g₂ (p₀.1, β)) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp heq
  refine ⟨by filter_upwards [hU] with y hy; exact hUV (Set.mk_mem_prod hy (mem_of_mem_nhds hV)),
    by filter_upwards [hV] with β hβ
       exact (show (fun y ↦ g₁ (y, β)) =ᶠ[𝓝 p₀.1] fun y ↦ g₂ (y, β) by
         filter_upwards [hU] with y hy; exact hUV (Set.mk_mem_prod hy hβ)).fderiv_eq,
    by filter_upwards [hV] with β hβ; exact hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hβ)⟩

/-- Smoothness of the first-argument slice $y \mapsto g(y, p_0.2)$ at $p_0.1$. -/
theorem contDiffAt_fst_slice {g : E₁ × P → E₂} {p₀ : E₁ × P} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g p₀) : ContDiffAt ℝ n (fun y ↦ g (y, p₀.2)) p₀.1 :=
  hg.comp p₀.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- Smoothness of the second-argument slice $\beta \mapsto g(p_0.1, \beta)$ at $p_0.2$. -/
theorem contDiffAt_snd_slice {g : E₁ × P → E₂} {p₀ : E₁ × P} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g p₀) : ContDiffAt ℝ n (fun β ↦ g (p₀.1, β)) p₀.2 :=
  hg.comp p₀.2 (contDiffAt_const.prodMk contDiffAt_id)

/-- Smoothness of the directional state-line restriction $t \mapsto g(p_0.1 + t q, p_0.2)$ at
$0$. -/
theorem contDiffAt_fst_line {g : E₁ × P → E₂} {p₀ : E₁ × P} {n : ℕ∞ω}
    (hg : ContDiffAt ℝ n g p₀) (q : E₁) :
    ContDiffAt ℝ n (fun t : ℝ ↦ g (p₀.1 + t • q, p₀.2)) 0 :=
  (show ContDiffAt ℝ n g (p₀.1 + (0 : ℝ) • q, p₀.2) by simpa using hg).comp 0
    ((contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).prodMk contDiffAt_const)

/-- If $g$ is $C^n$ at $p_0$ and $r + 1 \le n$, then `stateJac g` is $C^r$ at $p_0$. -/
theorem contDiffAt_stateJac {m : ℕ} {g : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    {r n : ℕ∞ω} (hg : ContDiffAt ℝ n g p₀) (hrn : r + 1 ≤ n) :
    ContDiffAt ℝ r (stateJac g) p₀ := by
  have hswap : ContDiffAt ℝ n (fun q : (Fin m → ℝ) × E₁ ↦ g (q.2, q.1)) (p₀.2, p₀.1) :=
    hg.comp (p₀.2, p₀.1) (contDiffAt_snd.prodMk contDiffAt_fst)
  rw [show stateJac g = fun p : E₁ × (Fin m → ℝ) ↦
      (fun q : (Fin m → ℝ) × E₁ ↦ fderiv ℝ (fun y ↦ g (y, q.1)) q.2) (p.2, p.1) from
    funext fun p ↦ stateJac_def g p]
  exact (hswap.fderiv_slice hrn).comp p₀ (contDiffAt_snd.prodMk contDiffAt_fst)

private lemma diffAt_stateJac_fst_apply {m : ℕ} {g : E₁ × (Fin m → ℝ) → E₂}
    {p₀ : E₁ × (Fin m → ℝ)} (hg : ContDiffAt ℝ 2 g p₀) (v : E₁) :
    DifferentiableAt ℝ (fun y ↦ stateJac g (y, p₀.2) v) p₀.1 :=
  ((contDiffAt_fst_slice (contDiffAt_stateJac hg le_rfl)).clm_apply
    (contDiffAt_const (c := v))).differentiableAt one_ne_zero

/-- Differentiability in the parameter argument of $β \mapsto J^{(g)}(p_0.1, \beta) v$ at $p_0.2$
when $g$ is $C^2$ at $p_0$. -/
theorem diffAt_stateJac_snd_apply {m : ℕ} {g : E₁ × (Fin m → ℝ) → E₂}
    {p₀ : E₁ × (Fin m → ℝ)} (hg : ContDiffAt ℝ 2 g p₀) (v : E₁) :
    DifferentiableAt ℝ (fun β ↦ stateJac g (p₀.1, β) v) p₀.2 :=
  ((contDiffAt_snd_slice (contDiffAt_stateJac hg le_rfl)).clm_apply
    (contDiffAt_const (c := v))).differentiableAt one_ne_zero

private lemma quadForm_eq_fderiv_stateJac {m : ℕ} {g : E₁ × (Fin m → ℝ) → E₂}
    {p₀ : E₁ × (Fin m → ℝ)} (hg : ContDiffAt ℝ 2 g p₀) (u v : E₁) :
    quadForm g p₀ u v = fderiv ℝ (fun y ↦ stateJac g (y, p₀.2) v) p₀.1 u := by
  rw [show (fun y ↦ stateJac g (y, p₀.2) v) = fun y ↦ fderiv ℝ (fun y' ↦ g (y', p₀.2)) y v from
      funext fun y ↦ stateJac_apply g (y, p₀.2) v,
    ((contDiffAt_fst_slice hg).hasFDerivAt_fderiv_apply le_rfl v).fderiv,
    ContinuousLinearMap.flip_apply, quadForm_eq_fderiv_fderiv]

/-- Derivative at $0$ of the directional state-line restriction $t \mapsto g(p_0.1 + t q, p_0.2)$
equals $J^{(g)}(p_0) q$. -/
theorem deriv_fst_line_zero {m : ℕ} {g : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hg : ContDiffAt ℝ 1 g p₀) (q : E₁) :
    _root_.deriv (fun t : ℝ ↦ g (p₀.1 + t • q, p₀.2)) 0 = stateJac g p₀ q := by
  have hd : HasFDerivAt (fun y ↦ g (y, p₀.2)) (stateJac g p₀) (p₀.1 + (0 : ℝ) • q) := by
    rw [zero_smul, add_zero, stateJac_def]
    exact ((contDiffAt_fst_slice hg).differentiableAt one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ p₀.1 + t • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p₀.1
  exact (hd.comp_hasDerivAt 0 hline).deriv

/-- Smoothness of `deriv g` at $t$ when $g : \mathbb{R} \to G$ is $C^n$ at $t$ and
$r + 1 \le n$. -/
theorem contDiffAt_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} {t : ℝ} {r n : ℕ∞ω} (hg : ContDiffAt ℝ n g t) (hrn : r + 1 ≤ n) :
    ContDiffAt ℝ r (_root_.deriv g) t := by
  rw [show _root_.deriv g = fun s ↦ fderiv ℝ g s 1 from
    funext fun s ↦ (fderiv_apply_one_eq_deriv).symm]
  exact (hg.fderiv_right hrn).clm_apply (contDiffAt_const (c := (1 : ℝ)))

private lemma iteratedDeriv_three_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : ℝ → G) (t : ℝ) :
    iteratedDeriv 3 u t = _root_.deriv (_root_.deriv (_root_.deriv u)) t := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_three_congr {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u v : ℝ → G} {t : ℝ} (h : u =ᶠ[𝓝 t] v) :
    iteratedDeriv 3 u t = iteratedDeriv 3 v t := by
  rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, h.deriv.deriv.deriv_eq]

private lemma iteratedDeriv_three_clm_apply_of_zero {φ : ℝ → E₂ →L[ℝ] E₃} {γ : ℝ → E₂}
    (hφ : ContDiffAt ℝ 3 φ 0) (hγ : ContDiffAt ℝ 3 γ 0) (hγ0 : γ 0 = 0)
    (hγ'0 : _root_.deriv γ 0 = 0) :
    iteratedDeriv 3 (fun t ↦ φ t (γ t)) 0 =
      φ 0 (iteratedDeriv 3 γ 0) + 3 • _root_.deriv φ 0 (iteratedDeriv 2 γ 0) := by
  have hd1 : _root_.deriv (fun t ↦ φ t (γ t)) =ᶠ[𝓝 0]
      fun t ↦ _root_.deriv φ t (γ t) + φ t (_root_.deriv γ t) := by
    filter_upwards [hφ.eventually (by simp), hγ.eventually (by simp)] with t htφ htγ
    exact deriv_clm_apply
      (htφ.differentiableAt (by norm_num)) (htγ.differentiableAt (by norm_num))
  have hd2 : _root_.deriv (_root_.deriv (fun t ↦ φ t (γ t))) =ᶠ[𝓝 0]
      fun t ↦ _root_.deriv (_root_.deriv φ) t (γ t) +
        (2 : ℝ) • _root_.deriv φ t (_root_.deriv γ t) +
        φ t (_root_.deriv (_root_.deriv γ) t) := by
    refine hd1.deriv.trans ?_
    filter_upwards [hφ.eventually (by simp), hγ.eventually (by simp)] with t htφ htγ
    have hφ1 := (contDiffAt_deriv htφ (r := 2) (by norm_num)).differentiableAt (by norm_num)
    have hγ1 := (contDiffAt_deriv htγ (r := 2) (by norm_num)).differentiableAt (by norm_num)
    rw [deriv_fun_add (hφ1.clm_apply (htγ.differentiableAt (by norm_num)))
        ((htφ.differentiableAt (by norm_num)).clm_apply hγ1),
      deriv_clm_apply hφ1 (htγ.differentiableAt (by norm_num)),
      deriv_clm_apply (htφ.differentiableAt (by norm_num)) hγ1, two_smul]; abel
  have hφ1 := ((contDiffAt_deriv hφ (r := 2) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hγ1 := ((contDiffAt_deriv hγ (r := 2) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hφ2 := ((contDiffAt_deriv (contDiffAt_deriv hφ (r := 2) (by norm_num)) (r := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hγ2 := ((contDiffAt_deriv (contDiffAt_deriv hγ (r := 2) (by norm_num)) (r := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hall : HasDerivAt (fun t ↦ _root_.deriv (_root_.deriv φ) t (γ t) +
      (2 : ℝ) • _root_.deriv φ t (_root_.deriv γ t) + φ t (_root_.deriv (_root_.deriv γ) t))
      ((_root_.deriv (_root_.deriv (_root_.deriv φ)) 0 (γ 0) +
          _root_.deriv (_root_.deriv φ) 0 (_root_.deriv γ 0)) +
        (2 : ℝ) • (_root_.deriv (_root_.deriv φ) 0 (_root_.deriv γ 0) +
          _root_.deriv φ 0 (_root_.deriv (_root_.deriv γ) 0)) +
        (_root_.deriv φ 0 (_root_.deriv (_root_.deriv γ) 0) +
          φ 0 (_root_.deriv (_root_.deriv (_root_.deriv γ)) 0))) 0 :=
    ((hφ2.clm_apply (hγ.differentiableAt (by norm_num)).hasDerivAt).fun_add
      ((hφ1.clm_apply hγ1).const_smul (2 : ℝ))).fun_add
      ((hφ.differentiableAt (by norm_num)).hasDerivAt.clm_apply hγ2)
  rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, iteratedDeriv_succ, iteratedDeriv_one,
    hd2.deriv_eq, hall.deriv, hγ0, hγ'0, map_zero, map_zero, two_smul,
    show (3 : ℕ) • _root_.deriv φ 0 (_root_.deriv (_root_.deriv γ) 0) =
      (2 : ℕ) • _root_.deriv φ 0 (_root_.deriv (_root_.deriv γ) 0) +
        _root_.deriv φ 0 (_root_.deriv (_root_.deriv γ) 0) from succ_nsmul _ 2, two_nsmul]
  abel

end SharedHelpers

/-! ### Applying Linear Mappings (`prop:prefactor` and Appendix A.3) -/

section LinearPrefactor

section PrefactorSlice

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {k : ℕ}
  {f : E₁ × (Fin k → ℝ) → E₂} {f_hat0 : E₁ × (Fin k → ℝ) → E₃}
  {M : E₁ × (Fin k → ℝ) → E₂ →L[ℝ] E₃} {p₀ : E₁ × (Fin k → ℝ)} {eM : E₂ ≃L[ℝ] E₃}

/-- At a zero $f(p_0) = 0$ where $\hat{f}_0 = M f$ locally,
$J^{(\hat{f}_0)}(p_0) = M_0 J^{(f)}(p_0)$. -/
theorem prefactorSlice_stateJac (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) :
    stateJac f_hat0 p₀ = eM.toContinuousLinearMap.comp (stateJac f p₀) := by
  ext v; rw [stateJac_apply, (prod_slices_eventuallyEq heq).1.fderiv_eq,
    fderiv_clm_apply ((contDiffAt_fst_slice hM).differentiableAt one_ne_zero)
      ((contDiffAt_fst_slice hf).differentiableAt one_ne_zero)]
  simp [hf0, ← heM, stateJac_apply]

/-- Equality of state-Jacobian kernels under an invertible prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_ker_stateJac (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) :
    LinearMap.ker (stateJac f_hat0 p₀).toLinearMap =
      LinearMap.ker (stateJac f p₀).toLinearMap := by
  rw [prefactorSlice_stateJac heq hf0 heM hf hM, ker_comp_equiv]

/-- Image of the state Jacobian under an invertible prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_range_stateJac (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) :
    LinearMap.range (stateJac f_hat0 p₀).toLinearMap =
      (LinearMap.range (stateJac f p₀).toLinearMap).map eM.toLinearMap := by
  rw [prefactorSlice_stateJac heq hf0 heM hf hM, range_comp_equiv]

/-- Invariance of Condition B0 under an invertible linear prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_satisfiesB0 (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) :
    SatisfiesB0 f_hat0 p₀ ↔ SatisfiesB0 f p₀ :=
  satisfiesB0_iff_of_stateJac_comp eM (prefactorSlice_stateJac heq hf0 heM hf hM)

private lemma prefactorSlice_stateJac_nhds (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p))
    (hf : ContDiffAt ℝ 2 f p₀) (hM : ContDiffAt ℝ 2 M p₀) (v : E₁) :
    ∀ᶠ p in 𝓝 p₀, stateJac f_hat0 p v = M p (stateJac f p v) + stateJac M p v (f p) := by
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ := mem_nhds_iff.mp heq
  obtain ⟨U₁, hU₁_mem, hU₁_cd⟩ := (hf.eventually (by simp)).exists_mem
  obtain ⟨U₂, hU₂_mem, hU₂_cd⟩ := (hM.eventually (by simp)).exists_mem
  filter_upwards [hU_open.mem_nhds hp₀U, hU₁_mem, hU₂_mem] with p hpU hpf hpM
  rw [stateJac_apply, (prod_slices_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hpU)
    fun _ hq ↦ hU_sub hq)).1.fderiv_eq, fderiv_clm_apply
    ((contDiffAt_fst_slice (hU₂_cd p hpM)).differentiableAt (by norm_num))
    ((contDiffAt_fst_slice (hU₁_cd p hpf)).differentiableAt (by norm_num))]
  simp [stateJac_apply]

/-- For $q \in \ker J^{(f)}(p_0)$ and arbitrary $h \in E_1$,
$B^{(\hat{f}_0)}(q, h) = M_0 B^{(f)}(q, h) + (D_q M)(J^{(f)}(p_0) h)$. -/
theorem prefactorSlice_quadForm_right (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 2 f p₀)
    (hM : ContDiffAt ℝ 2 M p₀) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (h : E₁) :
    quadForm f_hat0 p₀ q h = eM (quadForm f p₀ q h) + stateJac M p₀ q (stateJac f p₀ h) := by
  have hd_M := (contDiffAt_fst_slice hM).differentiableAt (by norm_num)
  have hd_f := (contDiffAt_fst_slice hf).differentiableAt (by norm_num)
  have hq0 : stateJac f p₀ q = 0 := hq
  rw [quadForm_eq_fderiv_stateJac ((hM.clm_apply hf).congr_of_eventuallyEq heq),
    (prod_slices_eventuallyEq (prefactorSlice_stateJac_nhds heq hf hM h)).1.fderiv_eq,
    fderiv_fun_add (hd_M.clm_apply (diffAt_stateJac_fst_apply hf h))
      ((diffAt_stateJac_fst_apply hM h).clm_apply hd_f), add_apply,
    fderiv_clm_apply hd_M (diffAt_stateJac_fst_apply hf h),
    fderiv_clm_apply (diffAt_stateJac_fst_apply hM h) hd_f]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Prod.mk.eta, hf0, map_zero, add_zero]
  rw [← quadForm_eq_fderiv_stateJac hf, ← stateJac_apply f p₀ q, hq0, map_zero, add_zero,
    ← stateJac_apply M p₀ q, ← heM, ContinuousLinearEquiv.coe_coe]

/-- Diagonal quadratic Taylor transport: for $q \in \ker J^{(f)}(p_0)$,
$B^{(\hat{f}_0)}(q, q) = M_0 B^{(f)}(q, q)$. -/
theorem prefactorSlice_quadForm_diag (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 2 f p₀)
    (hM : ContDiffAt ℝ 2 M p₀) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) :
    quadForm f_hat0 p₀ q q = eM (quadForm f p₀ q q) := by
  have hq0 : stateJac f p₀ q = 0 := hq
  rw [prefactorSlice_quadForm_right heq hf0 heM hf hM hq q, hq0, map_zero, add_zero]

/-- Equivalence of Condition B2 under an invertible linear prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_satisfiesB2 (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 2 f p₀)
    (hM : ContDiffAt ℝ 2 M p₀) :
    SatisfiesB2 f p₀ ↔ SatisfiesB2 f_hat0 p₀ :=
  (satisfiesB2_iff_of_stateJac_comp eM
    (prefactorSlice_stateJac heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num)))
    fun _ hq ↦ prefactorSlice_quadForm_diag heq hf0 heM hf hM hq).symm

/-- Parameter partial derivative transport: $\hat{f}_{0,\beta_i}(p_0) = M_0 f_{\beta_i}(p_0)$. -/
theorem prefactorSlice_paramPartial (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) (i : Fin k) :
    paramPartial f_hat0 p₀ i = eM (paramPartial f p₀ i) := by
  rw [paramPartial_def, paramPartial_def, paramDeriv_apply, paramDeriv_apply,
    (prod_slices_eventuallyEq heq).2.2.fderiv_eq, fderiv_clm_apply
      ((contDiffAt_snd_slice hM).differentiableAt one_ne_zero)
      ((contDiffAt_snd_slice hf).differentiableAt one_ne_zero)]
  simp [hf0, ← heM]

/-- Equivalence of `SatisfiesB3By` under an invertible linear prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_satisfiesB3By (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) (i : Fin k) :
    SatisfiesB3By f p₀ i ↔ SatisfiesB3By f_hat0 p₀ i :=
  (satisfiesB3By_iff_of_stateJac_comp eM (prefactorSlice_stateJac heq hf0 heM hf hM)
    (prefactorSlice_paramPartial heq hf0 heM hf hM i)).symm

/-- Equivalence of Condition B3 under an invertible linear prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_satisfiesB3 (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) :
    SatisfiesB3 f p₀ ↔ SatisfiesB3 f_hat0 p₀ := by
  rw [satisfiesB3_iff, satisfiesB3_iff]
  exact exists_congr fun i ↦ prefactorSlice_satisfiesB3By heq hf0 heM hf hM i

/-- Diagonal cubic Taylor transport: for $q \in \ker J^{(f)}(p_0)$,
$C^{(\hat{f}_0)}(q, q, q) = M_0 C^{(f)}(q, q, q) + 3 (D_q M)(B^{(f)}(q, q))$. -/
theorem prefactorSlice_cubicForm_diag (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 3 f p₀)
    (hM : ContDiffAt ℝ 3 M p₀) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) :
    cubicForm f_hat0 p₀ q q q =
      eM (cubicForm f p₀ q q q) + 3 • stateJac M p₀ q (quadForm f p₀ q q) := by
  have hline : ContinuousAt (fun t : ℝ ↦ p₀.1 + t • q) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hev_t : (fun t : ℝ ↦ f_hat0 (p₀.1 + t • q, p₀.2)) =ᶠ[𝓝 0]
      fun t ↦ M (p₀.1 + t • q, p₀.2) (f (p₀.1 + t • q, p₀.2)) :=
    (prod_slices_eventuallyEq heq).1.comp_tendsto (by simpa using hline.tendsto)
  have hγ'0 : _root_.deriv (fun t : ℝ ↦ f (p₀.1 + t • q, p₀.2)) 0 = 0 := by
    rw [deriv_fst_line_zero (hf.of_le (by norm_num)) q]; exact hq
  rw [cubicForm_diag_eq_iteratedDeriv_three
      (contDiffAt_fst_slice ((hM.clm_apply hf).congr_of_eventuallyEq heq)) q,
    iteratedDeriv_three_congr hev_t, iteratedDeriv_three_clm_apply_of_zero
      (contDiffAt_fst_line hM q) (contDiffAt_fst_line hf q) (by simp [hf0]) hγ'0,
    ← cubicForm_diag_eq_iteratedDeriv_three (contDiffAt_fst_slice hf) q,
    ← quadForm_diag_eq_iteratedDeriv_two ((contDiffAt_fst_slice hf).of_le (by norm_num)) q,
    deriv_fst_line_zero (hM.of_le (by norm_num)) q]
  simp [← heM]

/-- Exact cancellation of $(D_q M)(B^{(f)}(q, q))$ in the cusp nondegeneracy combination when
$q \in \ker J^{(f)}(p_0)$ and $J^{(f)}(p_0) h = B^{(f)}(q, q)$. -/
theorem prefactorSlice_cuspDiff (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 3 f p₀)
    (hM : ContDiffAt ℝ 3 M p₀) {q h : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap)
    (hh : stateJac f p₀ h = quadForm f p₀ q q) :
    cubicForm f_hat0 p₀ q q q - 3 • quadForm f_hat0 p₀ q h =
      eM (cubicForm f p₀ q q q - 3 • quadForm f p₀ q h) := by
  rw [prefactorSlice_cubicForm_diag heq hf0 heM hf hM hq,
    prefactorSlice_quadForm_right heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num))
      hq h, hh, smul_add, map_sub, map_nsmul]; abel

/-- Equivalence of Condition B4 under an invertible linear prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_satisfiesB4 (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 3 f p₀)
    (hM : ContDiffAt ℝ 3 M p₀) :
    SatisfiesB4 f p₀ ↔ SatisfiesB4 f_hat0 p₀ :=
  (satisfiesB4_iff_of_stateJac_comp eM
    (prefactorSlice_stateJac heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num)))
    (fun _ hq ↦ prefactorSlice_quadForm_diag heq hf0 heM (hf.of_le (by norm_num))
      (hM.of_le (by norm_num)) hq)
    fun _ hq _ hh ↦ prefactorSlice_cuspDiff heq hf0 heM hf hM hq hh).symm

/-- Directional parameter derivative transport:
$\mathcal{D}\hat{f}_0(p_0) = M_0 \mathcal{D}f(p_0)$. -/
theorem prefactorSlice_dirParamDeriv (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 1 f p₀)
    (hM : ContDiffAt ℝ 1 M p₀) (i j : Fin k) (K₁ K₂ : ℝ) :
    dirParamDeriv f_hat0 p₀ i j K₁ K₂ = eM (dirParamDeriv f p₀ i j K₁ K₂) := by
  rw [dirParamDeriv_def, dirParamDeriv_def,
    prefactorSlice_paramPartial heq hf0 heM hf hM i,
    prefactorSlice_paramPartial heq hf0 heM hf hM j, map_add, map_smul, map_smul]

/-- Exact cancellation of $(D_q M)(\mathcal{D}f(p_0))$ in the cusp transversality combination when
$q \in \ker J^{(f)}(p_0)$ and $J^{(f)}(p_0) h = \mathcal{D}f(p_0)$. -/
theorem prefactorSlice_cuspTransversality (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p))
    (hf0 : f p₀ = 0) (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 2 f p₀)
    (hM : ContDiffAt ℝ 2 M p₀) (i j : Fin k) (K₁ K₂ : ℝ) {q h : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap)
    (hh : stateJac f p₀ h = dirParamDeriv f p₀ i j K₁ K₂) :
    dirParamStateJac f_hat0 p₀ i j K₁ K₂ q - quadForm f_hat0 p₀ q h =
      eM (dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h) := by
  have hd_M := (contDiffAt_snd_slice hM).differentiableAt (by norm_num)
  have hd_f := (contDiffAt_snd_slice hf).differentiableAt (by norm_num)
  have hq0 : stateJac f p₀ q = 0 := hq
  have hDJ : dirParamStateJac f_hat0 p₀ i j K₁ K₂ q =
      eM (dirParamStateJac f p₀ i j K₁ K₂ q) +
        stateJac M p₀ q (dirParamDeriv f p₀ i j K₁ K₂) := by
    rw [dirParamStateJac_eq_fderiv, dirParamStateJac_eq_fderiv,
      (prod_slices_eventuallyEq (prefactorSlice_stateJac_nhds heq hf hM q)).2.2.fderiv_eq,
      fderiv_fun_add (hd_M.clm_apply (diffAt_stateJac_snd_apply hf q))
        ((diffAt_stateJac_snd_apply hM q).clm_apply hd_f), add_apply,
      fderiv_clm_apply hd_M (diffAt_stateJac_snd_apply hf q),
      fderiv_clm_apply (diffAt_stateJac_snd_apply hM q) hd_f]
    simp only [ContinuousLinearMap.comp_apply, Prod.mk.eta, hq0, hf0, map_zero, add_zero]
    rw [← paramDeriv_apply, ← dirParamDeriv_eq_paramDeriv, ← heM, ContinuousLinearEquiv.coe_coe]
  rw [hDJ, prefactorSlice_quadForm_right heq hf0 heM hf hM hq h, hh, map_sub]; abel

/-- Equivalence of `SatisfiesB5By` under an invertible linear prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_satisfiesB5By (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 2 f p₀)
    (hM : ContDiffAt ℝ 2 M p₀) (i j : Fin k) :
    SatisfiesB5By f p₀ i j ↔ SatisfiesB5By f_hat0 p₀ i j :=
  (satisfiesB5By_iff_of_stateJac_comp eM
    (prefactorSlice_stateJac heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num)))
    (fun K₁ K₂ ↦ prefactorSlice_dirParamDeriv heq hf0 heM (hf.of_le (by norm_num))
      (hM.of_le (by norm_num)) i j K₁ K₂)
    fun K₁ K₂ _ hq _ hh ↦
      prefactorSlice_cuspTransversality heq hf0 heM hf hM i j K₁ K₂ hq hh).symm

/-- Equivalence of Condition B5 under an invertible linear prefactor at $f(p_0) = 0$. -/
theorem prefactorSlice_satisfiesB5 (heq : ∀ᶠ p in 𝓝 p₀, f_hat0 p = M p (f p)) (hf0 : f p₀ = 0)
    (heM : eM.toContinuousLinearMap = M p₀) (hf : ContDiffAt ℝ 2 f p₀)
    (hM : ContDiffAt ℝ 2 M p₀) :
    SatisfiesB5 f p₀ ↔ SatisfiesB5 f_hat0 p₀ := by
  rw [satisfiesB5_iff, satisfiesB5_iff]
  exact exists_congr fun i ↦ exists_congr fun j ↦
    prefactorSlice_satisfiesB5By heq hf0 heM hf hM i j

end PrefactorSlice

section PrefactorFull

variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {k s : ℕ} {f : E₁ × (Fin k → ℝ) → E₂} {f_hat : E₁ × (Fin (k + s) → ℝ) → E₃}
  {M : E₁ × (Fin (k + s) → ℝ) → E₂ →L[ℝ] E₃}
  {y₀ : E₁} {β₀ : Fin k → ℝ} {γ₀ : Fin s → ℝ} {eM : E₂ ≃L[ℝ] E₃}

omit [NormedSpace ℝ E₁] in
private lemma prefactor_slice_eventuallyEq
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2))) :
    ∀ᶠ p : E₁ × (Fin k → ℝ) in 𝓝 (y₀, β₀),
      f_hat (p.1, joinParam p.2 γ₀) = M (p.1, joinParam p.2 γ₀) (f p) :=
  ((continuousAt_fst.prodMk ((contDiff_joinParam_left γ₀ (n := 1)).continuous.continuousAt.comp
    continuousAt_snd)).eventually heq).mono fun _ hp ↦ by simpa using hp

private lemma contDiffAt_f_hat_of_prefactor {n : ℕ∞ω}
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf : ContDiffAt ℝ n f (y₀, β₀)) (hM : ContDiffAt ℝ n M (y₀, joinParam β₀ γ₀)) :
    ContDiffAt ℝ n f_hat (y₀, joinParam β₀ γ₀) :=
  (hM.clm_apply ((show ContDiffAt ℝ n f
    ((y₀, joinParam β₀ γ₀).1, splitParamLeft (y₀, joinParam β₀ γ₀).2) by simpa using hf).comp
      (y₀, joinParam β₀ γ₀)
      (contDiffAt_fst.prodMk (contDiff_splitParamLeft.contDiffAt.comp _ contDiffAt_snd)))
    ).congr_of_eventuallyEq heq

private lemma contDiffAt_M_slice {n : ℕ∞ω} (hM : ContDiffAt ℝ n M (y₀, joinParam β₀ γ₀)) :
    ContDiffAt ℝ n (fun p : E₁ × (Fin k → ℝ) ↦ M (p.1, joinParam p.2 γ₀)) (y₀, β₀) :=
  hM.comp (y₀, β₀) (contDiffAt_fst.prodMk
    ((contDiff_joinParam_left γ₀).contDiffAt.comp _ contDiffAt_snd))

private lemma stateJac_slice_eq :
    stateJac (fun p : E₁ × (Fin k → ℝ) ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) =
      stateJac f_hat (y₀, joinParam β₀ γ₀) := by rw [stateJac_def, stateJac_def]

private lemma quadForm_slice_eq (u v : E₁) :
    quadForm (fun p : E₁ × (Fin k → ℝ) ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) u v =
      quadForm f_hat (y₀, joinParam β₀ γ₀) u v := by rw [quadForm_def, quadForm_def]

private lemma cubicForm_slice_eq (u₁ u₂ u₃ : E₁) :
    cubicForm (fun p : E₁ × (Fin k → ℝ) ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) u₁ u₂ u₃ =
      cubicForm f_hat (y₀, joinParam β₀ γ₀) u₁ u₂ u₃ := by rw [cubicForm_def, cubicForm_def]

private lemma prefactor_paramPartial_castAdd
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf : ContDiffAt ℝ 1 f (y₀, β₀)) (hM : ContDiffAt ℝ 1 M (y₀, joinParam β₀ γ₀)) (i : Fin k) :
    paramPartial (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) i =
      paramPartial f_hat (y₀, joinParam β₀ γ₀) (Fin.castAdd s i) := by
  have hcomp := ((contDiffAt_snd_slice (contDiffAt_f_hat_of_prefactor heq hf hM)).differentiableAt
    one_ne_zero).hasFDerivAt.comp β₀ (hasFDerivAt_joinParam_left β₀ γ₀)
  rw [paramPartial_def, paramPartial_def, paramDeriv_apply, paramDeriv_apply]
  change fderiv ℝ ((fun θ ↦ f_hat (y₀, θ)) ∘ fun β ↦ joinParam β γ₀) β₀ (Pi.single i 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, joinParamLeftCLM_single]

/-- Auxiliary parameters $\gamma_j$ have zero partial derivative
$\hat{f}_{\gamma_j}(\hat{p}_0) = 0$ when $\hat{f}(y, \beta, \gamma) = M f(y, \beta)$ and
$f(y_0, \beta_0) = 0$. -/
theorem prefactor_paramPartial_right
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (hf : ContDiffAt ℝ 1 f (y₀, β₀))
    (hM : ContDiffAt ℝ 1 M (y₀, joinParam β₀ γ₀)) (j : Fin s) :
    paramPartial f_hat (y₀, joinParam β₀ γ₀) (Fin.natAdd k j) = 0 := by
  have hcomp := ((contDiffAt_snd_slice (contDiffAt_f_hat_of_prefactor heq hf hM)).differentiableAt
    one_ne_zero).hasFDerivAt.comp γ₀ (hasFDerivAt_joinParam_right β₀ γ₀)
  have hev_zero : (fun γ ↦ f_hat (y₀, joinParam β₀ γ)) =ᶠ[𝓝 γ₀] fun _ ↦ (0 : E₃) := by
    filter_upwards [(continuousAt_const.prodMk
      (hasFDerivAt_joinParam_right β₀ γ₀).continuousAt).eventually heq] with γ hγ
    simp [hγ, hf0]
  rw [paramPartial_def, paramDeriv_apply, ← joinParamRightCLM_single j 1,
    ← ContinuousLinearMap.comp_apply _ _ (Pi.single j 1), ← hcomp.fderiv]
  change fderiv ℝ (fun γ ↦ f_hat (y₀, joinParam β₀ γ)) γ₀ (Pi.single j 1) = 0
  rw [hev_zero.fderiv_eq, fderiv_const_apply, zero_apply]

/-- No $\gamma_j$ parameter can unfold a fold bifurcation of $\hat{f}$ at
$(y_0, \beta_0, \gamma_0)$. -/
theorem prefactor_not_satisfiesB3By_right
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (hf : ContDiffAt ℝ 1 f (y₀, β₀))
    (hM : ContDiffAt ℝ 1 M (y₀, joinParam β₀ γ₀)) (j : Fin s) :
    ¬ SatisfiesB3By f_hat (y₀, joinParam β₀ γ₀) (Fin.natAdd k j) := by
  rw [satisfiesB3By_iff, prefactor_paramPartial_right heq hf0 hf hM j, not_not]
  exact Submodule.zero_mem _

/-- Equivalence of `SatisfiesB3By` between $f$ at $(y_0, \beta_0)$ and $\hat{f}$ at
$(y_0, \beta_0, \gamma_0)$ for $\beta_i$. -/
theorem prefactor_satisfiesB3By_left
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 1 f (y₀, β₀)) (hM : ContDiffAt ℝ 1 M (y₀, joinParam β₀ γ₀)) (i : Fin k) :
    SatisfiesB3By f (y₀, β₀) i ↔ SatisfiesB3By f_hat (y₀, joinParam β₀ γ₀) (Fin.castAdd s i) := by
  rw [prefactorSlice_satisfiesB3By (prefactor_slice_eventuallyEq heq) hf0 heM hf
    (contDiffAt_M_slice hM) i, satisfiesB3By_iff, satisfiesB3By_iff,
    prefactor_paramPartial_castAdd heq hf hM i, stateJac_slice_eq]

private lemma prefactor_fderiv_stateJac_castAdd
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf : ContDiffAt ℝ 2 f (y₀, β₀)) (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀))
    (i : Fin k) (q : E₁) :
    fderiv ℝ (fun β ↦ stateJac (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β) q) β₀
        (Pi.single i 1) =
      fderiv ℝ (fun θ ↦ stateJac f_hat (y₀, θ) q) (joinParam β₀ γ₀)
        (Pi.single (Fin.castAdd s i) 1) := by
  have hcomp := (diffAt_stateJac_snd_apply (contDiffAt_f_hat_of_prefactor heq hf hM)
    q).hasFDerivAt.comp β₀ (hasFDerivAt_joinParam_left β₀ γ₀)
  rw [show (fun β ↦ stateJac (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β) q) =
      (fun θ ↦ stateJac f_hat (y₀, θ) q) ∘ fun β ↦ joinParam β γ₀ from
      funext fun β ↦ by rw [Function.comp_apply, stateJac_apply, stateJac_apply],
    hcomp.fderiv, ContinuousLinearMap.comp_apply, joinParamLeftCLM_single]

private lemma prefactor_fderiv_stateJac_natAdd
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (hf : ContDiffAt ℝ 2 f (y₀, β₀))
    (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀)) (j : Fin s) {q : E₁}
    (hq : q ∈ LinearMap.ker (stateJac f (y₀, β₀)).toLinearMap) :
    fderiv ℝ (fun θ ↦ stateJac f_hat (y₀, θ) q) (joinParam β₀ γ₀) (Pi.single (Fin.natAdd k j) 1) =
      0 := by
  have hcomp := (diffAt_stateJac_snd_apply (contDiffAt_f_hat_of_prefactor heq hf hM)
    q).hasFDerivAt.comp γ₀ (hasFDerivAt_joinParam_right β₀ γ₀)
  obtain ⟨U, hU_sub, hU_open, hp₀U⟩ := mem_nhds_iff.mp heq
  obtain ⟨U_M, hUM_mem, hUM_cd⟩ := (hM.eventually (by simp)).exists_mem
  have hcont : ContinuousAt (fun γ : Fin s → ℝ ↦ (y₀, joinParam β₀ γ)) γ₀ :=
    continuousAt_const.prodMk (hasFDerivAt_joinParam_right β₀ γ₀).continuousAt
  have hq0 : stateJac f (y₀, β₀) q = 0 := hq
  have hev_zero : (fun γ ↦ stateJac f_hat (y₀, joinParam β₀ γ) q) =ᶠ[𝓝 γ₀] fun _ ↦ (0 : E₃) := by
    filter_upwards [hcont.eventually (hU_open.mem_nhds hp₀U), hcont.eventually hUM_mem]
      with γ hγU hγM
    have hy_ev : (fun y ↦ f_hat (y, joinParam β₀ γ)) =ᶠ[𝓝 y₀]
        fun y ↦ M (y, joinParam β₀ γ) (f (y, β₀)) :=
      ((prod_slices_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hγU)
        fun p hp ↦ hU_sub hp)).1).mono fun y hy ↦ by simpa using hy
    rw [stateJac_apply, hy_ev.fderiv_eq, fderiv_clm_apply
      ((contDiffAt_fst_slice (hUM_cd _ hγM)).differentiableAt (by norm_num))
      ((contDiffAt_fst_slice hf).differentiableAt (by norm_num))]
    simp only [ContinuousLinearMap.comp_apply, hf0, map_zero, add_zero]
    rw [← stateJac_apply f (y₀, β₀) q, hq0, map_zero]
  rw [← joinParamRightCLM_single j 1, ← ContinuousLinearMap.comp_apply _ _ (Pi.single j 1),
    ← hcomp.fderiv]
  change fderiv ℝ (fun γ ↦ stateJac f_hat (y₀, joinParam β₀ γ) q) γ₀ (Pi.single j 1) = 0
  rw [hev_zero.fderiv_eq, fderiv_const_apply, zero_apply]

/-- No parameter pair containing a $\gamma_j$ (in the first slot) can unfold a cusp bifurcation
when Condition B0 holds. -/
theorem prefactor_not_satisfiesB5By_right_left
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 2 f (y₀, β₀)) (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀))
    (hB0 : SatisfiesB0 f (y₀, β₀)) (j : Fin s) (φ : Fin (k + s)) :
    ¬ SatisfiesB5By f_hat (y₀, joinParam β₀ γ₀) (Fin.natAdd k j) φ := by
  intro hB5; obtain ⟨q, hq_ker, hq_ne⟩ := hB0.exists_ne_zero_mem_ker
  have hJ := stateJac_slice_eq.symm.trans (prefactorSlice_stateJac
    (prefactor_slice_eventuallyEq heq) hf0 heM (hf.of_le (by norm_num))
    ((contDiffAt_M_slice hM).of_le (by norm_num)))
  have hq_hat : q ∈ LinearMap.ker (stateJac f_hat (y₀, joinParam β₀ γ₀)).toLinearMap := by
    rwa [hJ, ker_comp_equiv]
  have hD0 : dirParamDeriv f_hat (y₀, joinParam β₀ γ₀) (Fin.natAdd k j) φ 1 0 = 0 := by
    rw [dirParamDeriv_def, one_smul, zero_smul, add_zero]
    exact prefactor_paramPartial_right heq hf0 (hf.of_le (by norm_num)) (hM.of_le (by norm_num)) j
  have hDJ0 : dirParamStateJac f_hat (y₀, joinParam β₀ γ₀) (Fin.natAdd k j) φ 1 0 q = 0 := by
    rw [dirParamStateJac_def, one_smul, zero_smul, add_zero]
    exact prefactor_fderiv_stateJac_natAdd heq hf0 hf hM j hq_ker
  rcases satisfiesB5By_iff.mp hB5 1 0 (by simp) with hnot | ⟨-, hfor⟩
  · exact hnot (hD0 ▸ Submodule.zero_mem _)
  · exact hfor q hq_hat hq_ne 0 (by simp [hD0]) (by simp [hDJ0])

/-- No parameter pair containing a $\gamma_j$ (in the second slot) can unfold a cusp bifurcation
when Condition B0 holds. -/
theorem prefactor_not_satisfiesB5By_left_right
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 2 f (y₀, β₀)) (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀))
    (hB0 : SatisfiesB0 f (y₀, β₀)) (φ : Fin (k + s)) (j : Fin s) :
    ¬ SatisfiesB5By f_hat (y₀, joinParam β₀ γ₀) φ (Fin.natAdd k j) := by
  intro hB5; apply prefactor_not_satisfiesB5By_right_left heq hf0 heM hf hM hB0 j φ
  rw [satisfiesB5By_iff] at hB5 ⊢; intro K₁ K₂ hK
  have hK' : (K₂, K₁) ≠ (0, 0) :=
    fun h ↦ hK (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  simpa [dirParamDeriv_comm, dirParamStateJac_comm] using hB5 K₂ K₁ hK'

/-- Equivalence of `SatisfiesB5By` between $f$ at $(y_0, \beta_0)$ and $\hat{f}$ at
$(y_0, \beta_0, \gamma_0)$ for a $\beta$-parameter pair $(\beta_i, \beta_j)$. -/
theorem prefactor_satisfiesB5By_left
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 2 f (y₀, β₀)) (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀)) (i j : Fin k) :
    SatisfiesB5By f (y₀, β₀) i j ↔
      SatisfiesB5By f_hat (y₀, joinParam β₀ γ₀) (Fin.castAdd s i) (Fin.castAdd s j) := by
  rw [prefactorSlice_satisfiesB5By (prefactor_slice_eventuallyEq heq) hf0 heM hf
    (contDiffAt_M_slice hM) i j, satisfiesB5By_iff, satisfiesB5By_iff, stateJac_slice_eq]
  refine forall₃_congr fun K₁ K₂ _ ↦ ?_
  have hD : dirParamDeriv (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) i j K₁ K₂ =
      dirParamDeriv f_hat (y₀, joinParam β₀ γ₀) (Fin.castAdd s i) (Fin.castAdd s j) K₁ K₂ := by
    rw [dirParamDeriv_def, dirParamDeriv_def,
      prefactor_paramPartial_castAdd heq (hf.of_le (by norm_num)) (hM.of_le (by norm_num)) i,
      prefactor_paramPartial_castAdd heq (hf.of_le (by norm_num)) (hM.of_le (by norm_num)) j]
  have hDJ : ∀ q : E₁,
      dirParamStateJac (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) i j K₁ K₂ q =
        dirParamStateJac f_hat (y₀, joinParam β₀ γ₀)
          (Fin.castAdd s i) (Fin.castAdd s j) K₁ K₂ q := fun q ↦ by
    rw [dirParamStateJac_def, dirParamStateJac_def,
      prefactor_fderiv_stateJac_castAdd heq hf hM i q,
      prefactor_fderiv_stateJac_castAdd heq hf hM j q]
  simp only [hD, hDJ, quadForm_slice_eq]

/-- Three-way equivalence of Condition B0 for $f$ at $(y_0, \beta_0)$, the slice
$\hat{f}(\cdot, \cdot, \gamma_0)$ at $(y_0, \beta_0)$, and $\hat{f}$ at
$(y_0, \beta_0, \gamma_0)$. -/
theorem prefactor_satisfiesB0
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 1 f (y₀, β₀)) (hM : ContDiffAt ℝ 1 M (y₀, joinParam β₀ γ₀)) :
    (SatisfiesB0 f (y₀, β₀) ↔ SatisfiesB0 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀)) ∧
      (SatisfiesB0 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) ↔
        SatisfiesB0 f_hat (y₀, joinParam β₀ γ₀)) :=
  ⟨(prefactorSlice_satisfiesB0 (prefactor_slice_eventuallyEq heq) hf0 heM hf
    (contDiffAt_M_slice hM)).symm, by rw [satisfiesB0_iff, satisfiesB0_iff, stateJac_slice_eq]⟩

/-- Three-way equivalence of Condition B2 for $f$, the $\gamma_0$-slice, and $\hat{f}$. -/
theorem prefactor_satisfiesB2
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 2 f (y₀, β₀)) (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀)) :
    (SatisfiesB2 f (y₀, β₀) ↔ SatisfiesB2 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀)) ∧
      (SatisfiesB2 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) ↔
        SatisfiesB2 f_hat (y₀, joinParam β₀ γ₀)) :=
  ⟨prefactorSlice_satisfiesB2 (prefactor_slice_eventuallyEq heq) hf0 heM hf
      (contDiffAt_M_slice hM),
    by simp only [satisfiesB2_iff, stateJac_slice_eq, quadForm_slice_eq]⟩

/-- Three-way equivalence of Condition B3 for $f$, the $\gamma_0$-slice, and $\hat{f}$. -/
theorem prefactor_satisfiesB3
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 1 f (y₀, β₀)) (hM : ContDiffAt ℝ 1 M (y₀, joinParam β₀ γ₀)) :
    (SatisfiesB3 f (y₀, β₀) ↔ SatisfiesB3 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀)) ∧
      (SatisfiesB3 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) ↔
        SatisfiesB3 f_hat (y₀, joinParam β₀ γ₀)) := by
  have h1 := prefactorSlice_satisfiesB3 (prefactor_slice_eventuallyEq heq) hf0 heM hf
    (contDiffAt_M_slice hM)
  refine ⟨h1, h1.symm.trans ?_⟩
  rw [satisfiesB3_iff, satisfiesB3_iff]
  refine ⟨fun ⟨i, hi⟩ ↦
      ⟨Fin.castAdd s i, (prefactor_satisfiesB3By_left heq hf0 heM hf hM i).mp hi⟩,
    fun ⟨idx, hidx⟩ ↦ Fin.addCases
      (fun i hi ↦ ⟨i, (prefactor_satisfiesB3By_left heq hf0 heM hf hM i).mpr hi⟩)
      (fun j hj ↦ absurd hj (prefactor_not_satisfiesB3By_right heq hf0 hf hM j)) idx hidx⟩

/-- Three-way equivalence of Condition B4 for $f$, the $\gamma_0$-slice, and $\hat{f}$. -/
theorem prefactor_satisfiesB4
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 3 f (y₀, β₀)) (hM : ContDiffAt ℝ 3 M (y₀, joinParam β₀ γ₀)) :
    (SatisfiesB4 f (y₀, β₀) ↔ SatisfiesB4 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀)) ∧
      (SatisfiesB4 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) ↔
        SatisfiesB4 f_hat (y₀, joinParam β₀ γ₀)) :=
  ⟨prefactorSlice_satisfiesB4 (prefactor_slice_eventuallyEq heq) hf0 heM hf
      (contDiffAt_M_slice hM),
    by simp only [satisfiesB4_iff, stateJac_slice_eq, quadForm_slice_eq, cubicForm_slice_eq]⟩

/-- Three-way equivalence of Condition B5 for $f$, the $\gamma_0$-slice, and $\hat{f}$, under
Condition B0. -/
theorem prefactor_satisfiesB5
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 2 f (y₀, β₀)) (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀))
    (hB0 : SatisfiesB0 f (y₀, β₀)) :
    (SatisfiesB5 f (y₀, β₀) ↔ SatisfiesB5 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀)) ∧
      (SatisfiesB5 (fun p ↦ f_hat (p.1, joinParam p.2 γ₀)) (y₀, β₀) ↔
        SatisfiesB5 f_hat (y₀, joinParam β₀ γ₀)) := by
  have h1 := prefactorSlice_satisfiesB5 (prefactor_slice_eventuallyEq heq) hf0 heM hf
    (contDiffAt_M_slice hM)
  refine ⟨h1, h1.symm.trans ?_⟩
  rw [satisfiesB5_iff, satisfiesB5_iff]
  refine ⟨fun ⟨i, j, hij⟩ ↦ ⟨Fin.castAdd s i, Fin.castAdd s j,
      (prefactor_satisfiesB5By_left heq hf0 heM hf hM i j).mp hij⟩,
    fun ⟨idx₁, idx₂, h⟩ ↦ Fin.addCases
      (fun i h1 ↦ Fin.addCases
        (fun j h2 ↦ ⟨i, j, (prefactor_satisfiesB5By_left heq hf0 heM hf hM i j).mpr h2⟩)
        (fun j h2 ↦ absurd h2
          (prefactor_not_satisfiesB5By_left_right heq hf0 heM hf hM hB0 (Fin.castAdd s i) j))
        idx₂ h1)
      (fun j h1 ↦ absurd h1 (prefactor_not_satisfiesB5By_right_left heq hf0 heM hf hM hB0 j idx₂))
      idx₁ h⟩

end PrefactorFull

section PrefactorEndomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {k s : ℕ} {f : E × (Fin k → ℝ) → E} {f_hat : E × (Fin (k + s) → ℝ) → E}
  {M : E × (Fin (k + s) → ℝ) → E →L[ℝ] E}
  {y₀ : E} {β₀ : Fin k → ℝ} {γ₀ : Fin s → ℝ} {eM : E ≃L[ℝ] E}

/-- Equivalence of `HasUnfoldedFoldByAt` between $f$ at $(y_0, \beta_0)$ for $\beta_i$ and
$\hat{f}$ at $(y_0, \beta_0, \gamma_0)$ for $\mathrm{castAdd}\,s\,i$, assuming simple degeneracy
at both points. -/
theorem prefactor_hasUnfoldedFoldByAt_left
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 2 f (y₀, β₀)) (hM : ContDiffAt ℝ 2 M (y₀, joinParam β₀ γ₀))
    (hB1_f : SatisfiesB1 f (y₀, β₀)) (hB1_hat : SatisfiesB1 f_hat (y₀, joinParam β₀ γ₀))
    (i : Fin k) :
    HasUnfoldedFoldByAt f (y₀, β₀) i ↔
      HasUnfoldedFoldByAt f_hat (y₀, joinParam β₀ γ₀) (Fin.castAdd s i) := by
  have hf_hat0 : f_hat (y₀, joinParam β₀ γ₀) = 0 := by simpa [hf0] using heq.self_of_nhds
  have hB2p := prefactor_satisfiesB2 heq hf0 heM hf hM
  have hB2 := hB2p.1.trans hB2p.2
  have hB3i := prefactor_satisfiesB3By_left heq hf0 heM (hf.of_le (by norm_num))
    (hM.of_le (by norm_num)) i
  simp only [hasUnfoldedFoldByAt_iff, hasNondegenerateFoldAt_iff, hf0, hf_hat0, hB1_f,
    hB1_hat, hB2, hB3i]

/-- Equivalence of `HasUnfoldedCuspByAt` between $f$ at $(y_0, \beta_0)$ for $(\beta_i, \beta_j)$
and $\hat{f}$ at $(y_0, \beta_0, \gamma_0)$ for $(\mathrm{castAdd}\,s\,i,
\mathrm{castAdd}\,s\,j)$, assuming simple degeneracy at both points. -/
theorem prefactor_hasUnfoldedCuspByAt_left
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 3 f (y₀, β₀)) (hM : ContDiffAt ℝ 3 M (y₀, joinParam β₀ γ₀))
    (hB1_f : SatisfiesB1 f (y₀, β₀)) (hB1_hat : SatisfiesB1 f_hat (y₀, joinParam β₀ γ₀))
    (i j : Fin k) :
    HasUnfoldedCuspByAt f (y₀, β₀) i j ↔
      HasUnfoldedCuspByAt f_hat (y₀, joinParam β₀ γ₀) (Fin.castAdd s i) (Fin.castAdd s j) := by
  have hf_hat0 : f_hat (y₀, joinParam β₀ γ₀) = 0 := by simpa [hf0] using heq.self_of_nhds
  have hB2p := prefactor_satisfiesB2 heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num))
  have hB4p := prefactor_satisfiesB4 heq hf0 heM hf hM
  have hB2 := hB2p.1.trans hB2p.2
  have hB4 := hB4p.1.trans hB4p.2
  have hB5ij := prefactor_satisfiesB5By_left heq hf0 heM (hf.of_le (by norm_num))
    (hM.of_le (by norm_num)) i j
  simp only [hasUnfoldedCuspByAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff,
    hf0, hf_hat0, hB1_f, hB1_hat, hB2, hB4, hB5ij]

/-- Full linear-prefactor proposition: equivalence of Conditions B2–B5 and, assuming simple
degeneracy (Condition B1) at both points, equivalence of unfolded fold and cusp bifurcations for
$f$ at $(y_0, \beta_0)$ and $\hat{f}$ at $(y_0, \beta_0, \gamma_0)$. -/
theorem prefactor_fold_cusp
    (heq : ∀ᶠ p in 𝓝 (y₀, joinParam β₀ γ₀), f_hat p = M p (f (p.1, splitParamLeft p.2)))
    (hf0 : f (y₀, β₀) = 0) (heM : eM.toContinuousLinearMap = M (y₀, joinParam β₀ γ₀))
    (hf : ContDiffAt ℝ 3 f (y₀, β₀)) (hM : ContDiffAt ℝ 3 M (y₀, joinParam β₀ γ₀))
    (hB1_f : SatisfiesB1 f (y₀, β₀)) (hB1_hat : SatisfiesB1 f_hat (y₀, joinParam β₀ γ₀)) :
    (SatisfiesB2 f (y₀, β₀) ↔ SatisfiesB2 f_hat (y₀, joinParam β₀ γ₀)) ∧
    (SatisfiesB3 f (y₀, β₀) ↔ SatisfiesB3 f_hat (y₀, joinParam β₀ γ₀)) ∧
    (SatisfiesB4 f (y₀, β₀) ↔ SatisfiesB4 f_hat (y₀, joinParam β₀ γ₀)) ∧
    (SatisfiesB5 f (y₀, β₀) ↔ SatisfiesB5 f_hat (y₀, joinParam β₀ γ₀)) ∧
    (HasUnfoldedFoldAt f (y₀, β₀) ↔ HasUnfoldedFoldAt f_hat (y₀, joinParam β₀ γ₀)) ∧
    (HasUnfoldedCuspAt f (y₀, β₀) ↔ HasUnfoldedCuspAt f_hat (y₀, joinParam β₀ γ₀)) := by
  have hf_hat0 : f_hat (y₀, joinParam β₀ γ₀) = 0 := by simpa [hf0] using heq.self_of_nhds
  have hB2p := prefactor_satisfiesB2 heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num))
  have hB3p := prefactor_satisfiesB3 heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num))
  have hB4p := prefactor_satisfiesB4 heq hf0 heM hf hM
  have hB5p := prefactor_satisfiesB5 heq hf0 heM (hf.of_le (by norm_num)) (hM.of_le (by norm_num))
    hB1_f.satisfiesB0
  have hB2 := hB2p.1.trans hB2p.2; have hB3 := hB3p.1.trans hB3p.2
  have hB4 := hB4p.1.trans hB4p.2; have hB5 := hB5p.1.trans hB5p.2
  exact ⟨hB2, hB3, hB4, hB5,
    by simp only [hasUnfoldedFoldAt_iff, hasNondegenerateFoldAt_iff, hf0, hf_hat0, hB1_f,
      hB1_hat, hB2, hB3],
    by simp only [hasUnfoldedCuspAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff,
      hf0, hf_hat0, hB1_f, hB1_hat, hB2, hB4, hB5]⟩

/-- Scalar denominator-clearing corollary: multiplying $f(y, \beta)$ locally by a smooth nonzero
scalar function $c(y, \beta)$ with $c(p_0) \ne 0$ preserves Conditions B0, B2–B5 and, assuming
Condition B1 at both points, unfolded fold and cusp bifurcations. -/
theorem scalarPrefactor_fold_cusp {f f_hat : E × (Fin k → ℝ) → E} {c : E × (Fin k → ℝ) → ℝ}
    {p₀ : E × (Fin k → ℝ)} (heq : ∀ᶠ p in 𝓝 p₀, f_hat p = c p • f p) (hf0 : f p₀ = 0)
    (hc0 : c p₀ ≠ 0) (hf : ContDiffAt ℝ 3 f p₀) (hc : ContDiffAt ℝ 3 c p₀)
    (hB1_f : SatisfiesB1 f p₀) (hB1_hat : SatisfiesB1 f_hat p₀) :
    (SatisfiesB0 f p₀ ↔ SatisfiesB0 f_hat p₀) ∧
    (SatisfiesB2 f p₀ ↔ SatisfiesB2 f_hat p₀) ∧
    (SatisfiesB3 f p₀ ↔ SatisfiesB3 f_hat p₀) ∧
    (SatisfiesB4 f p₀ ↔ SatisfiesB4 f_hat p₀) ∧
    (SatisfiesB5 f p₀ ↔ SatisfiesB5 f_hat p₀) ∧
    (HasUnfoldedFoldAt f p₀ ↔ HasUnfoldedFoldAt f_hat p₀) ∧
    (HasUnfoldedCuspAt f p₀ ↔ HasUnfoldedCuspAt f_hat p₀) := by
  let M : E × (Fin k → ℝ) → E →L[ℝ] E := fun p ↦ c p • ContinuousLinearMap.id ℝ E
  let eM : E ≃L[ℝ] E :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E (c p₀) hc0
      continuous_toFun := continuous_id.const_smul (c p₀)
      continuous_invFun := continuous_id.const_smul (c p₀)⁻¹ }
  have heM : eM.toContinuousLinearMap = M p₀ := by ext v; rfl
  have hM : ContDiffAt ℝ 3 M p₀ := hc.smul contDiffAt_const
  have heq' : ∀ᶠ p in 𝓝 p₀, f_hat p = M p (f p) := heq.mono fun p hp ↦ by simpa [M] using hp
  have hf_hat0 : f_hat p₀ = 0 := by simpa [hf0] using heq.self_of_nhds
  have hB2 := prefactorSlice_satisfiesB2 heq' hf0 heM (hf.of_le (by norm_num))
    (hM.of_le (by norm_num))
  have hB3 := prefactorSlice_satisfiesB3 heq' hf0 heM (hf.of_le (by norm_num))
    (hM.of_le (by norm_num))
  have hB4 := prefactorSlice_satisfiesB4 heq' hf0 heM hf hM
  have hB5 := prefactorSlice_satisfiesB5 heq' hf0 heM (hf.of_le (by norm_num))
    (hM.of_le (by norm_num))
  exact ⟨(prefactorSlice_satisfiesB0 heq' hf0 heM (hf.of_le (by norm_num))
      (hM.of_le (by norm_num))).symm, hB2, hB3, hB4, hB5,
    by simp only [hasUnfoldedFoldAt_iff, hasNondegenerateFoldAt_iff, hf0, hf_hat0, hB1_f,
      hB1_hat, hB2, hB3],
    by simp only [hasUnfoldedCuspAt_iff, hasNondegenerateCuspAt_iff, isPotentialCuspPointAt_iff,
      hf0, hf_hat0, hB1_f, hB1_hat, hB2, hB4, hB5]⟩

end PrefactorEndomorphism

end LinearPrefactor

end Papers.arxiv_2609_07265
