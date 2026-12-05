module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.OdeTimeFlow

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lagrange-d'Alembert Flows and Map Classes

Time-dependent and parameter-dependent Lagrange-d'Alembert flows (`lagrangeDAlembertFlow`,
`paramLagrangeDAlembertFlow`) and diffeomorphism/map classes (`LagrangeDAlembertMapSet`,
`ParamLagrangeDAlembertMapSet`), together with generator non-uniqueness under time-dependent
additive potentials and distinct forcing/potential decompositions.

## Main declarations

- **Time-dependent Lagrange-d'Alembert flows and maps**: `lagrangeDAlembertFlow`,
  `hasDerivWithinAt_lagrangeDAlembertFlow`, `lagrangeDAlembertFlow_eq_of_traj`,
  `lagrangeDAlembertFlow_comp`, `lagrangeDAlembertFlow_inv`, `contDiff_lagrangeDAlembertFlow`,
  `isCrDiffeomorph_lagrangeDAlembertFlow`, `continuousOn_lagrangeDAlembertFlow_joint`,
  `exists_crNormOn_lagrangeDAlembertFlow_le`, `LagrangeDAlembertMapSet`,
  `lagrangeDAlembertFlow_mem_mapSet`, `id_mem_lagrangeDAlembertMapSet`.
- **Generator non-uniqueness**: `isRegularForcedHamiltonianSystem_add_timeFun`,
  `lagrangeDAlembertFlow_add_timeFun`, `exists_distinct_forcing_same_lagrangeDAlembertFlow`.
- **Parametric Lagrange-d'Alembert flows and maps**: `paramLagrangeDAlembertFlow`,
  `hasDerivWithinAt_paramLagrangeDAlembertFlow`, `paramLagrangeDAlembertFlow_eq_of_traj`,
  `paramLagrangeDAlembertFlow_comp`, `paramLagrangeDAlembertFlow_inv`,
  `contDiffOn_paramLagrangeDAlembertFlow`, `exists_crNormOn_paramLagrangeDAlembertFlow_le`,
  `ParamLagrangeDAlembertMapSet`, `paramLagrangeDAlembertFlow_mem_mapSet`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- `\label{thm: Definition of Lagrange-d'Alembert maps}` and following remark:
  `lagrangeDAlembertFlow`, `LagrangeDAlembertMapSet`, `lagrangeDAlembertFlow_add_timeFun`,
  `exists_distinct_forcing_same_lagrangeDAlembertFlow`.
- `\label{thm: Definition of parametric Lagrange-d'Alembert maps}`:
  `paramLagrangeDAlembertFlow`, `contDiffOn_paramLagrangeDAlembertFlow`,
  `exists_crNormOn_paramLagrangeDAlembertFlow_le`, `ParamLagrangeDAlembertMapSet`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

section LagrangeDAlembertFlows

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

/-- Time-evolution flow of a forced Hamiltonian system `ż = X_{H, f}(z, t)` on `[0, T]`. -/
@[expose] def lagrangeDAlembertFlow {n : ℕ} (T : ℝ) (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t t₀ : ℝ) (z : PhaseSpace n) : PhaseSpace n :=
  odeTimeFlow T (fun x ↦ forcedHamiltonianVecField H f x.1 x.2) t t₀ z

theorem lagrangeDAlembertFlow_def {n : ℕ} (T : ℝ) (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t t₀ : ℝ) (z : PhaseSpace n) :
    lagrangeDAlembertFlow T H f t t₀ z =
      odeTimeFlow T (fun x ↦ forcedHamiltonianVecField H f x.1 x.2) t t₀ z := rfl

@[simp, grind =] theorem lagrangeDAlembertFlow_self {n : ℕ} (T : ℝ) (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (z : PhaseSpace n) :
    lagrangeDAlembertFlow T H f t₀ t₀ z = z :=
  odeTimeFlow_self _ _ ht₀ z

/-- Standing regularity of a forced Hamiltonian system implies `IsRegularGlobalOde`. -/
theorem IsRegularForcedHamiltonianSystem.isRegularGlobalOde {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f) :
    IsRegularGlobalOde r T (fun x ↦ forcedHamiltonianVecField H f x.1 x.2) :=
  ⟨hsys.1, contDiffOn_forcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1, hsys.2.2.2.2⟩

/-- Along `[0, T]`, `τ ↦ lagrangeDAlembertFlow T H f τ t₀ z` solves the forced Hamiltonian ODE. -/
theorem hasDerivWithinAt_lagrangeDAlembertFlow {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (z : PhaseSpace n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ lagrangeDAlembertFlow T H f τ t₀ z)
      (forcedHamiltonianVecField H f (lagrangeDAlembertFlow T H f t t₀ z) t) (Set.Icc 0 T) t :=
  hasDerivWithinAt_odeTimeFlow hsys.isRegularGlobalOde ht₀ z ht

/-- Any continuous forced Hamiltonian trajectory `γ` on `[0, T]` with `γ t₀ = z` equals
`lagrangeDAlembertFlow T H f · t₀ z`. -/
theorem lagrangeDAlembertFlow_eq_of_traj {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {z : PhaseSpace n} {γ : ℝ → PhaseSpace n}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T)) (hγ_init : γ t₀ = z)
    (hγ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (forcedHamiltonianVecField H f (γ t) t) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, lagrangeDAlembertFlow T H f t t₀ z = γ t :=
  odeTimeFlow_eq_of_traj hsys.isRegularGlobalOde ht₀ hγ_cont hγ_init hγ_deriv

/-- Groupoid composition identity for `lagrangeDAlembertFlow` over `[0, T]`. -/
theorem lagrangeDAlembertFlow_comp {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (z : PhaseSpace n) :
    lagrangeDAlembertFlow T H f t₂ t₁ (lagrangeDAlembertFlow T H f t₁ t₀ z) =
      lagrangeDAlembertFlow T H f t₂ t₀ z :=
  odeTimeFlow_comp hsys.isRegularGlobalOde ht₀ ht₁ ht₂ z

/-- Inverse flow identity for `lagrangeDAlembertFlow` over `[0, T]`. -/
theorem lagrangeDAlembertFlow_inv {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (z : PhaseSpace n) :
    lagrangeDAlembertFlow T H f t₀ t (lagrangeDAlembertFlow T H f t t₀ z) = z :=
  odeTimeFlow_inv hsys.isRegularGlobalOde ht₀ ht z

/-- Smooth $C^{r+1}$ dependence of `lagrangeDAlembertFlow T H f t t₀` on the initial state. -/
theorem contDiff_lagrangeDAlembertFlow {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (lagrangeDAlembertFlow T H f t t₀) :=
  contDiff_odeTimeFlow hsys.isRegularGlobalOde ht₀ ht

/-- Every time-slice map `lagrangeDAlembertFlow T H f t t₀` is a global $C^{r+1}$ diffeomorphism
of `PhaseSpace n`. -/
theorem isCrDiffeomorph_lagrangeDAlembertFlow {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    IsCrDiffeomorph (r + 1) (lagrangeDAlembertFlow T H f t t₀) :=
  isCrDiffeomorph_odeTimeFlow hsys.isRegularGlobalOde ht₀ ht

/-- Joint continuity of `(t, t₀, z) ↦ lagrangeDAlembertFlow T H f t t₀ z` on
`[0, T] × [0, T] × PhaseSpace n`. -/
theorem continuousOn_lagrangeDAlembertFlow_joint {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f) :
    ContinuousOn (fun p : ℝ × ℝ × PhaseSpace n ↦ lagrangeDAlembertFlow T H f p.1 p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) :=
  continuousOn_odeTimeFlow_joint hsys.isRegularGlobalOde

/-- Uniform $C^{r+1}(K)$ bound on `lagrangeDAlembertFlow T H f t t₀` over `t₀, t ∈ [0, T]`. -/
theorem exists_crNormOn_lagrangeDAlembertFlow_le {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {K : Set (PhaseSpace n)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      crNormOn (r + 1) K (lagrangeDAlembertFlow T H f t t₀) ≤ B :=
  exists_crNormOn_odeTimeFlow_le hsys.isRegularGlobalOde hK

/-- Class $LdA^{r+1}(T^*Q)$ of $C^{r+1}$ Lagrange-d'Alembert diffeomorphisms realized as time-`T`
flows of regular time-dependent forced Hamiltonian systems on `PhaseSpace n`. -/
def LagrangeDAlembertMapSet (n r : ℕ) : Set (PhaseSpace n → PhaseSpace n) :=
  { φ | IsCrDiffeomorph (r + 1) φ ∧
    ∃ (T : ℝ) (H : PhaseSpace n × ℝ → ℝ) (f : PhaseSpace n × ℝ → ConfigSpace n),
      IsRegularForcedHamiltonianSystem r T H f ∧ φ = lagrangeDAlembertFlow T H f T 0 }

@[simp, grind =] theorem mem_lagrangeDAlembertMapSet {n r : ℕ} {φ : PhaseSpace n → PhaseSpace n} :
    φ ∈ LagrangeDAlembertMapSet n r ↔
      IsCrDiffeomorph (r + 1) φ ∧
        ∃ (T : ℝ) (H : PhaseSpace n × ℝ → ℝ) (f : PhaseSpace n × ℝ → ConfigSpace n),
          IsRegularForcedHamiltonianSystem r T H f ∧ φ = lagrangeDAlembertFlow T H f T 0 :=
  Iff.rfl

/-- Every time-`T` flow `lagrangeDAlembertFlow T H f T 0` of a regular forced Hamiltonian system
belongs to `LagrangeDAlembertMapSet n r`. -/
theorem lagrangeDAlembertFlow_mem_mapSet {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    {f : PhaseSpace n × ℝ → ConfigSpace n} (hsys : IsRegularForcedHamiltonianSystem r T H f) :
    lagrangeDAlembertFlow T H f T 0 ∈ LagrangeDAlembertMapSet n r :=
  ⟨isCrDiffeomorph_lagrangeDAlembertFlow hsys (Set.left_mem_Icc.mpr hsys.1.le)
    (Set.right_mem_Icc.mpr hsys.1.le), T, H, f, hsys, rfl⟩

private noncomputable def harmonicHam (n : ℕ) (x : PhaseSpace n × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖x.1.2‖ ^ 2 + (1 / 2 : ℝ) * ‖x.1.1‖ ^ 2

private lemma contDiff_harmonicHam (n : ℕ) (s : WithTop ℕ∞) : ContDiff ℝ s (harmonicHam n) :=
  ((contDiff_const.mul ((contDiff_snd.comp contDiff_fst).norm_sq ℝ))).add
    (contDiff_const.mul ((contDiff_fst.comp contDiff_fst).norm_sq ℝ))

private lemma diffAt_half_norm_sq {n : ℕ} (x : ConfigSpace n) :
    DifferentiableAt ℝ (fun y : ConfigSpace n ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x :=
  ((hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)).differentiableAt

private lemma harmonic_fiberDeriv_eq {n : ℕ} (t : ℝ) (z : PhaseSpace n) :
    fiberDeriv (harmonicHam n) t z = z := by
  refine Prod.ext rfl ?_
  simp only [fiberDeriv_snd, harmonicHam]
  rw [gradVec_add (diffAt_half_norm_sq z.2) (differentiableAt_const _),
    gradVec_half_norm_sq, gradVec_const, add_zero]

private lemma harmonic_vecField_eq {n : ℕ} (z : PhaseSpace n) (t : ℝ) :
    forcedHamiltonianVecField (harmonicHam n) 0 z t = (z.2, -z.1) := by
  refine Prod.ext ?_ ?_
  · simp only [forcedHamiltonianVecField_fst, harmonicHam]
    rw [gradVec_add (diffAt_half_norm_sq z.2) (differentiableAt_const _),
      gradVec_half_norm_sq, gradVec_const, add_zero]
  · simp only [forcedHamiltonianVecField_snd, harmonicHam, Pi.zero_apply, add_zero]
    rw [gradVec_add (differentiableAt_const _) (diffAt_half_norm_sq z.1),
      gradVec_const, gradVec_half_norm_sq, zero_add]

private lemma harmonic_osc_hasDerivAt {n : ℕ} (z₀ : PhaseSpace n) (t₀ t : ℝ) :
    let γ : ℝ → PhaseSpace n := fun τ ↦
      (Real.cos (τ - t₀) • z₀.1 + Real.sin (τ - t₀) • z₀.2,
       -Real.sin (τ - t₀) • z₀.1 + Real.cos (τ - t₀) • z₀.2)
    HasDerivAt γ ((γ t).2, -(γ t).1) t := by
  intro γ
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := by
    have hd := (hasDerivAt_id t).sub (hasDerivAt_const t t₀)
    rw [sub_zero] at hd; exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (τ - t₀)) (-Real.sin (t - t₀)) t := by
    have hd := (Real.hasDerivAt_cos (t - t₀)).comp t hlin
    rw [mul_one] at hd; exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (τ - t₀)) (Real.cos (t - t₀)) t := by
    have hd := (Real.hasDerivAt_sin (t - t₀)).comp t hlin
    rw [mul_one] at hd; exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h1 : HasDerivAt (fun τ : ℝ ↦ (γ τ).1) (γ t).2 t :=
    ((hcos.smul_const z₀.1).add (hsin.smul_const z₀.2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h2 : HasDerivAt (fun τ : ℝ ↦ (γ τ).2) (-(γ t).1) t := by
    have hd := (hsin.neg.smul_const z₀.1).add (hcos.smul_const z₀.2)
    have heq : (-Real.cos (t - t₀)) • z₀.1 + (-Real.sin (t - t₀)) • z₀.2 = -(γ t).1 := by
      dsimp only [γ]; module
    rw [heq] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact h1.prodMk h2

private lemma isRegularForcedHamiltonianSystem_harmonic (n r : ℕ) :
    IsRegularForcedHamiltonianSystem r (2 * Real.pi) (harmonicHam n) 0 := by
  refine ⟨by positivity, (contDiff_harmonicHam n _).contDiffOn, contDiffOn_const,
    fun t _ ↦ by
      rw [show fiberDeriv (harmonicHam n) t = id from funext (harmonic_fiberDeriv_eq t)]
      exact ⟨contDiff_id, id, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun z₀ t₀ _ ↦ ?_⟩
  let γ : ℝ → PhaseSpace n := fun τ ↦
    (Real.cos (τ - t₀) • z₀.1 + Real.sin (τ - t₀) • z₀.2,
     -Real.sin (τ - t₀) • z₀.1 + Real.cos (τ - t₀) • z₀.2)
  refine ⟨γ, by dsimp only [γ]; fun_prop, Prod.ext (by simp [γ]) (by simp [γ]), fun t _ ↦ ?_⟩
  rw [harmonic_vecField_eq (γ t) t]
  exact (harmonic_osc_hasDerivAt z₀ t₀ t).hasDerivWithinAt

/-- The identity diffeomorphism belongs to `LagrangeDAlembertMapSet n r`, realized as the
period-`2π` harmonic oscillator flow. -/
theorem id_mem_lagrangeDAlembertMapSet (n r : ℕ) :
    (id : PhaseSpace n → PhaseSpace n) ∈ LagrangeDAlembertMapSet n r := by
  have hsys := isRegularForcedHamiltonianSystem_harmonic n r
  refine ⟨⟨contDiff_id, id, contDiff_id, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    2 * Real.pi, harmonicHam n, 0, hsys, funext fun z₀ ↦ ?_⟩
  let γ : ℝ → PhaseSpace n := fun τ ↦
    (Real.cos (τ - 0) • z₀.1 + Real.sin (τ - 0) • z₀.2,
     -Real.sin (τ - 0) • z₀.1 + Real.cos (τ - 0) • z₀.2)
  have hinit : γ 0 = z₀ := Prod.ext (by simp [γ]) (by simp [γ])
  have hper : γ (2 * Real.pi) = z₀ := Prod.ext (by simp [γ]) (by simp [γ])
  have heq := lagrangeDAlembertFlow_eq_of_traj hsys (Set.left_mem_Icc.mpr hsys.1.le)
    (γ := γ) (by dsimp only [γ]; fun_prop) hinit
    (fun t _ ↦ by
      rw [harmonic_vecField_eq (γ t) t]
      exact (harmonic_osc_hasDerivAt z₀ 0 t).hasDerivWithinAt)
    (2 * Real.pi) (Set.right_mem_Icc.mpr hsys.1.le)
  exact (heq.trans hper).symm

private lemma gradVec_add_timeFun_p {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T))
    (c : ℝ → ℝ) (z : PhaseSpace n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    gradVec (fun p ↦ H ((z.1, p), t) + c t) z.2 = gradVec (fun p ↦ H ((z.1, p), t)) z.2 := by
  have hp : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (fun p : ConfigSpace n ↦ H ((z.1, p), t)) :=
    contDiffOn_univ.mp (hH.comp (by fun_prop : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞)
      (fun p : ConfigSpace n ↦ ((z.1, p), t))).contDiffOn fun _ _ ↦ ⟨trivial, ht⟩)
  rw [gradVec_add (hp.differentiable (by simp) z.2) (differentiableAt_const _),
    gradVec_const, add_zero]

private lemma gradVec_add_timeFun_q {n r : ℕ} {T : ℝ} {H : PhaseSpace n × ℝ → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T))
    (c : ℝ → ℝ) (z : PhaseSpace n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    gradVec (fun q ↦ H ((q, z.2), t) + c t) z.1 = gradVec (fun q ↦ H ((q, z.2), t)) z.1 := by
  have hq : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) (fun q : ConfigSpace n ↦ H ((q, z.2), t)) :=
    contDiffOn_univ.mp (hH.comp (by fun_prop : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞)
      (fun q : ConfigSpace n ↦ ((q, z.2), t))).contDiffOn fun _ _ ↦ ⟨trivial, ht⟩)
  rw [gradVec_add (hq.differentiable (by simp) z.1) (differentiableAt_const _),
    gradVec_const, add_zero]

/-- Adding a purely time-dependent $C^{r+2}$ potential `c(t)` preserves
`IsRegularForcedHamiltonianSystem`. -/
theorem isRegularForcedHamiltonianSystem_add_timeFun {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f) {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) c (Set.Icc 0 T)) :
    IsRegularForcedHamiltonianSystem r T (fun x ↦ H x + c x.2) f := by
  have hfib : ∀ t ∈ Set.Icc 0 T, fiberDeriv (fun x ↦ H x + c x.2) t = fiberDeriv H t :=
    fun t ht ↦ funext fun z ↦ Prod.ext rfl (gradVec_add_timeFun_p hsys.2.1 c z ht)
  have hvec : ∀ t ∈ Set.Icc 0 T, ∀ z,
      forcedHamiltonianVecField (fun x ↦ H x + c x.2) f z t = forcedHamiltonianVecField H f z t :=
    fun t ht z ↦ Prod.ext (gradVec_add_timeFun_p hsys.2.1 c z ht)
      (by simp only [forcedHamiltonianVecField_snd, gradVec_add_timeFun_q hsys.2.1 c z ht])
  refine ⟨hsys.1, hsys.2.1.add (hc.comp contDiff_snd.contDiffOn fun _ hx ↦ hx.2), hsys.2.2.1,
    fun t ht ↦ by rw [hfib t ht]; exact hsys.2.2.2.1 t ht, fun z₀ t₀ ht₀ ↦ ?_⟩
  obtain ⟨γ, hγ_cont, hγ_init, hγ_deriv⟩ := hsys.2.2.2.2 z₀ t₀ ht₀
  exact ⟨γ, hγ_cont, hγ_init, fun t ht ↦ by rw [hvec t ht (γ t)]; exact hγ_deriv t ht⟩

/-- Adding a purely time-dependent $C^{r+2}$ potential `c(t)` leaves `lagrangeDAlembertFlow`
unchanged on `[0, T]`. -/
theorem lagrangeDAlembertFlow_add_timeFun {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f) {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) c (Set.Icc 0 T))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (z : PhaseSpace n) :
    lagrangeDAlembertFlow T (fun x ↦ H x + c x.2) f t t₀ z =
      lagrangeDAlembertFlow T H f t t₀ z := by
  have hsys' := isRegularForcedHamiltonianSystem_add_timeFun hsys hc
  refine lagrangeDAlembertFlow_eq_of_traj hsys' ht₀
    (γ := fun τ ↦ lagrangeDAlembertFlow T H f τ t₀ z)
    (continuousOn_odeTimeFlow hsys.isRegularGlobalOde ht₀ z)
    (lagrangeDAlembertFlow_self T H f ht₀ z) (fun τ hτ ↦ ?_) t ht
  have hvec : forcedHamiltonianVecField (fun x ↦ H x + c x.2) f
      (lagrangeDAlembertFlow T H f τ t₀ z) τ =
      forcedHamiltonianVecField H f (lagrangeDAlembertFlow T H f τ t₀ z) τ :=
    Prod.ext (gradVec_add_timeFun_p hsys.2.1 c _ hτ)
      (by simp only [forcedHamiltonianVecField_snd, gradVec_add_timeFun_q hsys.2.1 c _ hτ])
  rw [hvec]
  exact hasDerivWithinAt_lagrangeDAlembertFlow hsys ht₀ z hτ

/-- Non-uniqueness of generating systems: for `n ≥ 1`, distinct pairs `(H₁, f₁) ≠ (H₂, f₂)` with
`H₁ ≠ H₂` and `f₁ ≠ f₂` generate the exact same Lagrange-d'Alembert flow on `[0, T]`. -/
theorem exists_distinct_forcing_same_lagrangeDAlembertFlow {n : ℕ} [NeZero n] (r : ℕ) :
    ∃ (T : ℝ) (H₁ H₂ : PhaseSpace n × ℝ → ℝ) (f₁ f₂ : PhaseSpace n × ℝ → ConfigSpace n),
      IsRegularForcedHamiltonianSystem r T H₁ f₁ ∧
      IsRegularForcedHamiltonianSystem r T H₂ f₂ ∧
      H₁ ≠ H₂ ∧ f₁ ≠ f₂ ∧
      ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ z : PhaseSpace n,
        lagrangeDAlembertFlow T H₁ f₁ t t₀ z = lagrangeDAlembertFlow T H₂ f₂ t t₀ z := by
  let F₀ : ConfigSpace n := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero ‹NeZero n›.out⟩ 1
  have hF₀_ne : F₀ ≠ 0 := by simp [F₀]
  let H₂ : PhaseSpace n × ℝ → ℝ := fun x ↦ harmonicHam n x - ⟪F₀, x.1.1⟫_ℝ
  let f₂ : PhaseSpace n × ℝ → ConfigSpace n := fun _ ↦ -F₀
  have hgrad_inner : ∀ x : ConfigSpace n, gradVec (fun q : ConfigSpace n ↦ ⟪F₀, q⟫_ℝ) x = F₀ := by
    intro x
    have hlin : (fun q : ConfigSpace n ↦ ⟪F₀, q⟫_ℝ) = innerSL ℝ F₀ := rfl
    rw [gradVec_def, hlin, (innerSL ℝ F₀).hasFDerivAt.fderiv]
    exact (InnerProductSpace.toDual ℝ (ConfigSpace n)).injective
      (by rw [LinearIsometryEquiv.apply_symm_apply]; ext v; simp)
  have hsys₁ := isRegularForcedHamiltonianSystem_harmonic n r
  have hp_diff : ∀ (z : PhaseSpace n) (t : ℝ),
      DifferentiableAt ℝ (fun p : ConfigSpace n ↦ harmonicHam n ((z.1, p), t)) z.2 := fun z t ↦ by
    have hc : ContDiff ℝ ∞ (fun p : ConfigSpace n ↦ harmonicHam n ((z.1, p), t)) :=
      (contDiff_harmonicHam n ∞).comp
        (by fun_prop : ContDiff ℝ ∞ fun p : ConfigSpace n ↦ ((z.1, p), t))
    exact hc.differentiable (by simp) z.2
  have hq_diff : ∀ (z : PhaseSpace n) (t : ℝ),
      DifferentiableAt ℝ (fun q : ConfigSpace n ↦ harmonicHam n ((q, z.2), t)) z.1 := fun z t ↦ by
    have hc : ContDiff ℝ ∞ (fun q : ConfigSpace n ↦ harmonicHam n ((q, z.2), t)) :=
      (contDiff_harmonicHam n ∞).comp
        (by fun_prop : ContDiff ℝ ∞ fun q : ConfigSpace n ↦ ((q, z.2), t))
    exact hc.differentiable (by simp) z.1
  have hvec_eq : ∀ z t,
      forcedHamiltonianVecField H₂ f₂ z t = forcedHamiltonianVecField (harmonicHam n) 0 z t := by
    intro z t
    refine Prod.ext ?_ ?_
    · simp only [forcedHamiltonianVecField_fst, H₂]
      rw [gradVec_sub (hp_diff z t) (differentiableAt_const _), gradVec_const, sub_zero]
    · simp only [forcedHamiltonianVecField_snd, H₂, f₂, Pi.zero_apply, add_zero]
      have hdiff_in : DifferentiableAt ℝ (fun q : ConfigSpace n ↦ ⟪F₀, q⟫_ℝ) z.1 :=
        (innerSL ℝ F₀).differentiableAt
      rw [gradVec_sub (hq_diff z t) hdiff_in, hgrad_inner]
      abel
  have hfib_eq : ∀ t, fiberDeriv H₂ t = fiberDeriv (harmonicHam n) t := fun t ↦ funext fun z ↦
    Prod.ext rfl (by
      simp only [fiberDeriv_snd, H₂]
      rw [gradVec_sub (hp_diff z t) (differentiableAt_const _), gradVec_const, sub_zero])
  have hH₂_smooth : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H₂ :=
    (contDiff_harmonicHam n _).sub ((innerSL ℝ F₀).contDiff.comp (contDiff_fst.comp contDiff_fst))
  have hsys₂ : IsRegularForcedHamiltonianSystem r (2 * Real.pi) H₂ f₂ := by
    refine ⟨hsys₁.1, hH₂_smooth.contDiffOn, contDiffOn_const,
      fun t ht ↦ by rw [hfib_eq t]; exact hsys₁.2.2.2.1 t ht, fun z₀ t₀ ht₀ ↦ ?_⟩
    obtain ⟨γ, hγ_cont, hγ_init, hγ_deriv⟩ := hsys₁.2.2.2.2 z₀ t₀ ht₀
    exact ⟨γ, hγ_cont, hγ_init, fun t ht ↦ by rw [hvec_eq (γ t) t]; exact hγ_deriv t ht⟩
  refine ⟨2 * Real.pi, harmonicHam n, H₂, 0, f₂, hsys₁, hsys₂, ?_, ?_, ?_⟩
  · intro hH_eq
    have hpt := congrFun hH_eq ((F₀, 0), 0)
    have hinner1 : ⟪F₀, F₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq]; simp [F₀]
    dsimp only [H₂] at hpt
    linarith
  · intro hf_eq
    have hpt := congrFun hf_eq ((0, 0), 0)
    simp [f₂, hF₀_ne] at hpt
  · intro t₀ ht₀ t ht z
    refine (lagrangeDAlembertFlow_eq_of_traj hsys₂ ht₀
      (γ := fun τ ↦ lagrangeDAlembertFlow (2 * Real.pi) (harmonicHam n) 0 τ t₀ z)
      (continuousOn_odeTimeFlow hsys₁.isRegularGlobalOde ht₀ z)
      (lagrangeDAlembertFlow_self _ _ _ ht₀ z) (fun τ hτ ↦ ?_) t ht).symm
    rw [hvec_eq]; exact hasDerivWithinAt_lagrangeDAlembertFlow hsys₁ ht₀ z hτ

/-- Parameter-dependent Lagrange-d'Alembert flow `paramLagrangeDAlembertFlow T H f t t₀ (z, μ)`. -/
@[expose] def paramLagrangeDAlembertFlow {n l : ℕ} (T : ℝ)
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) : PhaseSpace n :=
  odeTimeFlow T (fun y : PhaseSpace n × ℝ ↦ paramForcedHamiltonianVecField H f y.1 y.2 x.2)
    t t₀ x.1

theorem paramLagrangeDAlembertFlow_def {n l : ℕ} (T : ℝ)
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    (t t₀ : ℝ) (x : PhaseSpace n × ConfigSpace l) :
    paramLagrangeDAlembertFlow T H f t t₀ x =
      odeTimeFlow T (fun y : PhaseSpace n × ℝ ↦ paramForcedHamiltonianVecField H f y.1 y.2 x.2)
        t t₀ x.1 := rfl

@[simp, grind =] theorem paramLagrangeDAlembertFlow_self {n l : ℕ} (T : ℝ)
    (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
    (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x : PhaseSpace n × ConfigSpace l) :
    paramLagrangeDAlembertFlow T H f t₀ t₀ x = x.1 :=
  odeTimeFlow_self _ _ ht₀ x.1

/-- For each fixed parameter `μ ∈ I`, `IsRegularParamForcedHamiltonianSystem` yields
`IsRegularGlobalOde` in `(z, t)`. -/
theorem IsRegularParamForcedHamiltonianSystem.isRegularGlobalOde_at {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f) {μ : ConfigSpace l} (hμ : μ ∈ I) :
    IsRegularGlobalOde r T
      (fun y : PhaseSpace n × ℝ ↦ paramForcedHamiltonianVecField H f y.1 y.2 μ) := by
  have hjoint := contDiffOn_paramForcedHamiltonianVecField
    hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1
  have hinj : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun y : PhaseSpace n × ℝ ↦ (y.1, y.2, μ)) := by fun_prop
  refine ⟨hsys.1, hjoint.comp hinj.contDiffOn fun y hy ↦ ⟨trivial, hy.2, hμ⟩,
    fun z₀ t₀ ht₀ ↦ hsys.2.2.2.2.2 z₀ μ hμ t₀ ht₀⟩

/-- Along `[0, T]`, `τ ↦ paramLagrangeDAlembertFlow T H f τ t₀ x` solves the parametric forced
Hamiltonian ODE for any `x.2 ∈ I`. -/
theorem hasDerivWithinAt_paramLagrangeDAlembertFlow {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {x : PhaseSpace n × ConfigSpace l} (hx : x.2 ∈ I)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ paramLagrangeDAlembertFlow T H f τ t₀ x)
      (paramForcedHamiltonianVecField H f (paramLagrangeDAlembertFlow T H f t t₀ x) t x.2)
      (Set.Icc 0 T) t :=
  hasDerivWithinAt_odeTimeFlow (hsys.isRegularGlobalOde_at hx) ht₀ x.1 ht

/-- Trajectory uniqueness for `paramLagrangeDAlembertFlow` at a fixed parameter `x.2 ∈ I`. -/
theorem paramLagrangeDAlembertFlow_eq_of_traj {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {x : PhaseSpace n × ConfigSpace l} (hx : x.2 ∈ I)
    {γ : ℝ → PhaseSpace n} (hγ_cont : ContinuousOn γ (Set.Icc 0 T)) (hγ_init : γ t₀ = x.1)
    (hγ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt γ (paramForcedHamiltonianVecField H f (γ t) t x.2) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, paramLagrangeDAlembertFlow T H f t t₀ x = γ t :=
  odeTimeFlow_eq_of_traj (hsys.isRegularGlobalOde_at hx) ht₀ hγ_cont hγ_init hγ_deriv

/-- Groupoid composition identity for `paramLagrangeDAlembertFlow` at `x.2 ∈ I`. -/
theorem paramLagrangeDAlembertFlow_comp {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    {x : PhaseSpace n × ConfigSpace l} (hx : x.2 ∈ I) :
    paramLagrangeDAlembertFlow T H f t₂ t₁ (paramLagrangeDAlembertFlow T H f t₁ t₀ x, x.2) =
      paramLagrangeDAlembertFlow T H f t₂ t₀ x :=
  odeTimeFlow_comp (hsys.isRegularGlobalOde_at hx) ht₀ ht₁ ht₂ x.1

/-- Inverse flow identity for `paramLagrangeDAlembertFlow` at `x.2 ∈ I`. -/
theorem paramLagrangeDAlembertFlow_inv {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T)
    {x : PhaseSpace n × ConfigSpace l} (hx : x.2 ∈ I) :
    paramLagrangeDAlembertFlow T H f t₀ t (paramLagrangeDAlembertFlow T H f t t₀ x, x.2) = x.1 :=
  odeTimeFlow_inv (hsys.isRegularGlobalOde_at hx) ht₀ ht x.1

private lemma exists_bumped_param_flow_on_compact {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    ∃ (W : Set (PhaseSpace n × ConfigSpace l))
      (F_bump : ℝ → PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l)
      (K_lip : ℝ) (M_der : ℕ → ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Set.univ ×ˢ I ∧
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_bump τ)) ∧
      (∀ j ≤ r + 1, ContinuousOn (fun p : ℝ × PhaseSpace n × ConfigSpace l ↦
        iteratedFDeriv ℝ j (F_bump p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ)) ∧
      0 ≤ K_lip ∧ (∀ τ ∈ Set.Icc 0 T, ∀ y z, ‖F_bump τ y - F_bump τ z‖ ≤ K_lip * ‖y - z‖) ∧
      (∀ j ≤ r + 1, 0 ≤ M_der j ∧ ∀ τ ∈ Set.Icc 0 T, ∀ y,
        ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ M_der j) ∧
      (∀ x ∈ W, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        ODE.nonautFlow F_bump 0 T t₀ x t = (paramLagrangeDAlembertFlow T H f t t₀ x, x.2)) := by
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  let g_aug : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ (paramForcedHamiltonianVecField H f p.1.1 p.2 p.1.2, 0)
  have hg_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g_aug (Ω ×ˢ Set.Icc 0 T) :=
    ((contDiffOn_paramForcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1).comp
      ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn
          (s := Ω ×ˢ Set.Icc 0 T))
      fun p hp ↦ ⟨trivial, hp.2, hp.1.2⟩).prodMk contDiffOn_const
  obtain ⟨W, F_bump, K_lip, M_der, hW, hKW, hWΩ, h1, h2, h3, h4, h5, h6, _, h7⟩ :=
    exists_bumped_flow_on_open hsys.1 (isOpen_univ.prod hsys.2.1) hg_aug
      (fun t s x ↦ (paramLagrangeDAlembertFlow T H f t s x, x.2))
      (fun x hx _ hs ↦ (continuousOn_odeTimeFlow (hsys.isRegularGlobalOde_at hx.2) hs x.1).prodMk
        continuousOn_const)
      (fun x _ _ hs ↦ Prod.ext (paramLagrangeDAlembertFlow_self T H f hs x) rfl)
      (fun _ hx _ _ _ _ ↦ ⟨trivial, hx.2⟩)
      (fun x hx _ hs τ hτ ↦ (hasDerivWithinAt_paramLagrangeDAlembertFlow hsys hs hx.2 hτ).prodMk
        (hasDerivWithinAt_const τ _ x.2))
      (fun y hy s hs γ hc hi _ hd t ht ↦ by
        have hsnd : ∀ τ ∈ Set.Icc 0 T, (γ τ).2 = y.2 := fun τ hτ ↦
          eqOn_Icc_of_hasDerivWithinAt_ode (r := 0) (g := fun _ : ConfigSpace l × ℝ ↦ 0)
            ⟨hsys.1, contDiffOn_const, fun w₀ _ _ ↦ ⟨fun _ ↦ w₀, continuousOn_const, rfl,
              fun _ _ ↦ hasDerivWithinAt_const _ _ w₀⟩⟩
            hs hc.snd continuousOn_const (fun u hu ↦ (hd u hu).snd)
            (fun _ _ ↦ hasDerivWithinAt_const _ _ y.2) (congrArg Prod.snd hi) hτ
        exact Prod.ext (paramLagrangeDAlembertFlow_eq_of_traj hsys hs hy.2 hc.fst
          (congrArg Prod.fst hi) (fun u hu ↦ by
            have hdf := (hd u hu).fst; dsimp only [g_aug] at hdf; rwa [hsnd u hu] at hdf) t ht)
          (hsnd t ht).symm)
      hK hKI
  exact ⟨W, F_bump, K_lip, M_der, hW, hKW, hWΩ, h1, h2, h3, h4, h5, h6,
    fun x hx t₀ ht₀ t ht ↦ (h7 x hx t₀ ht₀ t ht).symm⟩

/-- Joint $C^{r+1}$ smoothness of `(z, μ) ↦ paramLagrangeDAlembertFlow T H f t t₀ (z, μ)`
on `PhaseSpace n × I`. -/
theorem contDiffOn_paramLagrangeDAlembertFlow {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (paramLagrangeDAlembertFlow T H f t t₀) (Set.univ ×ˢ I) := by
  intro x hx
  obtain ⟨W, F_bump, _, _, hW, hxW, _, _, hF_slice, hF_iter, _, hLip, _, hagree⟩ :=
    exists_bumped_param_flow_on_compact hsys isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  have hflow_cont : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun y : PhaseSpace n × ConfigSpace l ↦ (ODE.nonautFlow F_bump 0 T t₀ y t).1) :=
    contDiff_fst.comp (ODE.contDiff_nonautFlow (n := (r : ℕ∞)) ht₀ ht
      (by exact_mod_cast hF_slice) (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip)
  refine (hflow_cont.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_
    (congrArg Prod.fst (hagree x (hxW rfl) t₀ ht₀ t ht)).symm).mono (Set.subset_univ _)
  filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds (hxW rfl))] with y hy
  exact (congrArg Prod.fst (hagree y hy t₀ ht₀ t ht)).symm

/-- Uniform $C^{r+1}(K)$ bound on `paramLagrangeDAlembertFlow T H f t t₀` over any compact set
`K ⊆ PhaseSpace n × I` and `t₀, t ∈ [0, T]`. -/
theorem exists_crNormOn_paramLagrangeDAlembertFlow_le {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    ∃ B : ℝ, 0 < B ∧ ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      crNormOn (r + 1) K (paramLagrangeDAlembertFlow T H f t t₀) ≤ B := by
  obtain ⟨W, F_bump, K_lip, M_der, hW, hKW, hWI, hF_univ, hF_slice, hF_iter,
      hK_nn, hLip, hM, hagree⟩ := exists_bumped_param_flow_on_compact hsys hK hKI
  obtain ⟨B, hB, hBder⟩ := exists_nonautFlow_deriv_bounds_on_compact hsys.1 hK_nn hF_univ hF_slice
    hF_iter hLip (hM 0 (Nat.zero_le _)).1 (fun τ hτ y ↦ by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)
        (E := PhaseSpace n × ConfigSpace l) (F := PhaseSpace n × ConfigSpace l)]
      exact (hM 0 (Nat.zero_le _)).2 τ hτ y) hK
  let π₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hπ₁ : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  refine ⟨B, hB, fun t₀ ht₀ t ht ↦ ?_⟩
  rw [crNormOn_le_iff hK (fun m hm ↦ contOn_norm_iteratedFDeriv_open hW hKW
    ((contDiffOn_paramLagrangeDAlembertFlow hsys ht₀ ht).mono hWI) hm) hB.le]
  intro m hm x hx
  have hev : paramLagrangeDAlembertFlow T H f t t₀ =ᶠ[𝓝 x]
      ⇑π₁ ∘ (fun y ↦ ODE.nonautFlow F_bump 0 T t₀ y t) := by
    filter_upwards [hW.mem_nhds (hKW hx)] with y hy
    exact (congrArg Prod.fst (hagree y hy t₀ ht₀ t ht)).symm
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m, π₁.iteratedFDeriv_comp_left
    (ODE.contDiff_nonautFlow (n := (r : ℕ∞)) ht₀ ht (by exact_mod_cast hF_slice)
      (fun j hj ↦ hF_iter j (by exact_mod_cast hj)) hLip).contDiffAt (by exact_mod_cast hm)]
  exact (π₁.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul hπ₁ (hBder m hm t₀ ht₀ t ht x hx) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul B))

/-- Class $LdA^{r+1}(T^*Q, I)$ of $C^{r+1}$ parametric Lagrange-d'Alembert maps on
`PhaseSpace n × I`. -/
def ParamLagrangeDAlembertMapSet (n l r : ℕ) (I : Set (ConfigSpace l)) :
    Set (PhaseSpace n × ConfigSpace l → PhaseSpace n) :=
  { φ | ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) φ (Set.univ ×ˢ I) ∧
    ∃ (T : ℝ) (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
      (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n),
      IsRegularParamForcedHamiltonianSystem r T I H f ∧
      Set.EqOn φ (paramLagrangeDAlembertFlow T H f T 0) (Set.univ ×ˢ I) }

@[simp, grind =] theorem mem_paramLagrangeDAlembertMapSet {n l r : ℕ}
    {I : Set (ConfigSpace l)} {φ : PhaseSpace n × ConfigSpace l → PhaseSpace n} :
    φ ∈ ParamLagrangeDAlembertMapSet n l r I ↔
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) φ (Set.univ ×ˢ I) ∧
        ∃ (T : ℝ) (H : PhaseSpace n × ℝ × ConfigSpace l → ℝ)
          (f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n),
          IsRegularParamForcedHamiltonianSystem r T I H f ∧
          Set.EqOn φ (paramLagrangeDAlembertFlow T H f T 0) (Set.univ ×ˢ I) :=
  Iff.rfl

/-- Every time-`T` parametric flow `paramLagrangeDAlembertFlow T H f T 0` of a regular parametric
forced Hamiltonian system belongs to `ParamLagrangeDAlembertMapSet n l r I`. -/
theorem paramLagrangeDAlembertFlow_mem_mapSet {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f) :
    paramLagrangeDAlembertFlow T H f T 0 ∈ ParamLagrangeDAlembertMapSet n l r I :=
  ⟨contDiffOn_paramLagrangeDAlembertFlow hsys (Set.left_mem_Icc.mpr hsys.1.le)
    (Set.right_mem_Icc.mpr hsys.1.le), T, H, f, hsys, Set.eqOn_refl _ _⟩

end LagrangeDAlembertFlows

end Papers.arxiv_2608_19688
end
end
