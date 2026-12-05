module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. de Castro, "From gauge-covariant
   Noether invariants to electromagnetic velocity-dependent mechanics", arXiv:2610.38128 (v1),
   https://arxiv.org/abs/2610.38128. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38128.DarwinLagrangian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Darwin Many-Particle Reduction Hierarchy (Section 4, Eqs. (39)–(40))

Formalization of the second half of the Darwin reduction hierarchy in Section 4 of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*,
verifying all results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Conserved Darwin invariants `darwinMomentum`, `darwinAngularMomentum`, `darwinEnergy`, exact
  Legendre transform, strict translation/rotation/time-translation invariance (`b = b_J = B_t = 0`),
  Euler–Lagrange conservation on collision-free trajectories, and bridges to
  `linearMomentumNBH`, `angularMomentumNBH`, `energyNBH`, and `TauCeti.energy_eq_of_eulerLagrange`
  (Eqs. (39)–(40)).
* Low-velocity `c → ∞` reduction to electrostatic `N`-particle mechanics and explicit nontrivial
  two-particle witnesses separating Darwin `O(c⁻²)` invariants from `O(1)` electrostatic charges.
-/

public section

noncomputable section

open Filter Function Set TauCeti
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_38128

/-! ### Private Calculus and Filter Helpers -/

private lemma const_on_of_hasDerivAt_zeroD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (hd : ∀ t ∈ J, HasDerivAt f 0 t) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    f t₀ = f t₁ :=
  hJ.is_const_of_deriv_eq_zero hJc
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) h₀ h₁

private lemma deriv_differentiableAt_of_contDiffAt_twoD {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ 2 r t) :
    DifferentiableAt ℝ (deriv r) t :=
  ((hr.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (1 : ℝ))

private lemma hasDerivAt_prodMk' {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F} {g : ℝ → G} {f' : F} {g' : G} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ (f τ, g τ)) (f', g') t :=
  (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt.congr_deriv (by simp)

private lemma hasDerivAt_pi' {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] {f : ℝ → ∀ i, F i}
    {f' : ∀ i, F i} {t : ℝ} (h : ∀ i, HasDerivAt (fun τ ↦ f τ i) (f' i) t) :
    HasDerivAt f f' t := by
  have := Fintype.ofFinite ι
  exact (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt.congr_deriv (by ext i; simp)

private lemma tendsto_finset_sum' {α ι F : Type*} [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] {l : Filter α} (s : Finset ι) {f : ι → α → F}
    {a : ι → F} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### 1. Darwin Invariants `P_D`, `J_D`, `E_D`, Symmetries, and Conservation (Eqs. (39)–(40)) -/

/-- Total Darwin linear momentum `P_D = ∑ Π_i^D`. -/
def darwinMomentum {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) : Vec3 :=
  ∑ i : Fin N, darwinCanonicalMomentum m q c eps0 r v i

theorem darwinMomentum_def {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) :
    darwinMomentum m q c eps0 r v = ∑ i : Fin N, darwinCanonicalMomentum m q c eps0 r v i := by
  rfl

@[simp, grind =]
theorem darwinMomentum_apply {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) (k : Fin 3) :
    darwinMomentum m q c eps0 r v k =
      ∑ i : Fin N, darwinCanonicalMomentum m q c eps0 r v i k := by
  rw [darwinMomentum_def, WithLp.ofLp_sum, Finset.sum_apply]

/-- Total Darwin angular momentum `J_D = ∑ r_i × Π_i^D`. -/
def darwinAngularMomentum {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) : Vec3 :=
  ∑ i : Fin N, cross3 (r i) (darwinCanonicalMomentum m q c eps0 r v i)

theorem darwinAngularMomentum_def {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) :
    darwinAngularMomentum m q c eps0 r v =
      ∑ i : Fin N, cross3 (r i) (darwinCanonicalMomentum m q c eps0 r v i) := by rfl

@[simp, grind =]
theorem darwinAngularMomentum_apply {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N)
    (k : Fin 3) :
    darwinAngularMomentum m q c eps0 r v k =
      ∑ i : Fin N, cross3 (r i) (darwinCanonicalMomentum m q c eps0 r v i) k := by
  rw [darwinAngularMomentum_def, WithLp.ofLp_sum, Finset.sum_apply]

/-- Total Darwin conserved energy `E_D`. -/
def darwinEnergy {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) : ℝ :=
  (∑ i : Fin N, ((1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 + (3 * m i * ‖v i‖ ^ 4) / (8 * c ^ 2))) +
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      darwinPairTerm q c eps0 r v p.1 p.2

theorem darwinEnergy_def {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) :
    darwinEnergy m q c eps0 r v =
      (∑ i : Fin N, ((1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 + (3 * m i * ‖v i‖ ^ 4) / (8 * c ^ 2))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          darwinPairTerm q c eps0 r v p.1 p.2 := by rfl

@[simp, grind =]
theorem darwinEnergy_apply {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ) (r v : Config N) :
    darwinEnergy m q c eps0 r v =
      (∑ i : Fin N, (2⁻¹ * m i * ‖v i‖ ^ 2 + (3 * m i * ‖v i‖ ^ 4) / (8 * c ^ 2))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          q p.1 * q p.2 / (4 * Real.pi * eps0 * ‖r p.1 - r p.2‖)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          darwinPairTerm q c eps0 r v p.1 p.2 := by
  simp [darwinEnergy_def]

/-- Exact Legendre transform identity `∑ ⟪v_i, ∂L_D/∂v_i⟫ - L_D = E_D`. -/
theorem inner_gradAt_sub_darwinLagrangian {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) :
    (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ darwinLagrangian m q c eps0 t r w) v⟫_ℝ) -
        darwinLagrangian m q c eps0 t r v =
      darwinEnergy m q c eps0 r v := by
  have hgrad : (∑ i : Fin N, ⟪v i, gradAt i (fun w ↦ darwinLagrangian m q c eps0 t r w) v⟫_ℝ) =
      (∑ i : Fin N, (m i * ‖v i‖ ^ 2 + m i * ‖v i‖ ^ 4 / (2 * c ^ 2))) +
        2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          darwinPairTerm q c eps0 r v p.1 p.2 := by
    have hterm (i : Fin N) :
        ⟪v i, gradAt i (fun w ↦ darwinLagrangian m q c eps0 t r w) v⟫_ℝ =
          (m i * ‖v i‖ ^ 2 + m i * ‖v i‖ ^ 4 / (2 * c ^ 2)) +
            ∑ j ∈ Finset.univ.erase i, darwinPairTerm q c eps0 r v i j := by
      rw [gradAt_darwinLagrangian, darwinCanonicalMomentum_def, darwinVectorPotential_def,
        inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, inner_smul_right, inner_sum]
      congr 1
      · ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [darwinPairTerm_eq_inner_darwinPairPotential]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [darwinPairSum_eq_half_sum_erase]; ring
  rw [hgrad, darwinLagrangian_def, darwinEnergy_def]
  have hkin : (∑ i : Fin N, (m i * ‖v i‖ ^ 2 + m i * ‖v i‖ ^ 4 / (2 * c ^ 2))) -
      (∑ i : Fin N, ((1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 + m i * ‖v i‖ ^ 4 / (8 * c ^ 2))) =
      ∑ i : Fin N, ((1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 + (3 * m i * ‖v i‖ ^ 4) / (8 * c ^ 2)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Homogeneous Euler bridge `E_D = strictEnergy(m, U_D) + 3 T_rel^(4)`. -/
theorem darwinEnergy_eq_strictEnergy_add_corr {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) :
    darwinEnergy m q c eps0 r v =
      strictEnergy m (darwinPotentialU q c eps0) t r v + 3 * darwinRelKineticCorr m c v := by
  rw [strictEnergy_darwinPotentialU_eq, nrKinetic_def, darwinRelKineticCorr_def,
    darwinPotentialU0_def, darwinPotentialU2_def, darwinEnergy_def, Finset.mul_sum]
  have hkin : (∑ i : Fin N, (1 / 2 : ℝ) * m i * ‖v i‖ ^ 2) +
      (∑ i : Fin N, 3 * (m i * ‖v i‖ ^ 4 / (8 * c ^ 2))) =
      ∑ i : Fin N, ((1 / 2 : ℝ) * m i * ‖v i‖ ^ 2 + (3 * m i * ‖v i‖ ^ 4) / (8 * c ^ 2)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- `linearMomentumNBH` with `b = 0` specializes to `darwinMomentum`. -/
theorem linearMomentumNBH_darwinLagrangian_zero {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) :
    linearMomentumNBH (darwinLagrangian m q c eps0) 0 t r v =
      darwinMomentum m q c eps0 r v := by
  rw [linearMomentumNBH_def, darwinMomentum_def]; simp only [Pi.zero_apply, sub_zero]
  exact Finset.sum_congr rfl fun i _ ↦ gradAt_darwinLagrangian m q c eps0 t r v i

/-- `angularMomentumNBH` with `b_J = 0` specializes to `darwinAngularMomentum`. -/
theorem angularMomentumNBH_darwinLagrangian_zero {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) :
    angularMomentumNBH (darwinLagrangian m q c eps0) 0 t r v =
      darwinAngularMomentum m q c eps0 r v := by
  rw [angularMomentumNBH_def, darwinAngularMomentum_def]; simp only [Pi.zero_apply, sub_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [gradAt_darwinLagrangian]

/-- `energyNBH` with `B_t = 0` specializes to `darwinEnergy`. -/
theorem energyNBH_darwinLagrangian_zero {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) :
    energyNBH (darwinLagrangian m q c eps0) 0 t r v = darwinEnergy m q c eps0 r v := by
  rw [energyNBH_def]; simp only [Pi.zero_apply, add_zero]
  exact inner_gradAt_sub_darwinLagrangian m q c eps0 t r v

/-- Strict spatial translation invariance of `darwinLagrangian`. -/
theorem darwinLagrangian_translation {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) (a : Vec3) :
    darwinLagrangian m q c eps0 t (fun i ↦ r i + a) v = darwinLagrangian m q c eps0 t r v := by
  have hdiff (i j : Fin N) : (r i + a) - (r j + a) = r i - r j := by abel
  simp only [darwinLagrangian_def, darwinPairTerm_def, hdiff]

/-- Strict rotation invariance of `darwinLagrangian` under any `R : Vec3 ≃ₗᵢ[ℝ] Vec3`. -/
theorem darwinLagrangian_rotation {N : ℕ} (m q : Fin N → ℝ) (c eps0 t : ℝ)
    (r v : Config N) (R : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    darwinLagrangian m q c eps0 t (fun i ↦ R (r i)) (fun i ↦ R (v i)) =
      darwinLagrangian m q c eps0 t r v := by
  simp only [darwinLagrangian_def, darwinPairTerm_def, ← map_sub, R.norm_map,
    rUnit_linearIsometryEquiv, R.inner_map_map]

/-- Strict time-translation invariance of `darwinLagrangian`. -/
theorem darwinLagrangian_time_indep {N : ℕ} (m q : Fin N → ℝ) (c eps0 t t' : ℝ)
    (r v : Config N) :
    darwinLagrangian m q c eps0 t' r v = darwinLagrangian m q c eps0 t r v := by
  rw [darwinLagrangian_def, darwinLagrangian_def]

private lemma fderiv_const_along_curve_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {γ : ℝ → E} {x v : E} (hγ0 : γ 0 = x) (hd : HasDerivAt γ v 0)
    (hconst : ∀ τ : ℝ, f (γ τ) = f x) :
    fderiv ℝ f x v = 0 := by
  by_cases hf : DifferentiableAt ℝ f x
  · have hcomp : HasDerivAt (fun τ ↦ f (γ τ)) (fderiv ℝ f x v) 0 :=
      hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hγ0.symm
    have hzero : HasDerivAt (fun τ ↦ f (γ τ)) 0 0 :=
      (hasDerivAt_const 0 (f x)).congr_of_eventuallyEq (Filter.Eventually.of_forall hconst)
    exact hcomp.unique hzero
  · rw [fderiv_zero_of_not_differentiableAt hf]; rfl

/-- Joint `(t, r, v)` differentiability of `darwinLagrangian` at any collision-free
configuration. -/
theorem differentiableAt_darwinLagrangian {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ)
    {t : ℝ} {r v : Config N} (hr : IsCollisionFree r) :
    DifferentiableAt ℝ
      (fun p : ℝ × Config N × Config N ↦ darwinLagrangian m q c eps0 p.1 p.2.1 p.2.2)
      (t, r, v) := by
  have heq : (fun p : ℝ × Config N × Config N ↦ darwinLagrangian m q c eps0 p.1 p.2.1 p.2.2) =
      fun p ↦ (nrKinetic m p.2.2 + darwinRelKineticCorr m c p.2.2) -
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin N × Fin N ↦ idx.1 < idx.2),
          q idx.1 * q idx.2 / (4 * Real.pi * eps0) * ‖p.2.1 idx.1 - p.2.1 idx.2‖⁻¹) +
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin N × Fin N ↦ idx.1 < idx.2),
          (q idx.1 * q idx.2 / (8 * Real.pi * eps0 * c ^ 2)) *
            (⟪p.2.2 idx.1, p.2.2 idx.2⟫_ℝ * ‖p.2.1 idx.1 - p.2.1 idx.2‖⁻¹ +
              ⟪p.2.2 idx.1, p.2.1 idx.1 - p.2.1 idx.2⟫_ℝ *
                ⟪p.2.2 idx.2, p.2.1 idx.1 - p.2.1 idx.2⟫_ℝ *
                (‖p.2.1 idx.1 - p.2.1 idx.2‖⁻¹) ^ 3) := by
    funext p
    rw [darwinLagrangian_def, nrKinetic_def, darwinRelKineticCorr_def, ← Finset.sum_add_distrib]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [div_eq_mul_inv, mul_inv]; ring
    · refine Finset.sum_congr rfl fun idx _ ↦
        darwinPairTerm_eq_alg q c eps0 p.2.1 p.2.2 idx.1 idx.2
  rw [heq]
  have hpV : DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ p.2.2) (t, r, v) :=
    differentiableAt_snd.comp _ differentiableAt_snd
  have hpR : DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ p.2.1) (t, r, v) :=
    differentiableAt_fst.comp _ differentiableAt_snd
  have hkin : DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦
      nrKinetic m p.2.2 + darwinRelKineticCorr m c p.2.2) (t, r, v) := by
    have hnr : DifferentiableAt ℝ (nrKinetic m) v := by
      have h' : nrKinetic m = fun w ↦ ∑ i : Fin N, (1 / 2 : ℝ) * m i * ⟪w i, w i⟫_ℝ := by
        funext w; rw [nrKinetic_def]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_self_eq_norm_sq]
      rw [h']
      have hid : DifferentiableAt ℝ (id : Config N → Config N) v := differentiableAt_id
      exact DifferentiableAt.fun_sum fun i _ ↦
        (((differentiableAt_pi.mp hid) i).inner ℝ ((differentiableAt_pi.mp hid) i)).const_mul _
    exact (hnr.add (differentiableAt_darwinRelKineticCorr m c v)).comp (t, r, v) hpV
  have hdiff_norm (idx : Fin N × Fin N) (hidx : idx ∈ Finset.univ.filter
      (fun idx : Fin N × Fin N ↦ idx.1 < idx.2)) :
      DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦
        ‖p.2.1 idx.1 - p.2.1 idx.2‖⁻¹) (t, r, v) := by
    have hne : r idx.1 - r idx.2 ≠ 0 :=
      sub_ne_zero.mpr ((isCollisionFree_iff r).mp hr idx.1 idx.2 (Finset.mem_filter.mp hidx).2.ne)
    have hdiff_map := ((differentiableAt_pi.mp hpR) idx.1).sub ((differentiableAt_pi.mp hpR) idx.2)
    exact (hdiff_map.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)
  have hcoul : DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin N × Fin N ↦ idx.1 < idx.2),
        q idx.1 * q idx.2 / (4 * Real.pi * eps0) * ‖p.2.1 idx.1 - p.2.1 idx.2‖⁻¹) (t, r, v) :=
    DifferentiableAt.fun_sum fun idx hidx ↦ (hdiff_norm idx hidx).const_mul _
  have hmag : DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin N × Fin N ↦ idx.1 < idx.2),
        (q idx.1 * q idx.2 / (8 * Real.pi * eps0 * c ^ 2)) *
          (⟪p.2.2 idx.1, p.2.2 idx.2⟫_ℝ * ‖p.2.1 idx.1 - p.2.1 idx.2‖⁻¹ +
            ⟪p.2.2 idx.1, p.2.1 idx.1 - p.2.1 idx.2⟫_ℝ *
              ⟪p.2.2 idx.2, p.2.1 idx.1 - p.2.1 idx.2⟫_ℝ *
              (‖p.2.1 idx.1 - p.2.1 idx.2‖⁻¹) ^ 3)) (t, r, v) := by
    refine DifferentiableAt.fun_sum fun idx hidx ↦ ?_
    have hv1 := (differentiableAt_pi.mp hpV) idx.1
    have hv2 := (differentiableAt_pi.mp hpV) idx.2
    have hd := ((differentiableAt_pi.mp hpR) idx.1).sub ((differentiableAt_pi.mp hpR) idx.2)
    have hn := hdiff_norm idx hidx
    exact (((hv1.inner ℝ hv2).mul hn).add (((hv1.inner ℝ hd).mul (hv2.inner ℝ hd)).mul
      (hn.pow 3))).const_mul _
  exact (hkin.sub hcoul).add hmag

private lemma isOpen_collisionFreeDomain (N : ℕ) :
    IsOpen { p : ℝ × Config N × Config N | IsCollisionFree p.2.1 } := by
  have heq : { p : ℝ × Config N × Config N | IsCollisionFree p.2.1 } =
      ⋂ (i : Fin N) (j : Fin N) (_ : i ≠ j),
        (fun p : ℝ × Config N × Config N ↦ p.2.1 i - p.2.1 j) ⁻¹' { x : Vec3 | x ≠ 0 } := by
    ext p
    simp only [mem_ofPred_eq, isCollisionFree_iff, mem_iInter, mem_preimage, sub_ne_zero]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦
      isOpen_ne.preimage (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).sub
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))

private lemma nonempty_collisionFreeDomain (N : ℕ) :
    { p : ℝ × Config N × Config N | IsCollisionFree p.2.1 }.Nonempty := by
  refine ⟨(0, (fun i : Fin N ↦ (i : ℝ) • vec3Basis 0), 0), ?_⟩
  rw [mem_ofPred_eq, isCollisionFree_iff]
  intro i j hij heq
  have h0 := congrArg (fun x : Vec3 ↦ x 0) heq
  simp only [PiLp.smul_apply, smul_eq_mul, vec3Basis_apply, ↓reduceIte, mul_one] at h0
  exact hij (Fin.ext (Nat.cast_injective h0))

/-- Strict translation quasi-invariance (`b = 0`) of `darwinLagrangian`. -/
theorem isQuasiInvariantCoord_darwinLagrangian_translation {N : ℕ} (m q : Fin N → ℝ)
    (c eps0 : ℝ) (a : Vec3) :
    IsQuasiInvariantCoord (darwinLagrangian m q c eps0) (fun _ _ ↦ 0) (fun _ _ _ ↦ a) 0
      { p : ℝ × Config N × Config N | IsCollisionFree p.2.1 } := by
  rw [isQuasiInvariantCoord_iff]
  refine ⟨isOpen_collisionFreeDomain N, nonempty_collisionFreeDomain N, fun t r v hp ↦ ?_⟩
  refine ⟨differentiableAt_darwinLagrangian m q c eps0 hp, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, ?_⟩
  have h0 : fderiv ℝ (fun _ : ℝ × Config N ↦ (0 : ℝ)) (t, r) = 0 := (hasFDerivAt_const _ _).fderiv
  have ha : fderiv ℝ (fun _ : ℝ × Config N ↦ fun _ : Fin N ↦ a) (t, r) = 0 :=
    (hasFDerivAt_const _ _).fderiv
  have hfz : fderiv ℝ (fun p : ℝ × Config N ↦ (0 : ℝ → Config N → ℝ) p.1 p.2) (t, r) = 0 :=
    (hasFDerivAt_const _ _).fderiv
  rw [h0, ha, hfz]; simp only [zero_apply, zero_smul, sub_zero, zero_mul, add_zero]
  have hγ : HasDerivAt (fun τ : ℝ ↦ (t, fun i ↦ r i + τ • a, v)) (0, fun _ ↦ a, 0) 0 := by
    refine hasDerivAt_prodMk' (hasDerivAt_const 0 t)
      (hasDerivAt_prodMk' (hasDerivAt_pi' fun i ↦ ?_) (hasDerivAt_const 0 v))
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (r i)
  exact fderiv_const_along_curve_eq_zero (by simp) hγ fun τ ↦
    darwinLagrangian_translation m q c eps0 t r v (τ • a)

/-- Strict time-translation quasi-invariance (`B_t = 0`) of `darwinLagrangian`. -/
theorem isQuasiInvariantCoord_darwinLagrangian_timeTrans {N : ℕ} (m q : Fin N → ℝ)
    (c eps0 : ℝ) :
    IsQuasiInvariantCoord (darwinLagrangian m q c eps0) (fun _ _ ↦ 1) (fun _ _ _ ↦ 0) 0
      { p : ℝ × Config N × Config N | IsCollisionFree p.2.1 } := by
  rw [isQuasiInvariantCoord_timeTrans_iff]
  refine ⟨isOpen_collisionFreeDomain N, nonempty_collisionFreeDomain N, fun t r v hp ↦ ?_⟩
  refine ⟨differentiableAt_darwinLagrangian m q c eps0 hp, differentiableAt_const _, ?_⟩
  have h0 : fderiv ℝ (fun p : ℝ × Config N ↦ (0 : ℝ → Config N → ℝ) p.1 p.2) (t, r) = 0 :=
    (hasFDerivAt_const _ _).fderiv
  rw [h0, zero_apply]
  have hγ : HasDerivAt (fun τ : ℝ ↦ (t + τ, r, v)) (1, 0, 0) 0 :=
    hasDerivAt_prodMk' ((hasDerivAt_id (0 : ℝ)).const_add t)
      (hasDerivAt_prodMk' (hasDerivAt_const 0 r) (hasDerivAt_const 0 v))
  exact fderiv_const_along_curve_eq_zero (by simp) hγ fun τ ↦
    darwinLagrangian_time_indep m q c eps0 t (t + τ) r v

private def rotExp (ω : Vec3) (τ : ℝ) : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
  let A : Vec3 →L[ℝ] Vec3 := (cross3 ω).toContinuousLinearMap
  let E : ℝ → Vec3 →L[ℝ] Vec3 := fun u ↦ NormedSpace.exp (u • A)
  have hderiv : ∀ (u : ℝ) (x : Vec3), HasDerivAt (fun s ↦ E s x) (A (E u x)) u := fun u x ↦ by
    have he := (hasDerivAt_exp_smul_const' A u).clm_apply (hasDerivAt_const u x)
    simpa [E, ContinuousLinearMap.mul_def] using he
  have hnorm : ∀ (u : ℝ) (x : Vec3), ‖E u x‖ = ‖x‖ := fun u x ↦ by
    have hsq : ∀ s : ℝ, HasDerivAt (fun s' ↦ ‖E s' x‖ ^ 2) 0 s := fun s ↦ by
      have hd := (hderiv s x).inner ℝ (hderiv s x)
      have h0 : ⟪E s x, A (E s x)⟫_ℝ = 0 := inner_cross3_right ω (E s x)
      have hid : ⟪E s x, A (E s x)⟫_ℝ + ⟪A (E s x), E s x⟫_ℝ = 0 := by
        rw [h0, zero_add, real_inner_comm, h0]
      rw [hid] at hd
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s' ↦ (real_inner_self_eq_norm_sq _).symm)
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hsq s).differentiableAt) (fun s ↦ (hsq s).deriv) u 0
    have h0 : E 0 x = x := by
      simp [E, zero_smul ℝ A, NormedSpace.exp_zero]
    rw [h0] at hconst
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst
  have hinj : Function.Injective (E τ : Vec3 →ₗ[ℝ] Vec3) := fun x y hxy ↦ by
    have hsub : ‖x - y‖ = 0 := by
      have hxy' : E τ x = E τ y := hxy
      rw [← hnorm τ (x - y), map_sub, hxy', sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hsub)
  { toLinearEquiv := LinearEquiv.ofBijective (E τ : Vec3 →ₗ[ℝ] Vec3)
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    norm_map' := hnorm τ }

/-- Strict rotation quasi-invariance (`b_J = 0`) of `darwinLagrangian`. -/
theorem isQuasiInvariantCoord_darwinLagrangian_rotation {N : ℕ} (m q : Fin N → ℝ)
    (c eps0 : ℝ) (ω : Vec3) :
    IsQuasiInvariantCoord (darwinLagrangian m q c eps0) (fun _ _ ↦ 0)
      (fun _ r' i ↦ cross3 ω (r' i)) 0
      { p : ℝ × Config N × Config N | IsCollisionFree p.2.1 } := by
  rw [isQuasiInvariantCoord_iff]
  refine ⟨isOpen_collisionFreeDomain N, nonempty_collisionFreeDomain N, fun t r v hp ↦ ?_⟩
  let L : (ℝ × Config N) →L[ℝ] Config N :=
    ContinuousLinearMap.pi fun i ↦ (cross3 ω).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Vec3) i).comp
        (ContinuousLinearMap.snd ℝ ℝ (Config N)))
  have hL : (fun p : ℝ × Config N ↦ fun i : Fin N ↦ cross3 ω (p.2 i)) = L := funext fun p ↦ rfl
  refine ⟨differentiableAt_darwinLagrangian m q c eps0 hp, differentiableAt_const _,
    by rw [hL]; exact L.differentiableAt, differentiableAt_const _, ?_⟩
  have h0 : fderiv ℝ (fun _ : ℝ × Config N ↦ (0 : ℝ)) (t, r) = 0 := (hasFDerivAt_const _ _).fderiv
  have hfz : fderiv ℝ (fun p : ℝ × Config N ↦ (0 : ℝ → Config N → ℝ) p.1 p.2) (t, r) = 0 :=
    (hasFDerivAt_const _ _).fderiv
  have hf_eta : fderiv ℝ (fun p : ℝ × Config N ↦ fun i : Fin N ↦ cross3 ω (p.2 i)) (t, r) (1, v) =
      fun i : Fin N ↦ cross3 ω (v i) := by
    rw [hL, L.fderiv]; rfl
  rw [h0, hfz, hf_eta]; simp only [zero_apply, zero_smul, sub_zero, zero_mul, add_zero]
  let A : Vec3 →L[ℝ] Vec3 := (cross3 ω).toContinuousLinearMap
  have hR_deriv (x : Vec3) : HasDerivAt (fun τ ↦ rotExp ω τ x) (cross3 ω x) 0 := by
    have he := (hasDerivAt_exp_smul_const' A 0).clm_apply (hasDerivAt_const (0 : ℝ) x)
    rw [zero_smul ℝ A, NormedSpace.exp_zero, mul_one, map_zero, add_zero] at he
    exact he
  have hγ : HasDerivAt (fun τ : ℝ ↦ (t, (fun i ↦ rotExp ω τ (r i)), (fun i ↦ rotExp ω τ (v i))))
      (0, (fun i ↦ cross3 ω (r i)), (fun i ↦ cross3 ω (v i))) 0 :=
    hasDerivAt_prodMk' (hasDerivAt_const 0 t)
      (hasDerivAt_prodMk' (hasDerivAt_pi' fun i ↦ hR_deriv (r i))
        (hasDerivAt_pi' fun i ↦ hR_deriv (v i)))
  have hγ0 : (t, (fun i ↦ rotExp ω 0 (r i)), (fun i ↦ rotExp ω 0 (v i))) = (t, r, v) := by
    have h0' : ∀ x : Vec3, rotExp ω 0 x = x := fun x ↦ by
      change (NormedSpace.exp ((0 : ℝ) • A)) x = x
      rw [zero_smul ℝ A, NormedSpace.exp_zero]; rfl
    ext <;> simp [h0']
  exact fderiv_const_along_curve_eq_zero hγ0 hγ fun τ ↦
    darwinLagrangian_rotation m q c eps0 t r v (rotExp ω τ)

/-- Pointwise conservation `d/dt P_D = 0` along a collision-free Darwin Euler–Lagrange
trajectory. -/
theorem hasDerivAt_darwinMomentum_eq_zero {N : ℕ} {m q : Fin N → ℝ} {c eps0 : ℝ}
    {r : ℝ → Config N} {J : Set ℝ} {t : ℝ}
    (hEL : IsCoordEulerLagrange (darwinLagrangian m q c eps0) r J) (ht : t ∈ J)
    (hcf : ∀ τ ∈ J, IsCollisionFree (r τ)) :
    HasDerivAt (fun τ ↦ darwinMomentum m q c eps0 (r τ) (deriv r τ)) 0 t := by
  have h := hasDerivAt_linearMomentumNBH_eq_zero (b := (0 : ℝ → Config N → Vec3)) hEL ht
    (fun a ↦ by
      have hz :
          (fun t' r' ↦ ⟪a, (0 : ℝ → Config N → Vec3) t' r'⟫_ℝ) = (0 : ℝ → Config N → ℝ) := by
        funext t' r'; simp
      simpa only [hz] using isQuasiInvariantCoord_darwinLagrangian_translation m q c eps0 a)
    (hcf t ht)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    (linearMomentumNBH_darwinLagrangian_zero m q c eps0 τ (r τ) (deriv r τ)).symm)

/-- Global conservation of `darwinMomentum` on a preconnected collision-free Euler–Lagrange
trajectory. -/
theorem darwinMomentum_const_of_eulerLagrange {N : ℕ} {m q : Fin N → ℝ} {c eps0 : ℝ}
    {r : ℝ → Config N} {J : Set ℝ}
    (hEL : IsCoordEulerLagrange (darwinLagrangian m q c eps0) r J) (hJc : IsPreconnected J)
    (hcf : ∀ τ ∈ J, IsCollisionFree (r τ)) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    darwinMomentum m q c eps0 (r t₀) (deriv r t₀) =
      darwinMomentum m q c eps0 (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zeroD ((isCoordEulerLagrange_def _ _ _).mp hEL).1 hJc
    (fun _ ht ↦ hasDerivAt_darwinMomentum_eq_zero hEL ht hcf) h₀ h₁

/-- Pointwise conservation `d/dt J_D = 0` along a collision-free Darwin Euler–Lagrange
trajectory. -/
theorem hasDerivAt_darwinAngularMomentum_eq_zero {N : ℕ} {m q : Fin N → ℝ} {c eps0 : ℝ}
    {r : ℝ → Config N} {J : Set ℝ} {t : ℝ}
    (hEL : IsCoordEulerLagrange (darwinLagrangian m q c eps0) r J) (ht : t ∈ J)
    (hcf : ∀ τ ∈ J, IsCollisionFree (r τ)) :
    HasDerivAt (fun τ ↦ darwinAngularMomentum m q c eps0 (r τ) (deriv r τ)) 0 t := by
  have h := hasDerivAt_angularMomentumNBH_eq_zero (bJ := (0 : ℝ → Config N → Vec3)) hEL ht
    (fun ω ↦ by
      have hz :
          (fun t' r' ↦ ⟪ω, (0 : ℝ → Config N → Vec3) t' r'⟫_ℝ) = (0 : ℝ → Config N → ℝ) := by
        funext t' r'; simp
      simpa only [hz] using isQuasiInvariantCoord_darwinLagrangian_rotation m q c eps0 ω)
    (hcf t ht)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    (angularMomentumNBH_darwinLagrangian_zero m q c eps0 τ (r τ) (deriv r τ)).symm)

/-- Global conservation of `darwinAngularMomentum` on a preconnected collision-free Euler–Lagrange
trajectory. -/
theorem darwinAngularMomentum_const_of_eulerLagrange {N : ℕ} {m q : Fin N → ℝ} {c eps0 : ℝ}
    {r : ℝ → Config N} {J : Set ℝ}
    (hEL : IsCoordEulerLagrange (darwinLagrangian m q c eps0) r J) (hJc : IsPreconnected J)
    (hcf : ∀ τ ∈ J, IsCollisionFree (r τ)) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    darwinAngularMomentum m q c eps0 (r t₀) (deriv r t₀) =
      darwinAngularMomentum m q c eps0 (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zeroD ((isCoordEulerLagrange_def _ _ _).mp hEL).1 hJc
    (fun _ ht ↦ hasDerivAt_darwinAngularMomentum_eq_zero hEL ht hcf) h₀ h₁

/-- Pointwise conservation `d/dt E_D = 0` along a collision-free Darwin Euler–Lagrange
trajectory. -/
theorem hasDerivAt_darwinEnergy_eq_zero {N : ℕ} {m q : Fin N → ℝ} {c eps0 : ℝ}
    {r : ℝ → Config N} {J : Set ℝ} {t : ℝ}
    (hEL : IsCoordEulerLagrange (darwinLagrangian m q c eps0) r J) (ht : t ∈ J)
    (hcf : ∀ τ ∈ J, IsCollisionFree (r τ)) :
    HasDerivAt (fun τ ↦ darwinEnergy m q c eps0 (r τ) (deriv r τ)) 0 t := by
  have h := hasDerivAt_energyNBH_eq_zero (Bt := (0 : ℝ → Config N → ℝ)) hEL ht
    (isQuasiInvariantCoord_darwinLagrangian_timeTrans m q c eps0) (hcf t ht)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
    (energyNBH_darwinLagrangian_zero m q c eps0 τ (r τ) (deriv r τ)).symm)

/-- Global conservation of `darwinEnergy` on a preconnected collision-free Euler–Lagrange
trajectory. -/
theorem darwinEnergy_const_of_eulerLagrange {N : ℕ} {m q : Fin N → ℝ} {c eps0 : ℝ}
    {r : ℝ → Config N} {J : Set ℝ}
    (hEL : IsCoordEulerLagrange (darwinLagrangian m q c eps0) r J) (hJc : IsPreconnected J)
    (hcf : ∀ τ ∈ J, IsCollisionFree (r τ)) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    darwinEnergy m q c eps0 (r t₀) (deriv r t₀) = darwinEnergy m q c eps0 (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zeroD ((isCoordEulerLagrange_def _ _ _).mp hEL).1 hJc
    (fun _ ht ↦ hasDerivAt_darwinEnergy_eq_zero hEL ht hcf) h₀ h₁

/-- Bridge between Darwin energy conservation and `TauCeti.energy_eq_of_eulerLagrange`. -/
theorem darwinEnergy_const_of_tauCeti_eulerLagrange {N : ℕ} (m q : Fin N → ℝ) (c eps0 : ℝ)
    (r : ℝ → Config N) (hEL : IsCoordEulerLagrange (darwinLagrangian m q c eps0) r Set.univ)
    (hcf : ∀ t : ℝ, IsCollisionFree (r t)) (t₀ t₁ : ℝ) :
    darwinEnergy m q c eps0 (r t₀) (deriv r t₀) = darwinEnergy m q c eps0 (r t₁) (deriv r t₁) := by
  rcases (isCoordEulerLagrange_def _ _ _).mp hEL with ⟨_, hr2, hELt⟩
  let L₀ : Config N × Config N → ℝ := fun p ↦ darwinLagrangian m q c eps0 0 p.1 p.2
  have hL_diff : ∀ t, DifferentiableAt ℝ L₀ (r t, deriv r t) := fun t ↦
    (differentiableAt_darwinLagrangian m q c eps0 (hcf t)).comp (r t, deriv r t)
      ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
  have hEL_L₀ : ∀ t,
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L₀ (r s, u)) (deriv r s))
        (fderiv ℝ (fun y ↦ L₀ (y, deriv r t)) (r t)) t := fun t ↦ by
    have hEq1 : (fun s ↦ fderiv ℝ (fun u ↦ L₀ (r s, u)) (deriv r s)) =
        fun τ ↦ fderiv ℝ (fun w ↦ darwinLagrangian m q c eps0 τ (r τ) w) (deriv r τ) := by
      funext s; congr 1; funext u; exact (darwinLagrangian_time_indep m q c eps0 0 s (r s) u).symm
    have hEq2 : fderiv ℝ (fun y ↦ L₀ (y, deriv r t)) (r t) =
        fderiv ℝ (fun y ↦ darwinLagrangian m q c eps0 t y (deriv r t)) (r t) := by
      congr 1; funext y; exact (darwinLagrangian_time_indep m q c eps0 0 t y (deriv r t)).symm
    rw [hEq1, hEq2]
    exact hELt t (mem_univ t)
  have hcons := TauCeti.energy_eq_of_eulerLagrange (L := L₀)
    (fun t ↦ ((hr2.contDiffAt (isOpen_univ.mem_nhds (mem_univ t))).differentiableAt
      (by norm_num)).hasDerivAt)
    hEL_L₀ hL_diff
    (fun t ↦ deriv_differentiableAt_of_contDiffAt_twoD
      (hr2.contDiffAt (isOpen_univ.mem_nhds (mem_univ t)))) t₀ t₁
  have hid : ∀ t, darwinEnergy m q c eps0 (r t) (deriv r t) =
      fderiv ℝ (fun u ↦ L₀ (r t, u)) (deriv r t) (deriv r t) - L₀ (r t, deriv r t) := fun t ↦ by
    have hLvt : DifferentiableAt ℝ (fun u ↦ L₀ (r t, u)) (deriv r t) :=
      (hL_diff t).comp (deriv r t) ((differentiableAt_const (r t)).prodMk differentiableAt_id)
    rw [fderiv_config_eq_sum_inner_gradAt hLvt, ← inner_gradAt_sub_darwinLagrangian m q c eps0 0
      (r t) (deriv r t)]
    simp_rw [real_inner_comm]; rfl
  rw [hid t₀, hid t₁]; exact hcons

/-! ### 2. NR-to-Darwin Reduction (`c → ∞`) and Nontrivial 2-Particle Witnesses -/

private lemma tendsto_const_div_sq_atTop (a : ℝ) :
    Filter.Tendsto (fun c : ℝ ↦ a / c ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)

private lemma tendsto_darwinPairTerm_sum {N : ℕ} (q : Fin N → ℝ) (eps0 : ℝ) (r v : Config N) :
    Filter.Tendsto (fun c : ℝ ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        darwinPairTerm q c eps0 r v p.1 p.2) atTop (𝓝 0) := by
  have hsum : Tendsto (fun c : ℝ ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        darwinPairTerm q c eps0 r v p.1 p.2)
      atTop (𝓝 (∑ _p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), (0 : ℝ))) :=
    tendsto_finset_sum' (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)) fun p _ ↦ by
      have heq : (fun c : ℝ ↦ darwinPairTerm q c eps0 r v p.1 p.2) =
          fun c ↦ (q p.1 * q p.2 / (8 * Real.pi * eps0 * ‖r p.1 - r p.2‖) *
            (⟪v p.1, v p.2⟫_ℝ + ⟪v p.1, rUnit (r p.1 - r p.2)⟫_ℝ *
              ⟪v p.2, rUnit (r p.1 - r p.2)⟫_ℝ)) / c ^ 2 := funext fun c ↦ by
        rw [darwinPairTerm_def]; ring
      rw [heq]; exact tendsto_const_div_sq_atTop _
  simpa only [Finset.sum_const_zero] using hsum

/-- Low-velocity `c → ∞` limit of `darwinLagrangian` recovers the electrostatic `N`-particle
Lagrangian `nrKinetic - U₀`. -/
theorem tendsto_darwinLagrangian {N : ℕ} (m q : Fin N → ℝ) (eps0 t : ℝ) (r v : Config N) :
    Filter.Tendsto (fun c ↦ darwinLagrangian m q c eps0 t r v) atTop
      (𝓝 (nrLagrangian m (darwinPotentialU0 q eps0) t r v)) := by
  have hcorr : Tendsto (fun c : ℝ ↦ darwinRelKineticCorr m c v) atTop (𝓝 0) := by
    have hsum : Tendsto (fun c : ℝ ↦ ∑ i : Fin N, m i * ‖v i‖ ^ 4 / (8 * c ^ 2))
        atTop (𝓝 (∑ _i : Fin N, (0 : ℝ))) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ by
        have heq : (fun c : ℝ ↦ m i * ‖v i‖ ^ 4 / (8 * c ^ 2)) =
            fun c ↦ (m i * ‖v i‖ ^ 4 / 8) / c ^ 2 := funext fun c ↦ by ring
        rw [heq]; exact tendsto_const_div_sq_atTop _
    simpa only [darwinRelKineticCorr_def, Finset.sum_const_zero] using hsum
  have heq : (fun c : ℝ ↦ darwinLagrangian m q c eps0 t r v) =
      fun c ↦ nrLagrangian m (darwinPotentialU0 q eps0) t r v + darwinRelKineticCorr m c v +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          darwinPairTerm q c eps0 r v p.1 p.2 := funext fun c ↦ by
    rw [darwinLagrangian_eq_nrKinetic_add_corr_sub_U, nrLagrangian_def, darwinPotentialU_def,
      darwinPotentialU2_def]; ring
  rw [heq]; simpa using (tendsto_const_nhds.add hcorr).add (tendsto_darwinPairTerm_sum q eps0 r v)

/-- Low-velocity `c → ∞` limit of `darwinVectorPotential` is `0`. -/
theorem tendsto_darwinVectorPotential {N : ℕ} (q : Fin N → ℝ) (eps0 : ℝ) (r v : Config N)
    (i : Fin N) :
    Filter.Tendsto (fun c ↦ darwinVectorPotential q c eps0 r v i) atTop (𝓝 0) := by
  have hsum : Tendsto (fun c : ℝ ↦
      ∑ j ∈ Finset.univ.erase i, darwinPairPotential (q j) c eps0 (r j) (v j) (r i))
      atTop (𝓝 (∑ _j ∈ Finset.univ.erase i, (0 : Vec3))) :=
    tendsto_finset_sum' (Finset.univ.erase i) fun j _ ↦ by
      have heq : (fun c : ℝ ↦ darwinPairPotential (q j) c eps0 (r j) (v j) (r i)) =
          fun c ↦ (c ^ 2)⁻¹ • ((q j / (8 * Real.pi * eps0 * ‖r i - r j‖)) •
            (v j + ⟪v j, rUnit (r i - r j)⟫_ℝ • rUnit (r i - r j))) := funext fun c ↦ by
        rw [darwinPairPotential_def, smul_smul]; congr 1; ring
      rw [heq]
      have hinv : Tendsto (fun c : ℝ ↦ (c ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_const_div_sq_atTop 1
      simpa using hinv.smul (tendsto_const_nhds (x :=
        (q j / (8 * Real.pi * eps0 * ‖r i - r j‖)) •
          (v j + ⟪v j, rUnit (r i - r j)⟫_ℝ • rUnit (r i - r j))))
  simpa only [darwinVectorPotential_def, Finset.sum_const_zero] using hsum

/-- Low-velocity `c → ∞` limit of `darwinCanonicalMomentum` is `m_i v_i`. -/
theorem tendsto_darwinCanonicalMomentum {N : ℕ} (m q : Fin N → ℝ) (eps0 : ℝ) (r v : Config N)
    (i : Fin N) :
    Filter.Tendsto (fun c ↦ darwinCanonicalMomentum m q c eps0 r v i) atTop (𝓝 (m i • v i)) := by
  simp only [darwinCanonicalMomentum_def]
  have h1 : Tendsto (fun c : ℝ ↦ (m i * ‖v i‖ ^ 2 / (2 * c ^ 2)) • v i) atTop (𝓝 0) := by
    have heq : (fun c : ℝ ↦ (m i * ‖v i‖ ^ 2 / (2 * c ^ 2)) • v i) =
        fun c ↦ ((m i * ‖v i‖ ^ 2 / 2) / c ^ 2) • v i := funext fun c ↦ by congr 1; ring
    rw [heq]; simpa using (tendsto_const_div_sq_atTop _).smul (tendsto_const_nhds (x := v i))
  have h2 := (tendsto_const_nhds (x := q i)).smul (tendsto_darwinVectorPotential q eps0 r v i)
  simpa using (tendsto_const_nhds.add h1).add h2

/-- Low-velocity `c → ∞` limit of `darwinMomentum` is `∑ m_i v_i`. -/
theorem tendsto_darwinMomentum {N : ℕ} (m q : Fin N → ℝ) (eps0 : ℝ) (r v : Config N) :
    Filter.Tendsto (fun c ↦ darwinMomentum m q c eps0 r v) atTop
      (𝓝 (∑ i : Fin N, m i • v i)) := by
  simp only [darwinMomentum_def]
  exact tendsto_finset_sum' Finset.univ fun i _ ↦ tendsto_darwinCanonicalMomentum m q eps0 r v i

/-- Low-velocity `c → ∞` limit of `darwinAngularMomentum` is `∑ r_i × m_i v_i`. -/
theorem tendsto_darwinAngularMomentum {N : ℕ} (m q : Fin N → ℝ) (eps0 : ℝ) (r v : Config N) :
    Filter.Tendsto (fun c ↦ darwinAngularMomentum m q c eps0 r v) atTop
      (𝓝 (∑ i : Fin N, cross3 (r i) (m i • v i))) := by
  simp only [darwinAngularMomentum_def]
  exact tendsto_finset_sum' Finset.univ fun i _ ↦
    ((cross3 (r i)).toContinuousLinearMap.continuous.tendsto _).comp
      (tendsto_darwinCanonicalMomentum m q eps0 r v i)

/-- Low-velocity `c → ∞` limit of `darwinEnergy` is `nrKinetic + U₀`. -/
theorem tendsto_darwinEnergy {N : ℕ} (m q : Fin N → ℝ) (eps0 t : ℝ) (r v : Config N) :
    Filter.Tendsto (fun c ↦ darwinEnergy m q c eps0 r v) atTop
      (𝓝 (nrKinetic m v + darwinPotentialU0 q eps0 t r v)) := by
  have hcorr : Tendsto (fun c : ℝ ↦ 3 * darwinRelKineticCorr m c v) atTop (𝓝 0) := by
    have hsum : Tendsto (fun c : ℝ ↦ ∑ i : Fin N, m i * ‖v i‖ ^ 4 / (8 * c ^ 2))
        atTop (𝓝 (∑ _i : Fin N, (0 : ℝ))) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦ by
        have heq : (fun c : ℝ ↦ m i * ‖v i‖ ^ 4 / (8 * c ^ 2)) =
            fun c ↦ (m i * ‖v i‖ ^ 4 / 8) / c ^ 2 := funext fun c ↦ by ring
        rw [heq]; exact tendsto_const_div_sq_atTop _
    have hsum0 : Tendsto (fun c : ℝ ↦ darwinRelKineticCorr m c v) atTop (𝓝 0) := by
      simpa only [darwinRelKineticCorr_def, Finset.sum_const_zero] using hsum
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hsum0
  have heq : (fun c : ℝ ↦ darwinEnergy m q c eps0 r v) =
      fun c ↦ (nrKinetic m v + darwinPotentialU0 q eps0 t r v) +
        3 * darwinRelKineticCorr m c v +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          darwinPairTerm q c eps0 r v p.1 p.2 := funext fun c ↦ by
    rw [darwinEnergy_eq_strictEnergy_add_corr (t := t), strictEnergy_darwinPotentialU_eq,
      darwinPotentialU2_def]; ring
  rw [heq]; simpa using (tendsto_const_nhds.add hcorr).add (tendsto_darwinPairTerm_sum q eps0 r v)

/-- Strict energy enhancement `E_D > T_nr + U₀` for two positive charges with non-negative
masses and positive Darwin pair bracket. -/
theorem darwinEnergy_gt_nr_two_particle (m q : Fin 2 → ℝ) (c eps0 t : ℝ) (r v : Config 2)
    (hm0 : 0 ≤ m 0) (hm1 : 0 ≤ m 1) (hq : 0 < q 0 * q 1) (hc : 0 < c) (heps : 0 < eps0)
    (hr : r 0 ≠ r 1)
    (hvel : 0 < ⟪v 0, v 1⟫_ℝ + ⟪v 0, rUnit (r 0 - r 1)⟫_ℝ * ⟪v 1, rUnit (r 0 - r 1)⟫_ℝ) :
    nrKinetic m v + darwinPotentialU0 q eps0 t r v < darwinEnergy m q c eps0 r v := by
  rw [darwinEnergy_eq_strictEnergy_add_corr (t := t), strictEnergy_darwinPotentialU_eq,
    darwinPotentialU2_def, sub_neg_eq_add]
  have hcorr : 0 ≤ 3 * darwinRelKineticCorr m c v := by
    rw [darwinRelKineticCorr_def, Fin.sum_univ_two]
    have ht0 : 0 ≤ m 0 * ‖v 0‖ ^ 4 / (8 * c ^ 2) := by positivity
    have ht1 : 0 ≤ m 1 * ‖v 1‖ ^ 4 / (8 * c ^ 2) := by positivity
    linarith
  have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) = {(0, 1)} := by decide
  rw [hfilt, Finset.sum_singleton, darwinPairTerm_def]
  have hrpos : 0 < ‖r 0 - r 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpair : 0 < q 0 * q 1 / (8 * Real.pi * eps0 * c ^ 2 * ‖r 0 - r 1‖) *
      (⟪v 0, v 1⟫_ℝ + ⟪v 0, rUnit (r 0 - r 1)⟫_ℝ * ⟪v 1, rUnit (r 0 - r 1)⟫_ℝ) :=
    mul_pos (div_pos hq (by positivity)) hvel
  linarith

/-- Explicit nontrivial 2-particle Darwin witness with transverse velocities (`v_i ⊥ (r_0 - r_1)`
and `⟪v_0, v_1⟫ > 0`), verifying `IsCollisionFree`, `A_D ≠ 0`, Coulomb gauge `div A_D = 0`,
`P_D ≠ ∑ m_i v_i`, `J_D ≠ ∑ r_i × m_i v_i`, and `E_D > T_nr + U₀`. -/
theorem exists_darwin_two_particle_witness :
    ∃ (m q : Fin 2 → ℝ) (c eps0 : ℝ) (r v : Config 2),
      m 0 = 1 ∧ m 1 = 1 ∧ q 0 = 1 ∧ q 1 = 1 ∧ 0 < c ∧ 0 < eps0 ∧
      IsCollisionFree r ∧ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧
      ⟪v 0, r 0 - r 1⟫_ℝ = 0 ∧ ⟪v 1, r 0 - r 1⟫_ℝ = 0 ∧ 0 < ⟪v 0, v 1⟫_ℝ ∧
      darwinVectorPotential q c eps0 r v 0 ≠ 0 ∧
      darwinVectorPotential q c eps0 r v 1 ≠ 0 ∧
      (∀ i : Fin 2, ∑ k : Fin 3,
        fderiv ℝ (fun y ↦ darwinFieldVectorPotential q c eps0 r v i y k) (r i) (vec3Basis k) = 0) ∧
      darwinMomentum m q c eps0 r v ≠ (∑ i : Fin 2, m i • v i) ∧
      darwinAngularMomentum m q c eps0 r v ≠ (∑ i : Fin 2, cross3 (r i) (m i • v i)) ∧
      nrKinetic m v + darwinPotentialU0 q eps0 0 r v < darwinEnergy m q c eps0 r v := by
  let m : Fin 2 → ℝ := ![1, 1]
  let q : Fin 2 → ℝ := ![1, 1]
  let r : Config 2 := ![0, vec3Basis 2]
  let v : Config 2 := ![vec3Basis 0, vec3Basis 0]
  have hcf : IsCollisionFree r := (isCollisionFree_iff r).mpr fun i j hij heq ↦ by
    have h2 := congrArg (fun x : Vec3 ↦ x 2) heq
    fin_cases i <;> fin_cases j <;> simp [r, vec3Basis_apply] at hij h2
  have h0_ne : v 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : Vec3 ↦ x 0) h; simp [v, vec3Basis_apply] at h0
  have horth : ⟪v 0, r 0 - r 1⟫_ℝ = 0 := by
    simp [v, r, inner_neg_right, inner_vec3Basis_left, vec3Basis_apply]
  have hpos_in : (0 : ℝ) < ⟪v 0, v 1⟫_ℝ := by
    have : ⟪v 0, v 1⟫_ℝ = 1 := by
      change ⟪vec3Basis 0, vec3Basis 0⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, norm_vec3Basis, one_pow]
    linarith
  have hnorm01 : ‖r 0 - r 1‖ = 1 := by simp [r, norm_neg, norm_vec3Basis]
  have hnorm10 : ‖r 1 - r 0‖ = 1 := by simp [r, norm_vec3Basis]
  have hru01 : ⟪vec3Basis 0, rUnit (r 0 - r 1)⟫_ℝ = 0 := by
    rw [rUnit_def, inner_smul_right]
    have h0 : ⟪vec3Basis 0, r 0 - r 1⟫_ℝ = 0 := horth
    rw [h0, mul_zero]
  have hru10 : ⟪vec3Basis 0, rUnit (r 1 - r 0)⟫_ℝ = 0 := by
    rw [show r 1 - r 0 = -(r 0 - r 1) by abel, rUnit_neg, inner_neg_right, hru01, neg_zero]
  have hA0_val : darwinVectorPotential q 1 1 r v 0 = (8 * Real.pi)⁻¹ • vec3Basis 0 := by
    rw [darwinVectorPotential_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.sum_singleton, darwinPairPotential_def]
    simp [q, v, hnorm01, hru01]
  have hA1_val : darwinVectorPotential q 1 1 r v 1 = (8 * Real.pi)⁻¹ • vec3Basis 0 := by
    rw [darwinVectorPotential_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.sum_singleton, darwinPairPotential_def]
    simp [q, v, hnorm10, hru10]
  have hpi_ne : (8 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity [Real.pi_pos])
  have hpi_inv_pos : (0 : ℝ) < (8 * Real.pi)⁻¹ := inv_pos.mpr (by positivity [Real.pi_pos])
  have hP_ne : darwinMomentum m q 1 1 r v ≠ ∑ i : Fin 2, m i • v i := fun heq ↦ by
    have hc0 := congrArg (fun x : Vec3 ↦ x 0) heq
    simp only [darwinMomentum_def, Fin.sum_univ_two, darwinCanonicalMomentum_def, hA0_val, hA1_val,
      m, q, v, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, norm_vec3Basis, one_pow,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3Basis_apply, ↓reduceIte, mul_one] at hc0
    linarith
  have hJ_ne : darwinAngularMomentum m q 1 1 r v ≠ ∑ i : Fin 2, cross3 (r i) (m i • v i) :=
    fun heq ↦ by
      have hc1 := congrArg (fun x : Vec3 ↦ x 1) heq
      simp only [darwinAngularMomentum_def, Fin.sum_univ_two, darwinCanonicalMomentum_def, hA1_val,
        m, q, r, v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_vec3Basis, one_pow,
        cross3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3Basis_apply] at hc1
      norm_num at hc1
      have : (0 : ℝ) < Real.pi⁻¹ * 8⁻¹ := mul_pos (inv_pos.mpr Real.pi_pos) (by norm_num)
      linarith
  have hE_gt : nrKinetic m v + darwinPotentialU0 q 1 0 r v < darwinEnergy m q 1 1 r v :=
    darwinEnergy_gt_nr_two_particle m q 1 1 0 r v zero_le_one zero_le_one (by norm_num [q])
      one_pos one_pos ((isCollisionFree_iff r).mp hcf 0 1 (by decide))
      (by
        have hru : ⟪v 0, rUnit (r 0 - r 1)⟫_ℝ = 0 := hru01
        have hru1 : ⟪v 1, rUnit (r 0 - r 1)⟫_ℝ = 0 := hru01
        rw [hru, hru1, mul_zero, add_zero]
        exact hpos_in)
  exact ⟨m, q, 1, 1, r, v, rfl, rfl, rfl, rfl, one_pos, one_pos, hcf, h0_ne, h0_ne, horth, horth,
    hpos_in, by rw [hA0_val]; exact smul_ne_zero hpi_ne h0_ne,
    by rw [hA1_val]; exact smul_ne_zero hpi_ne h0_ne,
    fun i ↦ div_darwinFieldVectorPotential_at_particle_eq_zero q 1 1 r v i hcf,
    hP_ne, hJ_ne, hE_gt⟩

/-- Explicit nontrivial 2-particle Darwin witness with mutually orthogonal velocities `v_0 ⊥ v_1`,
verifying `IsCollisionFree`, `A_D ≠ 0`, `div A_D = 0`, `P_D ≠ ∑ m_i v_i`, and `E_D > T_nr + U₀`. -/
theorem exists_darwin_two_particle_orthogonal_witness :
    ∃ (m q : Fin 2 → ℝ) (c eps0 : ℝ) (r v : Config 2),
      m 0 = 1 ∧ m 1 = 1 ∧ q 0 = 1 ∧ q 1 = 1 ∧ 0 < c ∧ 0 < eps0 ∧
      IsCollisionFree r ∧ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ ⟪v 0, v 1⟫_ℝ = 0 ∧
      darwinVectorPotential q c eps0 r v 0 ≠ 0 ∧
      (∀ i : Fin 2, ∑ k : Fin 3,
        fderiv ℝ (fun y ↦ darwinFieldVectorPotential q c eps0 r v i y k) (r i) (vec3Basis k) = 0) ∧
      darwinMomentum m q c eps0 r v ≠ (∑ i : Fin 2, m i • v i) ∧
      nrKinetic m v + darwinPotentialU0 q eps0 0 r v < darwinEnergy m q c eps0 r v := by
  let m : Fin 2 → ℝ := ![1, 1]
  let q : Fin 2 → ℝ := ![1, 1]
  let r : Config 2 := ![0, vec3Basis 0 + vec3Basis 1]
  let v : Config 2 := ![vec3Basis 0, vec3Basis 1]
  have hcf : IsCollisionFree r := (isCollisionFree_iff r).mpr fun i j hij heq ↦ by
    have h0 := congrArg (fun x : Vec3 ↦ x 0) heq
    fin_cases i <;> fin_cases j <;> simp [r, vec3Basis_apply] at hij h0
  have h0_ne : v 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : Vec3 ↦ x 0) h; simp [v, vec3Basis_apply] at h0
  have h1_ne : v 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun x : Vec3 ↦ x 1) h; simp [v, vec3Basis_apply] at h1
  have hv_orth : ⟪v 0, v 1⟫_ℝ = 0 := by simp [v, inner_vec3Basis_left, vec3Basis_apply]
  have hv0d : ⟪v 0, r 0 - r 1⟫_ℝ = -1 := by
    change ⟪vec3Basis 0, 0 - (vec3Basis 0 + vec3Basis 1)⟫_ℝ = -1
    rw [zero_sub, inner_neg_right, inner_add_right, inner_vec3Basis_left, inner_vec3Basis_left]
    simp [vec3Basis_apply]
  have hv1d : ⟪v 1, r 0 - r 1⟫_ℝ = -1 := by
    change ⟪vec3Basis 1, 0 - (vec3Basis 0 + vec3Basis 1)⟫_ℝ = -1
    rw [zero_sub, inner_neg_right, inner_add_right, inner_vec3Basis_left, inner_vec3Basis_left]
    simp [vec3Basis_apply]
  have hdiff_pos : 0 < ‖r 0 - r 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((isCollisionFree_iff r).mp hcf 0 1 (by decide)))
  have hprod_pos :
      0 < ⟪v 0, v 1⟫_ℝ + ⟪v 0, rUnit (r 0 - r 1)⟫_ℝ * ⟪v 1, rUnit (r 0 - r 1)⟫_ℝ := by
    rw [hv_orth, zero_add, rUnit_def, inner_smul_right, inner_smul_right, hv0d, hv1d]
    have hinv : 0 < ‖r 0 - r 1‖⁻¹ := inv_pos.mpr hdiff_pos
    nlinarith [mul_pos hinv hinv]
  have hA0_val0 : darwinVectorPotential q 1 1 r v 0 0 =
      (8 * Real.pi * ‖r 0 - r 1‖)⁻¹ * (‖r 0 - r 1‖⁻¹ * ‖r 0 - r 1‖⁻¹) := by
    rw [darwinVectorPotential_apply, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.sum_singleton, darwinPairPotential_apply, rUnit_def, inner_smul_right, hv1d]
    have hq1 : q 1 = 1 := rfl
    have hv10 : v 1 0 = 0 := by simp [v, vec3Basis_apply]
    have hr00 : r 0 0 = 0 := rfl
    have hr10 : r 1 0 = 1 := by simp [r, vec3Basis_apply]
    rw [hq1, hv10, hr00, hr10]; ring
  have hA1_val0 : darwinVectorPotential q 1 1 r v 1 0 =
      (8 * Real.pi * ‖r 0 - r 1‖)⁻¹ * (1 + ‖r 0 - r 1‖⁻¹ * ‖r 0 - r 1‖⁻¹) := by
    rw [darwinVectorPotential_apply, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.sum_singleton, darwinPairPotential_apply, rUnit_def, inner_smul_right,
      show ⟪v 0, r 1 - r 0⟫_ℝ = 1 by
        rw [show r 1 - r 0 = -(r 0 - r 1) by abel, inner_neg_right, hv0d, neg_neg],
      show ‖r 1 - r 0‖ = ‖r 0 - r 1‖ by rw [← norm_neg, neg_sub]]
    have hq0 : q 0 = 1 := rfl
    have hv00 : v 0 0 = 1 := by simp [v, vec3Basis_apply]
    have hr00 : r 0 0 = 0 := rfl
    have hr10 : r 1 0 = 1 := by simp [r, vec3Basis_apply]
    rw [hq0, hv00, hr00, hr10]; ring
  have hA0_pos : 0 < darwinVectorPotential q 1 1 r v 0 0 := by
    rw [hA0_val0]
    exact mul_pos (inv_pos.mpr (by positivity [Real.pi_pos]))
      (mul_pos (inv_pos.mpr hdiff_pos) (inv_pos.mpr hdiff_pos))
  have hA1_pos : 0 < darwinVectorPotential q 1 1 r v 1 0 := by
    rw [hA1_val0]
    have hinv2 : 0 < ‖r 0 - r 1‖⁻¹ * ‖r 0 - r 1‖⁻¹ :=
      mul_pos (inv_pos.mpr hdiff_pos) (inv_pos.mpr hdiff_pos)
    exact mul_pos (inv_pos.mpr (by positivity [Real.pi_pos])) (by linarith)
  have hA0_ne : darwinVectorPotential q 1 1 r v 0 ≠ 0 := fun hA ↦ by
    have hc0 := congrArg (fun x : Vec3 ↦ x 0) hA
    simp only [PiLp.zero_apply] at hc0
    linarith
  have hP_ne : darwinMomentum m q 1 1 r v ≠ ∑ i : Fin 2, m i • v i := fun heq ↦ by
    have h0 := congrArg (fun x : Vec3 ↦ x 0) heq
    rw [darwinMomentum_apply, Fin.sum_univ_two] at h0
    change darwinCanonicalMomentum m q 1 1 r v 0 0 + darwinCanonicalMomentum m q 1 1 r v 1 0 =
      (∑ i : Fin 2, m i • v i) 0 at h0
    rw [darwinCanonicalMomentum_apply, darwinCanonicalMomentum_apply,
      Fin.sum_univ_two, hA0_val0, hA1_val0] at h0
    simp only [m, q, v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_vec3Basis, one_pow,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec3Basis_apply] at h0
    norm_num at h0
    have ht1 : 0 < ‖r 0 - r 1‖⁻¹ * (Real.pi⁻¹ * (1 / 8)) *
        (‖r 0 - r 1‖⁻¹ * ‖r 0 - r 1‖⁻¹) := by positivity [Real.pi_pos]
    have ht2 : 0 < ‖r 0 - r 1‖⁻¹ * (Real.pi⁻¹ * (1 / 8)) *
        (1 + ‖r 0 - r 1‖⁻¹ * ‖r 0 - r 1‖⁻¹) := by positivity [Real.pi_pos]
    linarith
  have hE_gt : nrKinetic m v + darwinPotentialU0 q 1 0 r v < darwinEnergy m q 1 1 r v :=
    darwinEnergy_gt_nr_two_particle m q 1 1 0 r v zero_le_one zero_le_one (by norm_num [q])
      one_pos one_pos ((isCollisionFree_iff r).mp hcf 0 1 (by decide)) hprod_pos
  exact ⟨m, q, 1, 1, r, v, rfl, rfl, rfl, rfl, one_pos, one_pos, hcf, h0_ne, h1_ne, hv_orth,
    hA0_ne, fun i ↦ div_darwinFieldVectorPotential_at_particle_eq_zero q 1 1 r v i hcf,
    hP_ne, hE_gt⟩

private lemma hasFDerivAt_inv_norm_vec3 {z : Vec3} (hz : z ≠ 0) :
    HasFDerivAt (fun x : Vec3 ↦ ‖x‖⁻¹) ((-(‖z‖ ^ 3)⁻¹) • innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun x : Vec3 ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp; exact (real_inner_self_eq_norm_sq x).symm)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul, real_inner_comm z δ]; ring)
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm : HasFDerivAt (fun x : Vec3 ↦ ‖x‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
    have hs := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hnz)).comp_hasFDerivAt z hsq
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      dsimp; exact (Real.sqrt_sq (norm_nonneg x)).symm)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg z)]
    field_simp [hnz]
  refine ((hasDerivAt_inv hnz).comp_hasFDerivAt z hnorm).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnz]

/-- Unconditional non-degenerate `N = 2` joint-hypothesis witness for the Darwin Euler–Lagrange
equations on `Set.univ`: a symmetric opposite-charge subluminal circular bound orbit
(`c = 2`, `eps0 = 1`, `q = ![1, -1]`, `m = ![7 / (144 π), 7 / (144 π)]`) satisfying
`IsCollisionFree`, `IsCoordEulerLagrange (darwinLagrangian m q c eps0) r Set.univ`, and all
three Darwin conservation laws (`darwinMomentum`, `darwinAngularMomentum ≠ 0`, bound
`darwinEnergy < 0`). -/
theorem exists_darwin_two_particle_eulerLagrange_witness :
    ∃ (m q : Fin 2 → ℝ) (c eps0 : ℝ) (r : ℝ → Config 2),
      0 < c ∧ 0 < eps0 ∧ (∀ i : Fin 2, 0 < m i) ∧ q 0 ≠ 0 ∧ q 1 ≠ 0 ∧
      (∀ t : ℝ, ∀ i : Fin 2, 2 * ‖deriv r t i‖ ^ 2 ≤ c ^ 2) ∧
      (∀ t : ℝ, IsCollisionFree (r t)) ∧
      IsCoordEulerLagrange (darwinLagrangian m q c eps0) r Set.univ ∧
      (∀ t₀ t₁ : ℝ,
        darwinMomentum m q c eps0 (r t₀) (deriv r t₀) =
          darwinMomentum m q c eps0 (r t₁) (deriv r t₁)) ∧
      (∀ t₀ t₁ : ℝ,
        darwinAngularMomentum m q c eps0 (r t₀) (deriv r t₀) =
          darwinAngularMomentum m q c eps0 (r t₁) (deriv r t₁)) ∧
      (∀ t₀ t₁ : ℝ,
        darwinEnergy m q c eps0 (r t₀) (deriv r t₀) =
          darwinEnergy m q c eps0 (r t₁) (deriv r t₁)) ∧
      darwinAngularMomentum m q c eps0 (r 0) (deriv r 0) ≠ 0 ∧
      darwinEnergy m q c eps0 (r 0) (deriv r 0) < 0 ∧
      r 0 0 ≠ r (Real.pi / 2) 0 := by
  let m0 : ℝ := 7 / (144 * Real.pi)
  let m : Fin 2 → ℝ := ![m0, m0]
  let q : Fin 2 → ℝ := ![1, -1]
  let u : ℝ → Vec3 := fun t ↦ Real.cos t • vec3Basis 0 + Real.sin t • vec3Basis 1
  let u' : ℝ → Vec3 := fun t ↦ (-Real.sin t) • vec3Basis 0 + Real.cos t • vec3Basis 1
  let r : ℝ → Config 2 := fun t ↦ ![u t, -u t]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  have hm_pos : ∀ i : Fin 2, 0 < m i := fun i ↦ by
    fin_cases i <;> exact by dsimp [m, m0]; positivity
  have hu_deriv (t : ℝ) : HasDerivAt u (u' t) t :=
    ((Real.hasDerivAt_cos t).smul_const (vec3Basis 0)).fun_add
      ((Real.hasDerivAt_sin t).smul_const (vec3Basis 1))
  have hu'_deriv (t : ℝ) : HasDerivAt u' (-u t) t :=
    (((Real.hasDerivAt_sin t).neg.smul_const (vec3Basis 0)).fun_add
      ((Real.hasDerivAt_cos t).smul_const (vec3Basis 1))).congr_deriv (by
        ext k; fin_cases k <;> simp [u, vec3Basis_apply])
  have hu_norm (t : ℝ) : ‖u t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec3Basis_apply, Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, zero_add]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hu'_norm (t : ℝ) : ‖u' t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u', RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vec3Basis_apply, Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, zero_add]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hu_orth (t : ℝ) : ⟪u' t, u t⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u, u', RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, vec3Basis_apply, Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero,
      add_zero, zero_add]
    ring
  have hdiff (t : ℝ) : r t 0 - r t 1 = (2 : ℝ) • u t := by
    change u t - -u t = (2 : ℝ) • u t; rw [sub_neg_eq_add, two_smul]
  have hnorm_diff (t : ℝ) : ‖r t 0 - r t 1‖ = 2 := by
    rw [hdiff t, norm_smul, Real.norm_of_nonneg (by norm_num), hu_norm t, mul_one]
  have hdiff_ne (t : ℝ) : r t 0 - r t 1 ≠ 0 := by
    intro h0; have := hnorm_diff t; rw [h0, norm_zero] at this; norm_num at this
  have hcf (t : ℝ) : IsCollisionFree (r t) := (isCollisionFree_iff (r t)).mpr fun i j hij heq ↦ by
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hdiff_ne t (sub_eq_zero.mpr heq)
    · exact hdiff_ne t (sub_eq_zero.mpr heq.symm)
    · exact hij rfl
  have hr_c2 : ContDiff ℝ 2 r := by
    have hu_c2 : ContDiff ℝ 2 u :=
      (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
    exact contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [hu_c2, hu_c2.neg]
  have hderiv_r (t : ℝ) : deriv r t = ![u' t, -u' t] := by
    have hd : HasDerivAt r ![u' t, -u' t] t := hasDerivAt_pi' fun i ↦ by
      fin_cases i
      · exact hu_deriv t
      · exact (hu_deriv t).neg
    exact hd.deriv
  have hderiv_r0 (t : ℝ) : deriv r t 0 = u' t := by rw [hderiv_r t]; rfl
  have hderiv_r1 (t : ℝ) : deriv r t 1 = -u' t := by rw [hderiv_r t]; rfl
  have hsublum (t : ℝ) (i : Fin 2) : 2 * ‖deriv r t i‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [hderiv_r t]; fin_cases i
    · simp [hu'_norm t]; norm_num
    · simp [norm_neg, hu'_norm t]; norm_num
  have hPi0 (t : ℝ) : darwinCanonicalMomentum m q 2 1 (r t) (deriv r t) 0 =
      (9 / (128 * Real.pi)) • u' t := by
    rw [darwinCanonicalMomentum_def, darwinVectorPotential_def,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
      darwinPairPotential_def, hnorm_diff t, hdiff t, hderiv_r0 t, hderiv_r1 t]
    simp only [m, q, Matrix.cons_val_zero, Matrix.cons_val_one, hu'_norm t, one_pow, mul_one,
      one_smul, rUnit_def, inner_smul_right, inner_neg_left, hu_orth t, mul_zero, neg_zero,
      zero_smul, add_zero, smul_neg, ← neg_smul, ← add_smul]
    congr 1; dsimp [m0]; field_simp [hpi_ne]; ring
  have hPi1 (t : ℝ) : darwinCanonicalMomentum m q 2 1 (r t) (deriv r t) 1 =
      -((9 / (128 * Real.pi)) • u' t) := by
    have hdiff10 : r t 1 - r t 0 = -((2 : ℝ) • u t) := by rw [← neg_sub, hdiff t]
    have hnorm10 : ‖r t 1 - r t 0‖ = 2 := by rw [← norm_neg, neg_sub, hnorm_diff t]
    rw [darwinCanonicalMomentum_def, darwinVectorPotential_def,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
      darwinPairPotential_def, hnorm10, hdiff10, hderiv_r0 t, hderiv_r1 t]
    simp only [m, q, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, hu'_norm t, one_pow,
      mul_one, rUnit_def, inner_smul_right, inner_neg_right, hu_orth t, mul_zero, neg_zero,
      zero_smul, add_zero, smul_neg, neg_one_smul, ← neg_add, ← add_smul]
    congr 2; dsimp [m0]; field_simp [hpi_ne]; ring
  let D : Config 2 →L[ℝ] Vec3 :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Vec3) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Vec3) 1
  have hD (y : Config 2) : D y = y 0 - y 1 := rfl
  let dipoleCLM : Vec3 →L[ℝ] (Config 2 →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (Config 2) Vec3 ℝ).flip D).comp
      (InnerProductSpace.toDual ℝ Vec3).toContinuousLinearMap
  have hdipole (w : Vec3) (δ : Config 2) : dipoleCLM w δ = ⟪w, δ 0 - δ 1⟫_ℝ := rfl
  have hfderivV (τ : ℝ) :
      fderiv ℝ (fun w ↦ darwinLagrangian m q 2 1 τ (r τ) w) (deriv r τ) =
        dipoleCLM ((9 / (128 * Real.pi)) • u' τ) := by
    have hdiffV : DifferentiableAt ℝ (fun w ↦ darwinLagrangian m q 2 1 τ (r τ) w) (deriv r τ) :=
      DifferentiableAt.comp (f := fun w : Config 2 ↦ (τ, r τ, w))
        (g := fun p : ℝ × Config 2 × Config 2 ↦ darwinLagrangian m q 2 1 p.1 p.2.1 p.2.2)
        (deriv r τ) (differentiableAt_darwinLagrangian m q 2 1 (hcf τ))
        ((differentiableAt_const τ).prodMk
          ((differentiableAt_const (r τ)).prodMk differentiableAt_id))
    ext δ
    rw [fderiv_config_eq_sum_inner_gradAt hdiffV, Fin.sum_univ_two, gradAt_darwinLagrangian,
      gradAt_darwinLagrangian, hPi0 τ, hPi1 τ, inner_neg_left, ← sub_eq_add_neg,
      ← inner_sub_right, hdipole]
  have hfderivR (t : ℝ) :
      fderiv ℝ (fun y ↦ darwinLagrangian m q 2 1 t y (deriv r t)) (r t) =
        dipoleCLM (-((9 / (128 * Real.pi)) • u t)) := by
    have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) = {(0, 1)} := by decide
    let Ckin : ℝ :=
      ∑ i : Fin 2, ((1 / 2 : ℝ) * m i * ‖deriv r t i‖ ^ 2 + m i * ‖deriv r t i‖ ^ 4 / (8 * 2 ^ 2))
    have hL_eq : (fun y : Config 2 ↦ darwinLagrangian m q 2 1 t y (deriv r t)) =
        fun y ↦ Ckin + (9 / (32 * Real.pi)) * ‖D y‖⁻¹ +
          (1 / (32 * Real.pi)) * (⟪u' t, D y⟫_ℝ ^ 2 * (‖D y‖⁻¹) ^ 3) := by
      funext y
      rw [darwinLagrangian_def, hfilt, Finset.sum_singleton, Finset.sum_singleton,
        darwinPairTerm_eq_alg, hderiv_r0 t, hderiv_r1 t]
      have hvv : ⟪u' t, -u' t⟫_ℝ = -1 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq, hu'_norm t, one_pow]
      simp only [Ckin, q, Matrix.cons_val_zero, Matrix.cons_val_one, hD y, hvv, inner_neg_left]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hDr : D (r t) = (2 : ℝ) • u t := hdiff t
    have hinv_z : HasFDerivAt (fun x : Vec3 ↦ ‖x‖⁻¹) ((-(1 / 4 : ℝ)) • innerSL ℝ (u t))
        (D (r t)) := by
      refine (hasFDerivAt_inv_norm_vec3 (hdiff_ne t)).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [hnorm_diff t, hdiff t, inner_smul_left, RCLike.conj_to_real]
      ring
    have hterm1 : HasFDerivAt (fun y : Config 2 ↦ (9 / (32 * Real.pi)) * ‖D y‖⁻¹)
        (dipoleCLM (-((9 / (128 * Real.pi)) • u t))) (r t) := by
      refine ((hinv_z.comp (r t) D.hasFDerivAt).const_mul (9 / (32 * Real.pi))).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
        hdipole, hD, inner_neg_left, inner_smul_left, RCLike.conj_to_real]; ring
    have hterm2 : HasFDerivAt
        (fun y : Config 2 ↦ (1 / (32 * Real.pi)) * (⟪u' t, D y⟫_ℝ ^ 2 * (‖D y‖⁻¹) ^ 3))
        (0 : Config 2 →L[ℝ] ℝ) (r t) := by
      have hg : HasFDerivAt (fun y : Config 2 ↦ ⟪u' t, D y⟫_ℝ)
          ((innerSL ℝ (u' t)).comp D) (r t) := ((innerSL ℝ (u' t)).comp D).hasFDerivAt
      have hg0 : ⟪u' t, D (r t)⟫_ℝ = 0 := by
        rw [hDr, inner_smul_right, hu_orth t, mul_zero]
      have hg2 : HasFDerivAt (fun y : Config 2 ↦ ⟪u' t, D y⟫_ℝ ^ 2)
          (0 : Config 2 →L[ℝ] ℝ) (r t) := by
        simpa [hg0] using hg.pow 2
      have hh : DifferentiableAt ℝ (fun y : Config 2 ↦ (‖D y‖⁻¹) ^ 3) (r t) :=
        ((hinv_z.comp (r t) D.hasFDerivAt).differentiableAt).pow 3
      have hmul := (hg2.mul hh.hasFDerivAt).const_mul (1 / (32 * Real.pi))
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp [hg0]
    rw [hL_eq]
    have htot := ((hterm1.const_add Ckin).add hterm2).fderiv
    rw [add_zero] at htot
    exact htot
  have hEL : IsCoordEulerLagrange (darwinLagrangian m q 2 1) r Set.univ := by
    refine (isCoordEulerLagrange_def _ _ _).mpr ⟨isOpen_univ, hr_c2.contDiffOn, fun t _ ↦ ?_⟩
    simp_rw [hfderivV, hfderivR t]
    exact (dipoleCLM.hasFDerivAt.comp_hasDerivAt t
      ((hu'_deriv t).const_smul (9 / (128 * Real.pi)))).congr_deriv (by rw [smul_neg, map_neg])
  have hJ_ne : darwinAngularMomentum m q 2 1 (r 0) (deriv r 0) ≠ 0 := by
    intro h0
    have hc2 := congrArg (fun x : Vec3 ↦ x 2) h0
    rw [darwinAngularMomentum_apply, Fin.sum_univ_two, hPi0 0, hPi1 0] at hc2
    simp only [r, u, u', Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, Real.sin_zero,
      one_smul, zero_smul, neg_zero, add_zero, zero_add, cross3_apply, PiLp.zero_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, vec3Basis_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, PiLp.coe_symm_continuousLinearEquiv, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at hc2
    norm_num at hc2
  have hE_neg : darwinEnergy m q 2 1 (r 0) (deriv r 0) < 0 := by
    have hfilt : (Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2)) = {(0, 1)} := by decide
    rw [darwinEnergy_def, Fin.sum_univ_two, hfilt, Finset.sum_singleton, Finset.sum_singleton,
      darwinPairTerm_def, hderiv_r0 0, hderiv_r1 0]
    have hvv : ⟪u' 0, -u' 0⟫_ℝ = -1 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hu'_norm 0, one_pow]
    have hru0 : ⟪u' 0, rUnit (r 0 0 - r 0 1)⟫_ℝ = 0 := by
      rw [rUnit_def, hdiff 0, inner_smul_right, inner_smul_right, hu_orth 0, mul_zero, mul_zero]
    simp only [m, q, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, hu'_norm 0, one_pow,
      hnorm_diff 0, hvv, hru0, inner_neg_left, neg_zero, mul_zero, add_zero]
    have hval : ((1 / 2 : ℝ) * m0 * 1 + 3 * m0 * 1 / (8 * 2 ^ 2) +
        ((1 / 2 : ℝ) * m0 * 1 + 3 * m0 * 1 / (8 * 2 ^ 2))) +
        1 * -1 / (4 * Real.pi * 1 * 2) +
        1 * -1 / (8 * Real.pi * 1 * 2 ^ 2 * 2) * -1 = -119 / (2304 * Real.pi) := by
      dsimp [m0]; field_simp [hpi_ne]; ring
    rw [hval]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hr_ne : r 0 0 ≠ r (Real.pi / 2) 0 := by
    intro heq
    have hc0 := congrArg (fun x : Vec3 ↦ x 0) heq
    simp [r, u, vec3Basis_apply] at hc0
  exact ⟨m, q, 2, 1, r, by norm_num, one_pos, hm_pos, one_ne_zero, by norm_num [q], hsublum, hcf,
    hEL,
    fun t₀ t₁ ↦ darwinMomentum_const_of_eulerLagrange hEL isPreconnected_univ (fun t _ ↦ hcf t)
      (mem_univ t₀) (mem_univ t₁),
    fun t₀ t₁ ↦ darwinAngularMomentum_const_of_eulerLagrange hEL isPreconnected_univ
      (fun t _ ↦ hcf t) (mem_univ t₀) (mem_univ t₁),
    fun t₀ t₁ ↦ darwinEnergy_const_of_eulerLagrange hEL isPreconnected_univ (fun t _ ↦ hcf t)
      (mem_univ t₀) (mem_univ t₁),
    hJ_ne, hE_neg, hr_ne⟩

end Papers.arxiv_2610_38128

end
