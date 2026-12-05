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

public import Papers.arxiv_2610_38128.Defs
public import PaperLib.Geometry.Manifold.JetBundle.OdeSymmetry
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonrelativistic Quasi-Invariance & Relativistic Reduction (Section 3, Eqs. (12)–(19))

Formalization of Section 3 (first half) of A. S. de Castro's
*"From gauge-covariant Noether invariants to electromagnetic velocity-dependent mechanics"*:

* Relativistic canonical 3-momentum `relCanonicalMom3` and its `O(c⁻²)` expansion (Eqs. (12)–(15)).
* `N`-particle Noether–Bessel-Hagen quasi-invariance `IsQuasiInvariantCoord`, conserved charge
  `noetherNBHCharge`, bridges to `Manifold.noetherCurrent` and `TauCeti.noetherCharge`, exact
  4D-to-(3+1) identity `worldlineCharge_eq_coordNBHCharge`, and `c → ∞` reduction (Eqs. (16)–(19)).
-/

public section

noncomputable section

open Filter Function Manifold Set TauCeti
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_38128

/-! ### Private Calculus & Coordinate-Bridge Helpers -/

private lemma fderiv_comp_cle {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (e : E ≃L[ℝ] F) (x : E) :
    fderiv ℝ (f ∘ e) x = (fderiv ℝ f (e x)).comp (e : E →L[ℝ] F) := by
  by_cases hf : DifferentiableAt ℝ f (e x)
  · exact (hf.hasFDerivAt.comp x (e : E →L[ℝ] F).hasFDerivAt).fderiv
  · have hfe : ¬DifferentiableAt ℝ (f ∘ e) x := fun h ↦ hf <| by
      have heq : (f ∘ e) ∘ e.symm = f := funext fun y ↦ by simp
      have h1 := (by simpa using h : DifferentiableAt ℝ (f ∘ e) (e.symm (e x))).comp (e x)
        (e.symm : F →L[ℝ] E).differentiableAt
      rwa [heq] at h1
    rw [fderiv_zero_of_not_differentiableAt hfe, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.zero_comp]

private def vec3Basis (k : Fin 3) : Vec3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single k 1)

private lemma vec3Basis_apply (k i : Fin 3) : vec3Basis k i = if i = k then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> rfl

private lemma hasDerivAt_zero_vec3_of_basis {f : ℝ → Vec3} {t : ℝ}
    (h : ∀ k : Fin 3, HasDerivAt (fun τ ↦ ⟪vec3Basis k, f τ⟫_ℝ) 0 t) : HasDerivAt f 0 t := by
  have hsum : ∀ x : Vec3, (∑ k : Fin 3, ⟪vec3Basis k, x⟫_ℝ • vec3Basis k) = x := fun x ↦ by
    ext i; rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [PiLp.inner_apply, vec3Basis_apply]
  have hs : HasDerivAt (fun τ ↦ ∑ k : Fin 3, ⟪vec3Basis k, f τ⟫_ℝ • vec3Basis k) 0 t := by
    simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (h k).smul_const (vec3Basis k)
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ (hsum (f τ)).symm)

private lemma const_on_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (hd : ∀ t ∈ J, HasDerivAt f 0 t) {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    f t₀ = f t₁ :=
  hJ.is_const_of_deriv_eq_zero hJc
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) h₀ h₁

private lemma deriv_differentiableAt_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ 2 r t) :
    DifferentiableAt ℝ (deriv r) t :=
  ((hr.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (1 : ℝ))

private lemma differentiableAt_update_comp {N : ℕ} {f : Config N → ℝ} {v : Config N}
    (i : Fin N) (hf : DifferentiableAt ℝ f v) :
    DifferentiableAt ℝ (fun u : Vec3 ↦ f (Function.update v i u)) (v i) := by
  let singleCLM : Vec3 →L[ℝ] Config N :=
    ContinuousLinearMap.pi fun j ↦ if j = i then ContinuousLinearMap.id ℝ Vec3 else 0
  have hsingle (j : Fin N) (u : Vec3) : singleCLM u j = if j = i then u else 0 := by
    simp only [singleCLM, ContinuousLinearMap.pi_apply]; split_ifs <;> rfl
  have heq : (Function.update v i : Vec3 → Config N) =
      fun u ↦ (v - singleCLM (v i)) + singleCLM u := by
    funext u; ext j; simp only [Function.update_apply, Pi.add_apply, Pi.sub_apply, hsingle]
    split_ifs with h
    · subst h; abel
    · abel
  have hdu : DifferentiableAt ℝ (Function.update v i) (v i) := by
    rw [heq]; exact (differentiableAt_const _).add singleCLM.differentiableAt
  exact (by simpa only [Function.update_eq_self] using hf :
    DifferentiableAt ℝ f (Function.update v i (v i))).comp (v i) hdu

private lemma gradAt_sub {N : ℕ} (i : Fin N) {f g : Config N → ℝ} {v : Config N}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    gradAt i (fun w ↦ f w - g w) v = gradAt i f v - gradAt i g v := by
  rw [gradAt_def, gradAt_def, gradAt_def]
  exact TauCeti.gradient_sub (differentiableAt_update_comp i hf)
    (differentiableAt_update_comp i hg)

private lemma gradAt_add {N : ℕ} (i : Fin N) {f g : Config N → ℝ} {v : Config N}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) :
    gradAt i (fun w ↦ f w + g w) v = gradAt i f v + gradAt i g v := by
  rw [gradAt_def, gradAt_def, gradAt_def]
  exact TauCeti.gradient_add (differentiableAt_update_comp i hf)
    (differentiableAt_update_comp i hg)

/-! ### 1. Relativistic Canonical 3-Momentum and `O(c⁻²)` Expansion (Eqs. (12)–(15)) -/

/-- Relativistic canonical 3-momentum `Π = γ m v + q A(r, t)` (Eq. (13)). -/
def relCanonicalMom3 (m c q : ℝ) (_φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) : Vec3 :=
  lorentzGamma c v • (m • v) + q • Avec t r

theorem relCanonicalMom3_def (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) :
    relCanonicalMom3 m c q φ Avec t r v = lorentzGamma c v • (m • v) + q • Avec t r := by rfl

@[simp, grind =]
theorem relCanonicalMom3_apply (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) (i : Fin 3) :
    relCanonicalMom3 m c q φ Avec t r v i = lorentzGamma c v * (m * v i) + q * Avec t r i := by
  simp [relCanonicalMom3_def]

private lemma hasFDerivAt_relLagrangian_vel (m c q : ℝ) (φ : ℝ → Vec3 → ℝ)
    (Avec : ℝ → Vec3 → Vec3) (t : ℝ) (r v : Vec3) (hc : 0 < c) (hv : ‖v‖ < c) :
    HasFDerivAt (fun w ↦ relLagrangian m c q φ Avec t r w)
      (innerSL ℝ (relCanonicalMom3 m c q φ Avec t r v)) v := by
  have hsq : HasFDerivAt (fun w : Vec3 ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v :=
    ((TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 0 v).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun δv ↦ by simp [innerSL_apply_apply])
  have hsub : HasFDerivAt (fun w : Vec3 ↦ 1 - ‖w‖ ^ 2 / c ^ 2)
      (-(c ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ v)) v :=
    ((hsq.const_mul (-(c ^ 2)⁻¹)).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp; ring)
  have hpos : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hc 2)]
    exact pow_lt_pow_left₀ hv (norm_nonneg v) (by norm_num)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt v hsub
  have hlin : HasFDerivAt (fun w : Vec3 ↦ q * ⟪w, Avec t r⟫_ℝ) (q • innerSL ℝ (Avec t r)) v :=
    (((innerSL ℝ (Avec t r)).hasFDerivAt (x := v)).const_mul q).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp; rw [real_inner_comm])
  refine ((((hsqrt.const_mul (-m * c ^ 2)).sub_const (q * φ t r)).add hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      dsimp only [Pi.add_apply, Function.comp_def]
      rw [relLagrangian_def])).congr_fderiv (ContinuousLinearMap.ext fun δv ↦ ?_)
  have hc0 : c ≠ 0 := hc.ne'
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, relCanonicalMom3_def,
    lorentzGamma_def, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  field_simp [hc0]

/-- Velocity Fréchet derivative of `relLagrangian` equals pairing with `relCanonicalMom3`
(Eq. (13)). -/
theorem fderiv_vel_relLagrangian (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v δv : Vec3) (hc : 0 < c) (hv : ‖v‖ < c) :
    fderiv ℝ (fun w ↦ relLagrangian m c q φ Avec t r w) v δv =
      ⟪relCanonicalMom3 m c q φ Avec t r v, δv⟫_ℝ := by
  rw [(hasFDerivAt_relLagrangian_vel m c q φ Avec t r v hc hv).fderiv, innerSL_apply_apply]

/-- Velocity gradient of `relLagrangian` equals `relCanonicalMom3` (Eq. (13)). -/
theorem grad_vel_relLagrangian (m c q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) (hc : 0 < c) (hv : ‖v‖ < c) :
    gradient (fun w ↦ relLagrangian m c q φ Avec t r w) v =
      relCanonicalMom3 m c q φ Avec t r v :=
  HasGradientAt.gradient (hasFDerivAt_relLagrangian_vel m c q φ Avec t r v hc hv)

/-- Velocity gradient of `emPotentialU` is `-q A(r, t)` (Eq. (14)). -/
theorem grad_vel_emPotentialU (q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) :
    gradient (fun w ↦ emPotentialU q φ Avec t r w) v = -(q • Avec t r) := by
  refine HasGradientAt.gradient
    (((((innerSL ℝ (Avec t r)).hasFDerivAt (x := v)).const_mul (-q)).const_add
      (q * φ t r)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp; rw [emPotentialU_def, real_inner_comm]; ring) |>.congr_fderiv
      (ContinuousLinearMap.ext fun δv ↦ ?_))
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real]; ring

/-- Exact decomposition `Π = m v - ∂U/∂v + (γ - 1) m v` (Eq. (15)). -/
theorem relCanonicalMom3_eq_sub_grad_emPotentialU (m c q : ℝ) (φ : ℝ → Vec3 → ℝ)
    (Avec : ℝ → Vec3 → Vec3) (t : ℝ) (r v : Vec3) :
    relCanonicalMom3 m c q φ Avec t r v =
      m • v - gradient (fun w ↦ emPotentialU q φ Avec t r w) v +
        (lorentzGamma c v - 1) • (m • v) := by
  rw [relCanonicalMom3_def, grad_vel_emPotentialU, sub_neg_eq_add, sub_smul, one_smul]; abel

private lemma lorentzGamma_sub_one_le {c : ℝ} {v : Vec3} (hc0 : c ≠ 0)
    (hc : 2 * ‖v‖ ^ 2 ≤ c ^ 2) :
    0 ≤ lorentzGamma c v - 1 ∧ lorentzGamma c v - 1 ≤ 2 * ‖v‖ ^ 2 / c ^ 2 := by
  set x := ‖v‖ ^ 2 / c ^ 2
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  have hxhalf : x ≤ 1 / 2 := (div_le_iff₀ hc2).mpr (by linarith)
  set s := Real.sqrt (1 - x)
  have hs2 : s ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hshalf : 1 / 2 < s := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hgam : lorentzGamma c v - 1 = x / (s * (1 + s)) := by
    rw [lorentzGamma_def]; change s⁻¹ - 1 = x / (s * (1 + s))
    have h1s : 1 + s ≠ 0 := by linarith
    have hsne : s ≠ 0 := hs0.ne'
    have hx_eq : x = (1 - s) * (1 + s) := by linarith [hs2]
    rw [hx_eq]; field_simp [hsne, h1s]
  rw [hgam]
  have hden : 1 / 2 ≤ s * (1 + s) := by nlinarith
  refine ⟨div_nonneg (div_nonneg (sq_nonneg _) hc2.le) (mul_nonneg hs0.le (by linarith)), ?_⟩
  rw [div_le_div_iff₀ (mul_pos hs0 (by linarith)) hc2]
  have hx_mul : x * c ^ 2 = ‖v‖ ^ 2 := div_mul_cancel₀ _ hc2.ne'
  nlinarith [sq_nonneg ‖v‖]

/-- Explicit sharp `O(c⁻²)` bound for `Π - (m v - ∂U/∂v)` (Eq. (15)). -/
theorem norm_relCanonicalMom3_sub_nr_le (m q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) (c : ℝ) (hc : 2 * ‖v‖ ^ 2 ≤ c ^ 2) :
    ‖relCanonicalMom3 m c q φ Avec t r v -
        (m • v - gradient (fun w ↦ emPotentialU q φ Avec t r w) v)‖ ≤
      (2 * |m| * ‖v‖ ^ 3) / c ^ 2 := by
  rw [relCanonicalMom3_eq_sub_grad_emPotentialU, add_sub_cancel_left]
  by_cases hc0 : c = 0
  · subst hc0; have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v]); subst hv0; simp
  · obtain ⟨h0, hle⟩ := lorentzGamma_sub_one_le hc0 hc
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    calc (lorentzGamma c v - 1) * (|m| * ‖v‖)
        ≤ (2 * ‖v‖ ^ 2 / c ^ 2) * (|m| * ‖v‖) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (abs_nonneg m) (norm_nonneg v))
      _ = (2 * |m| * ‖v‖ ^ 3) / c ^ 2 := by ring

/-- Asymptotic `O(c⁻²)` error for the relativistic canonical momentum (Eq. (15)). -/
theorem relCanonicalMom3_sub_nr_isBigO (m q : ℝ) (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3)
    (t : ℝ) (r v : Vec3) :
    Asymptotics.IsBigO atTop
      (fun c : ℝ ↦ relCanonicalMom3 m c q φ Avec t r v -
        (m • v - gradient (fun w ↦ emPotentialU q φ Avec t r w) v))
      (fun c : ℝ ↦ c ^ (-2 : ℤ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * |m| * ‖v‖ ^ 3, eventually_atTop.mpr ⟨max 1 (2 * ‖v‖), fun c hc ↦ ?_⟩⟩
  have hc1 : 1 ≤ c := (le_max_left 1 (2 * ‖v‖)).trans hc
  have hcv : 2 * ‖v‖ ≤ c := (le_max_right 1 (2 * ‖v‖)).trans hc
  have hnorm : ‖c ^ (-2 : ℤ)‖ = (c ^ 2)⁻¹ := by
    rw [zpow_neg, Real.norm_eq_abs, abs_inv]; simp [abs_of_pos (by positivity : 0 < c ^ 2)]
  rw [hnorm, ← div_eq_mul_inv]
  exact norm_relCanonicalMom3_sub_nr_le m q φ Avec t r v c (by nlinarith [norm_nonneg v])

/-! ### 2. `N`-Particle Noether–Bessel-Hagen Construction & Relativistic Bridge (Eqs. (16)–(19)) -/

/-- Lift `(ξ, η)` on `ℝ × Config N` to a `PointVectorField (N * 3)`. -/
def toPointVectorField {N : ℕ} (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) :
    PointVectorField (N * 3) where
  xi t x := ξ t ((coordConfig N).symm x)
  eta t x := coordConfig N (η t ((coordConfig N).symm x))

theorem toPointVectorField_def {N : ℕ} (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) :
    toPointVectorField ξ η = ⟨fun t x ↦ ξ t ((coordConfig N).symm x),
      fun t x ↦ coordConfig N (η t ((coordConfig N).symm x))⟩ := by rfl

@[simp, grind =]
theorem toPointVectorField_xi {N : ℕ} (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N)
    (t : ℝ) (x : Fin (N * 3) → ℝ) :
    (toPointVectorField ξ η).xi t x = ξ t ((coordConfig N).symm x) := by rfl

@[simp, grind =]
theorem toPointVectorField_eta {N : ℕ} (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N)
    (t : ℝ) (x : Fin (N * 3) → ℝ) :
    (toPointVectorField ξ η).eta t x = coordConfig N (η t ((coordConfig N).symm x)) := by rfl

/-- Lift `L : ℝ → Config N → Config N → ℝ` to jet coordinates `ℝ × (Fin (N * 3) → ℝ)²`. -/
def toJetLagrangian {N : ℕ} (L : ℝ → Config N → Config N → ℝ) :
    ℝ × (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ) → ℝ :=
  fun p ↦ L p.1 ((coordConfig N).symm p.2.1) ((coordConfig N).symm p.2.2)

theorem toJetLagrangian_def {N : ℕ} (L : ℝ → Config N → Config N → ℝ) :
    toJetLagrangian L =
      fun p ↦ L p.1 ((coordConfig N).symm p.2.1) ((coordConfig N).symm p.2.2) := by rfl

theorem toJetLagrangian_apply {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (p : ℝ × (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) :
    toJetLagrangian L p = L p.1 ((coordConfig N).symm p.2.1) ((coordConfig N).symm p.2.2) := by rfl

/-- Lift boundary gauge term `B : ℝ → Config N → ℝ` to `ℝ × (Fin (N * 3) → ℝ)`. -/
def toJetBoundary {N : ℕ} (B : ℝ → Config N → ℝ) : ℝ × (Fin (N * 3) → ℝ) → ℝ :=
  fun p ↦ B p.1 ((coordConfig N).symm p.2)

theorem toJetBoundary_def {N : ℕ} (B : ℝ → Config N → ℝ) :
    toJetBoundary B = fun p ↦ B p.1 ((coordConfig N).symm p.2) := by rfl

theorem toJetBoundary_apply {N : ℕ} (B : ℝ → Config N → ℝ) (p : ℝ × (Fin (N * 3) → ℝ)) :
    toJetBoundary B p = B p.1 ((coordConfig N).symm p.2) := by rfl

/-- Coordinate-space quasi-invariance predicate `δL + L d(δt)/dt = dB/dt` on an open nonempty
domain `Ω` (Eq. (17)). -/
def IsQuasiInvariantCoord {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) (B : ℝ → Config N → ℝ)
    (Ω : Set (ℝ × Config N × Config N)) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧
    ∀ t : ℝ, ∀ r v : Config N, (t, r, v) ∈ Ω →
      DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v) ∧
      DifferentiableAt ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) ∧
      DifferentiableAt ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) ∧
      DifferentiableAt ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) ∧
      fderiv ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v)
          (ξ t r, η t r,
            fderiv ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) (1, v) -
              (fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v)) • v) +
        fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v) * L t r v =
      fderiv ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) (1, v)

theorem isQuasiInvariantCoord_def {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) (B : ℝ → Config N → ℝ)
    (Ω : Set (ℝ × Config N × Config N)) :
    IsQuasiInvariantCoord L ξ η B Ω ↔
      IsOpen Ω ∧ Ω.Nonempty ∧
        ∀ t : ℝ, ∀ r v : Config N, (t, r, v) ∈ Ω →
          DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v) ∧
          DifferentiableAt ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) ∧
          DifferentiableAt ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) ∧
          DifferentiableAt ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) ∧
          fderiv ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v)
              (ξ t r, η t r,
                fderiv ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) (1, v) -
                  (fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v)) • v) +
            fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v) * L t r v =
          fderiv ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) (1, v) := Iff.rfl

theorem isQuasiInvariantCoord_iff {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) (B : ℝ → Config N → ℝ)
    (Ω : Set (ℝ × Config N × Config N)) :
    IsQuasiInvariantCoord L ξ η B Ω ↔
      IsOpen Ω ∧ Ω.Nonempty ∧
        ∀ t : ℝ, ∀ r v : Config N, (t, r, v) ∈ Ω →
          DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v) ∧
          DifferentiableAt ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) ∧
          DifferentiableAt ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) ∧
          DifferentiableAt ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) ∧
          fderiv ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v)
              (ξ t r, η t r,
                fderiv ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) (1, v) -
                  (fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v)) • v) +
            fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v) * L t r v =
          fderiv ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) (1, v) := Iff.rfl

private def baseEquiv (N : ℕ) : (ℝ × Config N) ≃L[ℝ] (ℝ × (Fin (N * 3) → ℝ)) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (coordConfig N)

private def jetEquiv (N : ℕ) :
    (ℝ × Config N × Config N) ≃L[ℝ] (ℝ × (Fin (N * 3) → ℝ) × (Fin (N * 3) → ℝ)) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((coordConfig N).prodCongr (coordConfig N))

private lemma totalDeriv1_toJetBoundary {N : ℕ} (B : ℝ → Config N → ℝ) (t : ℝ) (r v : Config N) :
    totalDeriv1 (toJetBoundary B) t (coordConfig N r) (coordConfig N v) =
      fderiv ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) (1, v) := by
  rw [totalDeriv1_def]
  have hcomp : (fun p : ℝ × Config N ↦ B p.1 p.2) = toJetBoundary B ∘ baseEquiv N :=
    funext fun p ↦ by simp [baseEquiv, toJetBoundary_apply]
  rw [hcomp, fderiv_comp_cle (toJetBoundary B) (baseEquiv N) (t, r)]; rfl

private lemma totalDeriv1_toPointVectorField_xi {N : ℕ} (ξ : ℝ → Config N → ℝ)
    (η : ℝ → Config N → Config N) (t : ℝ) (r v : Config N) :
    totalDeriv1 (fun p ↦ (toPointVectorField ξ η).xi p.1 p.2) t (coordConfig N r)
        (coordConfig N v) =
      fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v) := by
  rw [totalDeriv1_def]
  have hcomp : (fun p : ℝ × Config N ↦ ξ p.1 p.2) =
      (fun p : ℝ × (Fin (N * 3) → ℝ) ↦ (toPointVectorField ξ η).xi p.1 p.2) ∘ baseEquiv N :=
    funext fun p ↦ by simp [baseEquiv]
  rw [hcomp, fderiv_comp_cle _ (baseEquiv N) (t, r)]; rfl

private lemma prolong1Coeff_toPointVectorField {N : ℕ} (ξ : ℝ → Config N → ℝ)
    (η : ℝ → Config N → Config N) (t : ℝ) (r v : Config N)
    (hη : DifferentiableAt ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r)) :
    (toPointVectorField ξ η).prolong1Coeff t (coordConfig N r) (coordConfig N v) =
      coordConfig N
        (fderiv ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) (1, v) -
          (fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v)) • v) := by
  funext ν
  rw [PointVectorField.prolong1Coeff_def, totalDeriv1_toPointVectorField_xi]
  let prν : Config N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ν).comp
      (coordConfig N).toContinuousLinearMap
  have hcomp : (fun p : ℝ × (Fin (N * 3) → ℝ) ↦ (toPointVectorField ξ η).eta p.1 p.2 ν) =
      (prν ∘ fun p : ℝ × Config N ↦ η p.1 p.2) ∘ (baseEquiv N).symm :=
    funext fun p ↦ by simp [prν, baseEquiv]
  have hpt : (baseEquiv N).symm (t, coordConfig N r) = (t, r) := by simp [baseEquiv]
  have hη' : HasFDerivAt (fun p : ℝ × Config N ↦ η p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r))
      ((baseEquiv N).symm (t, coordConfig N r)) := by rw [hpt]; exact hη.hasFDerivAt
  have hd : HasFDerivAt
      (fun p : ℝ × (Fin (N * 3) → ℝ) ↦ (toPointVectorField ξ η).eta p.1 p.2 ν)
      ((prν.comp (fderiv ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r))).comp
        (baseEquiv N).symm.toContinuousLinearMap) (t, coordConfig N r) := by
    rw [hcomp]
    exact (prν.hasFDerivAt.comp _ hη').comp (t, coordConfig N r)
      (baseEquiv N).symm.toContinuousLinearMap.hasFDerivAt
  rw [totalDeriv1_def, hd.fderiv]; simp [prν, baseEquiv]; ring

/-- Bridge between coordinate quasi-invariance `IsQuasiInvariantCoord` and
`Manifold.IsNoetherPointSymmetryOn U`. -/
theorem isQuasiInvariantCoord_iff_isNoetherPointSymmetryOn {N : ℕ}
    (L : ℝ → Config N → Config N → ℝ) (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N)
    (B : ℝ → Config N → ℝ) (U : Set (Fin (N * 3) → ℝ)) (hU : IsOpen U) (hUne : U.Nonempty)
    (hL : ∀ t : ℝ, ∀ r v : Config N, coordConfig N r ∈ U →
      DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v))
    (hξ : ∀ t : ℝ, ∀ r : Config N, coordConfig N r ∈ U →
      DifferentiableAt ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r))
    (hη : ∀ t : ℝ, ∀ r : Config N, coordConfig N r ∈ U →
      DifferentiableAt ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r))
    (hB : ∀ t : ℝ, ∀ r : Config N, coordConfig N r ∈ U →
      DifferentiableAt ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r)) :
    IsQuasiInvariantCoord L ξ η B { p : ℝ × Config N × Config N | coordConfig N p.2.1 ∈ U } ↔
      IsNoetherPointSymmetryOn U (toPointVectorField ξ η) (toJetLagrangian L)
        (toJetBoundary B) := by
  rw [isQuasiInvariantCoord_iff, isNoetherPointSymmetryOn_iff]
  have hLcomp : (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) =
      toJetLagrangian L ∘ jetEquiv N :=
    funext fun p ↦ by simp [jetEquiv, toJetLagrangian_apply]
  have hStep (t : ℝ) (r v : Config N)
      (hηtr : DifferentiableAt ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r)) :
      (fderiv ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (t, r, v)
          (ξ t r, η t r,
            fderiv ℝ (fun p : ℝ × Config N ↦ η p.1 p.2) (t, r) (1, v) -
              (fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v)) • v) +
        fderiv ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2) (t, r) (1, v) * L t r v =
      fderiv ℝ (fun p : ℝ × Config N ↦ B p.1 p.2) (t, r) (1, v)) ↔
      ((toPointVectorField ξ η).prolong1Action (toJetLagrangian L) t (coordConfig N r)
          (coordConfig N v) +
        totalDeriv1 (fun p ↦ (toPointVectorField ξ η).xi p.1 p.2) t (coordConfig N r)
          (coordConfig N v) * toJetLagrangian L (t, coordConfig N r, coordConfig N v) =
      totalDeriv1 (toJetBoundary B) t (coordConfig N r) (coordConfig N v)) := by
    rw [PointVectorField.prolong1Action_def, prolong1Coeff_toPointVectorField ξ η t r v hηtr,
      totalDeriv1_toPointVectorField_xi, totalDeriv1_toJetBoundary, hLcomp,
      fderiv_comp_cle (toJetLagrangian L) (jetEquiv N) (t, r, v)]
    simp [jetEquiv, toJetLagrangian_apply]
  have hΩopen : IsOpen { p : ℝ × Config N × Config N | coordConfig N p.2.1 ∈ U } :=
    hU.preimage ((coordConfig N).continuous.comp (continuous_fst.comp continuous_snd))
  have hΩne : { p : ℝ × Config N × Config N | coordConfig N p.2.1 ∈ U }.Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    exact ⟨(0, (coordConfig N).symm x, 0), by simpa using hx⟩
  refine ⟨fun h t x hx w ↦ ?_, fun h ↦ ⟨hΩopen, hΩne, fun t r v hmem ↦ ?_⟩⟩
  · obtain ⟨-, -, hp⟩ := h
    have hmem : (t, (coordConfig N).symm x, (coordConfig N).symm w) ∈
        { p : ℝ × Config N × Config N | coordConfig N p.2.1 ∈ U } := by simpa using hx
    obtain ⟨_, _, hηtr, _, hpde⟩ := hp t ((coordConfig N).symm x) ((coordConfig N).symm w) hmem
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (hStep t ((coordConfig N).symm x) ((coordConfig N).symm w) hηtr).mp hpde
  · refine ⟨hL t r v hmem, hξ t r hmem, hη t r hmem, hB t r hmem, ?_⟩
    exact (hStep t r v (hη t r hmem)).mpr (h t (coordConfig N r) hmem (coordConfig N v))

/-- Noether–Bessel-Hagen conserved charge `C_X^{NR}` (Eq. (18)). -/
def noetherNBHCharge {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) (B : ℝ → Config N → ℝ)
    (t : ℝ) (r v : Config N) : ℝ :=
  (∑ i : Fin N, ⟪gradAt i (fun w ↦ L t r w) v, η t r i - ξ t r • v i⟫_ℝ) +
    ξ t r * L t r v - B t r

theorem noetherNBHCharge_def {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) (B : ℝ → Config N → ℝ)
    (t : ℝ) (r v : Config N) :
    noetherNBHCharge L ξ η B t r v =
      (∑ i : Fin N, ⟪gradAt i (fun w ↦ L t r w) v, η t r i - ξ t r • v i⟫_ℝ) +
        ξ t r * L t r v - B t r := by rfl

/-- Equivalence between `noetherNBHCharge` and `Manifold.noetherCurrent`. -/
theorem noetherNBHCharge_eq_noetherCurrent {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) (B : ℝ → Config N → ℝ)
    (t : ℝ) (r v : Config N) (hLv : DifferentiableAt ℝ (fun w ↦ L t r w) v) :
    noetherNBHCharge L ξ η B t r v =
      noetherCurrent (toJetLagrangian L) (toPointVectorField ξ η) (toJetBoundary B) t
        (coordConfig N r) (coordConfig N v) := by
  rw [noetherNBHCharge_def, noetherCurrent_def, toJetLagrangian_apply, toPointVectorField_xi,
    toPointVectorField_eta, toJetBoundary_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  have hcomp : (fun w ↦ L t r w) =
      (fun w' : Fin (N * 3) → ℝ ↦ toJetLagrangian L (t, coordConfig N r, w')) ∘ coordConfig N :=
    funext fun w ↦ by simp [toJetLagrangian_apply]
  have hfderiv : fderiv ℝ (fun w ↦ L t r w) v (η t r - ξ t r • v) =
      fderiv ℝ (fun w' ↦ toJetLagrangian L (t, coordConfig N r, w')) (coordConfig N v)
        (coordConfig N (η t r) - ξ t r • coordConfig N v) := by
    rw [hcomp, fderiv_comp_cle _ (coordConfig N) v]; simp [map_sub, map_smul]
  rw [← hfderiv, fderiv_config_eq_sum_inner_gradAt hLv]
  simp only [Pi.sub_apply, Pi.smul_apply]; ring

/-- Bridge between `noetherNBHCharge` (with `ξ t r = 0`) and `TauCeti.noetherCharge`. -/
theorem noetherNBHCharge_eq_tauCeti_noetherCharge {N : ℕ} (L : ℝ → Config N → Config N → ℝ)
    (ξ : ℝ → Config N → ℝ) (η : ℝ → Config N → Config N) (B : ℝ → Config N → ℝ)
    (t : ℝ) (r v : Config N) (hLv : DifferentiableAt ℝ (fun w ↦ L t r w) v)
    (hξ : ξ t r = 0) :
    noetherNBHCharge L ξ η B t r v =
      TauCeti.noetherCharge (fun s qv ↦ L s qv.1 qv.2) (fun p ↦ η p.1 p.2)
        (fun p ↦ B p.1 p.2) t (r, v) := by
  rw [noetherNBHCharge_def, TauCeti.noetherCharge_apply, fderiv_config_eq_sum_inner_gradAt hLv, hξ]
  simp

private lemma deriv_coordConfig_eventuallyEq {N : ℕ} {r : ℝ → Config N} {J : Set ℝ}
    (hJ : IsOpen J) (hr2 : ContDiffOn ℝ 2 r J) {t : ℝ} (ht : t ∈ J) :
    deriv (fun τ ↦ coordConfig N (r τ)) =ᶠ[𝓝 t] fun τ ↦ coordConfig N (deriv r τ) := by
  filter_upwards [hJ.mem_nhds ht] with τ hτ
  have hdτ := (hr2.contDiffAt (hJ.mem_nhds hτ)).differentiableAt (by norm_num)
  exact ((coordConfig N).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hdτ.hasDerivAt).deriv

private lemma isCoordEulerLagrange_toJet {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {r : ℝ → Config N} {J : Set ℝ} (hEL : IsCoordEulerLagrange L r J) {t : ℝ} (ht : t ∈ J) :
    DifferentiableAt ℝ (fun τ ↦ coordConfig N (r τ)) t ∧
    DifferentiableAt ℝ (deriv (fun τ ↦ coordConfig N (r τ))) t ∧
    HasDerivAt (fun τ ↦ fderiv ℝ (fun w ↦ toJetLagrangian L (τ, coordConfig N (r τ), w))
      (deriv (fun τ ↦ coordConfig N (r τ)) τ))
      (fderiv ℝ (fun y ↦ toJetLagrangian L (t, y, deriv (fun τ ↦ coordConfig N (r τ)) t))
        (coordConfig N (r t))) t := by
  rcases (isCoordEulerLagrange_def L r J).mp hEL with ⟨hJ, hr2, hELt⟩
  have hrc := hr2.contDiffAt (hJ.mem_nhds ht)
  have hev := deriv_coordConfig_eventuallyEq hJ hr2 ht
  have hγ : DifferentiableAt ℝ (fun τ ↦ coordConfig N (r τ)) t :=
    ((coordConfig N).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hrc.differentiableAt (by norm_num)).hasDerivAt).differentiableAt
  have hγ' : DifferentiableAt ℝ (deriv (fun τ ↦ coordConfig N (r τ))) t :=
    DifferentiableAt.congr_of_eventuallyEq
      ((coordConfig N).toContinuousLinearMap.differentiableAt.comp t
        (deriv_differentiableAt_of_contDiffAt_two hrc)) hev
  refine ⟨hγ, hγ', ?_⟩
  let postSymm := (ContinuousLinearMap.compL ℝ (Fin (N * 3) → ℝ) (Config N) ℝ).flip
    (coordConfig N).symm.toContinuousLinearMap
  have hEL_jet := postSymm.hasFDerivAt.comp_hasDerivAt t (hELt t ht)
  have hEq1 : (fun τ ↦ postSymm (fderiv ℝ (fun w ↦ L τ (r τ) w) (deriv r τ))) =ᶠ[𝓝 t]
      fun τ ↦ fderiv ℝ (fun w ↦ toJetLagrangian L (τ, coordConfig N (r τ), w))
        (deriv (fun τ ↦ coordConfig N (r τ)) τ) := by
    filter_upwards [hev] with τ hτ
    have hcomp : (fun w ↦ toJetLagrangian L (τ, coordConfig N (r τ), w)) =
        (fun w' ↦ L τ (r τ) w') ∘ (coordConfig N).symm :=
      funext fun w ↦ by simp [toJetLagrangian_apply]
    rw [hτ, hcomp, fderiv_comp_cle _ (coordConfig N).symm (coordConfig N (deriv r τ))]
    simp [postSymm]
  have hEq2 : postSymm (fderiv ℝ (fun y ↦ L t y (deriv r t)) (r t)) =
      fderiv ℝ (fun y ↦ toJetLagrangian L (t, y, deriv (fun τ ↦ coordConfig N (r τ)) t))
        (coordConfig N (r t)) := by
    have hcomp : (fun y ↦ toJetLagrangian L (t, y, deriv (fun τ ↦ coordConfig N (r τ)) t)) =
        (fun y' ↦ L t y' (deriv r t)) ∘ (coordConfig N).symm :=
      funext fun y ↦ by simp [toJetLagrangian_apply, hev.self_of_nhds]
    rw [hcomp, fderiv_comp_cle _ (coordConfig N).symm (coordConfig N (r t))]; simp [postSymm]
  rw [hEq2] at hEL_jet; exact hEL_jet.congr_of_eventuallyEq hEq1.symm

/-- Pointwise conservation (`d/dt C_X^{NR} = 0`) along any coordinate Euler–Lagrange curve. -/
theorem hasDerivAt_noetherNBHCharge_eq_zero {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {ξ : ℝ → Config N → ℝ} {η : ℝ → Config N → Config N} {B : ℝ → Config N → ℝ}
    {r : ℝ → Config N} {J : Set ℝ} {Ω : Set (ℝ × Config N × Config N)} {t : ℝ}
    (hEL : IsCoordEulerLagrange L r J) (ht : t ∈ J) (hsym : IsQuasiInvariantCoord L ξ η B Ω)
    (hmem : (t, r t, deriv r t) ∈ Ω) :
    HasDerivAt (fun τ ↦ noetherNBHCharge L ξ η B τ (r τ) (deriv r τ)) 0 t := by
  have hJ := ((isCoordEulerLagrange_def L r J).mp hEL).1
  have hr2 := ((isCoordEulerLagrange_def L r J).mp hEL).2.1
  obtain ⟨hΩ, -, hsym_pt⟩ := (isQuasiInvariantCoord_iff L ξ η B Ω).mp hsym
  obtain ⟨hLt, hξt, hηt, hBt, hpde⟩ := hsym_pt t (r t) (deriv r t) hmem
  obtain ⟨hγ, hγ', hEL_jet⟩ := isCoordEulerLagrange_toJet hEL ht
  have hev_der := deriv_coordConfig_eventuallyEq hJ hr2 ht
  have hpt_jet : (jetEquiv N).symm (t, coordConfig N (r t),
      deriv (fun τ ↦ coordConfig N (r τ)) t) = (t, r t, deriv r t) := by
    rw [hev_der.self_of_nhds]; simp [jetEquiv]
  have hpt_base : (baseEquiv N).symm (t, coordConfig N (r t)) = (t, r t) := by simp [baseEquiv]
  have hLt_jet : DifferentiableAt ℝ (toJetLagrangian L)
      (t, coordConfig N (r t), deriv (fun τ ↦ coordConfig N (r τ)) t) := by
    have hcomp : toJetLagrangian L =
        (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) ∘ (jetEquiv N).symm :=
      funext fun p ↦ by simp [jetEquiv, toJetLagrangian_apply]
    have hL' : DifferentiableAt ℝ (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2)
        ((jetEquiv N).symm (t, coordConfig N (r t), deriv (fun τ ↦ coordConfig N (r τ)) t)) := by
      rw [hpt_jet]; exact hLt
    rw [hcomp]; exact hL'.comp _ (jetEquiv N).symm.toContinuousLinearMap.differentiableAt
  have hξ_jet : DifferentiableAt ℝ
      (fun p ↦ (toPointVectorField ξ η).xi p.1 p.2) (t, coordConfig N (r t)) := by
    have hcomp : (fun p : ℝ × (Fin (N * 3) → ℝ) ↦ (toPointVectorField ξ η).xi p.1 p.2) =
        (fun p : ℝ × Config N ↦ ξ p.1 p.2) ∘ (baseEquiv N).symm :=
      funext fun p ↦ by simp [baseEquiv]
    have hξ' : DifferentiableAt ℝ (fun p : ℝ × Config N ↦ ξ p.1 p.2)
        ((baseEquiv N).symm (t, coordConfig N (r t))) := by rw [hpt_base]; exact hξt
    rw [hcomp]; exact hξ'.comp _ (baseEquiv N).symm.toContinuousLinearMap.differentiableAt
  have hη_jet : DifferentiableAt ℝ
      (fun p ↦ (toPointVectorField ξ η).eta p.1 p.2) (t, coordConfig N (r t)) := by
    have hcomp : (fun p : ℝ × (Fin (N * 3) → ℝ) ↦ (toPointVectorField ξ η).eta p.1 p.2) =
        (coordConfig N).toContinuousLinearMap ∘ (fun p : ℝ × Config N ↦ η p.1 p.2) ∘
          (baseEquiv N).symm := funext fun p ↦ by simp [baseEquiv]
    have hη' : DifferentiableAt ℝ (fun p : ℝ × Config N ↦ η p.1 p.2)
        ((baseEquiv N).symm (t, coordConfig N (r t))) := by rw [hpt_base]; exact hηt
    rw [hcomp]; exact (coordConfig N).toContinuousLinearMap.differentiableAt.comp _
      (hη'.comp _ (baseEquiv N).symm.toContinuousLinearMap.differentiableAt)
  have hB_jet : DifferentiableAt ℝ (toJetBoundary B) (t, coordConfig N (r t)) := by
    have hcomp : toJetBoundary B = (fun p : ℝ × Config N ↦ B p.1 p.2) ∘ (baseEquiv N).symm :=
      funext fun p ↦ by simp [baseEquiv, toJetBoundary_apply]
    have hB' : DifferentiableAt ℝ (fun p : ℝ × Config N ↦ B p.1 p.2)
        ((baseEquiv N).symm (t, coordConfig N (r t))) := by rw [hpt_base]; exact hBt
    rw [hcomp]; exact hB'.comp _ (baseEquiv N).symm.toContinuousLinearMap.differentiableAt
  have hcond :
      (toPointVectorField ξ η).prolong1Action (toJetLagrangian L) t (coordConfig N (r t))
          (deriv (fun τ ↦ coordConfig N (r τ)) t) +
        totalDeriv1 (fun p ↦ (toPointVectorField ξ η).xi p.1 p.2) t (coordConfig N (r t))
          (deriv (fun τ ↦ coordConfig N (r τ)) t) *
          toJetLagrangian L (t, coordConfig N (r t),
            deriv (fun τ ↦ coordConfig N (r τ)) t) =
      totalDeriv1 (toJetBoundary B) t (coordConfig N (r t))
        (deriv (fun τ ↦ coordConfig N (r τ)) t) := by
    have hLcomp : (fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) =
        toJetLagrangian L ∘ jetEquiv N :=
      funext fun p ↦ by simp [jetEquiv, toJetLagrangian_apply]
    rw [hev_der.self_of_nhds, PointVectorField.prolong1Action_def,
      prolong1Coeff_toPointVectorField ξ η t (r t) (deriv r t) hηt,
      totalDeriv1_toPointVectorField_xi, totalDeriv1_toJetBoundary]
    rw [hLcomp, fderiv_comp_cle (toJetLagrangian L) (jetEquiv N) (t, r t, deriv r t)] at hpde
    simpa [jetEquiv, toJetLagrangian_apply] using hpde
  have hrc := hr2.contDiffAt (hJ.mem_nhds ht)
  have hcont : ContinuousAt (fun τ ↦ (τ, r τ, deriv r τ)) t :=
    continuousAt_id.prodMk ((hrc.differentiableAt (by norm_num)).continuousAt.prodMk
      (deriv_differentiableAt_of_contDiffAt_two hrc).continuousAt)
  have hev_mem : ∀ᶠ τ in 𝓝 t, (τ, r τ, deriv r τ) ∈ Ω :=
    hcont.eventually (hΩ.mem_nhds hmem)
  refine (Manifold.hasDerivAt_noetherCurrent_eq_zero hγ hγ' hEL_jet hLt_jet hξ_jet hη_jet
    hB_jet hcond).congr_of_eventuallyEq ?_
  filter_upwards [hev_mem, hev_der] with τ hτΩ hderτ
  have hw : DifferentiableAt ℝ (fun w : Config N ↦ (τ, r τ, w)) (deriv r τ) :=
    (differentiableAt_const τ).prodMk ((differentiableAt_const (r τ)).prodMk differentiableAt_id)
  have hLv : DifferentiableAt ℝ (fun w ↦ L τ (r τ) w) (deriv r τ) :=
    DifferentiableAt.comp (f := fun w : Config N ↦ (τ, r τ, w))
      (g := fun p : ℝ × Config N × Config N ↦ L p.1 p.2.1 p.2.2) (deriv r τ)
      (hsym_pt τ (r τ) (deriv r τ) hτΩ).1 hw
  rw [hderτ, ← noetherNBHCharge_eq_noetherCurrent L ξ η B τ (r τ) (deriv r τ) hLv]

/-- Global conservation of `noetherNBHCharge` on a preconnected Euler–Lagrange domain. -/
theorem noetherNBHCharge_const_of_eulerLagrange {N : ℕ} {L : ℝ → Config N → Config N → ℝ}
    {ξ : ℝ → Config N → ℝ} {η : ℝ → Config N → Config N} {B : ℝ → Config N → ℝ}
    {r : ℝ → Config N} {J : Set ℝ} {Ω : Set (ℝ × Config N × Config N)}
    (hEL : IsCoordEulerLagrange L r J) (hJc : IsPreconnected J)
    (hsym : IsQuasiInvariantCoord L ξ η B Ω) (hmem : ∀ τ ∈ J, (τ, r τ, deriv r τ) ∈ Ω)
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    noetherNBHCharge L ξ η B t₀ (r t₀) (deriv r t₀) =
      noetherNBHCharge L ξ η B t₁ (r t₁) (deriv r t₁) :=
  const_on_of_hasDerivAt_zero ((isCoordEulerLagrange_def L r J).mp hEL).1 hJc
    (fun t ht ↦ hasDerivAt_noetherNBHCharge_eq_zero hEL ht hsym (hmem t ht)) h₀ h₁

/-- Electromagnetic boundary term `B_X = ∑ q_i χ_X(r_i, t)` (Eq. (19)). -/
def emBoundaryTerm {N : ℕ} (q : Fin N → ℝ) (χ : ℝ → Vec3 → ℝ) (t : ℝ) (r : Config N) : ℝ :=
  ∑ i : Fin N, q i * χ t (r i)

theorem emBoundaryTerm_def {N : ℕ} (q : Fin N → ℝ) (χ : ℝ → Vec3 → ℝ) (t : ℝ) (r : Config N) :
    emBoundaryTerm q χ t r = ∑ i : Fin N, q i * χ t (r i) := by rfl

/-- Exact 4D-to-(3+1) worldline-to-NBH charge identity (Eqs. (10), (18), (19)). -/
theorem worldlineCharge_eq_coordNBHCharge (m c q ξ χ : ℝ)
    (φ : ℝ → Vec3 → ℝ) (Avec : ℝ → Vec3 → Vec3) (t : ℝ) (r v η : Vec3)
    (hc : 0 < c) (hv : ‖v‖ < c) :
    -lorentzGamma c v * m * c ^ 2 * ξ + lorentzGamma c v * m * ⟪v, η⟫_ℝ +
        (-q * φ t r * ξ + q * ⟪Avec t r, η⟫_ℝ) - q * χ =
      ⟪relCanonicalMom3 m c q φ Avec t r v, η - ξ • v⟫_ℝ +
        ξ * relLagrangian m c q φ Avec t r v - q * χ := by
  have hpos : 0 < 1 - ‖v‖ ^ 2 / c ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hc 2)]
    exact pow_lt_pow_left₀ hv (norm_nonneg v) (by norm_num)
  set s := Real.sqrt (1 - ‖v‖ ^ 2 / c ^ 2)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs2 : s ^ 2 = 1 - ‖v‖ ^ 2 / c ^ 2 := Real.sq_sqrt hpos.le
  have hc0 : c ≠ 0 := hc.ne'
  have hrel : ‖v‖ ^ 2 + c ^ 2 * s ^ 2 = c ^ 2 := by rw [hs2]; field_simp [hc0]; ring
  simp only [relCanonicalMom3_def, relLagrangian_def, lorentzGamma_def, inner_add_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, real_inner_comm (Avec t r) v]
  have hkey : -s⁻¹ * m * c ^ 2 * ξ = -s⁻¹ * (ξ * (m * ‖v‖ ^ 2)) + ξ * (-m * c ^ 2 * s) := by
    apply mul_left_cancel₀ hs0
    have hmul : s * (-s⁻¹ * m * c ^ 2 * ξ) = -(m * c ^ 2 * ξ) := by
      calc s * (-s⁻¹ * m * c ^ 2 * ξ) = -(s * s⁻¹) * (m * c ^ 2 * ξ) := by ring
        _ = -(m * c ^ 2 * ξ) := by rw [mul_inv_cancel₀ hs0]; ring
    have hrhs : s * (-s⁻¹ * (ξ * (m * ‖v‖ ^ 2)) + ξ * (-m * c ^ 2 * s)) =
        -(ξ * (m * ‖v‖ ^ 2)) - ξ * (m * c ^ 2 * s ^ 2) := by
      calc s * (-s⁻¹ * (ξ * (m * ‖v‖ ^ 2)) + ξ * (-m * c ^ 2 * s))
          = -(s * s⁻¹) * (ξ * (m * ‖v‖ ^ 2)) - ξ * (m * c ^ 2 * s ^ 2) := by ring
        _ = -(ξ * (m * ‖v‖ ^ 2)) - ξ * (m * c ^ 2 * s ^ 2) := by rw [mul_inv_cancel₀ hs0]; ring
    rw [hmul, hrhs]
    linear_combination m * ξ * hrel
  linear_combination hkey

/-- Low-velocity `c → ∞` limit of `noetherNBHCharge` for the relativistic Lagrangian
(Eq. (19)). -/
theorem tendsto_noetherNBHCharge_relLagrangian (m q : ℝ) (φ : ℝ → Vec3 → ℝ)
    (Avec : ℝ → Vec3 → Vec3) (ξ : ℝ → Config 1 → ℝ) (η : ℝ → Config 1 → Config 1)
    (χ : ℝ → Vec3 → ℝ) (t : ℝ) (r v : Config 1) :
    Filter.Tendsto
      (fun c ↦ noetherNBHCharge
        (fun t' r' v' ↦ relLagrangian m c q φ Avec t' (r' 0) (v' 0) + m * c ^ 2)
        ξ η (emBoundaryTerm (fun _ ↦ q) χ) t r v)
      atTop
      (𝓝 (noetherNBHCharge
        (fun t' r' v' ↦ (1 / 2 : ℝ) * m * ‖v' 0‖ ^ 2 - q * φ t' (r' 0) +
          q * ⟪v' 0, Avec t' (r' 0)⟫_ℝ)
        ξ η (emBoundaryTerm (fun _ ↦ q) χ) t r v)) := by
  have hdiv : Tendsto (fun c : ℝ ↦ ‖v 0‖ ^ 2 / c ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)
  have hsqrt : Tendsto (fun c : ℝ ↦ Real.sqrt (1 - ‖v 0‖ ^ 2 / c ^ 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
  have hgam : Tendsto (fun c : ℝ ↦ lorentzGamma c (v 0)) atTop (𝓝 1) := by
    simp_rw [lorentzGamma_def]; simpa using hsqrt.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hmom : Tendsto (fun c : ℝ ↦ relCanonicalMom3 m c q φ Avec t (r 0) (v 0)) atTop
      (𝓝 (m • v 0 + q • Avec t (r 0))) := by
    simp_rw [relCanonicalMom3_def]; simpa using (hgam.smul_const (m • v 0)).add tendsto_const_nhds
  have hL : Tendsto (fun c : ℝ ↦ relLagrangian m c q φ Avec t (r 0) (v 0) + m * c ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * m * ‖v 0‖ ^ 2 - q * φ t (r 0) + q * ⟪v 0, Avec t (r 0)⟫_ℝ)) := by
    have hkin : Tendsto
        (fun c : ℝ ↦ m * ‖v 0‖ ^ 2 / (1 + Real.sqrt (1 - ‖v 0‖ ^ 2 / c ^ 2)))
        atTop (𝓝 ((1 / 2 : ℝ) * m * ‖v 0‖ ^ 2)) := by
      have h2 : Tendsto (fun c : ℝ ↦ 1 + Real.sqrt (1 - ‖v 0‖ ^ 2 / c ^ 2)) atTop (𝓝 2) := by
        simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hsqrt
      convert (tendsto_const_nhds (x := m * ‖v 0‖ ^ 2)).div h2 (by norm_num : (2 : ℝ) ≠ 0) using 1
      ring
    refine ((hkin.sub_const (q * φ t (r 0))).add tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 ‖v 0‖)] with c hc
    have hc0 : 0 < c := (le_max_left 0 ‖v 0‖).trans_lt hc
    have hpos : 0 < 1 - ‖v 0‖ ^ 2 / c ^ 2 := by
      rw [sub_pos, div_lt_one (pow_pos hc0 2)]
      exact pow_lt_pow_left₀ ((le_max_right 0 ‖v 0‖).trans_lt hc) (norm_nonneg _) (by norm_num)
    set s := Real.sqrt (1 - ‖v 0‖ ^ 2 / c ^ 2)
    have hs2 : s ^ 2 = 1 - ‖v 0‖ ^ 2 / c ^ 2 := Real.sq_sqrt hpos.le
    have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖v 0‖ ^ 2 / c ^ 2)]
    have hcne := hc0.ne'
    have hdiff : m * ‖v 0‖ ^ 2 / (1 + s) = -m * c ^ 2 * s + m * c ^ 2 := by
      field_simp [h1s, hcne]
      have : m * ‖v 0‖ ^ 2 = m * c ^ 2 * (1 - s ^ 2) := by rw [hs2]; field_simp [hcne]; ring
      linarith
    rw [relLagrangian_def]; linarith
  have hgrad_nr : gradAt 0
      (fun w : Config 1 ↦ (1 / 2 : ℝ) * m * ‖w 0‖ ^ 2 - q * φ t (r 0) +
        q * ⟪w 0, Avec t (r 0)⟫_ℝ) v =
      m • v 0 + q • Avec t (r 0) := by
    have heq : (fun u : Vec3 ↦ (1 / 2 : ℝ) * m * ‖Function.update v 0 u 0‖ ^ 2 -
        q * φ t (r 0) + q * ⟪Function.update v 0 u 0, Avec t (r 0)⟫_ℝ) =
        fun u ↦ (1 / 2 : ℝ) * m * ‖u‖ ^ 2 - q * φ t (r 0) + q * ⟪u, Avec t (r 0)⟫_ℝ :=
      funext fun u ↦ by simp
    have h1 : HasFDerivAt (fun u : Vec3 ↦ (1 / 2 : ℝ) * m * ‖u‖ ^ 2 - q * φ t (r 0))
        (innerSL ℝ (m • v 0)) (v 0) := by
      have hg1 :=
        (TauCeti.hasGradientAt_mul_norm_sq_add m (-(q * φ t (r 0))) (v 0)).hasFDerivAt
      exact (hg1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply])
    have h2 : HasFDerivAt (fun u : Vec3 ↦ q * ⟪u, Avec t (r 0)⟫_ℝ)
        (innerSL ℝ (q • Avec t (r 0))) (v 0) :=
      ((((innerSL ℝ (Avec t (r 0))).hasFDerivAt (x := v 0)).const_mul q).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp; rw [real_inner_comm])).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply])
    rw [gradAt_def, heq]
    exact HasGradientAt.gradient
      ((h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ by simp [innerSL_apply_apply]))
  rw [noetherNBHCharge_def, Fin.sum_univ_one, hgrad_nr]
  refine (((hmom.inner tendsto_const_nhds).add (tendsto_const_nhds.mul hL)).sub
    tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 ‖v 0‖)] with c hc
  have hgrad_rel : gradAt 0
      (fun w : Config 1 ↦ relLagrangian m c q φ Avec t (r 0) (w 0) + m * c ^ 2) v =
      relCanonicalMom3 m c q φ Avec t (r 0) (v 0) := by
    have heq : (fun u : Vec3 ↦ relLagrangian m c q φ Avec t (r 0) (Function.update v 0 u 0) +
        m * c ^ 2) = fun u ↦ relLagrangian m c q φ Avec t (r 0) u + m * c ^ 2 :=
      funext fun u ↦ by simp
    rw [gradAt_def, heq]
    exact HasGradientAt.gradient ((hasFDerivAt_relLagrangian_vel m c q φ Avec t (r 0) (v 0)
      ((le_max_left 0 ‖v 0‖).trans_lt hc) ((le_max_right 0 ‖v 0‖).trans_lt hc)).add_const _)
  simp only [noetherNBHCharge_def, Fin.sum_univ_one]; rw [hgrad_rel]

end Papers.arxiv_2610_38128

end
