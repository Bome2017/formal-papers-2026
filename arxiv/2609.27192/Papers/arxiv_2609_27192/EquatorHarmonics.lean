module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2609_27192.CircleModes
public import Papers.arxiv_2609_27192.HarmonicProjection
public import Papers.arxiv_2609_27192.StandardHarmonicPoly

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Equator Restrictions of Standard Harmonics, Dual-Orbit Spanning, and Lemma 4.12

This module formalizes the harmonic equator-frequency nonvanishing argument (Lemmas 4.11 and 4.12):

1. **Equator restriction of standard spherical harmonics**: the continuous sphere evaluation
   `standardHarmonicSphereFun ℓ r` of `standardHarmonicPoly ℓ r` and the exact parity criterion
   for the $r$-th equator Fourier mode of both `standardHarmonicSphereFun ℓ r` and
   `SphericalHarmonic.sphericalHarmonic ℓ r` to be nonzero.
2. **Dual representation irreducibility and dual-orbit spanning**: for any finite-dimensional
   irreducible complex representation $\rho$ of a group $G$ on $V$, the dual representation
   $\rho^*$ on $V^*$ is irreducible via invariant coannihilators, the orbit of any nonzero linear
   functional $\Lambda \in V^*$ spans $V^*$, and consequently any nonzero vector $v \in V$ has a
   nonzero evaluation $\Lambda(\rho(g) v) \ne 0$ for some $g \in G$.
3. **Lemma 4.12 (`\label{l1O1}`)**: instantiating the dual-orbit principle on
   `so3HarmonicContRep ℓ` shows that every nonzero $Y \in \mathcal{H}_\ell(S^2)$ exhibits every
   admissible frequency $r$ ($|r| \le \ell$, $r \equiv \ell \pmod 2$) on some great circle, and
   hence `sphericalHarmonicCSubmodule ℓ ⊓ vanishingMode23ContSubmodule = ⊥` for every `ℓ ≥ 2`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_27192.standardHarmonicSphereFun`,
  `Papers.arxiv_2609_27192.standardHarmonicSphereFun_equator`,
  `Papers.arxiv_2609_27192.circleFourierCoeff_equator_standardHarmonicSphereFun_eq`,
  `Papers.arxiv_2609_27192.circleFourierCoeff_equator_standardHarmonicSphereFun_ne_zero`,
  `Papers.arxiv_2609_27192.rotatedEquatorFourierCLM_one_standardHarmonicSphereFun_ne_zero`,
  `Papers.arxiv_2609_27192.circleFourierCoeff_equator_sphericalHarmonic_eq`,
  `Papers.arxiv_2609_27192.circleFourierCoeff_equator_sphericalHarmonic_ne_zero`:
  equator restriction formulas and exact parity criteria for nonvanishing of the $r$-th equator
  Fourier mode.
- `Papers.arxiv_2609_27192.dualOrbitSubmodule`,
  `Papers.arxiv_2609_27192.dualOrbitSubmodule_invariant`,
  `Papers.arxiv_2609_27192.dualCoannihilator_invariant`,
  `Papers.arxiv_2609_27192.isIrreducible_dual_of_isIrreducible`,
  `Papers.arxiv_2609_27192.dualOrbitSubmodule_eq_top`,
  `Papers.arxiv_2609_27192.eq_zero_of_forall_dual_orbit_eq_zero`,
  `Papers.arxiv_2609_27192.exists_dual_apply_ne_zero_of_ne_zero`:
  irreducibility of the dual representation, full dual-orbit spanning, and the nonvanishing
  orbit-evaluation principle for finite-dimensional irreducible representations.
- `Papers.arxiv_2609_27192.exists_rotatedEquatorFourierCLM_ne_zero_of_sphericalHarmonic`,
  `Papers.arxiv_2609_27192.exists_greatCircle_circleFourierCoeff_ne_zero_of_sphericalHarmonic`,
  `Papers.arxiv_2609_27192.eq_zero_of_mem_sphericalHarmonicCSubmodule_inter_vanishingMode23`:
  Lemma 4.12 (`\label{l1O1}`) and the consequent vanishing of $\mathcal{H}_\ell(S^2) \cap V_{2,3}$
  for $\ell \ge 2$.

## Source correspondence

Formalizes `RotTransSC2_revised.tex` (`arXiv:2609.27192v1`):
- Section 4.6: Lemma 4.11 (`\label{votono1}`, lines 732–763).
- Section 4.7: Lemma 4.12 (`\label{l1O1}`, lines 767–841).
-/

public section

namespace Papers.arxiv_2609_27192

open scoped Matrix RealInnerProductSpace InnerProductSpace Pointwise Topology ComplexConjugate
open MeasureTheory Metric Set

/-! ### Part 1: Equator Restriction of Standard Spherical Harmonics -/

section EquatorHarmonics

private lemma continuous_eval_sphereS2 (p : MvPolynomial (Fin 3) ℂ) :
    Continuous fun u : SphereS2 ↦
      MvPolynomial.eval (fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul
      (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val))

/-- Continuous restriction of the complex homogeneous harmonic polynomial `standardHarmonicPoly ℓ r`
to the unit sphere $S^2 \subset \mathbb{R}^3$. -/
noncomputable def standardHarmonicSphereFun (ℓ : ℕ) (r : ℤ) : C(SphereS2, ℂ) where
  toFun u :=
    MvPolynomial.eval (fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ))
      (standardHarmonicPoly ℓ r)
  continuous_toFun := continuous_eval_sphereS2 (standardHarmonicPoly ℓ r)

/-- Unapplied coercion formula for `standardHarmonicSphereFun`. -/
theorem coe_standardHarmonicSphereFun (ℓ : ℕ) (r : ℤ) :
    (standardHarmonicSphereFun ℓ r : SphereS2 → ℂ) = fun u : SphereS2 ↦
      MvPolynomial.eval (fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ))
        (standardHarmonicPoly ℓ r) := (rfl)

/-- Pointwise evaluation of `standardHarmonicSphereFun ℓ r`. -/
@[simp, grind =]
theorem standardHarmonicSphereFun_apply (ℓ : ℕ) (r : ℤ) (u : SphereS2) :
    standardHarmonicSphereFun ℓ r u =
      MvPolynomial.eval (fun i ↦ ((u : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ))
        (standardHarmonicPoly ℓ r) := (rfl)

/-- For `ℓ < |r|`, `standardHarmonicSphereFun ℓ r` vanishes identically on $S^2$. -/
theorem standardHarmonicSphereFun_eq_zero_of_lt {ℓ : ℕ} {r : ℤ} (h : ℓ < r.natAbs) :
    standardHarmonicSphereFun ℓ r = 0 := by
  ext u
  simp [standardHarmonicPoly_eq_zero_of_lt h]

private lemma equatorPointS2_complexVec (θ : ℝ) :
    (fun i : Fin 3 ↦ ((equatorPointS2 θ : EuclideanSpace ℝ (Fin 3)).ofLp i : ℂ)) =
      ![((Real.cos θ : ℝ) : ℂ), ((Real.sin θ : ℝ) : ℂ), 0] := by
  funext i
  rw [coe_equatorPointS2, greatCircleVec_def]
  fin_cases i <;> simp

/-- Restriction of `standardHarmonicSphereFun ℓ r` to the horizontal equator
$(\cos\theta, \sin\theta, 0)$ for $|r| \le \ell$. -/
theorem standardHarmonicSphereFun_equator {ℓ : ℕ} {r : ℤ} (hr : r.natAbs ≤ ℓ) (θ : ℝ) :
    standardHarmonicSphereFun ℓ r (equatorPointS2 θ) =
      (((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).eval 0 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ)) := by
  rw [standardHarmonicSphereFun_apply, equatorPointS2_complexVec,
    eval_standardHarmonicPoly_equator hr θ]

/-- All circle Fourier coefficients of `standardHarmonicSphereFun ℓ r` along the equator
`equatorPointS2` for $|r| \le \ell$. -/
theorem circleFourierCoeff_equator_standardHarmonicSphereFun_eq_ite {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (m : ℤ) :
    circleFourierCoeff (fun θ ↦ standardHarmonicSphereFun ℓ r (equatorPointS2 θ)) m =
      if m = r then
        (((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).eval 0 : ℝ) : ℂ)
      else 0 := by
  simp_rw [standardHarmonicSphereFun_equator hr]
  rw [circleFourierCoeff_const_mul, circleFourierCoeff_exp r m]
  split_ifs <;> simp

/-- Exact $r$-th circle Fourier coefficient of `standardHarmonicSphereFun ℓ r` along the equator
`equatorPointS2` when $|r| \le \ell$. -/
theorem circleFourierCoeff_equator_standardHarmonicSphereFun_eq {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) :
    circleFourierCoeff (fun θ ↦ standardHarmonicSphereFun ℓ r (equatorPointS2 θ)) r =
      (((Polynomial.derivative^[r.natAbs] (Polynomial.legendre ℓ)).eval 0 : ℝ) : ℂ) := by
  rw [circleFourierCoeff_equator_standardHarmonicSphereFun_eq_ite hr r, ite_eq_left rfl]

/-- Nonvanishing of the $r$-th equator Fourier coefficient of `standardHarmonicSphereFun ℓ r`
whenever $|r| \le \ell$ and $\ell - |r|$ is even. -/
theorem circleFourierCoeff_equator_standardHarmonicSphereFun_ne_zero {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (heven : Even (ℓ - r.natAbs)) :
    circleFourierCoeff (fun θ ↦ standardHarmonicSphereFun ℓ r (equatorPointS2 θ)) r ≠ 0 := by
  rw [circleFourierCoeff_equator_standardHarmonicSphereFun_eq hr]
  exact Complex.ofReal_ne_zero.mpr (iterate_derivative_legendre_eval_zero_ne_zero hr heven)

/-- Exact parity criterion for nonvanishing of the $r$-th equator Fourier coefficient of
`standardHarmonicSphereFun ℓ r`. -/
theorem circleFourierCoeff_equator_standardHarmonicSphereFun_ne_zero_iff (ℓ : ℕ) (r : ℤ) :
    circleFourierCoeff (fun θ ↦ standardHarmonicSphereFun ℓ r (equatorPointS2 θ)) r ≠ 0 ↔
      r.natAbs ≤ ℓ ∧ Even (ℓ - r.natAbs) := by
  constructor
  · intro hne
    have hr : r.natAbs ≤ ℓ := by
      by_contra! hlt
      apply hne
      have hz : (fun θ ↦ standardHarmonicSphereFun ℓ r (equatorPointS2 θ)) = fun _ ↦ (0 : ℂ) := by
        ext θ
        simp [standardHarmonicSphereFun_eq_zero_of_lt hlt]
      rw [hz, circleFourierCoeff_def]
      simp
    refine ⟨hr, ?_⟩
    by_contra hneven
    apply hne
    rw [circleFourierCoeff_equator_standardHarmonicSphereFun_eq hr, Complex.ofReal_eq_zero]
    have hodd : Odd (ℓ + r.natAbs) := by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hneven
      exact ⟨m + r.natAbs, by omega⟩
    have hassoc : Real.assocLegendre ℓ (r.natAbs : ℤ) 0 = 0 := by
      simpa using assocLegendre_zero_eq_zero_of_odd (ℓ := ℓ) (r := (r.natAbs : ℤ)) hodd
    rw [Real.assocLegendre_natCast] at hassoc
    have hpow : (-1 : ℝ) ^ r.natAbs ≠ 0 := pow_ne_zero _ (by norm_num)
    have hbase : (1 - (0 : ℝ) ^ 2) ^ ((r.natAbs : ℝ) / 2) = 1 := by simp
    rw [hbase, mul_one] at hassoc
    exact (mul_eq_zero.mp hassoc).resolve_left hpow
  · rintro ⟨hr, heven⟩
    exact circleFourierCoeff_equator_standardHarmonicSphereFun_ne_zero hr heven

/-- Nonvanishing of `rotatedEquatorFourierCLM 1 r` on `standardHarmonicSphereFun ℓ r` whenever
$|r| \le \ell$ and $\ell - |r|$ is even. -/
theorem rotatedEquatorFourierCLM_one_standardHarmonicSphereFun_ne_zero {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (heven : Even (ℓ - r.natAbs)) :
    rotatedEquatorFourierCLM 1 r (standardHarmonicSphereFun ℓ r) ≠ 0 := by
  simpa [rotatedEquatorFourierCLM_apply] using
    circleFourierCoeff_equator_standardHarmonicSphereFun_ne_zero hr heven

/-- In particular, `standardHarmonicSphereFun ℓ r` is nonzero in $C(S^2, \mathbb{C})$ whenever
$|r| \le \ell$ and $\ell - |r|$ is even. -/
theorem standardHarmonicSphereFun_ne_zero {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (heven : Even (ℓ - r.natAbs)) :
    standardHarmonicSphereFun ℓ r ≠ 0 := by
  intro hzero
  apply rotatedEquatorFourierCLM_one_standardHarmonicSphereFun_ne_zero hr heven
  rw [hzero, map_zero]

/-- Exact $r$-th equator Fourier coefficient of `SphericalHarmonic.sphericalHarmonic ℓ r`. -/
theorem circleFourierCoeff_equator_sphericalHarmonic_eq (ℓ : ℕ) (r : ℤ) :
    circleFourierCoeff (fun θ ↦ SphericalHarmonic.sphericalHarmonic ℓ r θ (Real.pi / 2)) r =
      ((SphericalHarmonic.normFactor ℓ r * Real.assocLegendre ℓ r 0 : ℝ) : ℂ) := by
  simp_rw [sphericalHarmonic_equator]
  rw [circleFourierCoeff_const_mul, circleFourierCoeff_exp r r, ite_eq_left rfl, mul_one]

/-- Exact parity criterion for nonvanishing of the $r$-th equator Fourier coefficient of
`SphericalHarmonic.sphericalHarmonic ℓ r`. -/
theorem circleFourierCoeff_equator_sphericalHarmonic_ne_zero_iff (ℓ : ℕ) (r : ℤ) :
    circleFourierCoeff (fun θ ↦ SphericalHarmonic.sphericalHarmonic ℓ r θ (Real.pi / 2)) r ≠ 0 ↔
      r.natAbs ≤ ℓ ∧ Even (ℓ - r.natAbs) := by
  rw [circleFourierCoeff_equator_sphericalHarmonic_eq, Complex.ofReal_ne_zero,
    normFactor_mul_assocLegendre_zero_ne_zero_iff]

/-- Nonvanishing of the $r$-th equator Fourier coefficient of
`SphericalHarmonic.sphericalHarmonic ℓ r` whenever $|r| \le \ell$ and $\ell - |r|$ is even. -/
theorem circleFourierCoeff_equator_sphericalHarmonic_ne_zero {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (heven : Even (ℓ - r.natAbs)) :
    circleFourierCoeff (fun θ ↦ SphericalHarmonic.sphericalHarmonic ℓ r θ (Real.pi / 2)) r ≠ 0 :=
  (circleFourierCoeff_equator_sphericalHarmonic_ne_zero_iff ℓ r).mpr ⟨hr, heven⟩

end EquatorHarmonics

/-! ### Part 2: Dual Representation Irreducibility and Dual-Orbit Spanning -/

section DualRepresentation

/-- Submodule of `Module.Dual ℂ V` spanned by the `ρ.dual`-orbit of a linear functional `Λ`. -/
def dualOrbitSubmodule {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (Λ : Module.Dual ℂ V) : Submodule ℂ (Module.Dual ℂ V) :=
  Submodule.span ℂ (Set.range fun g : G ↦ ρ.dual g Λ)

/-- Definitional unfolding of `dualOrbitSubmodule`. -/
theorem dualOrbitSubmodule_def {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (Λ : Module.Dual ℂ V) :
    dualOrbitSubmodule ρ Λ = Submodule.span ℂ (Set.range fun g : G ↦ ρ.dual g Λ) := (rfl)

/-- Every element `ρ.dual g Λ` of the orbit lies in `dualOrbitSubmodule ρ Λ`. -/
theorem dual_apply_mem_dualOrbitSubmodule {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (Λ : Module.Dual ℂ V) (g : G) :
    ρ.dual g Λ ∈ dualOrbitSubmodule ρ Λ := by
  rw [dualOrbitSubmodule_def]
  exact Submodule.subset_span ⟨g, rfl⟩

/-- The base functional `Λ` lies in `dualOrbitSubmodule ρ Λ`. -/
@[simp]
theorem mem_dualOrbitSubmodule_self {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (Λ : Module.Dual ℂ V) :
    Λ ∈ dualOrbitSubmodule ρ Λ := by
  have h : ρ.dual 1 Λ = Λ := by rw [map_one, Module.End.one_eq_id, LinearMap.id_apply]
  simpa only [h] using dual_apply_mem_dualOrbitSubmodule ρ Λ 1

/-- `dualOrbitSubmodule ρ Λ` is invariant under the dual representation `ρ.dual`. -/
theorem dualOrbitSubmodule_invariant {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (Λ : Module.Dual ℂ V) (g : G) ⦃L : Module.Dual ℂ V⦄
    (hL : L ∈ dualOrbitSubmodule ρ Λ) :
    ρ.dual g L ∈ dualOrbitSubmodule ρ Λ := by
  rw [dualOrbitSubmodule_def] at hL ⊢
  induction hL using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    refine Submodule.subset_span ⟨g * h, ?_⟩
    dsimp only
    rw [map_mul, mul_apply_eq_comp]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- For any `ρ.dual`-invariant subspace `E` of `Module.Dual ℂ V`, its coannihilator
`E.dualCoannihilator` is invariant under `ρ`. -/
theorem dualCoannihilator_invariant {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (E : Submodule ℂ (Module.Dual ℂ V))
    (hE : ∀ (g : G) ⦃L : Module.Dual ℂ V⦄, L ∈ E → ρ.dual g L ∈ E)
    (g : G) ⦃v : V⦄ (hv : v ∈ E.dualCoannihilator) :
    ρ g v ∈ E.dualCoannihilator := by
  rw [Submodule.mem_dualCoannihilator] at hv ⊢
  intro L hL
  have hLg : ρ.dual g⁻¹ L ∈ E := hE g⁻¹ hL
  have hzero := hv (ρ.dual g⁻¹ L) hLg
  simpa [Representation.dual_apply, Module.Dual.transpose_apply] using hzero

/-- If `ρ : Representation ℂ G V` is irreducible and `V` is finite-dimensional, then the dual
representation `ρ.dual` on `Module.Dual ℂ V` is irreducible. -/
theorem isIrreducible_dual_of_isIrreducible {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) :
    ρ.dual.IsIrreducible := by
  have _ : Nontrivial (Subrepresentation ρ.dual) := by
    refine ⟨⟨⊥, ⊤, fun hbot ↦ ?_⟩⟩
    have _ : Nontrivial (Subrepresentation ρ) := hρ.toNontrivial
    have hsub_bot : (⊥ : Submodule ℂ (Module.Dual ℂ V)) = ⊤ :=
      congrArg Subrepresentation.toSubmodule hbot
    have hdual_all_zero : ∀ L : Module.Dual ℂ V, L = 0 := fun L ↦ by
      have hmem : L ∈ (⊥ : Submodule ℂ (Module.Dual ℂ V)) := by
        rw [hsub_bot]
        exact Submodule.mem_top
      exact (Submodule.mem_bot ℂ).mp hmem
    have hV_all_zero : ∀ v : V, v = 0 := fun v ↦
      (Module.forall_dual_apply_eq_zero_iff ℂ v).mp fun L ↦ by rw [hdual_all_zero L]; rfl
    have hrep_bot : (⊥ : Subrepresentation ρ) = ⊤ := by
      ext v
      simp [hV_all_zero v]
    exact bot_ne_top hrep_bot
  refine IsSimpleOrder.mk fun E ↦ ?_
  let W : Subrepresentation ρ :=
    ⟨E.toSubmodule.dualCoannihilator,
      dualCoannihilator_invariant ρ E.toSubmodule E.apply_mem_toSubmodule⟩
  rcases hρ.eq_bot_or_eq_top W with hW_bot | hW_top
  · right
    have hco : E.toSubmodule.dualCoannihilator = ⊥ :=
      congrArg Subrepresentation.toSubmodule hW_bot
    have hsub : E.toSubmodule = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := E.toSubmodule), hco,
        Submodule.dualAnnihilator_bot]
    exact Subrepresentation.toSubmodule_injective hsub
  · left
    have hco : E.toSubmodule.dualCoannihilator = ⊤ :=
      congrArg Subrepresentation.toSubmodule hW_top
    have hle : E.toSubmodule ≤ ⊥ := by
      have h1 := Submodule.le_dualCoannihilator_dualAnnihilator E.toSubmodule
      rwa [hco, Submodule.dualAnnihilator_top] at h1
    exact Subrepresentation.toSubmodule_injective (le_antisymm hle bot_le)

/-- For a finite-dimensional irreducible representation `ρ : Representation ℂ G V`, the span of the
`ρ.dual`-orbit of any nonzero linear functional `Λ` is the whole dual space `Module.Dual ℂ V`. -/
theorem dualOrbitSubmodule_eq_top {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible)
    {Λ : Module.Dual ℂ V} (hΛ : Λ ≠ 0) :
    dualOrbitSubmodule ρ Λ = ⊤ := by
  let E : Subrepresentation ρ.dual :=
    ⟨dualOrbitSubmodule ρ Λ, dualOrbitSubmodule_invariant ρ Λ⟩
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    apply hΛ
    have hmem : Λ ∈ (⊥ : Subrepresentation ρ.dual) := by
      rw [← hbot]
      exact mem_dualOrbitSubmodule_self ρ Λ
    exact (Submodule.mem_bot ℂ).mp hmem
  rcases (isIrreducible_dual_of_isIrreducible hρ).eq_bot_or_eq_top E with hbot | htop
  · exact absurd hbot hE_ne
  · exact congrArg Subrepresentation.toSubmodule htop

/-- If `ρ : Representation ℂ G V` is finite-dimensional and irreducible and `Λ : Module.Dual ℂ V`
is nonzero, then any vector `v : V` annihilated along the entire `G`-orbit of `Λ` must be zero. -/
theorem eq_zero_of_forall_dual_orbit_eq_zero {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible)
    {Λ : Module.Dual ℂ V} (hΛ : Λ ≠ 0) {v : V} (hv : ∀ g : G, Λ (ρ g v) = 0) :
    v = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ v).mp fun L ↦ ?_
  have hL : L ∈ dualOrbitSubmodule ρ Λ := by
    rw [dualOrbitSubmodule_eq_top hρ hΛ]
    exact Submodule.mem_top
  rw [dualOrbitSubmodule_def] at hL
  induction hL using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    simpa [Representation.dual_apply, Module.Dual.transpose_apply] using hv g⁻¹
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- Contrapositive dual-orbit evaluation principle: if `ρ : Representation ℂ G V` is
finite-dimensional and irreducible, `Λ : Module.Dual ℂ V` is nonzero, and `v : V` is nonzero, then
`Λ (ρ g v) ≠ 0` for some `g : G`. -/
theorem exists_dual_apply_ne_zero_of_ne_zero {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible)
    {Λ : Module.Dual ℂ V} (hΛ : Λ ≠ 0) {v : V} (hv : v ≠ 0) :
    ∃ g : G, Λ (ρ g v) ≠ 0 := by
  by_contra! h
  exact hv (eq_zero_of_forall_dual_orbit_eq_zero hρ hΛ h)

end DualRepresentation

/-! ### Part 3: Lemma 4.12 (`\label{l1O1}`) and Vanishing of $\mathcal{H}_\ell(S^2) \cap V_{2,3}$ -/

section Lemma412

private lemma standardHarmonicSphereFun_eq_sphereEvalC (ℓ : ℕ) (r : ℤ) :
    standardHarmonicSphereFun ℓ r = sphereEvalC (standardHarmonicPoly ℓ r) :=
  ContinuousMap.ext fun u ↦ (sphereEvalC_apply (standardHarmonicPoly ℓ r) u).symm

private lemma standardHarmonicSphereFun_mem_sphericalHarmonicCSubmodule (ℓ : ℕ) (r : ℤ) :
    standardHarmonicSphereFun ℓ r ∈ sphericalHarmonicCSubmodule ℓ := by
  rw [standardHarmonicSphereFun_eq_sphereEvalC]
  exact sphereEvalC_mem_sphericalHarmonicCSubmodule
    (standardHarmonicPoly_mem_harmonicSubmodule ℓ r)

/-- **Lemma 4.12 (`\label{l1O1}`) — `SO(3)`-rotated equator form**: for every nonzero complex
spherical harmonic $Y \in \mathcal{H}_\ell(S^2)$ and every admissible frequency $r \in \mathbb{Z}$
with $|r| \le \ell$ and $\ell - |r|$ even, there exists $g \in SO(3)$ such that the $r$-th
Fourier mode of $Y$ along the rotated equator $g C_0$ is nonzero. -/
theorem exists_rotatedEquatorFourierCLM_ne_zero_of_sphericalHarmonic {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (heven : Even (ℓ - r.natAbs)) {Y : C(SphereS2, ℂ)}
    (hY : Y ∈ sphericalHarmonicCSubmodule ℓ) (hY_ne : Y ≠ 0) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ, rotatedEquatorFourierCLM g r Y ≠ 0 := by
  let Λ : Module.Dual ℂ (sphericalHarmonicCSubmodule ℓ) :=
    (rotatedEquatorFourierCLM 1 r).toLinearMap.comp (sphericalHarmonicCSubmodule ℓ).subtype
  have hΛ_ne : Λ ≠ 0 := by
    intro h0
    let Y₀ : sphericalHarmonicCSubmodule ℓ :=
      ⟨standardHarmonicSphereFun ℓ r, standardHarmonicSphereFun_mem_sphericalHarmonicCSubmodule ℓ r⟩
    have hval : Λ Y₀ = 0 := by rw [h0]; rfl
    change rotatedEquatorFourierCLM 1 r (standardHarmonicSphereFun ℓ r) = 0 at hval
    exact rotatedEquatorFourierCLM_one_standardHarmonicSphereFun_ne_zero hr heven hval
  let v : sphericalHarmonicCSubmodule ℓ := ⟨Y, hY⟩
  have hv_ne : v ≠ 0 := fun hv0 ↦ hY_ne (congrArg Subtype.val hv0)
  obtain ⟨g, hg⟩ := exists_dual_apply_ne_zero_of_ne_zero
    (isIrreducible_so3HarmonicContRep ℓ) hΛ_ne hv_ne
  refine ⟨g⁻¹, ?_⟩
  change rotatedEquatorFourierCLM 1 r ((so3HarmonicContRep ℓ g v : sphericalHarmonicCSubmodule ℓ) :
    C(SphereS2, ℂ)) ≠ 0 at hg
  rw [so3HarmonicContRep_apply, rotatedEquatorFourierCLM_so3ActCont, mul_one] at hg
  exact hg

/-- **Lemma 4.12 (`\label{l1O1}`) — great-circle form**: for every nonzero complex spherical
harmonic $Y \in \mathcal{H}_\ell(S^2)$ and every admissible frequency $r \in \mathbb{Z}$ with
$|r| \le \ell$ and $\ell - |r|$ even, there exists an orthonormal pair $(e_1, e_2)$ in
$\mathbb{R}^3$ such that the $r$-th circle Fourier coefficient of $Y$ along the great circle
$\theta \mapsto \cos\theta \, e_1 + \sin\theta \, e_2$ is nonzero. -/
theorem exists_greatCircle_circleFourierCoeff_ne_zero_of_sphericalHarmonic {ℓ : ℕ} {r : ℤ}
    (hr : r.natAbs ≤ ℓ) (heven : Even (ℓ - r.natAbs)) {Y : C(SphereS2, ℂ)}
    (hY : Y ∈ sphericalHarmonicCSubmodule ℓ) (hY_ne : Y ≠ 0) :
    ∃ (e₁ e₂ : EuclideanSpace ℝ (Fin 3)) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
      (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0),
      circleFourierCoeff (fun θ ↦ Y (greatCirclePoint h₁ h₂ h₁₂ θ)) r ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_rotatedEquatorFourierCLM_ne_zero_of_sphericalHarmonic hr heven hY hY_ne
  let U := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g
  let e₁ : EuclideanSpace ℝ (Fin 3) := U (EuclideanSpace.single 0 1)
  let e₂ : EuclideanSpace ℝ (Fin 3) := U (EuclideanSpace.single 1 1)
  have h₁ : ‖e₁‖ = 1 := by
    change ‖U (EuclideanSpace.single 0 1)‖ = 1
    rw [U.norm_map]
    simp
  have h₂ : ‖e₂‖ = 1 := by
    change ‖U (EuclideanSpace.single 1 1)‖ = 1
    rw [U.norm_map]
    simp
  have h₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    change ⟪U (EuclideanSpace.single 0 1), U (EuclideanSpace.single 1 1)⟫_ℝ = 0
    rw [U.inner_map_map, EuclideanSpace.inner_single_right]
    simp
  have hpt (θ : ℝ) :
      Matrix.SpecialOrthogonalGroup.actSphere g (equatorPointS2 θ) =
        greatCirclePoint h₁ h₂ h₁₂ θ := by
    apply Subtype.ext
    rw [Matrix.SpecialOrthogonalGroup.coe_actSphere, coe_equatorPointS2, coe_greatCirclePoint,
      greatCircleVec_def, _root_.map_add, _root_.map_smul, _root_.map_smul, greatCircleVec_def]
  refine ⟨e₁, e₂, h₁, h₂, h₁₂, ?_⟩
  rw [rotatedEquatorFourierCLM_apply] at hg
  simpa only [hpt] using hg

/-- Every degree-`ℓ` complex spherical harmonic (`ℓ ≥ 2`) whose great-circle Fourier modes
`±2, ±3` vanish identically vanishes on $S^2$: $\mathcal{H}_\ell(S^2) \cap V_{2,3} = \{0\}$. -/
theorem eq_zero_of_mem_sphericalHarmonicCSubmodule_inter_vanishingMode23 {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {Y : C(SphereS2, ℂ)} (hY_harm : Y ∈ sphericalHarmonicCSubmodule ℓ)
    (hY_van : Y ∈ vanishingMode23ContSubmodule) :
    Y = 0 := by
  by_contra hY_ne
  rcases Nat.even_or_odd ℓ with heven | hodd
  · have hr : (2 : ℤ).natAbs ≤ ℓ := by simpa using hℓ
    have heven_sub : Even (ℓ - (2 : ℤ).natAbs) := by
      rcases heven with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      change ℓ - 2 = (k - 1) + (k - 1)
      omega
    obtain ⟨g, hg⟩ := exists_rotatedEquatorFourierCLM_ne_zero_of_sphericalHarmonic
      hr heven_sub hY_harm hY_ne
    exact hg (mem_vanishingMode23ContSubmodule_iff.mp hY_van g (by simp))
  · have hℓ3 : 3 ≤ ℓ := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hr : (3 : ℤ).natAbs ≤ ℓ := by simpa using hℓ3
    have heven_sub : Even (ℓ - (3 : ℤ).natAbs) := by
      rcases hodd with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      change ℓ - 3 = (k - 1) + (k - 1)
      omega
    obtain ⟨g, hg⟩ := exists_rotatedEquatorFourierCLM_ne_zero_of_sphericalHarmonic
      hr heven_sub hY_harm hY_ne
    exact hg (mem_vanishingMode23ContSubmodule_iff.mp hY_van g (by simp))

end Lemma412

end Papers.arxiv_2609_27192

end
