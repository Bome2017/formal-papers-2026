module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Topology.MappingTorus.Basic
public import Papers.arxiv_2608_21238.Lattice
public import Papers.arxiv_2608_21238.PrepotentialAndWeights
public import Papers.arxiv_2608_21238.Automorphisms

/-!
# Domain-Wall Curve-Volume Trajectories and Homological Mapping Tori

Formalizes Sections 5.1–5.2 and Section 6 of Braun, Lewis, Sacchi, and Schäfer-Nameki,
*$G_2$-Manifolds from 4d $\\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`) under standard Lean
axioms:

- Continuous Kähler trajectories and local domain-wall building blocks $\\mu_s^\\varepsilon$
  (`muSWallTrajectory`) and $\\mu_{t,\\mathbf{n}}^\\varepsilon$ (`muTWallTrajectory`), establishing
  midpoint invariance, curve-collapse loci, flavor splitting $SU(8) \\to SU(2n) \\times SU(8 - 2n)
  \\times U(1)$, constant elliptic-fiber volume $\\mathrm{Vol}(E) = m_{\\mathrm{KK}}$, and endpoint
  pullback relations.
- Topological mapping tori (`TauCeti.MappingTorus`) and `HomologicalMappingTorus` fibered over
  `UnitAddCircle`, together with $GL(10, \\mathbb{Z})$ homotopy rigidity
  (`continuous_latticePreserving_homotopy_eq`) and the exact circle-closing monodromy condition
  $\\mathcal{M} = (\\mu_1 \\cdots \\mu_k)^{-1}$ (`closing_monodromy_iff`).

## Main declarations

- `Papers.arxiv_2608_21238.muSWallTrajectory`, `muTNMidpointKahler_properties`,
  `muTWallTrajectory`
- `Papers.arxiv_2608_21238.HomologicalMappingTorus`, `mappingTorus_mk_step`,
  `continuous_latticePreserving_homotopy_eq`, `stackWalls`, `closing_monodromy_iff`,
  `wheel_stackWalls_inv`

## Source correspondence

- `G2-SCFT.tex` Sections 5.1–5.2, Equations (5.1)–(5.7), Figures 14–15
- `G2-SCFT.tex` Section 6 (`\label{sec: summary of construction}`,
  Figure 28 `\label{fig: n4 moduli space path}`)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti
/-! ### 1. Local Domain-Wall Curve-Volume Trajectories $\mu_s^\varepsilon$ and
$\mu_{t,\mathbf{n}}^\varepsilon$ -/

private theorem continuous_curveVolume_left (C : dp9Lattice) :
    Continuous (fun J : Fin 10 → ℝ ↦ curveVolume J C) := by
  simp only [curveVolume_def, realIntersection_def]; fun_prop

theorem curveVolume_rulingFiber_eq (J : Fin 10 → ℝ) :
    curveVolume J rulingFiber = J 1 := by
  simp [curveVolume_def, realIntersection_def, Fin.sum_univ_eight]

theorem curveVolume_rulingSection_eq (J : Fin 10 → ℝ) :
    curveVolume J rulingSection = J 0 := by
  simp [curveVolume_def, realIntersection_def, Fin.sum_univ_eight]

theorem curveVolume_matterCurve_eq (J : Fin 10 → ℝ) (i : Fin 8) :
    curveVolume J (matterCurve i) = -J (Fin.natAdd 2 i) := by
  fin_cases i <;>
    (simp only [curveVolume_def, realIntersection_def, toRealClass_apply, dp9Coord_matterCurve,
      Fin.sum_univ_eight, Fin.natAdd]; norm_num [Pi.single_apply])

theorem dp9Coord_eq_of_parts {x y : dp9Lattice} (h0 : dp9Coord x 0 = dp9Coord y 0)
    (h1 : dp9Coord x 1 = dp9Coord y 1)
    (hm : ∀ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) = dp9Coord y (Fin.natAdd 2 i)) : x = y := by
  apply dp9Coord.injective; ext j; fin_cases j
  exacts [h0, h1, hm 0, hm 1, hm 2, hm 3, hm 4, hm 5, hm 6, hm 7]

theorem curveVolume_add_right (J : Fin 10 → ℝ) (x y : dp9Lattice) :
    curveVolume J (x + y) = curveVolume J x + curveVolume J y := by
  simp only [curveVolume_def, realIntersection_def, toRealClass_apply, map_add, Pi.add_apply,
    Int.cast_add, Fin.sum_univ_eight]; ring

theorem curveVolume_sub_right (J : Fin 10 → ℝ) (x y : dp9Lattice) :
    curveVolume J (x - y) = curveVolume J x - curveVolume J y := by
  simp only [curveVolume_def, realIntersection_def, toRealClass_apply, map_sub, Pi.sub_apply,
    Int.cast_sub, Fin.sum_univ_eight]; ring

theorem curveVolume_zsmul_right (J : Fin 10 → ℝ) (z : ℤ) (x : dp9Lattice) :
    curveVolume J (z • x) = (z : ℝ) * curveVolume J x := by
  simp only [curveVolume_def, realIntersection_def, toRealClass_apply, map_zsmul, Pi.smul_apply,
    zsmul_eq_mul, Fin.sum_univ_eight]; push_cast; ring

theorem curveVolume_sum_right {ι : Type*} (J : Fin 10 → ℝ) (s : Finset ι)
    (f : ι → dp9Lattice) : curveVolume J (∑ i ∈ s, f i) = ∑ i ∈ s, curveVolume J (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [curveVolume_def, realIntersection_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, curveVolume_add_right, ih, Finset.sum_insert ha]

theorem curveVolume_eq_of_basis {J₁ J₂ : Fin 10 → ℝ} (f : dp9Lattice →ₗ[ℤ] dp9Lattice)
    (hF : curveVolume J₁ rulingFiber = curveVolume J₂ (f rulingFiber))
    (hS : curveVolume J₁ rulingSection = curveVolume J₂ (f rulingSection))
    (hM : ∀ i : Fin 8, curveVolume J₁ (matterCurve i) = curveVolume J₂ (f (matterCurve i)))
    (C : dp9Lattice) : curveVolume J₁ C = curveVolume J₂ (f C) := by
  conv_lhs => rw [eq_ruling_matter_comb C]
  conv_rhs => rw [eq_ruling_matter_comb C]
  simp only [map_add, map_zsmul, map_sum, curveVolume_add_right, curveVolume_zsmul_right,
    curveVolume_sum_right, hF, hS, hM]

/-- Equal-mass configuration $m_i = m_{\mathrm{KK}} / 8$ at the $\mu_s$ domain-wall midpoint. -/
noncomputable def muSMidpointMass (mKK : ℝ) : Fin 8 → ℝ := fun _ ↦ mKK / 8

@[simp]
theorem muSMidpointMass_apply (mKK : ℝ) (i : Fin 8) : muSMidpointMass mKK i = mKK / 8 := by rfl

@[simp]
theorem instantonMass_muSMidpointMass (mKK : ℝ) :
    instantonMass mKK (muSMidpointMass mKK) = 0 := by
  rw [instantonMass_def]; simp only [muSMidpointMass_apply, Fin.sum_univ_eight]; ring

/-- Midpoint Kähler class $J = \sum_{i=1}^8 \frac{m_{\mathrm{KK}}}{8} M_i$ at the $\mu_s$ wall. -/
noncomputable def muSMidpointKahler (mKK : ℝ) : Fin 10 → ℝ :=
  kahlerClass 0 0 (muSMidpointMass mKK)

theorem muSMidpointKahler_def (mKK : ℝ) :
    muSMidpointKahler mKK = kahlerClass 0 0 (muSMidpointMass mKK) := by rfl

/-- At the $\mu_s$ midpoint, the Kähler class is $\mu_s$-invariant, collapses both $F$ and
$\Sigma$, keeps $\mathrm{Vol}(E) = m_{\mathrm{KK}}$, and sets $\mathrm{Vol}(M_i) = -\frac{1}{8}
\mathrm{Vol}(E) = -\frac{m_{\mathrm{KK}}}{8}$. -/
theorem muSMidpointKahler_properties (mKK : ℝ) :
    (∀ C : dp9Lattice,
      curveVolume (muSMidpointKahler mKK) (muS.carrierEquiv C) =
        curveVolume (muSMidpointKahler mKK) C) ∧
      curveVolume (muSMidpointKahler mKK) rulingFiber = 0 ∧
      curveVolume (muSMidpointKahler mKK) rulingSection = 0 ∧
      curveVolume (muSMidpointKahler mKK) ellipticFiber = mKK ∧
      ∀ i : Fin 8,
        curveVolume (muSMidpointKahler mKK) (matterCurve i) = -mKK / 8 ∧
          curveVolume (muSMidpointKahler mKK) (matterCurve i) =
            -(1 / 8 : ℝ) * curveVolume (muSMidpointKahler mKK) ellipticFiber := by
  rw [muSMidpointKahler_def]
  have hE : curveVolume (kahlerClass 0 0 (muSMidpointMass mKK)) ellipticFiber = mKK := by
    rw [← instantonMass_muSMidpointMass mKK, curveVolume_ellipticFiber]
  have hS : curveVolume (kahlerClass 0 0 (muSMidpointMass mKK)) rulingSection = 0 := by
    rw [curveVolume_rulingSection_eq, kahlerClass_apply]; simp
  refine ⟨fun C ↦ ?_, by simp, hS, hE, fun i ↦ ?_⟩
  · have hdw := curveVolume_kahlerClass_domainWall_eq_muS 0 0 (muSMidpointMass mKK) C
    have hm : (fun i : Fin 8 ↦ muSMidpointMass mKK i + (0 : ℝ) / 2) = muSMidpointMass mKK := by
      ext i; ring
    rw [hm, show (0 : ℝ) + 0 / 2 = 0 by ring, neg_zero] at hdw; exact hdw.symm
  · rw [curveVolume_matterCurve, muSMidpointMass_apply, hE]; constructor <;> ring

/-- Continuous piecewise-linear Kähler trajectory $\mu_s^\varepsilon$ on $[0, \varepsilon]$. -/
noncomputable def muSWallTrajectory (ε mKK σ0 t : ℝ) : Fin 10 → ℝ :=
  let τ := t - ε / 2
  fun j ↦
    if j.val = 0 then σ0 / ε * (|τ| - τ)
    else if j.val = 1 then σ0 / ε * (|τ| + τ)
    else (mKK - 4 * (σ0 / ε) * |τ|) / 8

@[simp]
theorem muSWallTrajectory_apply (ε mKK σ0 t : ℝ) (j : Fin 10) :
    muSWallTrajectory ε mKK σ0 t j =
      if j.val = 0 then σ0 / ε * (|t - ε / 2| - (t - ε / 2))
      else if j.val = 1 then σ0 / ε * (|t - ε / 2| + (t - ε / 2))
      else (mKK - 4 * (σ0 / ε) * |t - ε / 2|) / 8 := by rfl

theorem continuous_muSWallTrajectory (ε mKK σ0 : ℝ) :
    Continuous (muSWallTrajectory ε mKK σ0) := by
  refine continuous_pi fun j ↦ ?_; simp only [muSWallTrajectory_apply]; split_ifs <;> fun_prop

theorem continuous_curveVolume_muSWallTrajectory (ε mKK σ0 : ℝ) (C : dp9Lattice) :
    Continuous (fun t ↦ curveVolume (muSWallTrajectory ε mKK σ0 t) C) :=
  (continuous_curveVolume_left C).comp (continuous_muSWallTrajectory ε mKK σ0)

/-- Reflection symmetry $t \mapsto \varepsilon - t$ of `muSWallTrajectory` along $\mu_s$. -/
theorem curveVolume_muSWallTrajectory_symm (ε mKK σ0 t : ℝ) (C : dp9Lattice) :
    curveVolume (muSWallTrajectory ε mKK σ0 (ε - t)) C =
      curveVolume (muSWallTrajectory ε mKK σ0 t) (muS.carrierEquiv C) := by
  have habs : |(ε - t) - ε / 2| = |t - ε / 2| := by
    rw [show (ε - t) - ε / 2 = -(t - ε / 2) by ring, abs_neg]
  have htau : (ε - t) - ε / 2 = -(t - ε / 2) := by ring
  refine curveVolume_eq_of_basis muS.carrierEquiv.toLinearMap ?_ ?_ (fun i ↦ ?_) C
  · change curveVolume _ rulingFiber = curveVolume _ (muS.carrierEquiv rulingFiber)
    rw [muS_carrierEquiv_rulingFiber, curveVolume_rulingFiber_eq, curveVolume_rulingSection_eq,
      muSWallTrajectory_apply, muSWallTrajectory_apply, habs, htau]
    simp only [Fin.val_one, one_ne_zero, Fin.val_zero, ↓reduceIte]; ring
  · change curveVolume _ rulingSection = curveVolume _ (muS.carrierEquiv rulingSection)
    rw [muS_carrierEquiv_rulingSection, curveVolume_rulingSection_eq, curveVolume_rulingFiber_eq,
      muSWallTrajectory_apply, muSWallTrajectory_apply, habs, htau]
    simp only [Fin.val_one, one_ne_zero, Fin.val_zero, ↓reduceIte]; ring
  · change curveVolume _ (matterCurve i) = curveVolume _ (muS.carrierEquiv (matterCurve i))
    rw [muS_carrierEquiv_matterCurve, curveVolume_matterCurve_eq, curveVolume_matterCurve_eq]
    fin_cases i <;> simp [habs]

@[simp]
theorem muSWallTrajectory_midpoint (ε mKK σ0 : ℝ) :
    muSWallTrajectory ε mKK σ0 (ε / 2) = muSMidpointKahler mKK := by
  ext j; rw [muSWallTrajectory_apply, muSMidpointKahler_def, kahlerClass_apply]
  fin_cases j <;> simp

/-- Complete geometric properties of the local domain-wall building block $\mu_s^\varepsilon$. -/
theorem muSWallTrajectory_properties (ε mKK σ0 : ℝ) (hε : 0 < ε) (hmKK : 0 < mKK)
    (hσ0 : 0 < σ0) (hbound : σ0 < mKK / 2) :
    let J := muSWallTrajectory ε mKK σ0
    (∀ t : ℝ, curveVolume (J t) ellipticFiber = mKK ∧ 0 < curveVolume (J t) ellipticFiber) ∧
      (∀ t : ℝ, t ≤ ε / 2 → curveVolume (J t) rulingFiber = 0) ∧
      (∀ t : ℝ, t < ε / 2 → 0 < curveVolume (J t) rulingSection) ∧
      curveVolume (J (ε / 2)) rulingSection = 0 ∧
      (∀ t : ℝ, ε / 2 ≤ t → curveVolume (J t) (muS.carrierEquiv rulingFiber) = 0) ∧
      (∀ t : ℝ, ε / 2 < t → 0 < curveVolume (J t) (muS.carrierEquiv rulingSection)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ε → ∀ i : Fin 8, curveVolume (J t) (matterCurve i) < 0) ∧
      ∀ C : dp9Lattice, curveVolume (J ε) C = curveVolume (J 0) (muS.carrierEquiv C) := by
  dsimp only; have hdiv : 0 < σ0 / ε := div_pos hσ0 hε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun C ↦ by
    simpa using curveVolume_muSWallTrajectory_symm ε mKK σ0 0 C⟩
  · intro t
    have hE : curveVolume (muSWallTrajectory ε mKK σ0 t) ellipticFiber = mKK := by
      simp only [curveVolume_def, realIntersection_def, muSWallTrajectory_apply,
        toRealClass_apply, dp9Coord_ellipticFiber, Fin.sum_univ_eight]; norm_num; ring
    exact ⟨hE, hE.symm ▸ hmKK⟩
  · intro t ht; rw [curveVolume_rulingFiber_eq, muSWallTrajectory_apply,
      abs_of_nonpos (by linarith)]; simp
  · intro t ht; rw [curveVolume_rulingSection_eq, muSWallTrajectory_apply,
      abs_of_nonpos (by linarith)]; simp only [Fin.val_zero, ↓reduceIte]; nlinarith
  · rw [muSWallTrajectory_midpoint]; exact (muSMidpointKahler_properties mKK).2.2.1
  · intro t ht; rw [muS_carrierEquiv_rulingFiber, curveVolume_rulingSection_eq,
      muSWallTrajectory_apply, abs_of_nonneg (by linarith)]; simp
  · intro t ht; rw [muS_carrierEquiv_rulingSection, curveVolume_rulingFiber_eq,
      muSWallTrajectory_apply, abs_of_nonneg (by linarith)]
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte]; nlinarith
  · intro t ht0 htε i
    have habs_le : |t - ε / 2| ≤ ε / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul_le : 4 * (σ0 / ε) * |t - ε / 2| ≤ 2 * σ0 := by
      calc 4 * (σ0 / ε) * |t - ε / 2| ≤ 4 * (σ0 / ε) * (ε / 2) :=
            mul_le_mul_of_nonneg_left habs_le (by positivity)
        _ = 2 * σ0 := by field_simp [hε.ne']; ring
    rw [curveVolume_matterCurve_eq, muSWallTrajectory_apply]
    have hge : (Fin.natAdd 2 i).val ≠ 0 ∧ (Fin.natAdd 2 i).val ≠ 1 := by
      change 2 + i.val ≠ 0 ∧ 2 + i.val ≠ 1; omega
    simp only [hge.1, hge.2, ↓reduceIte]; linarith

/-- Midpoint mass configuration for the $\mu_{t,n}$ domain wall. -/
noncomputable def muTNMidpointMass (n : Fin 5) (mKK : ℝ) : Fin 8 → ℝ :=
  fun i ↦ if i.val < 2 * n.val then 0 else mKK / (2 * (8 - 2 * (n.val : ℝ)))

@[simp]
theorem muTNMidpointMass_apply (n : Fin 5) (mKK : ℝ) (i : Fin 8) :
    muTNMidpointMass n mKK i =
      if i.val < 2 * n.val then 0 else mKK / (2 * (8 - 2 * (n.val : ℝ))) := by rfl

/-- Midpoint Kähler class at the $\mu_{t,n}$ domain wall ($\phi = 0$). -/
noncomputable def muTNMidpointKahler (n : Fin 5) (mKK : ℝ) : Fin 10 → ℝ :=
  kahlerClass 0 (instantonMass mKK (muTNMidpointMass n mKK)) (muTNMidpointMass n mKK)

theorem muTNMidpointKahler_def (n : Fin 5) (mKK : ℝ) :
    muTNMidpointKahler n mKK =
      kahlerClass 0 (instantonMass mKK (muTNMidpointMass n mKK)) (muTNMidpointMass n mKK) := by
  rfl

/-- Midpoint curve volumes, $SU(8) \to SU(2n) \times SU(8 - 2n) \times U(1)$ simple-root
splitting, and $\mu_{t,n}$-invariance at the $\mu_{t,n}$ domain wall. -/
theorem muTNMidpointKahler_properties (n : Fin 5) (mKK : ℝ) :
    let J := muTNMidpointKahler n mKK
    curveVolume J ellipticFiber = mKK ∧
      curveVolume J rulingFiber = 0 ∧
      (∀ i : Fin 8, i.val < 2 * n.val → curveVolume J (matterCurve i) = 0) ∧
      (1 ≤ n.val → n.val ≤ 3 → 0 < mKK →
        ∀ i : Fin 8, 2 * n.val ≤ i.val →
          curveVolume J (matterCurve i) = -mKK / (2 * (8 - 2 * (n.val : ℝ))) ∧
            curveVolume J (matterCurve i) ≠ 0) ∧
      (1 ≤ n.val → n.val ≤ 3 → curveVolume J rulingSection = mKK / 4) ∧
      (n = 4 → curveVolume J rulingSection = mKK / 2) ∧
      (1 ≤ n.val → n.val ≤ 3 → mKK ≠ 0 →
        ∀ j : Fin 7,
          (curveVolume J (a7SimpleRoot j) ≠ 0 ↔ j.val = 2 * n.val - 1) ∧
            (j.val = 2 * n.val - 1 →
              curveVolume J (a7SimpleRoot j) = -mKK / (2 * (8 - 2 * (n.val : ℝ))))) ∧
      ∀ C : dp9Lattice, curveVolume J ((muTN n).carrierEquiv C) = curveVolume J C := by
  dsimp only
  have hsec_eq : ∀ ml : ℝ, ∀ m : Fin 8 → ℝ,
      curveVolume (kahlerClass 0 ml m) rulingSection = ml := fun ml m ↦ by
    rw [curveVolume_rulingSection_eq, kahlerClass_apply]; simp
  refine ⟨by rw [muTNMidpointKahler_def, curveVolume_ellipticFiber],
    by rw [muTNMidpointKahler_def, curveVolume_rulingFiber, mul_zero], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [muTNMidpointKahler_def, curveVolume_matterCurve, muTNMidpointMass_apply]
    simp [hi]
  · intro _ hn3 hmKK i hi
    rw [muTNMidpointKahler_def, curveVolume_matterCurve, muTNMidpointMass_apply]
    simp only [not_lt.mpr hi, ↓reduceIte, zero_sub]
    have hn_le : (n.val : ℝ) ≤ 3 := by exact_mod_cast hn3
    have hpos : 0 < mKK / (2 * (8 - 2 * (n.val : ℝ))) := div_pos hmKK (by linarith)
    exact ⟨by ring, by linarith⟩
  · intro hn1 hn3; rw [muTNMidpointKahler_def, hsec_eq, instantonMass_def]
    fin_cases n <;> dsimp at hn1 hn3 <;> try omega
    all_goals simp only [muTNMidpointMass_apply, Fin.sum_univ_eight]; norm_num; ring
  · rintro rfl; rw [muTNMidpointKahler_def, hsec_eq, instantonMass_def]
    simp only [muTNMidpointMass_apply, Fin.sum_univ_eight]; norm_num
  · intro hn1 hn3 hmKK j; rw [muTNMidpointKahler_def]
    fin_cases n <;> dsimp at hn1 hn3 <;> try omega
    all_goals
      (fin_cases j <;>
        (dsimp only; rw [a7SimpleRoot_apply, boxSimpleRoot_def]; dsimp only;
          rw [curveVolume_sub_right, curveVolume_matterCurve, curveVolume_matterCurve];
          simp only [muTNMidpointMass_apply]; norm_num));
      exact ⟨hmKK, by ring⟩
  · intro C; rw [muTNMidpointKahler_def]
    set m := muTNMidpointMass n mKK; set ml := instantonMass mKK m
    have h := (curveVolume_kahlerClass_mixedGluing_eq_muTN n 0 ml m C).symm
    have hm' : (fun i : Fin 8 ↦ if i.val < 2 * n.val then -m i else m i) = m := by
      ext i; simp only [m, muTNMidpointMass_apply]; split_ifs <;> ring
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ i.val < 2 * n.val), m i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [m, (Finset.mem_filter.mp hi).2]
    rwa [hm', hsum, add_zero] at h

private theorem zmod2_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

private theorem bitVal_le_one (b : ZMod 2) : bitVal b ≤ 1 := by
  rcases zmod2_zero_or_one b with rfl | rfl <;> simp

private theorem two_mul_bitHalfWeight_le_six {v : evenBitVectors} {i : Fin 8} (hi : v.1 i = 0) :
    2 * bitHalfWeight v ≤ 6 := by
  have hsum := two_mul_bitHalfWeight v
  have hb0 := bitVal_le_one (v.1 0); have hb1 := bitVal_le_one (v.1 1)
  have hb2 := bitVal_le_one (v.1 2); have hb3 := bitVal_le_one (v.1 3)
  have hb4 := bitVal_le_one (v.1 4); have hb5 := bitVal_le_one (v.1 5)
  have hb6 := bitVal_le_one (v.1 6); have hb7 := bitVal_le_one (v.1 7)
  simp only [Fin.sum_univ_eight] at hsum
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi;
      rw [hi, bitVal_zero] at hsum; omega)

/-- Mass trajectory for the generalized domain-wall building block
$\mu_{t,\mathbf{n}}^\varepsilon$ ($\mathbf{n} \in \mathcal{S}$). -/
noncomputable def muTWallMass (v : evenBitVectors) (ε mKK t : ℝ) : Fin 8 → ℝ :=
  fun i ↦
    if v.1 i = 1 then mKK / 16 * (ε / 2 - t)
    else mKK / (2 * (8 - 2 * (bitHalfWeight v : ℝ)))

@[simp]
theorem muTWallMass_apply (v : evenBitVectors) (ε mKK t : ℝ) (i : Fin 8) :
    muTWallMass v ε mKK t i =
      if v.1 i = 1 then mKK / 16 * (ε / 2 - t)
      else mKK / (2 * (8 - 2 * (bitHalfWeight v : ℝ))) := by rfl

/-- Continuous Kähler trajectory $\mu_{t,\mathbf{n}}^\varepsilon$ on $[0, \varepsilon]$. -/
noncomputable def muTWallTrajectory (v : evenBitVectors) (ε mKK t : ℝ) : Fin 10 → ℝ :=
  let m := muTWallMass v ε mKK t
  kahlerClass 0 (instantonMass mKK m) m

theorem muTWallTrajectory_def (v : evenBitVectors) (ε mKK t : ℝ) :
    muTWallTrajectory v ε mKK t =
      kahlerClass 0 (instantonMass mKK (muTWallMass v ε mKK t)) (muTWallMass v ε mKK t) := by rfl

/-- Reflection symmetry $t \mapsto \varepsilon - t$ of `muTWallTrajectory` along
$\mu_{t,\mathbf{n}}$. -/
theorem curveVolume_muTWallTrajectory_symm (v : evenBitVectors) (ε mKK t : ℝ) (C : dp9Lattice) :
    curveVolume (muTWallTrajectory v ε mKK (ε - t)) C =
      curveVolume (muTWallTrajectory v ε mKK t) ((muTVec v).carrierEquiv C) := by
  rw [muTWallTrajectory_def, muTWallTrajectory_def]
  set mL := muTWallMass v ε mKK (ε - t); set mR := muTWallMass v ε mKK t
  have hm_rel : ∀ i : Fin 8, mL i = (1 - 2 * (bitVal (v.1 i) : ℝ)) * mR i := fun i ↦ by
    simp only [mL, mR, muTWallMass_apply]
    rcases zmod2_zero_or_one (v.1 i) with h | h
    · simp [h]
    · simp only [h, ↓reduceIte, bitVal_one, Int.cast_one]; ring
  have hsec_eq : ∀ ml : ℝ, ∀ m : Fin 8 → ℝ,
      curveVolume (kahlerClass 0 ml m) rulingSection = ml := fun ml m ↦ by
    rw [curveVolume_rulingSection_eq, kahlerClass_apply]; simp
  refine curveVolume_eq_of_basis (muTVec v).carrierEquiv.toLinearMap ?_ ?_ (fun i ↦ ?_) C
  · change curveVolume _ rulingFiber = curveVolume _ ((muTVec v).carrierEquiv rulingFiber)
    rw [muTVec_carrierEquiv_rulingFiber, curveVolume_rulingFiber, curveVolume_rulingFiber]
  · change curveVolume _ rulingSection = curveVolume _ ((muTVec v).carrierEquiv rulingSection)
    rw [muTVec_carrierEquiv_rulingSection, curveVolume_sub_right, curveVolume_add_right, hsec_eq,
      hsec_eq, curveVolume_zsmul_right, curveVolume_rulingFiber, curveVolume_sum_right]
    simp only [curveVolume_zsmul_right, curveVolume_matterCurve, instantonMass_def, hm_rel,
      Fin.sum_univ_eight]; ring
  · change curveVolume _ (matterCurve i) = curveVolume _ ((muTVec v).carrierEquiv (matterCurve i))
    rw [muTVec_carrierEquiv_matterCurve, curveVolume_matterCurve]
    rcases zmod2_zero_or_one (v.1 i) with h | h
    · simp [h, hm_rel i]
    · simp only [h, ↓reduceIte, curveVolume_sub_right, curveVolume_rulingFiber,
        curveVolume_matterCurve, hm_rel i, bitVal_one, Int.cast_one]; ring

/-- Complete properties of the local domain-wall building block
$\mu_{t,\mathbf{n}}^\varepsilon$. -/
theorem muTWallTrajectory_properties (v : evenBitVectors) (ε mKK : ℝ) :
    let J := muTWallTrajectory v ε mKK
    (∀ C : dp9Lattice, Continuous (fun t ↦ curveVolume (J t) C)) ∧
      (∀ t : ℝ, curveVolume (J t) ellipticFiber = mKK) ∧
      (∀ t : ℝ, curveVolume (J t) rulingFiber = 0) ∧
      (0 < mKK → 0 < curveVolume (J (ε / 2)) rulingSection) ∧
      (∀ C : dp9Lattice,
        curveVolume (J (ε / 2)) ((muTVec v).carrierEquiv C) = curveVolume (J (ε / 2)) C) ∧
      (mKK ≠ 0 → ∀ i : Fin 8, curveVolume (J (ε / 2)) (matterCurve i) = 0 ↔ v.1 i = 1) ∧
      ∀ C : dp9Lattice, curveVolume (J ε) C = curveVolume (J 0) ((muTVec v).carrierEquiv C) := by
  dsimp only
  refine ⟨?_, fun t ↦ by rw [muTWallTrajectory_def, curveVolume_ellipticFiber],
    fun t ↦ by rw [muTWallTrajectory_def, curveVolume_rulingFiber, mul_zero], ?_, ?_, ?_, ?_⟩
  · intro C
    have hcont_m : ∀ i : Fin 8, Continuous (fun t ↦ muTWallMass v ε mKK t i) := fun i ↦ by
      simp only [muTWallMass_apply]; split_ifs <;> fun_prop
    have hcont_J : Continuous (muTWallTrajectory v ε mKK) := by
      refine continuous_pi fun j ↦ ?_
      simp only [muTWallTrajectory_def, kahlerClass_apply, instantonMass_def]
      split_ifs <;> fun_prop
    exact (continuous_curveVolume_left C).comp hcont_J
  · intro hmKK
    rw [muTWallTrajectory_def, curveVolume_rulingSection_eq, kahlerClass_apply]
    simp only [Fin.val_zero, ↓reduceDIte, mul_zero, zero_add, instantonMass_def]
    by_cases hall : ∀ i : Fin 8, v.1 i = 1
    · rw [Finset.sum_eq_zero fun i _ ↦ by simp [hall i]]; linarith
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      have hi₀_zero : v.1 i₀ = 0 := by
        rcases zmod2_zero_or_one (v.1 i₀) with h | h
        · exact h
        · exact absurd h hi₀
      have hle : (2 * bitHalfWeight v : ℝ) ≤ 6 :=
        by exact_mod_cast two_mul_bitHalfWeight_le_six hi₀_zero
      have hne : (8 - 2 * (bitHalfWeight v : ℝ)) ≠ 0 := by linarith
      have hterm : ∀ i : Fin 8, muTWallMass v ε mKK (ε / 2) i =
          (1 - (bitVal (v.1 i) : ℝ)) * (mKK / (2 * (8 - 2 * (bitHalfWeight v : ℝ)))) := fun i ↦ by
        rw [muTWallMass_apply]; rcases zmod2_zero_or_one (v.1 i) with h | h <;> simp [h]
      have hsum_eq : ∑ i : Fin 8, muTWallMass v ε mKK (ε / 2) i = mKK / 2 := by
        simp only [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin]
        have h2 : (∑ i : Fin 8, (bitVal (v.1 i) : ℝ)) = 2 * (bitHalfWeight v : ℝ) := by
          exact_mod_cast (two_mul_bitHalfWeight v).symm
        rw [h2]; field_simp [hne]; ring
      rw [hsum_eq]; linarith
  · intro C
    have h := curveVolume_muTWallTrajectory_symm v ε mKK (ε / 2) C
    rw [show ε - ε / 2 = ε / 2 by ring] at h; exact h.symm
  · intro hmKK i; rw [muTWallTrajectory_def, curveVolume_matterCurve, muTWallMass_apply]
    rcases zmod2_zero_or_one (v.1 i) with h | h
    · simp only [h, zero_ne_one, ↓reduceIte, zero_sub, neg_eq_zero, iff_false]
      have hle : (2 * bitHalfWeight v : ℝ) ≤ 6 :=
        by exact_mod_cast two_mul_bitHalfWeight_le_six h
      exact div_ne_zero hmKK (by linarith)
    · simp [h]
  · intro C; simpa using curveVolume_muTWallTrajectory_symm v ε mKK 0 C

/-! ### 2. Topological Mapping Tori $\mathcal{T}[\mathcal{F}]$ and Circle-Closing Monodromy -/

/-- Fundamental monodromy identification $[\Phi(x), t + 1] = [x, t]$ in
`TauCeti.MappingTorus Φ`. -/
theorem mappingTorus_mk_step {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X) (t : ℝ) (x : X) :
    TauCeti.MappingTorus.mk Φ (Φ x) (t + 1) = TauCeti.MappingTorus.mk Φ x t :=
  TauCeti.MappingTorus.mk_apply_add_one Φ x t

private noncomputable def dp9RealMap (M : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (u : Fin 10 → ℝ) : Fin 10 → ℝ :=
  fun j ↦ ∑ k : Fin 10, u k * (dp9Coord (M.carrierEquiv (dp9Coord.symm (Pi.single k 1))) j : ℝ)

private theorem dp9RealMap_one (u : Fin 10 → ℝ) : dp9RealMap 1 u = u := by
  ext j; simp [dp9RealMap, dp9Isom_one_carrierEquiv, Pi.single_apply]

private theorem dp9RealMap_mul (M₁ M₂ : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (u : Fin 10 → ℝ) : dp9RealMap (M₁ * M₂) u = dp9RealMap M₁ (dp9RealMap M₂ u) := by
  ext j; simp only [dp9RealMap, dp9Isom_mul_carrierEquiv, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum]; congr 1
  set y := M₂.carrierEquiv (dp9Coord.symm (Pi.single k 1))
  have hy : y = ∑ m : Fin 10, dp9Coord y m • dp9Coord.symm (Pi.single m 1) := by
    apply dp9Coord.injective; ext m; simp [Pi.single_apply]
  conv_lhs => rw [hy]
  simp only [map_sum, map_zsmul, Finset.sum_apply, zsmul_eq_mul, Int.cast_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Pi.mul_apply]

/-- Homeomorphism of $H_2(S, \mathbb{R}) \simeq (\mathrm{Fin}\ 10 \to \mathbb{R})$ induced by
$M \in \mathrm{Isometry}(I_{1,9}, I_{1,9})$. -/
noncomputable def dp9RealHomeomorph (M : IntegralLattice.Isometry dp9Lattice dp9Lattice) :
    (Fin 10 → ℝ) ≃ₜ (Fin 10 → ℝ) where
  toFun := dp9RealMap M
  invFun := dp9RealMap M⁻¹
  left_inv u := by rw [← dp9RealMap_mul, inv_mul_cancel, dp9RealMap_one]
  right_inv u := by rw [← dp9RealMap_mul, mul_inv_cancel, dp9RealMap_one]
  continuous_toFun := continuous_pi fun _ ↦ by simp only [dp9RealMap]; fun_prop
  continuous_invFun := continuous_pi fun _ ↦ by simp only [dp9RealMap]; fun_prop

private theorem dp9RealHomeomorph_apply (M : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (u : Fin 10 → ℝ) : dp9RealHomeomorph M u = dp9RealMap M u := rfl

@[simp]
theorem dp9RealHomeomorph_toRealClass (M : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (C : dp9Lattice) : dp9RealHomeomorph M (toRealClass C) = toRealClass (M.carrierEquiv C) := by
  ext j; rw [dp9RealHomeomorph_apply, toRealClass_apply]
  simp only [dp9RealMap, toRealClass_apply]
  have hC : C = ∑ k : Fin 10, dp9Coord C k • dp9Coord.symm (Pi.single k 1) := by
    apply dp9Coord.injective; ext k; simp [Pi.single_apply]
  conv_rhs => rw [hC]
  simp only [map_sum, map_zsmul, Finset.sum_apply, zsmul_eq_mul, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.mul_apply]

private theorem continuous_unitInterval_int_ge (g : unitInterval → ℝ) (hg : Continuous g)
    (hint : ∀ t, ∃ z : ℤ, g t = z) : g 1 ≤ g 0 := by
  by_contra hlt
  obtain ⟨z₀, hz₀⟩ := hint 0
  obtain ⟨z₁, hz₁⟩ := hint 1
  have hz : z₀ < z₁ := Int.cast_lt.mp (hz₀ ▸ hz₁ ▸ (not_le.mp hlt))
  have hmem : g 0 + 1 / 2 ∈ Set.Icc (g 0) (g 1) := by
    have hz' : (z₀ : ℝ) + 1 ≤ z₁ := by exact_mod_cast (by omega : z₀ + 1 ≤ z₁)
    constructor <;> linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
    hg.continuousOn hmem
  obtain ⟨z, hz⟩ := hint t
  have h2 : (2 * z : ℤ) = 2 * z₀ + 1 := by
    exact_mod_cast (by linarith : (2 * (z : ℝ)) = 2 * (z₀ : ℝ) + 1)
  omega

private theorem continuous_unitInterval_int_const (g : unitInterval → ℝ) (hg : Continuous g)
    (hint : ∀ t, ∃ z : ℤ, g t = z) : g 0 = g 1 := by
  have h1 : g 1 ≤ g 0 := continuous_unitInterval_int_ge g hg hint
  have h2 : -g 1 ≤ -g 0 :=
    continuous_unitInterval_int_ge (-g) hg.neg fun t ↦ let ⟨z, hz⟩ := hint t; ⟨-z, by simp [hz]⟩
  linarith

/-- Integrality rigidity of $GL(10, \mathbb{Z})$ monodromies (Section 6): any continuous path of
lattice-preserving maps on $H_2(S, \mathbb{R})$ between `dp9RealHomeomorph M₁` and
`dp9RealHomeomorph M₂` forces $M_1 = M_2$ (in particular, non-trivial monodromies cannot be
continuously deformed to the identity). -/
theorem continuous_latticePreserving_homotopy_eq
    (H : unitInterval → (Fin 10 → ℝ) → (Fin 10 → ℝ))
    (hcont : ∀ x : Fin 10 → ℝ, Continuous (fun t ↦ H t x))
    (hlatt : ∀ (t : unitInterval) (C : dp9Lattice), H t (toRealClass C) ∈ Set.range toRealClass)
    (M₁ M₂ : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (h0 : H 0 = dp9RealHomeomorph M₁) (h1 : H 1 = dp9RealHomeomorph M₂) : M₁ = M₂ := by
  apply dp9Isom_ext
  intro C
  apply dp9Coord.injective
  ext j
  have hconst := continuous_unitInterval_int_const (fun t ↦ H t (toRealClass C) j)
    ((continuous_apply j).comp (hcont (toRealClass C))) fun t ↦ by
      obtain ⟨D, hD⟩ := hlatt t C
      exact ⟨dp9Coord D j, by rw [← hD, toRealClass_apply]⟩
  have hL : H 0 (toRealClass C) j = (dp9Coord (M₁.carrierEquiv C) j : ℝ) := by
    rw [h0, dp9RealHomeomorph_toRealClass, toRealClass_apply]
  have hR : H 1 (toRealClass C) j = (dp9Coord (M₂.carrierEquiv C) j : ℝ) := by
    rw [h1, dp9RealHomeomorph_toRealClass, toRealClass_apply]
  exact Int.cast_injective (α := ℝ) (hL.symm.trans (hconst.trans hR))

/-- Homological mapping torus $\mathcal{T}[\mathcal{F}]$ over $S^1 = \mathbb{R}/\mathbb{Z}$ with
monodromy $\mathcal{M}[2g]$ (`fluxMonodromy g hg`), realized on `TauCeti.MappingTorus`. -/
abbrev HomologicalMappingTorus (g : dp9Lattice) (hg : g ∈ affineE8Submodule) : Type :=
  TauCeti.MappingTorus (dp9RealHomeomorph (fluxMonodromy g hg))

/-- Ordered left-to-right stacking product $\mu_1 \cdots \mu_k$ under `wallComp`. -/
noncomputable def stackWalls :
    List (IntegralLattice.Isometry dp9Lattice dp9Lattice) →
      IntegralLattice.Isometry dp9Lattice dp9Lattice :=
  List.foldr wallComp 1

@[simp]
theorem stackWalls_nil : stackWalls [] = 1 := by rfl

@[simp]
theorem stackWalls_cons (f : IntegralLattice.Isometry dp9Lattice dp9Lattice)
    (fs : List (IntegralLattice.Isometry dp9Lattice dp9Lattice)) :
    stackWalls (f :: fs) = wallComp f (stackWalls fs) := by rfl

theorem wallComp_eq_mul_swap (f g : IntegralLattice.Isometry dp9Lattice dp9Lattice) :
    wallComp f g = g * f :=
  dp9Isom_ext fun x ↦ by rw [wallComp_carrierEquiv_apply, dp9Isom_mul_carrierEquiv]

theorem stackWalls_singleton (f : IntegralLattice.Isometry dp9Lattice dp9Lattice) :
    stackWalls [f] = f := by rw [stackWalls_cons, stackWalls_nil, wallComp_eq_mul_swap, one_mul]

theorem stackWalls_append (l₁ l₂ : List (IntegralLattice.Isometry dp9Lattice dp9Lattice)) :
    stackWalls (l₁ ++ l₂) = wallComp (stackWalls l₁) (stackWalls l₂) := by
  induction l₁ with
  | nil => rw [List.nil_append, stackWalls_nil, wallComp_eq_mul_swap, mul_one]
  | cons f fs ih => simp only [List.cons_append, stackWalls_cons, ih, wallComp_eq_mul_swap,
      mul_assoc]

/-- Circle-closing monodromy characterization: `M` closes every stacked domain-wall trajectory
satisfying $\mathrm{Vol}_{J(L)}(C) = \mathrm{Vol}_{J(0)}(\mathcal{D}(C))$ into
$\mathrm{Vol}_{J(L)}(M(C)) = \mathrm{Vol}_{J(0)}(C)$ iff $M = (\mu_1 \cdots \mu_k)^{-1}$. -/
theorem closing_monodromy_iff (walls : List (IntegralLattice.Isometry dp9Lattice dp9Lattice))
    (M : IntegralLattice.Isometry dp9Lattice dp9Lattice) :
    (∀ J₀ JL : Fin 10 → ℝ,
      (∀ C : dp9Lattice, curveVolume JL C = curveVolume J₀ ((stackWalls walls).carrierEquiv C)) →
      ∀ C : dp9Lattice, curveVolume JL (M.carrierEquiv C) = curveVolume J₀ C) ↔
    M = (stackWalls walls)⁻¹ := by
  constructor
  · intro hclose
    refine eq_inv_of_mul_eq_one_right (dp9Isom_ext fun C ↦ ?_)
    rw [dp9Isom_mul_carrierEquiv, dp9Isom_one_carrierEquiv]
    set W := stackWalls walls; set D := W.carrierEquiv (M.carrierEquiv C)
    have hvol_eq : ∀ J₀ : Fin 10 → ℝ, curveVolume J₀ D = curveVolume J₀ C := fun J₀ ↦ by
      let JL : Fin 10 → ℝ := fun k ↦
        if k.val = 0 then curveVolume J₀ (W.carrierEquiv rulingSection)
        else if k.val = 1 then curveVolume J₀ (W.carrierEquiv rulingFiber)
        else -curveVolume J₀ (W.carrierEquiv (matterCurve ⟨k.val - 2, by omega⟩))
      have hJL : ∀ X : dp9Lattice, curveVolume JL X = curveVolume J₀ (W.carrierEquiv X) := by
        refine curveVolume_eq_of_basis W.carrierEquiv.toLinearMap
          (by rw [curveVolume_rulingFiber_eq]; simp [JL])
          (by rw [curveVolume_rulingSection_eq]; simp [JL]) (fun i ↦ ?_)
        rw [curveVolume_matterCurve_eq]; fin_cases i <;> simp [JL]
      rw [← hJL (M.carrierEquiv C)]; exact hclose J₀ JL hJL C
    have hcoord_m : ∀ i : Fin 8,
        dp9Coord D (Fin.natAdd 2 i) = dp9Coord C (Fin.natAdd 2 i) := fun i ↦ by
      have h := hvol_eq (-Pi.single (Fin.natAdd 2 i) 1)
      fin_cases i <;>
        (simp only [curveVolume_def, realIntersection_def, toRealClass_apply,
          Fin.sum_univ_eight, Fin.natAdd] at h ⊢; norm_num [Pi.single_apply] at h; exact h)
    exact dp9Coord_eq_of_parts
      (Int.cast_injective (α := ℝ) (by
        simpa [curveVolume_def, realIntersection_def, Fin.sum_univ_eight] using
          hvol_eq (Pi.single 1 1)))
      (Int.cast_injective (α := ℝ) (by
        simpa [curveVolume_def, realIntersection_def, Fin.sum_univ_eight] using
          hvol_eq (Pi.single 0 1)))
      hcoord_m
  · rintro rfl J₀ JL hJL C
    rw [hJL, ← dp9Isom_mul_carrierEquiv, mul_inv_cancel, dp9Isom_one_carrierEquiv]

/-- For involutive walls ($\mu_i^2 = 1$), $(\mu_1 \cdots \mu_k)^{-1} = \mu_k \cdots \mu_1$. -/
theorem stackWalls_inv_eq_reverse_of_involutive
    (walls : List (IntegralLattice.Isometry dp9Lattice dp9Lattice))
    (hinv : ∀ w ∈ walls, w * w = 1) : (stackWalls walls)⁻¹ = stackWalls walls.reverse := by
  induction walls with
  | nil => simp
  | cons w ws ih =>
    have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right (hinv w (List.mem_cons_self ..))
    rw [List.reverse_cons, stackWalls_append, stackWalls_singleton, stackWalls_cons,
      wallComp_eq_mul_swap, wallComp_eq_mul_swap, mul_inv_rev,
      ih (fun u hu ↦ hinv u (List.mem_cons_of_mem w hu)), hwinv]

/-- Reversal formula $((\mu_{t,n} \mu_s \mu_{t,4} \mu_s)^2)^{-1} =
(\mu_s \mu_{t,4} \mu_s \mu_{t,n})^2$. -/
theorem wheel_stackWalls_inv (n : Fin 5) :
    (stackWalls ([muTN n, muS, muTN 4, muS] ++ [muTN n, muS, muTN 4, muS]))⁻¹ =
      stackWalls ([muS, muTN 4, muS, muTN n] ++ [muS, muTN 4, muS, muTN n]) := by
  rw [stackWalls_inv_eq_reverse_of_involutive]; · rfl
  intro w hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact muTN_mul_self n
  · exact muS_mul_self
  · exact muTN_mul_self 4
  · exact muS_mul_self

end Papers.arxiv_2608_21238
