module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.LinearSubspace
public import Papers.arxiv_2609_00673.PlanarBranch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Realizability Examples and Nonuniqueness in Section 4.2

Formalization of the three concrete Section 4.2 examples from `arXiv:2609.00673` under standard
Lean axioms:

1. **`\label{ex:torsion-nonrealizable}`**: for $n = 4$ and $(\phi_0, \phi_1) = (0.1, -0.1)$, the
   offsets $\beta = (0, \pi - 0.1, 0.2)$ have empty angular positivity intersection, so no turning
   angles yield a non-orthogonal discrete general helix.
2. **`\label{ex:pi-helix}`**: for $\alpha = 0.9$ and $\psi = (0.6, -0.6, 0.4, 1.0)$, phase
   parametrization gives a unit-edge nonplanar non-orthogonal discrete general helix ($n = 5$)
   with backtracking step $\phi_0 = \pi$ ($T_2 = T_0$), $\phi_1, \phi_2 \notin \{0, \pi\}$, and
   unique axis cosine $\cos(0.9)$.
3. **`\label{ex:nonunique-axis}`**: for $n = 3$, $\theta_0 = \theta_1 = 0.8$, and $\phi_0 = \pi$,
   every realizing polygon has $T_2 = T_0 \neq T_1$, admissible unit helical directions form the
   great circle $S^2 \cap (T_1 - T_0)^\perp$, the plane normals $\pm B_0$ yield the orthogonal
   branch ($\alpha = \pi / 2$), and all other directions on the great circle sweep the full
   non-orthogonal helix-angle interval $[\theta / 2, \pi / 2) = [2/5, \pi / 2)$.

## Source correspondence

- `\label{ex:torsion-nonrealizable}` (`nonrealizablePhi`, `torsionPhaseOffset_nonrealizablePhi`,
  `torsionPhaseInter_nonrealizablePhi_eq_empty`, `not_exists_phaseParametrization_nonrealizablePhi`,
  `not_mem_span_linearSubspace_nonrealizablePhi`, `not_exists_helix_nonrealizablePhi`)
- `\label{ex:pi-helix}` / `\label{fig:pi-helix}` (`piHelixAlpha`, `piHelixPsi`, `piHelixPhi`,
  `piHelixTheta`, `isPhaseParametrization_piHelix`, `piHelix_helicalDirection_of_frenetData`,
  `piHelix_backtracking_and_nonplanar_of_frenetData`, `exists_piHelixPolygon`)
- `\label{ex:nonunique-axis}` / `\label{fig:axis-nonuniqueness}` (`nonuniqueTheta`, `nonuniquePhi`,
  `nonuniquePolygon`, `nonuniquePolygon_spec`, `nonunique_branch_overlap`,
  `nonunique_hasHelicalDirection_eq_greatCircle`, `nonunique_helicalDirection_dichotomy`,
  `nonunique_exists_helicalDirection_of_angle`, `nonunique_min_angle_attained`,
  `nonunique_exists_helicalDirection_of_angle_Icc`)

-/

@[expose] public section

open scoped EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section NonrealizableTorsionExample

/-- Prescribed torsion-angle sequence $(\phi_0, \phi_1) = (0.1, -0.1)$ for $n = 4$. -/
noncomputable def nonrealizablePhi : Fin (4 - 2) → ℝ := ![1 / 10, -1 / 10]

/-- Every entry of `nonrealizablePhi` lies in $(-\pi, \pi]$. -/
theorem nonrealizablePhi_mem_Ioc (j : Fin (4 - 2)) : nonrealizablePhi j ∈ Set.Ioc (-π) π := by
  have hpi := Real.pi_gt_three
  fin_cases j <;> simp [nonrealizablePhi] <;> constructor <;> linarith

/-- Explicit phase offsets $\beta = (0, \pi - 0.1, 0.2)$ for `nonrealizablePhi`. -/
theorem torsionPhaseOffset_nonrealizablePhi :
    torsionPhaseOffset nonrealizablePhi = ![0, π - 1 / 10, 1 / 5] := by
  have h0 : torsionPhaseOffset nonrealizablePhi ⟨0, by decide⟩ = 0 :=
    torsionPhaseOffset_zero (by decide) nonrealizablePhi
  have h1 : torsionPhaseOffset nonrealizablePhi (currFrameIdx (0 : Fin 2)) = π - 1 / 10 := by
    rw [torsionPhaseOffset_succ nonrealizablePhi 0]
    change π - nonrealizablePhi 0 - torsionPhaseOffset nonrealizablePhi ⟨0, by decide⟩ = _
    rw [h0]; simp [nonrealizablePhi]
  have h2 : torsionPhaseOffset nonrealizablePhi (currFrameIdx (1 : Fin 2)) = 1 / 5 := by
    rw [torsionPhaseOffset_succ nonrealizablePhi 1]
    have hprev : prevFrameIdx (n := 4) 1 = currFrameIdx (n := 4) 0 := by ext; simp
    rw [hprev, h1]; simp [nonrealizablePhi]; ring
  ext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

private lemma angle_zsmul_coe_real (k : ℕ) (x : ℝ) :
    (((-1 : ℝ) ^ k * x : ℝ) : Real.Angle) = ((-1 : ℤ) ^ k) • (x : Real.Angle) := by
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk.neg_one_pow]
  · simp [hk.neg_one_pow]

private lemma mem_Ioo_pi_div_two_of_abs_le_pi_cos_pos {x : ℝ} (habs : |x| ≤ π)
    (hcos : 0 < Real.cos x) : x ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  rcases abs_le.mp habs with ⟨hm, hp⟩
  by_contra hnot
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  rcases hnot with h1 | h2
  · have hcn : Real.cos x ≤ 0 := by
      have : Real.cos (-x) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
      simpa [Real.cos_neg] using this
    linarith
  · have hcn : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith [Real.pi_pos])
    linarith

/-- For `nonrealizablePhi`, the angular positivity intersection
$\bigcap_{i=0}^2 \{\psi \in \mathbb{R}/2\pi\mathbb{Z} : \cos((-1)^i\psi + \beta_i) > 0\}$
is empty. -/
theorem torsionPhaseInter_nonrealizablePhi_eq_empty :
    (⋂ i : Fin 3,
      {ψ : Real.Angle |
        0 < Real.Angle.cos
          (((-1 : ℤ) ^ i.1) • ψ + (torsionPhaseOffset nonrealizablePhi i : Real.Angle))}) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro ψ hψ
  rw [Set.mem_iInter] at hψ
  have h0 := hψ 0
  have h1 := hψ 1
  have h2 := hψ 2
  set ψ₀ : ℝ := ψ.toReal
  have hcoe : (ψ₀ : Real.Angle) = ψ := Real.Angle.coe_toReal ψ
  have habs : |ψ₀| ≤ π := Real.Angle.abs_toReal_le_pi ψ
  have hpi := Real.pi_gt_three
  have hoff := torsionPhaseOffset_nonrealizablePhi
  have hcos0 : 0 < Real.cos ψ₀ := by
    simpa [Set.mem_ofPred_eq, congrFun hoff 0, ← hcoe, Real.Angle.cos_coe] using h0
  have hψ₀_mem : ψ₀ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    mem_Ioo_pi_div_two_of_abs_le_pi_cos_pos habs hcos0
  have hcos1 : 0 < -Real.cos (ψ₀ + 1 / 10) := by
    have h1' : 0 < Real.Angle.cos (((-ψ₀ + (π - 1 / 10) : ℝ) : Real.Angle)) := by
      simpa [Set.mem_ofPred_eq, congrFun hoff 1, ← hcoe, pow_one, neg_smul,
        Real.Angle.coe_add, Real.Angle.coe_neg, Real.Angle.coe_sub] using h1
    rw [Real.Angle.cos_coe, show -ψ₀ + (π - 1 / 10) = π - (ψ₀ + 1 / 10) by ring,
      Real.cos_pi_sub] at h1'
    exact h1'
  have hψ₀_gt : π / 2 - 1 / 10 < ψ₀ := by
    by_contra hle
    rw [not_lt] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hpos : 0 < Real.cos (ψ₀ + 1 / 10) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ₀_mem.1], by linarith⟩
      linarith
    · have hzero : Real.cos (ψ₀ + 1 / 10) = 0 := by
        rw [show ψ₀ + 1 / 10 = π / 2 by linarith, Real.cos_pi_div_two]
      linarith
  have hcos2 : 0 < Real.cos (ψ₀ + 1 / 5) := by
    have h2' : 0 < Real.Angle.cos (((ψ₀ + 1 / 5 : ℝ) : Real.Angle)) := by
      simpa [Set.mem_ofPred_eq, congrFun hoff 2, ← hcoe, Real.Angle.coe_add] using h2
    rwa [Real.Angle.cos_coe] at h2'
  have hnonpos : Real.cos (ψ₀ + 1 / 5) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hψ₀_mem.2])
  linarith

/-- No turning-angle sequence in $(0, \pi)$ together with `nonrealizablePhi` admits a phase
parametrization. -/
theorem not_exists_phaseParametrization_nonrealizablePhi :
    ¬ ∃ θ : Fin 3 → ℝ,
      (∀ i : Fin 3, θ i ∈ Set.Ioo 0 π) ∧
      ∃ α ψ, IsPhaseParametrization θ nonrealizablePhi α ψ := by
  rintro ⟨θ, -, α, ψ, hp⟩
  have hmem : (ψ ⟨0, by decide⟩ : Real.Angle) ∈ ⋂ i : Fin 3,
      {ψ' : Real.Angle |
        0 < Real.Angle.cos
          (((-1 : ℤ) ^ i.1) • ψ' + (torsionPhaseOffset nonrealizablePhi i : Real.Angle))} := by
    refine Set.mem_iInter.mpr fun i => ?_
    change 0 < Real.Angle.cos
      (((-1 : ℤ) ^ i.1) • (ψ ⟨0, by decide⟩ : Real.Angle) +
        (torsionPhaseOffset nonrealizablePhi i : Real.Angle))
    rw [← angle_zsmul_coe_real, ← Real.Angle.coe_add,
      ← phase_eq_angle_alt_add_offset (by decide) hp.2.2.2 i, Real.Angle.cos_coe]
    exact Real.cos_pos_of_mem_Ioo (hp.2.1 i)
  rw [torsionPhaseInter_nonrealizablePhi_eq_empty] at hmem
  exact Set.notMem_empty _ hmem

/-- For any turning angles $\theta_i \in (0, \pi)$, the half-turning tangent vector
$(\tan(\theta_i / 2))$ does not lie in the subspace $\mathrm{span}\{a, b\}$ determined by
`nonrealizablePhi`. -/
theorem not_mem_span_linearSubspace_nonrealizablePhi (θ : Fin 3 → ℝ)
    (hθ : ∀ i : Fin 3, θ i ∈ Set.Ioo 0 π) :
    (fun i => Real.tan (θ i / 2)) ∉
      Submodule.span ℝ
        {linearSubspaceVecA nonrealizablePhi, linearSubspaceVecB nonrealizablePhi} := by
  intro hmem
  exact not_exists_phaseParametrization_nonrealizablePhi
    ⟨θ, hθ, (exists_phaseParametrization_iff_mem_span_linearSubspace (n := 4) (by decide) hθ
      nonrealizablePhi).mpr hmem⟩

/-- No Frenet polygonal curve $P : \mathrm{Fin}\,5 \to \mathbb{R}^3$ with torsion angles
`nonrealizablePhi` is a non-orthogonal discrete general helix. -/
theorem not_exists_helix_nonrealizablePhi :
    ¬ ∃ P : Fin 5 → ℝ³,
      IsFrenetPolygonalCurve P ∧
        torsionAngle P = nonrealizablePhi ∧
        IsNonOrthogonalDiscreteGeneralHelix P := by
  rintro ⟨P, hP, htor, hhel⟩
  obtain ⟨α, ψ, hp⟩ :=
    (isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization (n := 4) (by decide)
      hP).mp hhel
  rw [htor] at hp
  exact not_exists_phaseParametrization_nonrealizablePhi
    ⟨turningAngle P, turningAngle_mem_Ioo hP, α, ψ, hp⟩

end NonrealizableTorsionExample

section PiHelixExample

/-- Acute helix angle $\alpha = 0.9$ in Example `\label{ex:pi-helix}`. -/
noncomputable def piHelixAlpha : ℝ := 9 / 10

/-- Phase sequence $\psi = (0.6, -0.6, 0.4, 1.0)$ in Example `\label{ex:pi-helix}`. -/
noncomputable def piHelixPsi : Fin 4 → ℝ := ![3 / 5, -3 / 5, 2 / 5, 1]

/-- Signed torsion angles $(\pi, -\pi + 0.2, \pi - 1.4)$ in Example `\label{ex:pi-helix}`. -/
noncomputable def piHelixPhi : Fin 3 → ℝ := ![π, -π + 1 / 5, π - 7 / 5]

/-- Turning angles $\theta_i = 2 \arctan(\tan(0.9)\cos\psi_i)$ in Example `\label{ex:pi-helix}`. -/
noncomputable def piHelixTheta : Fin 4 → ℝ :=
  fun i => 2 * Real.arctan (Real.tan piHelixAlpha * Real.cos (piHelixPsi i))

/-- The helix angle `piHelixAlpha = 0.9` lies in $(0, \pi / 2)$. -/
theorem piHelixAlpha_mem_Ioo : piHelixAlpha ∈ Set.Ioo 0 (π / 2) := by
  have hpi := Real.pi_gt_three
  exact ⟨by norm_num [piHelixAlpha], by dsimp [piHelixAlpha]; linarith⟩

/-- Every phase `piHelixPsi i` lies in $(-\pi / 2, \pi / 2)$. -/
theorem piHelixPsi_mem_Ioo (i : Fin 4) : piHelixPsi i ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  have hpi := Real.pi_gt_three
  fin_cases i <;> simp [piHelixPsi] <;> constructor <;> linarith

/-- Every torsion angle `piHelixPhi j` lies in $(-\pi, \pi]$. -/
theorem piHelixPhi_mem_Ioc (j : Fin 3) : piHelixPhi j ∈ Set.Ioc (-π) π := by
  have hpi := Real.pi_gt_three
  fin_cases j
  · exact ⟨by simp [piHelixPhi]; linarith, by simp [piHelixPhi]⟩
  · exact ⟨by simp [piHelixPhi], by simp [piHelixPhi]; linarith⟩
  · exact ⟨by simp [piHelixPhi]; linarith, by simp [piHelixPhi]; norm_num⟩

/-- The first torsion angle of `piHelixPhi` equals $\pi$, while the subsequent two lie strictly
away from $\{0, \pi\}$. -/
theorem piHelixPhi_values :
    piHelixPhi 0 = π ∧
      (piHelixPhi 1 ≠ 0 ∧ piHelixPhi 1 ≠ π) ∧
      (piHelixPhi 2 ≠ 0 ∧ piHelixPhi 2 ≠ π) := by
  have hpi := Real.pi_gt_three
  refine ⟨rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [piHelixPhi] <;> linarith

/-- Every turning angle `piHelixTheta i` lies in $(0, \pi)$. -/
theorem piHelixTheta_mem_Ioo (i : Fin 4) : piHelixTheta i ∈ Set.Ioo 0 π := by
  have htan_pos : 0 < Real.tan piHelixAlpha :=
    Real.tan_pos_of_pos_of_lt_pi_div_two piHelixAlpha_mem_Ioo.1 piHelixAlpha_mem_Ioo.2
  have hcos_pos : 0 < Real.cos (piHelixPsi i) :=
    Real.cos_pos_of_mem_Ioo (piHelixPsi_mem_Ioo i)
  have hprod_pos : 0 < Real.tan piHelixAlpha * Real.cos (piHelixPsi i) :=
    mul_pos htan_pos hcos_pos
  dsimp [piHelixTheta]
  exact ⟨mul_pos two_pos (Real.arctan_pos.mpr hprod_pos),
    by linarith [Real.arctan_lt_pi_div_two (Real.tan piHelixAlpha * Real.cos (piHelixPsi i))]⟩

/-- `(piHelixTheta, piHelixPhi, piHelixAlpha, piHelixPsi)` satisfies `IsPhaseParametrization`. -/
theorem isPhaseParametrization_piHelix :
    IsPhaseParametrization (n := 5) piHelixTheta piHelixPhi piHelixAlpha piHelixPsi := by
  refine ⟨piHelixAlpha_mem_Ioo, piHelixPsi_mem_Ioo, fun i => ?_, fun j => ?_⟩
  · dsimp [piHelixTheta]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  · fin_cases j
    · change (π : Real.Angle) = ((π - 3 / 5 - (-3 / 5) : ℝ) : Real.Angle)
      congr 1; ring
    · change ((-π + 1 / 5 : ℝ) : Real.Angle) = ((π - (-3 / 5) - 2 / 5 : ℝ) : Real.Angle)
      rw [show (π - (-3 / 5) - 2 / 5 : ℝ) = π + 1 / 5 by ring,
        Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_neg, Real.Angle.neg_coe_pi]
    · change ((π - 7 / 5 : ℝ) : Real.Angle) = ((π - 2 / 5 - 1 : ℝ) : Real.Angle)
      congr 1; ring

/-- Every Frenet polygonal curve realizing `(piHelixTheta, piHelixPhi)` is a non-orthogonal
discrete general helix admitting a unique positive oriented helical direction $U$, and this
direction satisfies $\langle T_k, U \rangle = \cos(0.9)$ for all $k$. -/
theorem piHelix_helicalDirection_of_frenetData {P : Fin 6 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = piHelixTheta)
    (htor : torsionAngle P = piHelixPhi) :
    IsNonOrthogonalDiscreteGeneralHelix P ∧
      ∃ U : ℝ³, ‖U‖ = 1 ∧
        (∀ k : Fin 5, ⟪unitEdgeTangent P k, U⟫ = Real.cos piHelixAlpha) ∧
        ∀ {U' : ℝ³} {c' : ℝ}, ‖U'‖ = 1 → 0 < c' →
          (∀ k : Fin 5, ⟪unitEdgeTangent P k, U'⟫ = c') →
          U' = U ∧ c' = Real.cos piHelixAlpha := by
  have hpP : IsPhaseParametrization (turningAngle P) (torsionAngle P) piHelixAlpha piHelixPsi := by
    rw [hturn, htor]; exact isPhaseParametrization_piHelix
  have hhel : IsNonOrthogonalDiscreteGeneralHelix P :=
    (isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization (n := 5) (by decide)
      hP).mpr ⟨piHelixAlpha, piHelixPsi, hpP⟩
  obtain ⟨U, hU, c, hc_pos, hc⟩ :=
    exists_positive_helical_direction_of_isNonOrthogonalDiscreteGeneralHelix hhel
  obtain ⟨⟨α', ψ'⟩, ⟨hp', hcosα', -⟩, -⟩ :=
    phaseParametrization_unique_for_direction (n := 5) (by decide) hP hU hc_pos hc
  have hφ1_ne : torsionAngle P 1 ≠ π := by rw [htor]; exact piHelixPhi_values.2.1.2
  have huniq := isPhaseParametrization_unique_of_torsionAngle_ne_pi (n := 5) (by decide)
    (turningAngle_mem_Ioo hP) (torsionAngle_mem_Ioc P) hφ1_ne hp' hpP
  have hc_eq : c = Real.cos piHelixAlpha := by rw [← hcosα', huniq.1]
  have hc_cos : ∀ k : Fin 5, ⟪unitEdgeTangent P k, U⟫ = Real.cos piHelixAlpha := fun k =>
    (hc k).trans hc_eq
  refine ⟨hhel, U, hU, hc_cos, fun {U' c'} hU' hc'_pos hc' => ?_⟩
  exact helicalDirection_unique_of_torsionAngle_ne_pi (n := 5) (by decide) hP hφ1_ne hU' hU
    hc'_pos (hc_eq ▸ hc_pos) hc' hc_cos

/-- Every Frenet polygonal curve realizing `(piHelixTheta, piHelixPhi)` exhibits the backtracking
step $\phi_0 = \pi$ ($T_2 = T_0$), has $\phi_1, \phi_2 \notin \{0, \pi\}$, and is nonplanar (admits
no orthogonal axis and cannot lie in any affine plane). -/
theorem piHelix_backtracking_and_nonplanar_of_frenetData {P : Fin 6 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = piHelixTheta)
    (htor : torsionAngle P = piHelixPhi) :
    torsionAngle P 0 = π ∧
      unitEdgeTangent P 2 = unitEdgeTangent P 0 ∧
      (torsionAngle P 1 ≠ 0 ∧ torsionAngle P 1 ≠ π) ∧
      (torsionAngle P 2 ≠ 0 ∧ torsionAngle P 2 ≠ π) ∧
      (¬ ∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin 5, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
      (¬ ∃ U₀ : ℝ³, U₀ ≠ 0 ∧ ∀ k : Fin 6, ⟪P k - P 0, U₀⟫ = 0) ∧
      (¬ ∃ A : AffineSubspace ℝ ℝ³,
        Module.finrank ℝ A.direction = 2 ∧ ∀ k : Fin 6, P k ∈ A) := by
  have hpP : IsPhaseParametrization (turningAngle P) (torsionAngle P) piHelixAlpha piHelixPsi := by
    rw [hturn, htor]; exact isPhaseParametrization_piHelix
  have hhel : IsNonOrthogonalDiscreteGeneralHelix P :=
    (piHelix_helicalDirection_of_frenetData hP hturn htor).1
  have hphi0 : torsionAngle P 0 = π := htor ▸ piHelixPhi_values.1
  have hphi1 : torsionAngle P 1 ≠ 0 ∧ torsionAngle P 1 ≠ π := htor ▸ piHelixPhi_values.2.1
  have hphi2 : torsionAngle P 2 ≠ 0 ∧ torsionAngle P 2 ≠ π := htor ▸ piHelixPhi_values.2.2
  have hT2 : unitEdgeTangent P 2 = unitEdgeTangent P 0 :=
    (backtracking_torsionAngle_eq_pi_iff hP hpP 0).2.mp hphi0
  have hno_orth : ¬ ∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin 5, ⟪unitEdgeTangent P k, U₀⟫ = 0 := by
    intro horth
    have hall := (branch_overlap_iff_isNonOrthogonal_and_all_torsionAngle_eq_pi
      (n := 5) (by decide) hP).mp ⟨horth, hhel⟩
    exact hphi1.2 (hall.2 1)
  have hno_nonzero : ¬ ∃ U₀ : ℝ³, U₀ ≠ 0 ∧ ∀ k : Fin 6, ⟪P k - P 0, U₀⟫ = 0 := by
    rintro ⟨U₀, hU₀_ne, hU₀_orth⟩
    let U₁ : ℝ³ := ‖U₀‖⁻¹ • U₀
    have hU₁_norm : ‖U₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hU₀_ne)]
    have hU₁_planar : ∀ k : Fin 6, ⟪P k - P 0, U₁⟫ = 0 := fun k => by
      dsimp [U₁]; rw [real_inner_smul_right, hU₀_orth k, mul_zero]
    exact hno_orth ⟨U₁, hU₁_norm, (orthogonal_axis_iff_planar P U₁).mpr hU₁_planar⟩
  have hno_plane :
      ¬ ∃ A : AffineSubspace ℝ ℝ³, Module.finrank ℝ A.direction = 2 ∧ ∀ k : Fin 6, P k ∈ A :=
    fun hplane => hno_orth ((isDiscreteGeneralHelix_zero_iff_mem_affinePlane P).mpr hplane)
  exact ⟨hphi0, hT2, hphi1, hphi2, hno_orth, hno_nonzero, hno_plane⟩

/-- Existence of a unit-edge Frenet polygonal curve $P : \mathrm{Fin}\,6 \to \mathbb{R}^3$
realizing `(piHelixTheta, piHelixPhi)` as a non-orthogonal discrete general helix with helical
direction $U$ satisfying $\langle T_k, U \rangle = \cos(0.9)$. -/
theorem exists_piHelixPolygon :
    ∃ P : Fin 6 → ℝ³,
      IsFrenetPolygonalCurve P ∧
        (∀ k : Fin 5, edgeLength P k = 1) ∧
        turningAngle P = piHelixTheta ∧
        torsionAngle P = piHelixPhi ∧
        IsNonOrthogonalDiscreteGeneralHelix P ∧
        ∃ U : ℝ³, ‖U‖ = 1 ∧ ∀ k : Fin 5, ⟪unitEdgeTangent P k, U⟫ = Real.cos piHelixAlpha := by
  obtain ⟨P₀, hP₀, hturn₀, htor₀, -⟩ :=
    (exists_frenet_helix_iff_exists_phaseParametrization (n := 5) (by decide)
      piHelixTheta_mem_Ioo piHelixPhi_mem_Ioc).mpr
      ⟨piHelixAlpha, piHelixPsi, isPhaseParametrization_piHelix⟩
  let P : Fin 6 → ℝ³ := reedgePolygon P₀ (fun _ => 1)
  have hP : IsFrenetPolygonalCurve P :=
    isFrenetPolygonalCurve_reedgePolygon hP₀ (fun _ => one_pos)
  have hlen : ∀ k : Fin 5, edgeLength P k = 1 :=
    edgeLength_reedgePolygon hP₀.hasNonzeroEdges (fun _ => one_pos)
  have hturn : turningAngle P = piHelixTheta := by
    ext i
    rw [turningAngle_reedgePolygon hP₀.hasNonzeroEdges (fun _ => one_pos) i, hturn₀]
  have htor : torsionAngle P = piHelixPhi := by
    ext j
    rw [torsionAngle_reedgePolygon hP₀.hasNonzeroEdges (fun _ => one_pos) j, htor₀]
  obtain ⟨hhel, U, hU, hc, -⟩ := piHelix_helicalDirection_of_frenetData hP hturn htor
  exact ⟨P, hP, hlen, hturn, htor, hhel, U, hU, hc⟩

end PiHelixExample

section NonuniqueAxisExample

/-- Prescribed constant turning angles $\theta_0 = \theta_1 = 0.8$ for
Example `\label{ex:nonunique-axis}`. -/
noncomputable def nonuniqueTheta : Fin 2 → ℝ := ![4 / 5, 4 / 5]

/-- Prescribed torsion angle $\phi_0 = \pi$ for Example `\label{ex:nonunique-axis}`. -/
noncomputable def nonuniquePhi : Fin 1 → ℝ := ![π]

/-- Every turning angle in `nonuniqueTheta` lies in $(0, \pi)$. -/
theorem nonuniqueTheta_mem_Ioo (i : Fin 2) : nonuniqueTheta i ∈ Set.Ioo 0 π := by
  have hpi := Real.pi_gt_three
  fin_cases i <;> simp [nonuniqueTheta] <;> linarith

/-- Every torsion angle in `nonuniquePhi` lies in $(-\pi, \pi]$. -/
theorem nonuniquePhi_mem_Ioc (j : Fin 1) : nonuniquePhi j ∈ Set.Ioc (-π) π := by
  have hpi := Real.pi_pos
  fin_cases j
  simp [nonuniquePhi]
  linarith

/-- Canonical unit-edge Frenet polygon realizing `(nonuniqueTheta, nonuniquePhi)` for $n = 3$. -/
noncomputable def nonuniquePolygon : Fin 4 → ℝ³ :=
  reconstructPolygon 0 (fun _ => 1)
    (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0]) (WithLp.toLp 2 ![0, 0, 1])
    nonuniqueTheta nonuniquePhi

private lemma standardFrame3_isRightHanded :
    InnerProductGeometry.IsRightHandedFrame3
      (WithLp.toLp 2 ![1, 0, 0] : ℝ³)
      (WithLp.toLp 2 ![0, 1, 0] : ℝ³)
      (WithLp.toLp 2 ![0, 0, 1] : ℝ³) := by
  rw [InnerProductGeometry.isRightHandedFrame3_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : ℝ³)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : ℝ³)]
  · have hsq : ‖(WithLp.toLp 2 ![0, 1, 0] : ℝ³)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1, 0] : ℝ³)]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    norm_num [Fin.sum_univ_three, dotProduct]
  · ext k; fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
      InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two]

/-- `nonuniquePolygon` is a unit-edge Frenet polygonal curve realizing
`(nonuniqueTheta, nonuniquePhi)`. -/
theorem nonuniquePolygon_spec :
    IsFrenetPolygonalCurve nonuniquePolygon ∧
      (∀ k : Fin 3, edgeLength nonuniquePolygon k = 1) ∧
      turningAngle nonuniquePolygon = nonuniqueTheta ∧
      torsionAngle nonuniquePolygon = nonuniquePhi := by
  obtain ⟨hP, -, hlen, hturn, htor, -, -, -⟩ :=
    exists_polygon_of_frenetData (n := 3) (by decide) 0 (fun _ => one_pos)
      standardFrame3_isRightHanded nonuniqueTheta_mem_Ioo nonuniquePhi_mem_Ioc
  exact ⟨hP, fun k => congrFun hlen k, hturn, htor⟩

/-- For any Frenet polygonal curve realizing `(nonuniqueTheta, nonuniquePhi)`, $T_2 = T_0$. -/
theorem nonunique_unitEdgeTangent_two_eq_zero {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) :
    unitEdgeTangent P 2 = unitEdgeTangent P 0 := by
  have hphi : torsionAngle P 0 = π := by rw [htor]; rfl
  have htheta : turningAngle P (currFrameIdx (0 : Fin 1)) =
      turningAngle P (prevFrameIdx (0 : Fin 1)) := by rw [hturn]; rfl
  exact curr_unitEdgeTangent_succ_eq_prev_of_torsionAngle_eq_pi hP 0 hphi htheta

/-- For any Frenet polygonal curve realizing `(nonuniqueTheta, nonuniquePhi)`, $T_0 \neq T_1$. -/
theorem nonunique_unitEdgeTangent_zero_ne_one {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) :
    unitEdgeTangent P 0 ≠ unitEdgeTangent P 1 :=
  unitEdgeTangent_zero_ne_one (n := 3) (by decide) hP

/-- For any Frenet polygonal curve realizing `(nonuniqueTheta, nonuniquePhi)`, the unit edge
tangents alternate between $T_0$ and $T_1$. -/
theorem nonunique_alternating_tangents {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) (k : Fin 3) :
    unitEdgeTangent P k = if Even k.1 then unitEdgeTangent P 0 else unitEdgeTangent P 1 := by
  have h2 := nonunique_unitEdgeTangent_two_eq_zero hP hturn htor
  fin_cases k <;> simp [h2]

/-- For any Frenet polygonal curve realizing `(nonuniqueTheta, nonuniquePhi)`, the tangent set
equals $\{T_0, T_1\}$. -/
theorem nonunique_range_unitEdgeTangent {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) :
    Set.range (unitEdgeTangent P) = {unitEdgeTangent P 0, unitEdgeTangent P 1} := by
  have h2 := nonunique_unitEdgeTangent_two_eq_zero hP hturn htor
  ext X
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩; fin_cases k <;> simp [h2]
  · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]

/-- Any Frenet polygonal curve realizing `(nonuniqueTheta, nonuniquePhi)` lies on the
branch-overlap locus of `branch_overlap_iff` (`PlanarBranch.lean`). -/
theorem nonunique_branch_overlap {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) :
    ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin 3, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ∧
      (Set.range (unitEdgeTangent P)).ncard = 2 := by
  have hpi : ∀ j : Fin (3 - 2), torsionAngle P j = π := fun j => by
    obtain rfl : j = 0 := Fin.ext (Fin.val_eq_zero j); rw [htor]; rfl
  have htheta : ∀ i : Fin (3 - 1), turningAngle P i = turningAngle P ⟨0, by decide⟩ := fun i => by
    rw [hturn]; fin_cases i <;> rfl
  have hover := (branch_overlap_iff (n := 3) (by decide) hP).1.mpr ⟨hpi, htheta⟩
  exact ⟨hover, (branch_overlap_iff (n := 3) (by decide) hP).2.2.2.mp hover⟩

/-- Predicate characterization of helical directions for `(nonuniqueTheta, nonuniquePhi)`:
$U$ is a helical direction if and only if $\|U\| = 1$ and $\langle T_1 - T_0, U \rangle = 0$. -/
theorem nonunique_hasHelicalDirection_iff {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) (U : ℝ³) :
    HasHelicalDirection P U ↔
      ‖U‖ = 1 ∧ ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, U⟫ = 0 :=
  hasHelicalDirection_of_alternating_iff (n := 3) (by decide)
    (nonunique_alternating_tangents hP hturn htor) U

/-- **Great-circle characterization (`\label{ex:nonunique-axis}`)**: for any Frenet polygonal curve
realizing `(nonuniqueTheta, nonuniquePhi)`, the admissible unit helical directions form the great
circle $S^2 \cap (T_1 - T_0)^\perp$. -/
theorem nonunique_hasHelicalDirection_eq_greatCircle {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) :
    {U : ℝ³ | HasHelicalDirection P U} =
      Metric.sphere (0 : ℝ³) 1 ∩ {U : ℝ³ | ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, U⟫ = 0} := by
  ext U
  rw [Set.mem_ofPred_eq, nonunique_hasHelicalDirection_iff hP hturn htor U]
  simp

section GreatCircleFrame

private noncomputable def nonuniqueE1 (P : Fin 4 → ℝ³) : ℝ³ :=
  ‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖⁻¹ •
    (unitEdgeTangent P 0 + unitEdgeTangent P 1)

private noncomputable def nonuniqueE2 (P : Fin 4 → ℝ³) : ℝ³ :=
  ‖unitEdgeTangent P 1 - unitEdgeTangent P 0‖⁻¹ •
    (unitEdgeTangent P 1 - unitEdgeTangent P 0)

private lemma cos_two_fifths_pos : 0 < Real.cos (2 / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

private lemma sin_two_fifths_pos : 0 < Real.sin (2 / 5) :=
  Real.sin_pos_of_mem_Ioo ⟨by norm_num, by linarith [Real.pi_gt_three]⟩

private lemma nonunique_inner_T0_B0 (P : Fin 4 → ℝ³) :
    ⟪unitEdgeTangent P 0, discreteBinormal P 0⟫ = 0 :=
  inner_prevEdgeTangent_discreteBinormal P 0

private lemma nonunique_inner_T1_B0 (P : Fin 4 → ℝ³) :
    ⟪unitEdgeTangent P 1, discreteBinormal P 0⟫ = 0 :=
  inner_currEdgeTangent_discreteBinormal P 0

private lemma nonunique_inner_tangents {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta) :
    ⟪unitEdgeTangent P 0, unitEdgeTangent P 1⟫ = Real.cos (4 / 5) := by
  have hc := cos_turningAngle hP.hasNonzeroEdges 0; rw [hturn] at hc; exact hc.symm

private lemma nonunique_norm_add {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta) :
    ‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖ = 2 * Real.cos (2 / 5) := by
  have hcos : 1 + Real.cos (4 / 5 : ℝ) = 2 * Real.cos (2 / 5) ^ 2 := by
    rw [show (4 / 5 : ℝ) = 2 * (2 / 5) by ring, Real.cos_two_mul]; ring
  have h01 := nonunique_inner_tangents hP hturn
  have h10 : ⟪unitEdgeTangent P 1, unitEdgeTangent P 0⟫ = Real.cos (4 / 5) :=
    (real_inner_comm _ _).trans h01
  have hsq : ‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖ ^ 2 = (2 * Real.cos (2 / 5)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_self_unitEdgeTangent hP.hasNonzeroEdges 0,
      inner_self_unitEdgeTangent hP.hasNonzeroEdges 1, h01, h10]
    linarith [hcos]
  nlinarith [norm_nonneg (unitEdgeTangent P 0 + unitEdgeTangent P 1), cos_two_fifths_pos]

private lemma nonunique_norm_sub {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta) :
    ‖unitEdgeTangent P 1 - unitEdgeTangent P 0‖ = 2 * Real.sin (2 / 5) := by
  have hcos : 1 - Real.cos (4 / 5 : ℝ) = 2 * Real.sin (2 / 5) ^ 2 := by
    rw [show (4 / 5 : ℝ) = 2 * (2 / 5) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (2 / 5)]
  have h01 := nonunique_inner_tangents hP hturn
  have h10 : ⟪unitEdgeTangent P 1, unitEdgeTangent P 0⟫ = Real.cos (4 / 5) :=
    (real_inner_comm _ _).trans h01
  have hsq : ‖unitEdgeTangent P 1 - unitEdgeTangent P 0‖ ^ 2 = (2 * Real.sin (2 / 5)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_unitEdgeTangent hP.hasNonzeroEdges 0,
      inner_self_unitEdgeTangent hP.hasNonzeroEdges 1, h01, h10]
    linarith [hcos]
  nlinarith [norm_nonneg (unitEdgeTangent P 1 - unitEdgeTangent P 0), sin_two_fifths_pos]

private lemma nonunique_frame_isRightHanded {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta) :
    InnerProductGeometry.IsRightHandedFrame3
      (nonuniqueE1 P) (nonuniqueE2 P) (discreteBinormal P 0) := by
  have hw_pos : 0 < ‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖ := by
    rw [nonunique_norm_add hP hturn]; exact mul_pos two_pos cos_two_fifths_pos
  have hd_pos : 0 < ‖unitEdgeTangent P 1 - unitEdgeTangent P 0‖ := by
    rw [nonunique_norm_sub hP hturn]; exact mul_pos two_pos sin_two_fifths_pos
  have he₁_norm : ‖nonuniqueE1 P‖ = 1 := by
    dsimp [nonuniqueE1]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
  have he₂_norm : ‖nonuniqueE2 P‖ = 1 := by
    dsimp [nonuniqueE2]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hd_pos.ne']
  have he₁₂ : ⟪nonuniqueE1 P, nonuniqueE2 P⟫ = 0 := by
    dsimp [nonuniqueE1, nonuniqueE2]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, inner_self_unitEdgeTangent hP.hasNonzeroEdges 0,
      inner_self_unitEdgeTangent hP.hasNonzeroEdges 1,
      real_inner_comm (unitEdgeTangent P 1) (unitEdgeTangent P 0)]
    ring
  have hcross : InnerProductGeometry.cross3 (nonuniqueE1 P) (nonuniqueE2 P) =
      discreteBinormal P 0 := by
    have hcr0 : InnerProductGeometry.cross3
        (unitEdgeTangent P 0 + unitEdgeTangent P 1)
        (unitEdgeTangent P 1 - unitEdgeTangent P 0) =
        (2 * Real.sin (4 / 5)) • discreteBinormal P 0 := by
      have hcr_t := cross3_prev_curr_unitEdgeTangent hP 0
      change InnerProductGeometry.cross3 (unitEdgeTangent P 0) (unitEdgeTangent P 1) =
        Real.sin (turningAngle P 0) • discreteBinormal P 0 at hcr_t
      rw [hturn] at hcr_t
      have hcr_t' : InnerProductGeometry.cross3 (unitEdgeTangent P 0) (unitEdgeTangent P 1) =
          Real.sin (4 / 5) • discreteBinormal P 0 := hcr_t
      rw [InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_sub_right,
        InnerProductGeometry.cross3_sub_right, InnerProductGeometry.cross3_self,
        InnerProductGeometry.cross3_self, sub_zero, zero_sub,
        InnerProductGeometry.cross3_anticomm (unitEdgeTangent P 1), neg_neg, hcr_t',
        ← two_smul ℝ, smul_smul]
    have hsin45 : 2 * Real.sin (4 / 5 : ℝ) =
        ‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖ *
          ‖unitEdgeTangent P 1 - unitEdgeTangent P 0‖ := by
      rw [nonunique_norm_add hP hturn, nonunique_norm_sub hP hturn,
        show (4 / 5 : ℝ) = 2 * (2 / 5) by ring, Real.sin_two_mul]
      ring
    dsimp [nonuniqueE1, nonuniqueE2]
    rw [InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right, hcr0,
      smul_smul, smul_smul, hsin45,
      show ‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖⁻¹ *
          ‖unitEdgeTangent P 1 - unitEdgeTangent P 0‖⁻¹ *
          (‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖ *
            ‖unitEdgeTangent P 1 - unitEdgeTangent P 0‖) = 1 by
        field_simp [hw_pos.ne', hd_pos.ne'],
      one_smul]
  exact (InnerProductGeometry.isRightHandedFrame3_iff _ _ _).mpr
    ⟨he₁_norm, he₂_norm, he₁₂, hcross.symm⟩

private lemma nonunique_inner_T0_e1 {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta) :
    ⟪unitEdgeTangent P 0, nonuniqueE1 P⟫ = Real.cos (2 / 5) := by
  have hcos : 1 + Real.cos (4 / 5 : ℝ) = 2 * Real.cos (2 / 5) ^ 2 := by
    rw [show (4 / 5 : ℝ) = 2 * (2 / 5) by ring, Real.cos_two_mul]; ring
  dsimp [nonuniqueE1]
  rw [real_inner_smul_right, inner_add_right,
    inner_self_unitEdgeTangent hP.hasNonzeroEdges 0, nonunique_inner_tangents hP hturn,
    nonunique_norm_add hP hturn, hcos]
  have hne : Real.cos (2 / 5) ≠ 0 := cos_two_fifths_pos.ne'
  field_simp [hne]

private lemma nonunique_inner_sub_e1 {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) :
    ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, nonuniqueE1 P⟫ = 0 := by
  dsimp [nonuniqueE1]
  rw [real_inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
    inner_self_unitEdgeTangent hP.hasNonzeroEdges 0,
    inner_self_unitEdgeTangent hP.hasNonzeroEdges 1,
    real_inner_comm (unitEdgeTangent P 1) (unitEdgeTangent P 0)]
  ring

private lemma nonunique_greatCircle_coords {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) {U : ℝ³}
    (hU : ‖U‖ = 1) (hperp : ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, U⟫ = 0) :
    let a : ℝ := ⟪nonuniqueE1 P, U⟫
    let b : ℝ := ⟪discreteBinormal P 0, U⟫
    U = a • nonuniqueE1 P + b • discreteBinormal P 0 ∧
      a ^ 2 + b ^ 2 = 1 ∧
      ∀ k : Fin 3, ⟪unitEdgeTangent P k, U⟫ = a * Real.cos (2 / 5) := by
  intro a b
  have hf := nonunique_frame_isRightHanded hP hturn
  have he₂U : ⟪nonuniqueE2 P, U⟫ = 0 := by
    dsimp [nonuniqueE2]
    rw [real_inner_smul_left, hperp, mul_zero]
  have hU_eq : U = a • nonuniqueE1 P + b • discreteBinormal P 0 := by
    have hexp := hf.eq_inner_smul_add U
    rw [he₂U, zero_smul, add_zero] at hexp
    exact hexp
  have hab_sq : a ^ 2 + b ^ 2 = 1 := by
    have hnorm : ‖U‖ ^ 2 = 1 := by rw [hU, one_pow]
    conv_lhs at hnorm => rw [hU_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_b, hf.inner_b_t, hf.inner_b_b] at hnorm
    linarith
  have hT0 : ⟪unitEdgeTangent P 0, U⟫ = a * Real.cos (2 / 5) := by
    conv_lhs => rw [hU_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      nonunique_inner_T0_e1 hP hturn, nonunique_inner_T0_B0 P, mul_zero, add_zero, mul_comm]
  have hT1 : ⟪unitEdgeTangent P 1, U⟫ = a * Real.cos (2 / 5) := by
    rw [← hT0]
    exact sub_eq_zero.mp (by simpa [inner_sub_left] using hperp)
  have hT_all : ∀ k : Fin 3, ⟪unitEdgeTangent P k, U⟫ = a * Real.cos (2 / 5) := fun k => by
    fin_cases k <;> dsimp
    · exact hT0
    · exact hT1
    · rw [nonunique_unitEdgeTangent_two_eq_zero hP hturn htor]; exact hT0
  exact ⟨hU_eq, hab_sq, hT_all⟩

end GreatCircleFrame

/-- **Orthogonal vs. non-orthogonal dichotomy on the great circle (`\label{ex:nonunique-axis}`)**:
on any Frenet polygon realizing `(nonuniqueTheta, nonuniquePhi)`, the two opposite plane normals
$\pm B_0$ lie on the great circle and form the orthogonal branch ($\alpha = \pi/2$), whereas every
other vector $U$ on the great circle is a non-orthogonal helical direction whose acute helix angle
lies in $[\theta/2, \pi/2) = [2/5, \pi/2)$. Every vector on the great circle has acute helix angle
in $[2/5, \pi/2]$. -/
theorem nonunique_helicalDirection_dichotomy {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) :
    discreteBinormal P 0 ≠ -discreteBinormal P 0 ∧
      (∀ s ∈ ({discreteBinormal P 0, -discreteBinormal P 0} : Set ℝ³),
        HasHelicalDirection P s ∧
          (∀ k : Fin 3, ⟪unitEdgeTangent P k, s⟫ = 0) ∧
          Real.arccos |⟪unitEdgeTangent P 0, s⟫| = π / 2) ∧
      ∀ U : ℝ³, HasHelicalDirection P U →
        Real.arccos |⟪unitEdgeTangent P 0, U⟫| ∈ Set.Icc (2 / 5) (π / 2) ∧
        (U ≠ discreteBinormal P 0 → U ≠ -discreteBinormal P 0 →
          (∀ k : Fin 3, ⟪unitEdgeTangent P k, U⟫ ≠ 0) ∧
            Real.arccos |⟪unitEdgeTangent P 0, U⟫| ∈ Set.Ico (2 / 5) (π / 2)) := by
  have hB_norm : ‖discreteBinormal P 0‖ = 1 := norm_discreteBinormal hP 0
  have hB_ne_neg : discreteBinormal P 0 ≠ -discreteBinormal P 0 := by
    intro h
    have h0 : discreteBinormal P 0 = 0 := by
      have : (2 : ℝ) • discreteBinormal P 0 = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    rw [h0, norm_zero] at hB_norm
    exact zero_ne_one hB_norm
  have hB_hel : HasHelicalDirection P (discreteBinormal P 0) := by
    rw [nonunique_hasHelicalDirection_iff hP hturn htor]
    refine ⟨hB_norm, ?_⟩
    rw [inner_sub_left, nonunique_inner_T1_B0 P, nonunique_inner_T0_B0 P, sub_self]
  have hB_orth : ∀ k : Fin 3, ⟪unitEdgeTangent P k, discreteBinormal P 0⟫ = 0 := fun k => by
    fin_cases k <;> dsimp
    · exact nonunique_inner_T0_B0 P
    · exact nonunique_inner_T1_B0 P
    · rw [nonunique_unitEdgeTangent_two_eq_zero hP hturn htor]; exact nonunique_inner_T0_B0 P
  have hpair : ∀ s ∈ ({discreteBinormal P 0, -discreteBinormal P 0} : Set ℝ³),
      HasHelicalDirection P s ∧ (∀ k : Fin 3, ⟪unitEdgeTangent P k, s⟫ = 0) ∧
        Real.arccos |⟪unitEdgeTangent P 0, s⟫| = π / 2 := by
    rintro s (rfl | rfl)
    · exact ⟨hB_hel, hB_orth, by simp [hB_orth 0]⟩
    · refine ⟨(hasHelicalDirection_neg P (discreteBinormal P 0)).mpr hB_hel,
        fun k => by rw [inner_neg_right, hB_orth k, neg_zero],
        by simp [inner_neg_right, hB_orth 0]⟩
  refine ⟨hB_ne_neg, hpair, fun U hU_hel => ?_⟩
  obtain ⟨hU_norm, hU_perp⟩ := (nonunique_hasHelicalDirection_iff hP hturn htor U).mp hU_hel
  obtain ⟨hU_eq, hab_sq, hT_all⟩ := nonunique_greatCircle_coords hP hturn htor hU_norm hU_perp
  set a : ℝ := ⟪nonuniqueE1 P, U⟫
  set b : ℝ := ⟪discreteBinormal P 0, U⟫
  have ha_abs_le : |a| ≤ 1 := by
    have : |a| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg b]
    exact (abs_le_of_sq_le_sq' this (by norm_num)).2
  have hcos_pos : 0 < Real.cos (2 / 5) := cos_two_fifths_pos
  have hT0_le : |⟪unitEdgeTangent P 0, U⟫| ≤ Real.cos (2 / 5) := by
    rw [hT_all 0, abs_mul, abs_of_pos hcos_pos]
    exact mul_le_of_le_one_left hcos_pos.le ha_abs_le
  have h_ge : 2 / 5 ≤ Real.arccos |⟪unitEdgeTangent P 0, U⟫| := by
    have harccos : Real.arccos (Real.cos (2 / 5)) = 2 / 5 :=
      Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])
    rw [← harccos]
    exact Real.arccos_le_arccos hT0_le
  have h_le : Real.arccos |⟪unitEdgeTangent P 0, U⟫| ≤ π / 2 :=
    Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  refine ⟨⟨h_ge, h_le⟩, fun hne_pos hne_neg => ?_⟩
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow two_ne_zero, zero_add] at hab_sq
    rcases sq_eq_one_iff.mp hab_sq with hb1 | hbm1
    · exact hne_pos (by rw [hU_eq, ha0, zero_smul, zero_add, hb1, one_smul])
    · exact hne_neg (by rw [hU_eq, ha0, zero_smul, zero_add, hbm1, neg_one_smul])
  have hT_ne : ∀ k : Fin 3, ⟪unitEdgeTangent P k, U⟫ ≠ 0 := fun k => by
    rw [hT_all k]; exact mul_ne_zero ha_ne hcos_pos.ne'
  exact ⟨hT_ne, h_ge, Real.arccos_lt_pi_div_two.mpr (abs_pos.mpr (hT_ne 0))⟩

/-- **Full continuous helix-angle range (`\label{ex:nonunique-axis}`)**: for every
$\alpha \in [\theta/2, \pi/2) = [2/5, \pi/2)$, there exists a non-orthogonal helical direction $U$
on the great circle $S^2 \cap (T_1 - T_0)^\perp$ with $\langle T_k, U \rangle = \cos\alpha$ and
acute helix angle $\arccos|\langle T_0, U \rangle| = \alpha$. -/
theorem nonunique_exists_helicalDirection_of_angle {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) {α : ℝ} (hα : α ∈ Set.Ico (2 / 5) (π / 2)) :
    ∃ U : ℝ³,
      HasHelicalDirection P U ∧
        U ∈ Metric.sphere (0 : ℝ³) 1 ∩
          {V : ℝ³ | ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, V⟫ = 0} ∧
        (∀ k : Fin 3, ⟪unitEdgeTangent P k, U⟫ = Real.cos α) ∧
        Real.arccos |⟪unitEdgeTangent P 0, U⟫| = α := by
  have hpi := Real.pi_gt_three
  have hcos_α_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hcos_le : Real.cos α ≤ Real.cos (2 / 5) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [hα.2, Real.pi_pos]) hα.1
  let a : ℝ := Real.cos α / Real.cos (2 / 5)
  have ha_le : a ≤ 1 := (div_le_one cos_two_fifths_pos).mpr hcos_le
  have ha_nonneg : 0 ≤ a := div_nonneg hcos_α_pos.le cos_two_fifths_pos.le
  have ha_sq_le : a ^ 2 ≤ 1 := by nlinarith
  let b : ℝ := √(1 - a ^ 2)
  let U : ℝ³ := a • nonuniqueE1 P + b • discreteBinormal P 0
  have hf := nonunique_frame_isRightHanded hP hturn
  have hU_norm : ‖U‖ = 1 := by
    have hsq : ‖U‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [U]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hf.inner_t_t, hf.inner_t_b, hf.inner_b_t, hf.inner_b_b]
      have hb_sq : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ha_sq_le)
      linarith
    nlinarith [norm_nonneg U]
  have hU_perp : ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, U⟫ = 0 := by
    have hB_perp : ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, discreteBinormal P 0⟫ = 0 := by
      rw [inner_sub_left, nonunique_inner_T1_B0 P, nonunique_inner_T0_B0 P, sub_self]
    dsimp only [U]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      nonunique_inner_sub_e1 hP, hB_perp, mul_zero, mul_zero, add_zero]
  have hU_gc : U ∈ Metric.sphere (0 : ℝ³) 1 ∩
      {V : ℝ³ | ⟪unitEdgeTangent P 1 - unitEdgeTangent P 0, V⟫ = 0} :=
    ⟨by simpa using hU_norm, hU_perp⟩
  have hU_hel : HasHelicalDirection P U :=
    (nonunique_hasHelicalDirection_iff hP hturn htor U).mpr ⟨hU_norm, hU_perp⟩
  have hT0 : ⟪unitEdgeTangent P 0, U⟫ = Real.cos α := by
    dsimp only [U]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      nonunique_inner_T0_e1 hP hturn, nonunique_inner_T0_B0 P, mul_zero, add_zero]
    dsimp [a]
    exact div_mul_cancel₀ _ cos_two_fifths_pos.ne'
  have hT_all : ∀ k : Fin 3, ⟪unitEdgeTangent P k, U⟫ = Real.cos α := fun k => by
    fin_cases k <;> dsimp
    · exact hT0
    · rw [← hT0]
      exact sub_eq_zero.mp (by simpa [inner_sub_left] using hU_perp)
    · rw [nonunique_unitEdgeTangent_two_eq_zero hP hturn htor]; exact hT0
  have harccos : Real.arccos |⟪unitEdgeTangent P 0, U⟫| = α := by
    rw [hT0, abs_of_pos hcos_α_pos]
    exact Real.arccos_cos (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  exact ⟨U, hU_hel, hU_gc, hT_all, harccos⟩

/-- **Attainment of the minimum angle $\alpha = \theta / 2 = 2 / 5$**: the normalized sum
$U_{\min} = \|T_0 + T_1\|^{-1}(T_0 + T_1)$ lies on the great circle and attains
$\langle T_k, U_{\min} \rangle = \cos(2/5)$, giving acute helix angle $2/5$. -/
theorem nonunique_min_angle_attained {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) :
    let Umin : ℝ³ := ‖unitEdgeTangent P 0 + unitEdgeTangent P 1‖⁻¹ •
      (unitEdgeTangent P 0 + unitEdgeTangent P 1)
    HasHelicalDirection P Umin ∧
      (∀ k : Fin 3, ⟪unitEdgeTangent P k, Umin⟫ = Real.cos (2 / 5)) ∧
      Real.arccos |⟪unitEdgeTangent P 0, Umin⟫| = 2 / 5 := by
  change HasHelicalDirection P (nonuniqueE1 P) ∧
    (∀ k : Fin 3, ⟪unitEdgeTangent P k, nonuniqueE1 P⟫ = Real.cos (2 / 5)) ∧
    Real.arccos |⟪unitEdgeTangent P 0, nonuniqueE1 P⟫| = 2 / 5
  have hf := nonunique_frame_isRightHanded hP hturn
  have hperp := nonunique_inner_sub_e1 hP
  have hhel : HasHelicalDirection P (nonuniqueE1 P) :=
    (nonunique_hasHelicalDirection_iff hP hturn htor (nonuniqueE1 P)).mpr ⟨hf.norm_t, hperp⟩
  have hT0 := nonunique_inner_T0_e1 hP hturn
  have hT_all : ∀ k : Fin 3, ⟪unitEdgeTangent P k, nonuniqueE1 P⟫ = Real.cos (2 / 5) := fun k => by
    fin_cases k <;> dsimp
    · exact hT0
    · rw [← hT0]; exact sub_eq_zero.mp (by simpa [inner_sub_left] using hperp)
    · rw [nonunique_unitEdgeTangent_two_eq_zero hP hturn htor]; exact hT0
  have harccos : Real.arccos |⟪unitEdgeTangent P 0, nonuniqueE1 P⟫| = 2 / 5 := by
    rw [hT0, abs_of_pos cos_two_fifths_pos]
    exact Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])
  exact ⟨hhel, hT_all, harccos⟩

/-- **Full closed-interval range $[\theta/2, \pi/2] = [2/5, \pi/2]$**: every angle
$\alpha \in [2/5, \pi/2]$ is realized on the great circle $S^2 \cap (T_1 - T_0)^\perp$ with
$\langle T_k, U \rangle = \cos\alpha$ and $\arccos|\langle T_0, U \rangle| = \alpha$, including
the orthogonal endpoint $\alpha = \pi/2$ at $U = B_0$. -/
theorem nonunique_exists_helicalDirection_of_angle_Icc {P : Fin 4 → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hturn : turningAngle P = nonuniqueTheta)
    (htor : torsionAngle P = nonuniquePhi) {α : ℝ} (hα : α ∈ Set.Icc (2 / 5) (π / 2)) :
    ∃ U : ℝ³,
      HasHelicalDirection P U ∧
        (∀ k : Fin 3, ⟪unitEdgeTangent P k, U⟫ = Real.cos α) ∧
        Real.arccos |⟪unitEdgeTangent P 0, U⟫| = α := by
  rcases lt_or_eq_of_le hα.2 with hlt | rfl
  · obtain ⟨U, hhel, -, hT, harc⟩ :=
      nonunique_exists_helicalDirection_of_angle hP hturn htor ⟨hα.1, hlt⟩
    exact ⟨U, hhel, hT, harc⟩
  · obtain ⟨-, hpair, -⟩ := nonunique_helicalDirection_dichotomy hP hturn htor
    obtain ⟨hhel, hT, harc⟩ := hpair (discreteBinormal P 0) (Set.mem_insert _ _)
    exact ⟨discreteBinormal P 0, hhel, fun k => by rw [hT k, Real.cos_pi_div_two], harc⟩

end NonuniqueAxisExample

end Papers.arxiv_2609_00673
