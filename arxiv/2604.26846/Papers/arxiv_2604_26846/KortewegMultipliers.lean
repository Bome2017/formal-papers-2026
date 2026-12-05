module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zagorka Matić, Srboljub Simić, and Peter Ván, "Constitutive Modelling of Korteweg Fluids Using
Liu's Method", arXiv:2604.26846 (v1), https://arxiv.org/abs/2604.26846. Original paper
copyright (c) 2026 Zagorka Matić, Srboljub Simić, and Peter Ván, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_26846.KortewegSetup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korteweg Fluids: Computation of Lagrange Multipliers

Formalizes Section 4.4 ("Computation of the multipliers") of *Constitutive Modelling of Korteweg
Fluids Using Liu's Method* (`arXiv:2604.26846v1`), determining the Lagrange multipliers
$(\Lambda^\rho, \Lambda^{\mathbf{v}}, \Lambda^e, \Lambda^{\nabla\rho})$ and the state-space
independences of the specific entropy function $s(e, \mathcal{C}_s)$ from the Liu equations.

## Main declarations

- `Papers.arxiv_2604_26846.korteweg_lamV_eq_neg_lamE_mul_v`,
  `Papers.arxiv_2604_26846.korteweg_lamRho_prelim`,
  `Papers.arxiv_2604_26846.korteweg_multipliers_prelim`: preliminary relations
  `\eqref{modifikovana Trho Kortevegovi fluidi}` and `\eqref{Tv_i' Kortevegovi fluidi}`
  (`Lemma \ref{Lema:Lambda1}`).
- `Papers.arxiv_2604_26846.korteweg_s_hessRho_rel`,
  `Papers.arxiv_2604_26846.korteweg_s_theta_rel`,
  `Papers.arxiv_2604_26846.korteweg_s_gradTheta_rel`,
  `Papers.arxiv_2604_26846.korteweg_s_strain_rel`,
  `Papers.arxiv_2604_26846.korteweg_lamE_eq_inv_theta`,
  `Papers.arxiv_2604_26846.korteweg_sBase_independences`,
  `Papers.arxiv_2604_26846.korteweg_theorem_lamE`: energy multiplier $\Lambda^e = 1/\theta$
  (`\eqref{mnozitelj Lambda-e Kortevegovi fluidi}`) and vanishing of
  $\partial s/\partial\rho_{,kl}$, $\partial s/\partial\theta_{,k}$, and
  $\partial s/\partial D_{kl}$ (`\eqref{s-argumenti Kortevegovi fluidi}`,
  `Theorem \ref{Te:Lambda-e}`).
- `Papers.arxiv_2604_26846.korteweg_lamRho_explicit`,
  `Papers.arxiv_2604_26846.korteweg_lamV_explicit`,
  `Papers.arxiv_2604_26846.korteweg_multipliers_lamRho_lamV`: explicit expressions
  `\eqref{mnozitelj Lambda-rho Kortevegovi fluidi}` and
  `\eqref{mnozitelj Lambda-vi Kortevegovi fluidi}` (`Corollary`).
- `Papers.arxiv_2604_26846.kCoeffVorticity_expand`,
  `Papers.arxiv_2604_26846.korteweg_vorticity_reduced`,
  `Papers.arxiv_2604_26846.korteweg_vorticity_iff_symmetric_outer`,
  `Papers.arxiv_2604_26846.korteweg_lamGradRho_capillary_satisfies`,
  `Papers.arxiv_2604_26846.korteweg_symmetric_outer_iff_collinear`: vorticity reduction
  `\eqref{WijReduced Kortevegovi fluidi}`, outer-product symmetry
  `\eqref{Lambda-grad-rho simetrija}`, and capillary multiplier form
  `\eqref{mnozitelj Lambda-grad-rho Kortevegovi fluidi}` (`Theorem \ref{Te:Lambda-grad-rho}`).

## Source correspondence

Corresponds to Section 4.4 of
`MSV_Korteweg_Fluids.tex` (`arXiv:2604.26846v1`):
- `Lemma \ref{Lema:Lambda1}` (`\eqref{modifikovana Trho Kortevegovi fluidi}`,
  `\eqref{Tv_i' Kortevegovi fluidi}`): `korteweg_lamV_eq_neg_lamE_mul_v`,
  `korteweg_lamRho_prelim`, `korteweg_multipliers_prelim`.
- `Theorem \ref{Te:Lambda-e}` (`\eqref{s po rho-kl}`–`\eqref{s-argumenti Kortevegovi fluidi}`):
  `korteweg_s_hessRho_rel`, `korteweg_s_theta_rel`, `korteweg_s_gradTheta_rel`,
  `korteweg_s_strain_rel`, `korteweg_lamE_eq_inv_theta`, `korteweg_sBase_independences`,
  `korteweg_theorem_lamE`.
- `Corollary` (`\eqref{mnozitelj Lambda-rho Kortevegovi fluidi}`,
  `\eqref{mnozitelj Lambda-vi Kortevegovi fluidi}`): `korteweg_lamRho_explicit`,
  `korteweg_lamV_explicit`, `korteweg_multipliers_lamRho_lamV`.
- `Theorem \ref{Te:Lambda-grad-rho}` (`\eqref{WijExpand Kortevegovi fluidi}`–
  `\eqref{mnozitelj Lambda-grad-rho Kortevegovi fluidi}`): `kCoeffVorticity_expand`,
  `korteweg_vorticity_reduced`, `korteweg_vorticity_iff_symmetric_outer`,
  `korteweg_lamGradRho_capillary_satisfies`, `korteweg_symmetric_outer_iff_collinear`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_26846

/-! ### Preliminary multiplier relations (`Lemma \ref{Lema:Lambda1}`) -/

/-- Momentum multiplier relation `\eqref{Tv_i' Kortevegovi fluidi}` from `Lemma \ref{Lema:Lambda1}`:
when $\rho \neq 0$, vanishing of the $\partial_t v_i$ coefficient `\eqref{Tv_i Kortevegovi fluidi}`
yields $\Lambda^{v_i} = -\Lambda^e v_i$. -/
theorem korteweg_lamV_eq_neg_lamE_mul_v {st : KortewegState} {v : Vec3} {L : KortewegMultipliers}
    (hrho : st.rho ≠ 0) (hTv : ∀ i : Fin 3, kCoeffDtV st v L i = 0) :
    ∀ i : Fin 3, L.lamV i = -L.lamE * v i := by
  intro i
  have hi := hTv i
  rw [kCoeffDtV_def] at hi
  have hmul : (L.lamV i + L.lamE * v i) * st.rho = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hzero | hrho0
  · linarith
  · exact absurd hrho0 hrho

/-- Preliminary mass multiplier relation `\eqref{modifikovana Trho Kortevegovi fluidi}` from
`Lemma \ref{Lema:Lambda1}`: substituting $\Lambda^{v_i} = -\Lambda^e v_i$ into the vanishing
$\partial_t \rho$ coefficient `\eqref{Trho Kortevegovi fluidi}` expresses $\Lambda^\rho$ in terms
of $\Lambda^e$. -/
theorem korteweg_lamRho_prelim {st : KortewegState} {v : Vec3} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0)
    (hTrho : kCoeffDtRho st v C L = 0)
    (hTv : ∀ i : Fin 3, kCoeffDtV st v L i = 0) :
    L.lamRho = C.sTotalFn st + st.rho * C.totalRho st + (1 / 2 : ℝ) * L.lamE * ‖v‖ ^ 2 -
      L.lamE * C.eFn st - L.lamE * st.rho * ksDRho C.eFn st := by
  have hvi := korteweg_lamV_eq_neg_lamE_mul_v hrho hTv
  rw [kCoeffDtRho_def] at hTrho
  have hdot : ∑ i : Fin 3, L.lamV i * v i = -L.lamE * ‖v‖ ^ 2 := by
    rw [vec3_norm_sq_eq_sum]
    simp only [hvi, Fin.sum_univ_three]
    ring
  rw [hdot] at hTrho
  linarith

/-- Combined preliminary multiplier relations (`Lemma \ref{Lema:Lambda1}`,
`\eqref{modifikovana Trho Kortevegovi fluidi}` and `\eqref{Tv_i' Kortevegovi fluidi}`). -/
theorem korteweg_multipliers_prelim {st : KortewegState} {v : Vec3} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0)
    (hTrho : kCoeffDtRho st v C L = 0)
    (hTv : ∀ i : Fin 3, kCoeffDtV st v L i = 0) :
    (L.lamRho = C.sTotalFn st + st.rho * C.totalRho st + (1 / 2 : ℝ) * L.lamE * ‖v‖ ^ 2 -
        L.lamE * C.eFn st - L.lamE * st.rho * ksDRho C.eFn st) ∧
      (∀ i : Fin 3, L.lamV i = -L.lamE * v i) :=
  ⟨korteweg_lamRho_prelim hrho hTrho hTv, korteweg_lamV_eq_neg_lamE_mul_v hrho hTv⟩

/-! ### Energy multiplier and entropy independences (`Theorem \ref{Te:Lambda-e}`) -/

/-- Reduced $\partial_t \rho_{,kl}$ relation `\eqref{s po rho-kl}`:
$(\partial s/\partial e - \Lambda^e)\,\partial e/\partial \rho_{,kl} +
\partial s/\partial \rho_{,kl} = 0$. -/
theorem korteweg_s_hessRho_rel {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} {k l : Fin 3} (hrho : st.rho ≠ 0)
    (hTrho_kl : kCoeffDtHessRho st C L k l = 0) :
    (ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
        ksDHessRho k l C.eFn st +
      subDHessRho k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0 := by
  rw [kCoeffDtHessRho_def, kortewegTotalHessRho_def] at hTrho_kl
  have hmul : st.rho *
      ((ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
        ksDHessRho k l C.eFn st +
      subDHessRho k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with hrho0 | hrel
  · exact absurd hrho0 hrho
  · exact hrel

/-- Reduced $\partial_t \theta$ relation `\eqref{s po theta}`:
$(\partial s/\partial e - \Lambda^e)\,\partial e/\partial \theta = 0$. -/
theorem korteweg_s_theta_rel {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0)
    (hTtheta : kCoeffDtTheta st C L = 0) :
    (ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
      ksDTheta C.eFn st = 0 := by
  rw [kCoeffDtTheta_def, kortewegTotalTheta_def] at hTtheta
  have hmul : st.rho *
      ((ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
        ksDTheta C.eFn st) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with hrho0 | hrel
  · exact absurd hrho0 hrho
  · exact hrel

/-- Reduced $\partial_t \theta_{,k}$ relation `\eqref{s po theta-k}`:
$(\partial s/\partial e - \Lambda^e)\,\partial e/\partial \theta_{,k} +
\partial s/\partial \theta_{,k} = 0$. -/
theorem korteweg_s_gradTheta_rel {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} {k : Fin 3} (hrho : st.rho ≠ 0)
    (hTtheta_k : kCoeffDtGradTheta st C L k = 0) :
    (ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
        ksDGradTheta k C.eFn st +
      subDGradTheta k C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0 := by
  rw [kCoeffDtGradTheta_def, kortewegTotalGradTheta_def] at hTtheta_k
  have hmul : st.rho *
      ((ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
        ksDGradTheta k C.eFn st +
      subDGradTheta k C.sBaseFn (C.eFn st) (kortewegSubStateOf st)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with hrho0 | hrel
  · exact absurd hrho0 hrho
  · exact hrel

/-- Reduced $\partial_t D_{kl}$ relation `\eqref{s po D-kl}`:
$(\partial s/\partial e - \Lambda^e)\,\partial e/\partial D_{kl} +
\partial s/\partial D_{kl} = 0$. -/
theorem korteweg_s_strain_rel {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} {k l : Fin 3} (hrho : st.rho ≠ 0)
    (hTD_kl : kCoeffDtStrain st C L k l = 0) :
    (ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
        ksDStrain k l C.eFn st +
      subDStrain k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0 := by
  rw [kCoeffDtStrain_def, kortewegTotalStrain_def] at hTD_kl
  have hmul : st.rho *
      ((ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE) *
        ksDStrain k l C.eFn st +
      subDStrain k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with hrho0 | hrel
  · exact absurd hrho0 hrho
  · exact hrel

/-- Energy multiplier determination `\eqref{mnozitelj Lambda-e Kortevegovi fluidi}` from
`Theorem \ref{Te:Lambda-e}`: when $\rho \neq 0$, $\partial e/\partial\theta \neq 0$, and
$\partial s/\partial e = 1/\theta$, vanishing of `\eqref{Ttheta Kortevegovi fluidi}` yields
$\Lambda^e = 1/\theta$. -/
theorem korteweg_lamE_eq_inv_theta {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0) (he_theta : ksDTheta C.eFn st ≠ 0)
    (hthermo : KortewegThermoRelations C st)
    (hTtheta : kCoeffDtTheta st C L = 0) :
    L.lamE = 1 / st.theta := by
  have hrel := korteweg_s_theta_rel hrho hTtheta
  rw [kortewegThermoRelations_iff] at hthermo
  rcases mul_eq_zero.mp hrel with hdiff | he0
  · have hs_eq : ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = L.lamE :=
      sub_eq_zero.mp hdiff
    rw [← hs_eq, hthermo.1]
  · exact absurd he0 he_theta

/-- State-space independences `\eqref{s-argumenti Kortevegovi fluidi}` from
`Theorem \ref{Te:Lambda-e}`: $s_{\mathrm{base}}$ is independent of $\rho_{,kl}$,
$\theta_{,k}$, and $D_{kl}$. -/
theorem korteweg_sBase_independences {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0) (he_theta : ksDTheta C.eFn st ≠ 0)
    (hthermo : KortewegThermoRelations C st)
    (hTtheta : kCoeffDtTheta st C L = 0)
    (hTrho_kl : ∀ k l : Fin 3, kCoeffDtHessRho st C L k l = 0)
    (hTtheta_k : ∀ k : Fin 3, kCoeffDtGradTheta st C L k = 0)
    (hTD_kl : ∀ k l : Fin 3, kCoeffDtStrain st C L k l = 0) :
    (∀ k l : Fin 3, subDHessRho k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0) ∧
      (∀ k : Fin 3, subDGradTheta k C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0) ∧
      (∀ k l : Fin 3, subDStrain k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0) := by
  have hlamE := korteweg_lamE_eq_inv_theta hrho he_theta hthermo hTtheta
  rw [kortewegThermoRelations_iff] at hthermo
  have hdiff : ksDE C.sBaseFn (C.eFn st) (kortewegSubStateOf st) - L.lamE = 0 := by
    rw [hthermo.1, hlamE, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · intro k l
    have hrel := korteweg_s_hessRho_rel hrho (hTrho_kl k l)
    rw [hdiff, zero_mul, zero_add] at hrel
    exact hrel
  · intro k
    have hrel := korteweg_s_gradTheta_rel hrho (hTtheta_k k)
    rw [hdiff, zero_mul, zero_add] at hrel
    exact hrel
  · intro k l
    have hrel := korteweg_s_strain_rel hrho (hTD_kl k l)
    rw [hdiff, zero_mul, zero_add] at hrel
    exact hrel

/-- Combined `Theorem \ref{Te:Lambda-e}`: determination of $\Lambda^e = 1/\theta$
(`\eqref{mnozitelj Lambda-e Kortevegovi fluidi}`) together with the entropy state-space
independences `\eqref{s-argumenti Kortevegovi fluidi}`. -/
theorem korteweg_theorem_lamE {st : KortewegState} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0) (he_theta : ksDTheta C.eFn st ≠ 0)
    (hthermo : KortewegThermoRelations C st)
    (hTtheta : kCoeffDtTheta st C L = 0)
    (hTrho_kl : ∀ k l : Fin 3, kCoeffDtHessRho st C L k l = 0)
    (hTtheta_k : ∀ k : Fin 3, kCoeffDtGradTheta st C L k = 0)
    (hTD_kl : ∀ k l : Fin 3, kCoeffDtStrain st C L k l = 0) :
    L.lamE = 1 / st.theta ∧
      (∀ k l : Fin 3, subDHessRho k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0) ∧
      (∀ k : Fin 3, subDGradTheta k C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0) ∧
      (∀ k l : Fin 3, subDStrain k l C.sBaseFn (C.eFn st) (kortewegSubStateOf st) = 0) :=
  ⟨korteweg_lamE_eq_inv_theta hrho he_theta hthermo hTtheta,
    korteweg_sBase_independences hrho he_theta hthermo hTtheta hTrho_kl hTtheta_k hTD_kl⟩

/-! ### Explicit mass and momentum multipliers (`Corollary`) -/

/-- Explicit mass multiplier `\eqref{mnozitelj Lambda-rho Kortevegovi fluidi}` from the
Corollary to `Theorem \ref{Te:Lambda-e}`:
$\Lambda^\rho = -\frac{1}{\theta}(e - \theta s + p/\rho - \frac{1}{2}|\mathbf{v}|^2)$. -/
theorem korteweg_lamRho_explicit {st : KortewegState} {v : Vec3} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0) (htheta : st.theta ≠ 0)
    (he_theta : ksDTheta C.eFn st ≠ 0) (hthermo : KortewegThermoRelations C st)
    (hTrho : kCoeffDtRho st v C L = 0)
    (hTv : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hTtheta : kCoeffDtTheta st C L = 0) :
    L.lamRho = -(1 / st.theta) * (C.eFn st - st.theta * C.sTotalFn st +
      C.pFn st / st.rho - (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  have hlamRho := korteweg_lamRho_prelim hrho hTrho hTv
  have hlamE := korteweg_lamE_eq_inv_theta hrho he_theta hthermo hTtheta
  rw [kortewegThermoRelations_iff] at hthermo
  rw [hlamRho, hlamE, kortewegTotalRho_def, hthermo.1, hthermo.2]
  field_simp [hrho, htheta]
  ring

/-- Explicit momentum multiplier `\eqref{mnozitelj Lambda-vi Kortevegovi fluidi}` from the
Corollary to `Theorem \ref{Te:Lambda-e}`: $\Lambda^{v_i} = -v_i / \theta$. -/
theorem korteweg_lamV_explicit {st : KortewegState} {v : Vec3} {C : KortewegConstitutive}
    {L : KortewegMultipliers} (hrho : st.rho ≠ 0)
    (he_theta : ksDTheta C.eFn st ≠ 0) (hthermo : KortewegThermoRelations C st)
    (hTv : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hTtheta : kCoeffDtTheta st C L = 0) :
    ∀ i : Fin 3, L.lamV i = -(v i / st.theta) := by
  have hlamV := korteweg_lamV_eq_neg_lamE_mul_v hrho hTv
  have hlamE := korteweg_lamE_eq_inv_theta hrho he_theta hthermo hTtheta
  intro i
  rw [hlamV i, hlamE]
  ring

/-- Combined Corollary determining $\Lambda^\rho$
(`\eqref{mnozitelj Lambda-rho Kortevegovi fluidi}`) and $\Lambda^{v_i}$
(`\eqref{mnozitelj Lambda-vi Kortevegovi fluidi}`). -/
theorem korteweg_multipliers_lamRho_lamV {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers}
    (hrho : st.rho ≠ 0) (htheta : st.theta ≠ 0)
    (he_theta : ksDTheta C.eFn st ≠ 0) (hthermo : KortewegThermoRelations C st)
    (hTrho : kCoeffDtRho st v C L = 0)
    (hTv : ∀ i : Fin 3, kCoeffDtV st v L i = 0)
    (hTtheta : kCoeffDtTheta st C L = 0) :
    (L.lamRho = -(1 / st.theta) * (C.eFn st - st.theta * C.sTotalFn st +
        C.pFn st / st.rho - (1 / 2 : ℝ) * ‖v‖ ^ 2)) ∧
      (∀ i : Fin 3, L.lamV i = -(v i / st.theta)) :=
  ⟨korteweg_lamRho_explicit hrho htheta he_theta hthermo hTrho hTv hTtheta,
    korteweg_lamV_explicit hrho he_theta hthermo hTv hTtheta⟩

/-! ### Density-gradient multiplier (`Theorem \ref{Te:Lambda-grad-rho}`) -/

/-- Expanded vorticity contraction `\eqref{WijExpand Kortevegovi fluidi}` separating the
vanishing momentum-multiplier combination $-\rho(\Lambda^{v_i} + \Lambda^e v_i)v_j W_{ij}$. -/
theorem kCoeffVorticity_expand (st : KortewegState) (v : Vec3) (C : KortewegConstitutive)
    (L : KortewegMultipliers) (W : Mat3) :
    (∑ i : Fin 3, ∑ j : Fin 3, W i j * kCoeffVorticity st v C L i j) =
      (∑ i : Fin 3, ∑ j : Fin 3, -st.rho * (L.lamV i + L.lamE * v i) * v j * W i j) +
        L.lamE * matContract (C.tFn st) W -
        ∑ i : Fin 3, ∑ j : Fin 3, L.lamGradRho j * st.gradRho i * W i j := by
  simp only [kCoeffVorticity_def, matContract_def, Fin.sum_univ_three]
  ring

/-- Reduced vorticity orthogonality condition `\eqref{WijReduced Kortevegovi fluidi}`: when
$\Lambda^{v_i} = -\Lambda^e v_i$ and the stress tensor $t_{ij}$ is symmetric, vanishing of
the vorticity contraction reduces to
$\sum_{i,j} \Lambda^{\nabla\rho}_j \rho_{,i} W_{ij} = 0$. -/
theorem korteweg_vorticity_reduced {st : KortewegState} {v : Vec3} {C : KortewegConstitutive}
    {L : KortewegMultipliers} {W : Mat3}
    (hT_sym : IsSymmetricMat (C.tFn st)) (hW_skew : IsSkewMat W)
    (hlamV : ∀ i : Fin 3, L.lamV i = -L.lamE * v i)
    (hWij : ∑ i : Fin 3, ∑ j : Fin 3, W i j * kCoeffVorticity st v C L i j = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, L.lamGradRho j * st.gradRho i * W i j = 0 := by
  rw [kCoeffVorticity_expand, matContract_sym_skew hT_sym hW_skew] at hWij
  have hv_zero :
      (∑ i : Fin 3, ∑ j : Fin 3, -st.rho * (L.lamV i + L.lamE * v i) * v j * W i j) = 0 := by
    simp only [hlamV, Fin.sum_univ_three]
    ring
  rw [hv_zero] at hWij
  linarith

/-- Orthogonality of the outer product $\Lambda^{\nabla\rho}_j \rho_{,i}$ to all
skew-symmetric matrices $W_{ij}$ is equivalent to symmetry of the outer product
`\eqref{Lambda-grad-rho simetrija}`:
$\Lambda^{\nabla\rho}_j \rho_{,i} = \Lambda^{\nabla\rho}_i \rho_{,j}$. -/
theorem korteweg_vorticity_iff_symmetric_outer (st : KortewegState) (L : KortewegMultipliers) :
    (∀ W : Mat3, IsSkewMat W → ∑ i : Fin 3, ∑ j : Fin 3,
        L.lamGradRho j * st.gradRho i * W i j = 0) ↔
      ∀ i j : Fin 3, L.lamGradRho j * st.gradRho i = L.lamGradRho i * st.gradRho j := by
  constructor
  · intro h i j
    let W : Mat3 := fun a b ↦ matBasis i j a b - matBasis j i a b
    have hW_skew : IsSkewMat W := by
      intro a b
      simp only [W, matBasis_apply]
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
    have hW := h W hW_skew
    simp only [W, matBasis_apply, Fin.sum_univ_three] at hW
    fin_cases i <;> fin_cases j <;> simp at hW ⊢ <;> linarith
  · intro hsym W hW
    have hA_sym : IsSymmetricMat (fun i j : Fin 3 ↦ L.lamGradRho j * st.gradRho i) :=
      fun i j ↦ hsym i j
    simpa only [matContract_def] using matContract_sym_skew hA_sym hW

/-- Verification of `Theorem \ref{Te:Lambda-grad-rho}`
(`\eqref{mnozitelj Lambda-grad-rho Kortevegovi fluidi}` / `\eqref{Lambda-grad-rho konacno}`):
for any scalar capillary coefficient $\alpha(\rho, \theta)$, setting
$\Lambda^{\nabla\rho}_i = \frac{1}{\theta} \alpha(\rho, \theta) \rho_{,i}$ satisfies the
outer-product symmetry `\eqref{Lambda-grad-rho simetrija}` and eliminates the full vorticity
contraction `∑ i, ∑ j, W i j * kCoeffVorticity st v C L i j = 0` for every skew-symmetric `W`. -/
theorem korteweg_lamGradRho_capillary_satisfies {st : KortewegState} {v : Vec3}
    {C : KortewegConstitutive} {L : KortewegMultipliers} (alpha : ℝ → ℝ → ℝ)
    (hT_sym : IsSymmetricMat (C.tFn st))
    (hlamV : ∀ i : Fin 3, L.lamV i = -L.lamE * v i)
    (hlamGrad : L.lamGradRho =
      WithLp.toLp 2 (fun i ↦ (1 / st.theta) * alpha st.rho st.theta * st.gradRho i)) :
    (∀ i j : Fin 3, L.lamGradRho j * st.gradRho i = L.lamGradRho i * st.gradRho j) ∧
      (∀ W : Mat3, IsSkewMat W →
        ∑ i : Fin 3, ∑ j : Fin 3, W i j * kCoeffVorticity st v C L i j = 0) := by
  have hsym : ∀ i j : Fin 3, L.lamGradRho j * st.gradRho i = L.lamGradRho i * st.gradRho j := by
    intro i j
    rw [hlamGrad]
    ring
  refine ⟨hsym, ?_⟩
  intro W hW
  rw [kCoeffVorticity_expand, matContract_sym_skew hT_sym hW]
  have hv_zero :
      (∑ i : Fin 3, ∑ j : Fin 3, -st.rho * (L.lamV i + L.lamE * v i) * v j * W i j) = 0 := by
    simp only [hlamV, Fin.sum_univ_three]
    ring
  have hgrad_zero : ∑ i : Fin 3, ∑ j : Fin 3, L.lamGradRho j * st.gradRho i * W i j = 0 :=
    (korteweg_vorticity_iff_symmetric_outer st L).mpr hsym W hW
  rw [hv_zero, hgrad_zero]
  ring

/-- Characterization of outer-product symmetry `\eqref{Lambda-grad-rho simetrija}` when
$\theta \neq 0$ and $\nabla\rho \neq 0$: $\Lambda^{\nabla\rho}_j \rho_{,i} =
\Lambda^{\nabla\rho}_i \rho_{,j}$ holds if and only if $\Lambda^{\nabla\rho}_i =
\frac{1}{\theta} c\,\rho_{,i}$ for some scalar $c \in \mathbb{R}$. -/
theorem korteweg_symmetric_outer_iff_collinear {st : KortewegState} {L : KortewegMultipliers}
    (htheta : st.theta ≠ 0) (hgrad : st.gradRho ≠ 0) :
    (∀ i j : Fin 3, L.lamGradRho j * st.gradRho i = L.lamGradRho i * st.gradRho j) ↔
      ∃ c : ℝ, ∀ i : Fin 3, L.lamGradRho i = (1 / st.theta) * c * st.gradRho i := by
  constructor
  · intro hsym
    have hex : ∃ k : Fin 3, st.gradRho k ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hgrad
      ext k
      exact hno k
    rcases hex with ⟨k, hk⟩
    refine ⟨st.theta * (L.lamGradRho k / st.gradRho k), fun i ↦ ?_⟩
    have hik := hsym i k
    field_simp [htheta, hk] at hik ⊢
    exact hik.symm
  · rintro ⟨c, hc⟩ i j
    rw [hc i, hc j]
    ring

end Papers.arxiv_2604_26846
