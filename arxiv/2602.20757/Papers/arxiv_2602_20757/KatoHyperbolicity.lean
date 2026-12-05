module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.ModelDefs

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrized Wave Speeds and Kato Hyperbolicity for the GLM-CGL System

Formalization of the symmetrized Godunov+GLM wave speeds (Section 3.3) and Kato
hyperbolicity and wave-speed regime orderings (Appendix A) for the GLM-CGL equations of
Singh, Kumar, Bhoriya, and Balsara (`arXiv:2602.20757v2`) under standard Lean axioms.

## Main declarations

* Unit magnetic field bounds and directional Kato Alfvén formulas:
  `unitBX_sq_mem_Icc`, `unitBY_sq_mem_Icc`, `katoAlfvenSq_unitBX`, `katoAlfvenSq_unitBY`.
* Symmetrized wave speeds (`cas-sc-main.tex:569-581`): `symDisc`, `symDisc_nonneg`,
  `symSlowSq_nonneg`, `symSlowSq_le_symFastSq`, `symFastSq_add_symSlowSq`,
  `symFastSq_mul_symSlowSq`, `symSlowSq_le_perpSoundSq_le_symFastSq`,
  `glmCglEigTilde_disc_nonneg`.
* Kato hyperbolicity & ordering regimes (`cas-sc-main.tex:1297-1356`): `katoDisc_nonneg`,
  `katoAlfvenSq_nonneg`, `katoDiscShift_nonpos`, `katoSlowSq_nonneg`,
  `katoSlowSq_le_katoFastSq`, `katoAlfvenSq_quad_eval`, `katoRegime1_order`,
  `katoRegime2_order`, `katoRegime2_strict`, `katoRegime3_order`, `katoRegime3_strict`.

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 3.3 (`\eqref{eq:eigenval_x}`, `\eqref{eq:eigenval_y}`),
  Appendix A (`\label{Eiegn_value_admissible domain}`, `cas-sc-main.tex:1297-1356`).
-/

public section

namespace Papers.arxiv_2602_20757

section SymmetrizedAndKatoWaveSpeeds

private lemma unitSq_mem_Icc_aux {a b c : ℝ} :
    (a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  by_cases h0 : a ^ 2 + b ^ 2 + c ^ 2 = 0
  · simp [h0]
  · have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_pow, Real.sq_sqrt hpos.le, div_le_one hpos]
    linarith [sq_nonneg b, sq_nonneg c]

/-- Squared unit magnetic field `x`-component `b_x^2` lies in `[0, 1]`. -/
theorem unitBX_sq_mem_Icc (U : Fin 10 → ℝ) : unitBX U ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitBX_apply, magNorm_apply]
  exact unitSq_mem_Icc_aux

/-- Squared unit magnetic field `y`-component `b_y^2` lies in `[0, 1]`. -/
theorem unitBY_sq_mem_Icc (U : Fin 10 → ℝ) : unitBY U ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitBY_apply, magNorm_apply]
  have hcomm : U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 = U 7 ^ 2 + U 6 ^ 2 + U 8 ^ 2 := by ring
  rw [hcomm]
  exact unitSq_mem_Icc_aux

/-- Equivalence between `katoAlfvenSq` at `u = b_x^2` and
`(B_x^2 - (p_\parallel - p_\perp) b_x^2) / \rho`. -/
theorem katoAlfvenSq_unitBX (U : Fin 10 → ℝ) :
    katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) (unitBX U ^ 2) =
      (U 6 ^ 2 - (U 4 - pPerp U) * unitBX U ^ 2) / U 0 := by
  rw [katoAlfvenSq_apply, unitBX_apply, magNorm_apply, magSq_apply]
  by_cases h0 : U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 = 0
  · have h6 : U 6 = 0 := by nlinarith [sq_nonneg (U 6), sq_nonneg (U 7), sq_nonneg (U 8)]
    simp [h6]
  · have hpos : 0 < U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring

/-- Equivalence between `katoAlfvenSq` at `u = b_y^2` and
`(B_y^2 - (p_\parallel - p_\perp) b_y^2) / \rho`. -/
theorem katoAlfvenSq_unitBY (U : Fin 10 → ℝ) :
    katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) (unitBY U ^ 2) =
      (U 7 ^ 2 - (U 4 - pPerp U) * unitBY U ^ 2) / U 0 := by
  rw [katoAlfvenSq_apply, unitBY_apply, magNorm_apply, magSq_apply]
  by_cases h0 : U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 = 0
  · have h7 : U 7 = 0 := by nlinarith [sq_nonneg (U 6), sq_nonneg (U 7), sq_nonneg (U 8)]
    simp [h7]
  · have hpos : 0 < U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring

/-- Symmetrized fast/slow discriminant `(v_a^2 + a^2)^2 - 4 v_{ad}^2 a^2`. -/
noncomputable def symDisc (U : Fin 10 → ℝ) (Bd : ℝ) : ℝ :=
  (totalAlfvenSq U + perpSoundSq U) ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U

/-- Definitional expansion of `symDisc`. -/
theorem symDisc_def (U : Fin 10 → ℝ) (Bd : ℝ) :
    symDisc U Bd =
      (totalAlfvenSq U + perpSoundSq U) ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U := by rfl

@[simp] theorem symDisc_apply (U : Fin 10 → ℝ) (Bd : ℝ) :
    symDisc U Bd =
      (totalAlfvenSq U + perpSoundSq U) ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U := by rfl

/-- Sum-of-squares form of the symmetrized discriminant `symDisc`. -/
theorem symDisc_eq (U : Fin 10 → ℝ) (Bd : ℝ) :
    symDisc U Bd =
      (totalAlfvenSq U - perpSoundSq U) ^ 2 +
        4 * (totalAlfvenSq U - dirAlfvenSq U Bd) * perpSoundSq U := by
  rw [symDisc_def]
  ring

/-- Nonnegativity of `symDisc` when `\rho > 0`, `p_\perp \ge 0`, and `B_d^2 \le |\mathbf{B}|^2`. -/
theorem symDisc_nonneg {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    0 ≤ symDisc U Bd := by
  rw [symDisc_eq]
  have ha : 0 ≤ perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have hdiff : 0 ≤ totalAlfvenSq U - dirAlfvenSq U Bd := by
    rw [totalAlfvenSq_apply, dirAlfvenSq_apply, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hBd) hρ.le
  positivity

/-- Nonnegativity of `symSlowSq` when `\rho > 0` and `p_\perp \ge 0`. -/
theorem symSlowSq_nonneg {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) :
    0 ≤ symSlowSq U Bd := by
  rw [symSlowSq_apply]
  set s := totalAlfvenSq U + perpSoundSq U
  set d := s ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U
  have hs : 0 ≤ s := by
    rw [show s = magSq U / U 0 + 2 * pPerp U / U 0 by
      simp only [s, totalAlfvenSq_apply, perpSoundSq_apply]]
    rw [magSq_apply]
    positivity
  have hprod : 0 ≤ dirAlfvenSq U Bd * perpSoundSq U := by
    rw [dirAlfvenSq_apply, perpSoundSq_apply]
    positivity
  have hdle : Real.sqrt d ≤ s := by
    rw [Real.sqrt_le_left hs]
    dsimp [d]
    linarith
  linarith

/-- Ordering `symSlowSq U Bd \le symFastSq U Bd`. -/
theorem symSlowSq_le_symFastSq (U : Fin 10 → ℝ) (Bd : ℝ) :
    symSlowSq U Bd ≤ symFastSq U Bd := by
  rw [symSlowSq_apply, symFastSq_apply]
  have hsq : 0 ≤ Real.sqrt ((totalAlfvenSq U + perpSoundSq U) ^ 2 -
      4 * dirAlfvenSq U Bd * perpSoundSq U) := Real.sqrt_nonneg _
  linarith

/-- Trace identity `c_f^2 + c_s^2 = v_a^2 + a^2`. -/
theorem symFastSq_add_symSlowSq (U : Fin 10 → ℝ) (Bd : ℝ) :
    symFastSq U Bd + symSlowSq U Bd = totalAlfvenSq U + perpSoundSq U := by
  rw [symFastSq_apply, symSlowSq_apply]
  ring

/-- Product identity `c_f^2 c_s^2 = v_{ad}^2 a^2`. -/
theorem symFastSq_mul_symSlowSq {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    symFastSq U Bd * symSlowSq U Bd = dirAlfvenSq U Bd * perpSoundSq U := by
  have hd : 0 ≤ symDisc U Bd := symDisc_nonneg hρ hp hBd
  rw [symDisc_apply] at hd
  rw [symFastSq_apply, symSlowSq_apply]
  have hsq :
      Real.sqrt ((totalAlfvenSq U + perpSoundSq U) ^ 2 -
        4 * dirAlfvenSq U Bd * perpSoundSq U) ^ 2 =
      (totalAlfvenSq U + perpSoundSq U) ^ 2 - 4 * dirAlfvenSq U Bd * perpSoundSq U :=
    Real.sq_sqrt hd
  nlinarith [hsq]

/-- Interlacing inequality `c_s^2 \le a^2 \le c_f^2` for symmetrized wave speeds. -/
theorem symSlowSq_le_perpSoundSq_le_symFastSq {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    symSlowSq U Bd ≤ perpSoundSq U ∧ perpSoundSq U ≤ symFastSq U Bd := by
  have hsum := symFastSq_add_symSlowSq U Bd
  have hmul := symFastSq_mul_symSlowSq hρ hp hBd
  have hle := symSlowSq_le_symFastSq U Bd
  have hdiff : 0 ≤ totalAlfvenSq U - dirAlfvenSq U Bd := by
    rw [totalAlfvenSq_apply, dirAlfvenSq_apply, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr hBd) hρ.le
  have ha : 0 ≤ perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have hprod : 0 ≤ (symFastSq U Bd - perpSoundSq U) * (perpSoundSq U - symSlowSq U Bd) := by
    have hid :
        (symFastSq U Bd - perpSoundSq U) * (perpSoundSq U - symSlowSq U Bd) =
          perpSoundSq U * (totalAlfvenSq U - dirAlfvenSq U Bd) := by
      nlinarith [hsum, hmul]
    rw [hid]
    exact mul_nonneg ha hdiff
  constructor
  · by_contra! hlt
    have h1 : 0 < symFastSq U Bd - perpSoundSq U := by linarith
    have h2 : perpSoundSq U - symSlowSq U Bd < 0 := by linarith
    nlinarith
  · by_contra! hlt
    have h1 : symFastSq U Bd - perpSoundSq U < 0 := by linarith
    have h2 : 0 < perpSoundSq U - symSlowSq U Bd := by linarith
    nlinarith

/-- Nonnegativity of the GLM discriminant `4 c_h^2 + v_d^2` in `\tilde{\Lambda}_d`. -/
theorem glmCglEigTilde_disc_nonneg (ch vd : ℝ) : 0 ≤ 4 * ch ^ 2 + vd ^ 2 := by positivity

/-- Sum-of-squares factorization of the Kato fast/slow discriminant. -/
theorem katoDisc_eq (bsq pParVal pPerpVal u : ℝ) :
    katoTrace bsq pParVal pPerpVal u ^ 2 + katoDiscShift bsq pParVal pPerpVal u =
      (bsq + (2 - u) * pPerpVal - 4 * u * pParVal) ^ 2 + 4 * u * (1 - u) * pPerpVal ^ 2 := by
  rw [katoTrace_apply, katoDiscShift_apply]
  ring

/-- Nonnegativity of the Kato discriminant for any directional weight `u \in [0, 1]`. -/
theorem katoDisc_nonneg {bsq pParVal pPerpVal u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ katoTrace bsq pParVal pPerpVal u ^ 2 + katoDiscShift bsq pParVal pPerpVal u := by
  rw [katoDisc_eq]
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have h0 : 0 ≤ u := hu.1
  positivity

/-- Nonnegativity of `katoAlfvenSq` on the admissible domain `IsAdmissibleDomain`. -/
theorem katoAlfvenSq_nonneg {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u := by
  rw [katoAlfvenSq_apply]
  obtain ⟨hpos, _, hmax⟩ := isAdmissibleDomain_iff.mp hadm
  rw [isPositiveState_iff] at hpos
  rw [pMax_apply] at hmax
  have h0 : 0 ≤ u := hu.1
  have hρ : 0 < U 0 := hpos.1
  have hsub : 0 ≤ magSq U + pPerp U - U 4 := sub_nonneg.mpr hmax
  positivity

/-- Nonpositivity of `katoDiscShift` on `IsAdmissibleDomain` (ensuring `c_s^2 \ge 0`). -/
theorem katoDiscShift_nonpos {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    katoDiscShift (magSq U) (U 4) (pPerp U) u ≤ 0 := by
  obtain ⟨hpos, hmin, hmax⟩ := isAdmissibleDomain_iff.mp hadm
  rw [isPositiveState_iff] at hpos
  have hp4 : 0 < U 4 := hpos.2.1
  have hpp : 0 < pPerp U := hpos.2.2
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  have hden : 0 < 6 * pPerp U + 3 * magSq U := by linarith
  rw [pMin_apply, div_le_iff₀ hden] at hmin
  rw [pMax_apply] at hmax
  have hv0 : pPerp U ^ 2 - 6 * U 4 * pPerp U - 3 * magSq U * U 4 ≤ 0 := by linarith
  have hv1 : 3 * U 4 * (U 4 - (magSq U + pPerp U)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hmax)
  have hlin :
      pPerp U ^ 2 * (1 - u) - 3 * U 4 * pPerp U * (2 - u) +
          3 * U 4 ^ 2 * u - 3 * magSq U * U 4 =
        (1 - u) * (pPerp U ^ 2 - 6 * U 4 * pPerp U - 3 * magSq U * U 4) +
          u * (3 * U 4 * (U 4 - (magSq U + pPerp U))) := by ring
  have h0 : 0 ≤ u := hu.1
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hcomb :
      pPerp U ^ 2 * (1 - u) - 3 * U 4 * pPerp U * (2 - u) +
        3 * U 4 ^ 2 * u - 3 * magSq U * U 4 ≤ 0 := by
    rw [hlin]
    nlinarith
  rw [katoDiscShift_apply]
  have hid :
      4 * (pPerp U ^ 2 * u * (1 - u) - 3 * U 4 * pPerp U * u * (2 - u) +
          3 * U 4 ^ 2 * u ^ 2 - 3 * u * magSq U * U 4) =
        4 * u * (pPerp U ^ 2 * (1 - u) - 3 * U 4 * pPerp U * (2 - u) +
          3 * U 4 ^ 2 * u - 3 * magSq U * U 4) := by ring
  rw [hid]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hcomb

private lemma katoTrace_pos {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < katoTrace (magSq U) (U 4) (pPerp U) u := by
  have hpos : IsPositiveState U := hadm.isPositiveState
  rw [isPositiveState_iff] at hpos
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  rw [katoTrace_apply]
  have hid :
      magSq U + 2 * pPerp U + u * (2 * U 4 - pPerp U) =
        magSq U + (2 - u) * pPerp U + 2 * u * U 4 := by ring
  rw [hid]
  have h0 : 0 ≤ u := hu.1
  have h2u : 0 < 2 - u := by linarith [hu.2]
  nlinarith [hpos.2.1, hpos.2.2]

/-- Nonnegativity of Kato slow wave speed squared on `IsAdmissibleDomain`. -/
theorem katoSlowSq_nonneg {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u := by
  have hpos : IsPositiveState U := hadm.isPositiveState
  rw [isPositiveState_iff] at hpos
  have ht : 0 ≤ katoTrace (magSq U) (U 4) (pPerp U) u := (katoTrace_pos hadm hu).le
  have hd4 : katoDiscShift (magSq U) (U 4) (pPerp U) u ≤ 0 := katoDiscShift_nonpos hadm hu
  rw [katoSlowSq_apply]
  have hsqrt :
      Real.sqrt (katoTrace (magSq U) (U 4) (pPerp U) u ^ 2 +
          katoDiscShift (magSq U) (U 4) (pPerp U) u) ≤
        katoTrace (magSq U) (U 4) (pPerp U) u := by
    rw [Real.sqrt_le_left ht]
    linarith
  exact div_nonneg (sub_nonneg.mpr hsqrt) (by linarith [hpos.1])

/-- Ordering `katoSlowSq \le katoFastSq` on `IsAdmissibleDomain`. -/
theorem katoSlowSq_le_katoFastSq {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) :
    katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u ≤
      katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u := by
  have hpos : IsPositiveState U := hadm.isPositiveState
  rw [isPositiveState_iff] at hpos
  rw [katoSlowSq_apply, katoFastSq_apply]
  refine div_le_div_of_nonneg_right ?_ (by linarith [hpos.1])
  have hs : 0 ≤ Real.sqrt (katoTrace (magSq U) (U 4) (pPerp U) u ^ 2 +
      katoDiscShift (magSq U) (U 4) (pPerp U) u) := Real.sqrt_nonneg _
  linarith

/-- Quadratic evaluation showing `c_a^2` crosses `c_s^2` at `p_M/4 + 3 p_m/4`. -/
theorem katoAlfvenSq_quad_eval {U : Fin 10 → ℝ} {u : ℝ}
    (hpos : IsPositiveState U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    U 0 ^ 2 *
        ((katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
            katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) *
          (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
            katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u)) =
      -u * (1 - u) * (pMax U + pPerp U) * (pMax U + 3 * pMin U - 4 * U 4) := by
  rw [isPositiveState_iff] at hpos
  have hρ : U 0 ≠ 0 := hpos.1.ne'
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  have hden : 6 * pPerp U + 3 * magSq U ≠ 0 := by linarith [hpos.2.2]
  have hdisc :
      0 ≤ katoTrace (magSq U) (U 4) (pPerp U) u ^ 2 +
        katoDiscShift (magSq U) (U 4) (pPerp U) u := katoDisc_nonneg hu
  rw [katoAlfvenSq_apply, katoFastSq_apply, katoSlowSq_apply, pMax_apply, pMin_apply]
  set t := katoTrace (magSq U) (U 4) (pPerp U) u
  set d := katoDiscShift (magSq U) (U 4) (pPerp U) u
  set s := Real.sqrt (t ^ 2 + d)
  set a := u * (magSq U + pPerp U - U 4)
  have hsq : s ^ 2 = t ^ 2 + d := Real.sq_sqrt hdisc
  have hlhs :
      U 0 ^ 2 * ((a / U 0 - (t + s) / (2 * U 0)) * (a / U 0 - (t - s) / (2 * U 0))) =
        a ^ 2 - t * a - d / 4 := by
    have h1 :
        U 0 ^ 2 * ((a / U 0 - (t + s) / (2 * U 0)) * (a / U 0 - (t - s) / (2 * U 0))) =
          ((2 * a - t) ^ 2 - s ^ 2) / 4 := by
      field_simp [hρ]
      ring
    rw [h1, hsq]
    ring
  rw [hlhs]
  dsimp [a, t, d]
  rw [katoTrace_apply, katoDiscShift_apply]
  apply mul_left_cancel₀ hden
  have hmul : (6 * pPerp U + 3 * magSq U) * (pPerp U ^ 2 / (6 * pPerp U + 3 * magSq U)) =
      pPerp U ^ 2 := mul_div_cancel₀ _ hden
  calc
    (6 * pPerp U + 3 * magSq U) *
        ((u * (magSq U + pPerp U - U 4)) ^ 2 -
          (magSq U + 2 * pPerp U + u * (2 * U 4 - pPerp U)) * (u * (magSq U + pPerp U - U 4)) -
          4 * (pPerp U ^ 2 * u * (1 - u) - 3 * U 4 * pPerp U * u * (2 - u) +
            3 * U 4 ^ 2 * u ^ 2 - 3 * u * magSq U * U 4) / 4)
        = (6 * pPerp U + 3 * magSq U) * (-u * (1 - u) * (magSq U + 2 * pPerp U) *
            (magSq U + pPerp U - 4 * U 4)) -
          3 * u * (1 - u) * (magSq U + 2 * pPerp U) * pPerp U ^ 2 := by ring
    _ = (6 * pPerp U + 3 * magSq U) * (-u * (1 - u) * (magSq U + 2 * pPerp U) *
            (magSq U + pPerp U - 4 * U 4)) -
          3 * u * (1 - u) * (magSq U + 2 * pPerp U) *
            ((6 * pPerp U + 3 * magSq U) * (pPerp U ^ 2 / (6 * pPerp U + 3 * magSq U))) := by
          rw [hmul]
    _ = (6 * pPerp U + 3 * magSq U) *
          (-u * (1 - u) * (magSq U + pPerp U + pPerp U) *
            (magSq U + pPerp U + 3 * (pPerp U ^ 2 / (6 * pPerp U + 3 * magSq U)) - 4 * U 4)) := by
          ring

private lemma pMin_pos_of_pos {U : Fin 10 → ℝ} (hpos : IsPositiveState U) : 0 < pMin U := by
  rw [isPositiveState_iff] at hpos
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  rw [pMin_apply]
  exact div_pos (sq_pos_of_pos hpos.2.2) (by linarith [hpos.2.2])

private lemma kato_quad_nonpos_order {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hupper : U 4 ≤ pMax U / 4 + 3 * pMin U / 4) :
    katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u ≤
        katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u ∧
      katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u ≤
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u := by
  have hpos := hadm.isPositiveState
  rw [isPositiveState_iff] at hpos
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  have hpmax : 0 < pMax U + pPerp U := by
    rw [pMax_apply]
    linarith [hpos.2.2]
  have hreg : 0 ≤ pMax U + 3 * pMin U - 4 * U 4 := by linarith
  have h0 : 0 ≤ u := hu.1
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hrhs : -u * (1 - u) * (pMax U + pPerp U) * (pMax U + 3 * pMin U - 4 * U 4) ≤ 0 := by
    have hnonneg :
        0 ≤ u * (1 - u) * (pMax U + pPerp U) * (pMax U + 3 * pMin U - 4 * U 4) := by
      positivity
    linarith
  have hquad := katoAlfvenSq_quad_eval hadm.isPositiveState hu
  have hρ2 : 0 < U 0 ^ 2 := sq_pos_of_pos hpos.1
  have hprod :
      (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
          katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) *
        (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
          katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤ 0 := by
    nlinarith [hquad, hrhs, hρ2]
  have hle := katoSlowSq_le_katoFastSq hadm (u := u)
  constructor
  · by_contra! hlt
    have h1' : katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u < 0 := by linarith
    have h2' : katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
        katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u < 0 := by linarith
    nlinarith
  · by_contra! hlt
    have h1' : 0 < katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u := by linarith
    have h2' : 0 < katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
        katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u := by linarith
    nlinarith

private lemma kato_midpoint_lt {U : Fin 10 → ℝ} {u : ℝ}
    (hadm : IsAdmissibleDomain U) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hlow : pMax U / 4 ≤ U 4) (hstrict : u < 1 ∨ pMax U / 4 < U 4) :
    katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u <
      (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u +
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) / 2 := by
  have hpos := hadm.isPositiveState
  rw [isPositiveState_iff] at hpos
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  have hmid :
      (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u +
          katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) / 2 =
        katoTrace (magSq U) (U 4) (pPerp U) u / (2 * U 0) := by
    rw [katoSlowSq_apply, katoFastSq_apply]
    field_simp [hpos.1.ne']
    ring
  rw [hmid, katoAlfvenSq_apply, katoTrace_apply]
  rw [pMax_apply] at hlow hstrict
  have hlin :
      (magSq U + 2 * pPerp U + u * (2 * U 4 - pPerp U)) -
          2 * (u * (magSq U + pPerp U - U 4)) =
        (1 - u) * (magSq U + 2 * pPerp U) + u * (4 * U 4 - (magSq U + pPerp U)) := by ring
  have hnum :
      0 < (1 - u) * (magSq U + 2 * pPerp U) + u * (4 * U 4 - (magSq U + pPerp U)) := by
    have h4 : 0 ≤ 4 * U 4 - (magSq U + pPerp U) := by linarith
    have hm2 : 0 < magSq U + 2 * pPerp U := by linarith [hpos.2.2]
    rcases hstrict with hu1 | hpar
    · have h1 : 0 < (1 - u) * (magSq U + 2 * pPerp U) :=
        mul_pos (sub_pos.mpr hu1) hm2
      have h2 : 0 ≤ u * (4 * U 4 - (magSq U + pPerp U)) := mul_nonneg hu.1 h4
      linarith
    · rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa using hm2
      · have h1 : 0 ≤ (1 - u) * (magSq U + 2 * pPerp U) :=
          mul_nonneg (sub_nonneg.mpr hu.2) hm2.le
        have h2 : 0 < u * (4 * U 4 - (magSq U + pPerp U)) :=
          mul_pos hu0 (by linarith)
        linarith
  have hdiff :
      0 < (magSq U + 2 * pPerp U + u * (2 * U 4 - pPerp U)) / (2 * U 0) -
        u * (magSq U + pPerp U - U 4) / U 0 := by
    have heq :
        (magSq U + 2 * pPerp U + u * (2 * U 4 - pPerp U)) / (2 * U 0) -
            u * (magSq U + pPerp U - U 4) / U 0 =
          ((1 - u) * (magSq U + 2 * pPerp U) +
            u * (4 * U 4 - (magSq U + pPerp U))) / (2 * U 0) := by
      field_simp [hpos.1.ne']
      linarith [hlin]
    rw [heq]
    exact div_pos hnum (by linarith [hpos.1])
  linarith

/-- Kato Regime 1 wave-speed ordering `c_s \le c_a \le c_f` (`cas-sc-main.tex:1320`). -/
theorem katoRegime1_order {U : Fin 10 → ℝ} {u : ℝ}
    (h1 : IsKatoRegime1 U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ∧
      Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
  rw [isKatoRegime1_iff] at h1
  have hm := pMin_pos_of_pos h1.1.isPositiveState
  have hord := kato_quad_nonpos_order h1.1 hu (by linarith [h1.2])
  exact ⟨Real.sqrt_le_sqrt hord.1, Real.sqrt_le_sqrt hord.2⟩

/-- Kato Regime 2 wave-speed ordering `c_s \le c_a \le c_f` (`cas-sc-main.tex:1321`). -/
theorem katoRegime2_order {U : Fin 10 → ℝ} {u : ℝ}
    (h2 : IsKatoRegime2 U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ∧
      Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
  rw [isKatoRegime2_iff] at h2
  have hord := kato_quad_nonpos_order h2.1 hu h2.2.2
  exact ⟨Real.sqrt_le_sqrt hord.1, Real.sqrt_le_sqrt hord.2⟩

/-- Kato Regime 2 strict fast separation `c_s \le c_a < c_f` when `u < 1` or `p_M/4 < p_\parallel`
(`cas-sc-main.tex:1321`). -/
theorem katoRegime2_strict {U : Fin 10 → ℝ} {u : ℝ}
    (h2 : IsKatoRegime2 U) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hstrict : u < 1 ∨ pMax U / 4 < U 4) :
    Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ∧
      Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) <
        Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
  rw [isKatoRegime2_iff] at h2
  have hord := kato_quad_nonpos_order h2.1 hu h2.2.2
  have hmid := kato_midpoint_lt h2.1 hu h2.2.1 hstrict
  have hlt :
      katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u <
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u := by
    have hsf := katoSlowSq_le_katoFastSq h2.1 (u := u)
    linarith
  exact ⟨Real.sqrt_le_sqrt hord.1, Real.sqrt_lt_sqrt (katoAlfvenSq_nonneg h2.1 hu) hlt⟩

/-- Kato Regime 3 wave-speed ordering `c_a \le c_s \le c_f` (`cas-sc-main.tex:1322`). -/
theorem katoRegime3_order {U : Fin 10 → ℝ} {u : ℝ}
    (h3 : IsKatoRegime3 U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ∧
      Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
  rw [isKatoRegime3_iff] at h3
  have hpos := h3.1.isPositiveState
  have hm := pMin_pos_of_pos hpos
  rw [isPositiveState_iff] at hpos
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  have hpmax : 0 < pMax U + pPerp U := by rw [pMax_apply]; linarith [hpos.2.2]
  have hreg : pMax U + 3 * pMin U - 4 * U 4 ≤ 0 := by linarith [h3.2]
  have h0 : 0 ≤ u := hu.1
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hrhs : 0 ≤ -u * (1 - u) * (pMax U + pPerp U) * (pMax U + 3 * pMin U - 4 * U 4) := by
    have hnonpos : u * (1 - u) * (pMax U + pPerp U) * (pMax U + 3 * pMin U - 4 * U 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hreg
    linarith
  have hquad := katoAlfvenSq_quad_eval h3.1.isPositiveState hu
  have hρ2 : 0 < U 0 ^ 2 := sq_pos_of_pos hpos.1
  have hprod :
      0 ≤ (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
          katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) *
        (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
          katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
    nlinarith [hquad, hrhs, hρ2]
  have hmid := kato_midpoint_lt h3.1 hu (by linarith [h3.2]) (Or.inr (by linarith [h3.2]))
  have hsf := katoSlowSq_le_katoFastSq h3.1 (u := u)
  have hltf :
      katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u <
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u := by linarith
  have hle :
      katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u ≤
        katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u := by
    by_contra! hgt
    have h1' : katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u < 0 := by linarith
    have h2' : 0 < katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u -
        katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u := by linarith
    nlinarith
  exact ⟨Real.sqrt_le_sqrt hle, Real.sqrt_le_sqrt hsf⟩

/-- Kato Regime 3 strict fast separation `c_a \le c_s < c_f` (`cas-sc-main.tex:1322`). -/
theorem katoRegime3_strict {U : Fin 10 → ℝ} {u : ℝ}
    (h3 : IsKatoRegime3 U) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (katoAlfvenSq (U 0) (magSq U) (U 4) (pPerp U) u) ≤
        Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) ∧
      Real.sqrt (katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u) <
        Real.sqrt (katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u) := by
  have hord := katoRegime3_order h3 hu
  rw [isKatoRegime3_iff] at h3
  have hm := pMin_pos_of_pos h3.1.isPositiveState
  have hpos := h3.1.isPositiveState
  rw [isPositiveState_iff] at hpos
  have hB : 0 ≤ magSq U := by rw [magSq_apply]; positivity
  have hpar : pMax U / 4 < U 4 := by linarith [h3.2]
  have hdisc_pos :
      0 < katoTrace (magSq U) (U 4) (pPerp U) u ^ 2 +
        katoDiscShift (magSq U) (U 4) (pPerp U) u := by
    rw [katoDisc_eq]
    by_cases hu1 : u = 1
    · subst hu1
      rw [pMax_apply] at hpar
      have hne : magSq U + (2 - 1) * pPerp U - 4 * 1 * U 4 ≠ 0 := by linarith
      have hsq : 0 < (magSq U + (2 - 1) * pPerp U - 4 * 1 * U 4) ^ 2 := sq_pos_of_ne_zero hne
      linarith
    · have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · have hne : magSq U + (2 - 0) * pPerp U - 4 * 0 * U 4 ≠ 0 := by linarith [hpos.2.2]
        have hsq : 0 < (magSq U + (2 - 0) * pPerp U - 4 * 0 * U 4) ^ 2 := sq_pos_of_ne_zero hne
        linarith
      · have h1 : 0 < 4 * u * (1 - u) * pPerp U ^ 2 := by
          have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
          have hpp : 0 < pPerp U ^ 2 := sq_pos_of_pos hpos.2.2
          positivity
        linarith [sq_nonneg (magSq U + (2 - u) * pPerp U - 4 * u * U 4)]
  have hsf_lt :
      katoSlowSq (U 0) (magSq U) (U 4) (pPerp U) u <
        katoFastSq (U 0) (magSq U) (U 4) (pPerp U) u := by
    rw [katoSlowSq_apply, katoFastSq_apply]
    refine div_lt_div_of_pos_right ?_ (by linarith [hpos.1])
    have hs : 0 < Real.sqrt (katoTrace (magSq U) (U 4) (pPerp U) u ^ 2 +
        katoDiscShift (magSq U) (U 4) (pPerp U) u) := Real.sqrt_pos.mpr hdisc_pos
    linarith
  exact ⟨hord.1, Real.sqrt_lt_sqrt (katoSlowSq_nonneg h3.1 hu) hsf_lt⟩

end SymmetrizedAndKatoWaveSpeeds

end Papers.arxiv_2602_20757
