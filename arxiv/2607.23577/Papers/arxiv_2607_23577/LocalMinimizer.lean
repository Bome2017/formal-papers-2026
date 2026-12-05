module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Ranjan Bhowal, Debashis Paul, Gopal K
   Basak, Samarjit Das, "Estimation of multiple precision matrices under shared support with
   heterogeneous edge strengths", arXiv:2607.23577 (v1), https://arxiv.org/abs/2607.23577v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23577/README.md.
-/

public import Papers.arxiv_2607_23577.Carriers
public import Papers.arxiv_2607_23577.BiConvexity
public import Papers.arxiv_2607_23577.StrictConvexity
public import Papers.arxiv_2607_23577.NeumannGlasso

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Penalty Bounds, Compactness, Unique Local Minimizer, and KKT Optimality

Admissible Mglasso tuning-parameter region `(49)`, compactness and existence/uniqueness of the
local support-restricted minimizer `(46)`, and KKT optimality sufficiency `(50)-(53)` on
`supNormSupportPosDefBall` for `arXiv:2607.23577v1`, proved under standard Lean axioms.

## Main declarations

- **Penalty bound `(49)`**: `nonempty_of_hasCommonSupport_arePosDef`, `mglassoMuBound`,
  `mglassoMuBound_def`, `mglassoMuBound_pos`, `mglassoMuBound_lt_localStrictConvexConst`,
  `exists_admissible_mglasso_penalties`.
- **Compactness & unique minimizer `(46)`**: `supNormSupportPosDefBall_eq_hermitian`,
  `isCompact_supNormSupportPosDefBall`, `mem_supNormSupportPosDefBall_self`,
  `continuousOn_mglassoObj_supNormSupportPosDefBall`,
  `existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall_of_le`,
  `existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall`.
- **KKT optimality `(50)-(53)`**: `meanSignSubgrad`, `meanSignSubgrad_def`,
  `meanSignSubgrad_apply`, `meanSignSubgrad_eq_on_ball`, `mglassoObj_lt_of_kkt_on_support`,
  `isMinOn_mglassoObj_of_kkt_on_support`.

## Source correspondence (`main2.tex`)

- `\label{(46)}`, `\label{(49)}`: `mglassoMuBound`, `mglassoMuBound_lt_localStrictConvexConst`,
  `exists_admissible_mglasso_penalties`, `isCompact_supNormSupportPosDefBall`,
  `existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall_of_le`,
  `existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall`.
- `\label{(50)}`–`\label{(53)}`: `meanSignSubgrad`, `mglassoObj_lt_of_kkt_on_support`,
  `isMinOn_mglassoObj_of_kkt_on_support`.

## Formalization notes

See `Papers/arxiv_2607_23577/README.md` (`## Formalization Notes`) (local minimization is carried
out on the support-restricted neighborhood `supNormSupportPosDefBall` so that `Theorem 1` applies).
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_23577

/-! ### 1. Penalty Bound `(49)` and Admissible Tuning Parameters -/

section PenaltyBound

/-- Nonemptiness of the shared support `E` when `V`, `ι` are nonempty and `Ω₀` is positive
definite with support `E`. -/
lemma nonempty_of_hasCommonSupport_arePosDef {V ι : Type*} [Nonempty V] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    (hsupp : HasCommonSupport Ω₀ E) (hpd : ArePosDef Ω₀) : E.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty V›; obtain ⟨l₀⟩ := ‹Nonempty ι›
  exact ⟨(i₀, i₀), ((hasCommonSupport_iff Ω₀ E).mp hsupp l₀ i₀ i₀).mpr
    (((arePosDef_iff Ω₀).mp hpd l₀).diag_pos.ne')⟩

/-- Upper bound `(49)` (`main2.tex:386`) on `μ` in terms of `α`, `λ`, `L₁`, `C₁`, and `d`. -/
def mglassoMuBound {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (L₁ α lam : ℝ) : ℝ :=
  let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
  let d := (maxRowCard E : ℝ)
  min (α * lam / ((2 - α) * (Fintype.card ι : ℝ)))
    (((L₁⁻¹ + C₁)⁻¹ ^ 2 * (C₁ / d)) /
      (16 * Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
        (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + C₁ / d) ^ 2))

/-- Definitional expansion of `mglassoMuBound`. -/
lemma mglassoMuBound_def {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] (Ω₀ : ι → Matrix V V ℝ) (E : Finset (V × V))
    (L₁ α lam : ℝ) :
    mglassoMuBound Ω₀ E L₁ α lam =
      let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
      let d := (maxRowCard E : ℝ)
      min (α * lam / ((2 - α) * (Fintype.card ι : ℝ)))
        (((L₁⁻¹ + C₁)⁻¹ ^ 2 * (C₁ / d)) /
          (16 * Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
            (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) +
              C₁ / d) ^ 2)) := by rfl

private lemma mglassoSecondBranch_pos {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁) :
    let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
    let d := (maxRowCard E : ℝ)
    0 < ((L₁⁻¹ + C₁)⁻¹ ^ 2 * (C₁ / d)) /
      (16 * Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
        (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + C₁ / d) ^ 2) := by
  intro C₁ d
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hC₁ : 0 < C₁ := constC1_pos ((arePosDef_iff _).mpr fun l ↦
    ((arePosDef_iff Ω₀).mp hpd l).inv) hE
  have hd : 0 < d := Nat.cast_pos.mpr (maxRowCard_pos_of_commonSupport hsupp hpd)
  have hL₁ : 0 < L₁ := ((hasEigenvalueBounds_iff Ω₀ L₁).mp heig).1
  obtain ⟨i₀⟩ := ‹Nonempty V›; obtain ⟨l₀⟩ := ‹Nonempty ι›
  have hdiag : 0 < |Ω₀ l₀ i₀ i₀| + C₁ / d := by
    linarith [((arePosDef_iff Ω₀).mp hpd l₀).diag_pos (i := i₀), le_abs_self (Ω₀ l₀ i₀ i₀),
      div_pos hC₁ hd]
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
      (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + C₁ / d) ^ 2 :=
    (pow_pos (hdiag.trans_le (add_le_add (Finset.le_sup' (fun l : ι ↦ |Ω₀ l i₀ i₀|)
      (Finset.mem_univ l₀)) le_rfl)) 2).trans_le (Finset.le_sup' (fun p : V × V ↦
      (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + C₁ / d) ^ 2)
      (Finset.mem_univ (i₀, i₀)))
  positivity

/-- Positivity of `mglassoMuBound` under shared support, bounded eigenvalues, `α ∈ (0, 1]`,
and `lam > 0`. -/
theorem mglassoMuBound_pos {V ι : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype ι] [Nonempty ι] {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α lam : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hlam : 0 < lam) :
    0 < mglassoMuBound Ω₀ E L₁ α lam := by
  rw [mglassoMuBound_def]
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h2α : 0 < 2 - α := by linarith
  exact lt_min (by positivity) (mglassoSecondBranch_pos hsupp heig)

/-- Under Assumption 6.1 (`HasMinSignalStrength`), `mglassoMuBound` from `(49)` lies strictly
below `localStrictConvexConst` at radius `ε = C₁ / d`. -/
theorem mglassoMuBound_lt_localStrictConvexConst {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ : ℝ} (α lam : ℝ)
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hsig : HasMinSignalStrength Ω₀ E) :
    mglassoMuBound Ω₀ E L₁ α lam <
      localStrictConvexConst Ω₀ E L₁
        (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)) := by
  let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E
  let d := (maxRowCard E : ℝ); let ε := C₁ / d
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hC₁ : 0 < C₁ := constC1_pos ((arePosDef_iff _).mpr fun l ↦
    ((arePosDef_iff Ω₀).mp hpd l).inv) hE
  have hd : 0 < d := Nat.cast_pos.mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).1
  have hε : 0 < ε := div_pos hC₁ hd
  have hinf_gt : ε + ε ^ ((1 : ℝ) / 4) < E.inf' hE (fun p ↦ |meanMat Ω₀ p.1 p.2|) :=
    (Finset.lt_inf'_iff hE).mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).2
  have hpow4_eq : (ε ^ ((1 : ℝ) / 4)) ^ 4 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hε_lt_pow4 : ε < (E.inf' hE (fun p ↦ |meanMat Ω₀ p.1 p.2|) - ε) ^ 4 :=
    hpow4_eq.symm.trans_lt (pow_lt_pow_left₀ (by linarith)
      (Real.rpow_pos_of_pos hε _).le (by norm_num))
  have hdε : d * ε = C₁ := mul_div_cancel₀ C₁ hd.ne'
  have hL₁ : 0 < L₁ := ((hasEigenvalueBounds_iff Ω₀ L₁).mp heig).1
  have hB₂_pos := mglassoSecondBranch_pos hsupp heig
  let Msup := Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
    (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + ε) ^ 2
  have hMsup_pos : 0 < 16 * Msup := by
    by_contra hle; push Not at hle
    obtain ⟨p₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset (V × V)).Nonempty)
    have hnn : 0 ≤ 16 * Msup := mul_nonneg (by norm_num) ((sq_nonneg _).trans
      (Finset.le_sup' (fun p : V × V ↦ (Finset.univ.sup' Finset.univ_nonempty
        (fun l : ι ↦ |Ω₀ l p.1 p.2|) + ε) ^ 2) (Finset.mem_univ p₀)))
    have h0 : 16 * Msup = 0 := le_antisymm hle hnn
    dsimp only [C₁, d] at hB₂_pos
    change 0 < ((L₁⁻¹ + C₁)⁻¹ ^ 2 * ε) / (16 * Msup) at hB₂_pos
    rw [h0, div_zero] at hB₂_pos; exact lt_irrefl 0 hB₂_pos
  have hinv_pos : 0 < (L₁⁻¹ + C₁)⁻¹ ^ 2 := by positivity
  rw [mglassoMuBound_def, localStrictConvexConst_def]; simp only [hE, ↓reduceDIte]
  refine (min_le_right _ _).trans_lt ?_
  change ((L₁⁻¹ + C₁)⁻¹ ^ 2 * ε) / (16 * Msup) <
    (E.inf' hE (fun p ↦ |meanMat Ω₀ p.1 p.2|) - ε) ^ 4 / (16 * Msup) * (L₁⁻¹ + d * ε)⁻¹ ^ 2
  rw [hdε, div_mul_eq_mul_div, mul_comm ((E.inf' hE _ - ε) ^ 4)]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hε_lt_pow4 hinv_pos) hMsup_pos

/-- Non-vacuity of the tuning-parameter constraints in Theorem 2: for every `α ∈ (0, 1]` and
`delta > 0`, there exist `lam > 0`, `mu > 0` with `mu < mglassoMuBound` and
`mu + lam / L = (8 / α) * delta`. -/
theorem exists_admissible_mglasso_penalties {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ α delta : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hdelta : 0 < delta) :
    ∃ lam mu : ℝ, 0 < lam ∧ 0 < mu ∧
      mu < mglassoMuBound Ω₀ E L₁ α lam ∧
      mu + lam / (Fintype.card ι : ℝ) = (8 / α) * delta := by
  let C₁ := constC1 (fun l ↦ (Ω₀ l)⁻¹) E; let d := (maxRowCard E : ℝ)
  let B₂ := ((L₁⁻¹ + C₁)⁻¹ ^ 2 * (C₁ / d)) /
    (16 * Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
      (Finset.univ.sup' Finset.univ_nonempty (fun l : ι ↦ |Ω₀ l p.1 p.2|) + C₁ / d) ^ 2)
  have hB₂ : 0 < B₂ := mglassoSecondBranch_pos hsupp heig
  let L : ℝ := Fintype.card ι; have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  let mu : ℝ := (1 / 2) * min (4 * delta) B₂
  let lam : ℝ := L * ((8 / α) * delta - mu)
  have hmu_pos : 0 < mu := mul_pos (by norm_num) (lt_min (by positivity) hB₂)
  have hmu_le_2d : mu ≤ 2 * delta := by
    dsimp only [mu]
    linarith [min_le_left (4 * delta) B₂]
  have hmu_lt_B₂ : mu < B₂ := by
    dsimp only [mu]
    linarith [min_le_right (4 * delta) B₂]
  have h8α_ge : 8 * delta ≤ (8 / α) * delta :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hα_pos).mpr (by linarith)) hdelta.le
  refine ⟨lam, mu, mul_pos hL (by linarith), hmu_pos, ?_, ?_⟩
  · rw [mglassoMuBound_def]; refine lt_min ?_ hmu_lt_B₂
    rw [lt_div_iff₀ (mul_pos (by linarith) hL)]
    have hlam_eq : α * lam = L * (8 * delta - α * mu) := by
      dsimp only [lam]; field_simp [hα_pos.ne']
    rw [show mu * ((2 - α) * L) = L * (2 * mu - α * mu) by ring, hlam_eq]
    exact mul_lt_mul_of_pos_left (by linarith) hL
  · dsimp only [lam]; rw [mul_div_cancel_left₀ _ hL.ne']; ring

end PenaltyBound

/-! ### 2. Compactness and Unique Local Minimizer `(46)` -/

section CompactnessAndExistence

/-- For `ε ≤ C₁ / d`, positive definiteness on `supNormSupportPosDefBall Ω₀ E ε` is automatic
from Hermitian symmetry, support in `E`, and membership in `supNormBall Ω₀ ε`. -/
theorem supNormSupportPosDefBall_eq_hermitian {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (hpd : ArePosDef Ω₀)
    (hε : ε ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)) :
    supNormSupportPosDefBall Ω₀ E ε =
      {Ω : ι → Matrix V V ℝ |
        (∀ l, (Ω l).IsHermitian) ∧ (∀ l, HasSupportIn (Ω l) E) ∧ Ω ∈ supNormBall Ω₀ ε} := by
  have hd : (0 : ℝ) < maxRowCard E :=
    Nat.cast_pos.mpr (maxRowCard_pos_of_commonSupport hsupp hpd)
  ext Ω; rw [mem_supNormSupportPosDefBall_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h, h1, h2⟩ ↦ ⟨fun l ↦ ((arePosDef_iff Ω).mp h l).isHermitian, h1, h2⟩,
    fun ⟨hH, hS, hB⟩ ↦ ⟨(arePosDef_iff Ω).mpr fun l ↦ ?_, hS, hB⟩⟩
  have hΩ₀l : (Ω₀ l).PosDef := (arePosDef_iff Ω₀).mp hpd l
  let Δ := Ω l - Ω₀ l
  have hΔ_supp : HasSupportIn Δ E := (hasSupportIn_iff Δ E).mpr fun i j hij ↦ by
    have h1 := (hasSupportIn_iff (Ω l) E).mp (hS l) i j hij
    have h2 := not_not.mp (((hasCommonSupport_iff Ω₀ E).mp hsupp l i j).not.mp hij)
    simp [Δ, h1, h2]
  have hΔ_norm : Matrix.entryMaxNorm Δ ≤ 1 / (3 * (maxRowCard E : ℝ) * kappaSigma (Ω₀ l)⁻¹) :=
    ((mem_supNormBall_iff).mp hB l).trans (hε.trans ((div_le_div_of_nonneg_right
      ((constC1_le (fun k ↦ (Ω₀ k)⁻¹) E l).trans (min_le_left _ _)) hd.le).trans_eq (by ring)))
  simpa only [Δ, add_sub_cancel] using
    posDef_add_of_lInfOpNorm_le hΩ₀l ((hH l).sub hΩ₀l.isHermitian) hΔ_supp hΔ_norm

/-- Compactness of `supNormSupportPosDefBall Ω₀ E ε` whenever `ε ≤ C₁ / d`. -/
theorem isCompact_supNormSupportPosDefBall {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (hpd : ArePosDef Ω₀)
    (hε : ε ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)) :
    IsCompact (supNormSupportPosDefBall Ω₀ E ε) := by
  rw [supNormSupportPosDefBall_eq_hermitian hsupp hpd hε]
  let R : ι → ℝ := fun l ↦ Matrix.entryMaxNorm (Ω₀ l) + max ε 0
  have hbox : IsCompact (Set.pi Set.univ fun l : ι ↦
      {M : Matrix V V ℝ | ∀ i j : V, M i j ∈ Set.Icc (-(R l)) (R l)}) :=
    isCompact_univ_pi fun l ↦ (isCompact_Icc (a := -(R l)) (b := R l)).matrix
  have hcl_H : IsClosed {Ω : ι → Matrix V V ℝ | ∀ l : ι, (Ω l).IsHermitian} := by
    rw [show {Ω : ι → Matrix V V ℝ | ∀ l : ι, (Ω l).IsHermitian} =
      ⋂ l : ι, {Ω | (Ω l)ᴴ = Ω l} by ext Ω; simp [Matrix.IsHermitian]]
    exact isClosed_iInter fun l ↦
      isClosed_eq (continuous_apply l).matrix_conjTranspose (continuous_apply l)
  have hcl_S : IsClosed {Ω : ι → Matrix V V ℝ | ∀ l : ι, HasSupportIn (Ω l) E} := by
    rw [show {Ω : ι → Matrix V V ℝ | ∀ l : ι, HasSupportIn (Ω l) E} =
      ⋂ (l : ι) (p : {p : V × V // p ∉ E}), {Ω | Ω l p.1.1 p.1.2 = 0} by
      ext Ω; simp [hasSupportIn_iff, Prod.forall]]
    exact isClosed_iInter fun l ↦ isClosed_iInter fun p ↦
      isClosed_eq ((continuous_apply l).matrix_elem p.1.1 p.1.2) continuous_const
  have hcl_B : IsClosed (supNormBall Ω₀ ε) := by
    rw [supNormBall_def,
      show {Ω : ι → Matrix V V ℝ | ∀ l : ι, Matrix.entryMaxNorm (Ω l - Ω₀ l) ≤ ε} =
        ⋂ l : ι, {Ω | Matrix.entryMaxNorm (Ω l - Ω₀ l) ≤ ε} by ext Ω; simp]
    exact isClosed_iInter fun l ↦ isClosed_le
      (Matrix.continuous_entryMaxNorm.comp ((continuous_apply l).sub continuous_const))
      continuous_const
  refine hbox.of_isClosed_subset (hcl_H.inter (hcl_S.inter hcl_B)) fun Ω hΩ l _ i j ↦ ?_
  have h1 : |Ω l i j - Ω₀ l i j| ≤ max ε 0 :=
    ((Matrix.abs_entry_le_entryMaxNorm (Ω l - Ω₀ l) i j).trans
      ((mem_supNormBall_iff).mp hΩ.2.2 l)).trans (le_max_left ε 0)
  have h2 : |Ω₀ l i j| ≤ Matrix.entryMaxNorm (Ω₀ l) := Matrix.abs_entry_le_entryMaxNorm _ i j
  have hsum : |Ω l i j| ≤ Matrix.entryMaxNorm (Ω₀ l) + max ε 0 := by
    have htri := abs_add_le (Ω l i j - Ω₀ l i j) (Ω₀ l i j)
    rw [sub_add_cancel] at htri
    linarith
  exact abs_le.mp (hsum.trans_eq rfl)

/-- The true precision family `Ω₀` belongs to `supNormSupportPosDefBall Ω₀ E ε` for `0 ≤ ε`. -/
theorem mem_supNormSupportPosDefBall_self {V ι : Type*} [Fintype V]
    {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (hpd : ArePosDef Ω₀) (hε : 0 ≤ ε) :
    Ω₀ ∈ supNormSupportPosDefBall Ω₀ E ε := by
  rw [mem_supNormSupportPosDefBall_iff]
  refine ⟨hpd, fun l ↦ (hasSupportIn_iff (Ω₀ l) E).mpr fun i j hij ↦
    not_not.mp (((hasCommonSupport_iff Ω₀ E).mp hsupp l i j).not.mp hij),
    (mem_supNormBall_iff).mpr fun l ↦ by simpa using hε⟩

private lemma abs_meanMat_sub_le_of_supNormBall {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι] {Ω₀ Ω : ι → Matrix V V ℝ} {ε : ℝ}
    (hΩ : Ω ∈ supNormBall Ω₀ ε) (i j : V) :
    |meanMat Ω i j - meanMat Ω₀ i j| ≤ ε := by
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_nn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := (inv_pos.mpr hL).le
  rw [show meanMat Ω i j - meanMat Ω₀ i j = (meanMat Ω - meanMat Ω₀) i j from rfl,
    ← meanMat_sub Ω Ω₀, meanMat_apply, abs_mul, abs_of_pos (inv_pos.mpr hL)]
  calc (Fintype.card ι : ℝ)⁻¹ * |∑ l : ι, (Ω l - Ω₀ l) i j|
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, |(Ω l - Ω₀ l) i j| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _l : ι, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          (Matrix.abs_entry_le_entryMaxNorm _ i j).trans ((mem_supNormBall_iff).mp hΩ l)) hinv_nn
    _ = ε := by simp [Finset.sum_const, nsmul_eq_mul, hL.ne']

/-- Continuity of `mglassoObj S lam mu` on `supNormSupportPosDefBall Ω₀ E ε` whenever
`ε < |meanMat Ω₀ p.1 p.2|` for all `p ∈ E`. -/
theorem continuousOn_mglassoObj_supNormSupportPosDefBall {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι]
    (S : ι → Matrix V V ℝ) (lam mu : ℝ) {Ω₀ : ι → Matrix V V ℝ}
    {E : Finset (V × V)} {ε : ℝ} (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|) :
    ContinuousOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun Ω _ ↦ ?_
    classical rw [mglassoObj_def, offDiagL1Norm_eq_sum]; simp [Fintype.card_eq_zero]
  · let B := supNormSupportPosDefBall Ω₀ E ε
    have hmean_ne : ∀ Ω ∈ B, ∀ p ∈ E, meanMat Ω p.1 p.2 ≠ 0 := fun Ω hΩ p hp h0 ↦ by
      have hdiff := abs_meanMat_sub_le_of_supNormBall
        ((mem_supNormSupportPosDefBall_iff).mp hΩ).2.2 p.1 p.2
      rw [h0, zero_sub, abs_neg] at hdiff; exact (hmin p hp).not_ge hdiff
    have hcont_mean : ∀ i j : V, Continuous (fun Ω : ι → Matrix V V ℝ ↦ meanMat Ω i j) :=
      fun i j ↦ by
        simp only [meanMat_apply]
        exact continuous_const.mul (continuous_finsetSum Finset.univ fun l _ ↦
          (continuous_apply l).matrix_elem i j)
    have hcont_smooth : ContinuousOn
        (fun Ω : ι → Matrix V V ℝ ↦
          ∑ l : ι, (-Real.log (Ω l).det + (S l * Ω l).trace) +
            lam * (∑ i : V, ∑ j : V, if i = j then 0 else |meanMat Ω i j|) +
            mu * ∑ l : ι, ∑ p ∈ E,
              (Ω l p.1 p.2 - meanMat Ω p.1 p.2) ^ 2 / (meanMat Ω p.1 p.2) ^ 2) B := by
      refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
      · refine continuousOn_finsetSum Finset.univ fun l _ ↦ ContinuousOn.add ?_ ?_
        · exact (ContinuousOn.log (continuous_apply l).matrix_det.continuousOn fun Ω hΩ ↦
            (((arePosDef_iff Ω).mp
              ((mem_supNormSupportPosDefBall_iff).mp hΩ).1 l).det_pos.ne')).neg
        · exact (continuous_const.mul (continuous_apply l)).matrix_trace.continuousOn
      · refine Continuous.continuousOn (continuous_const.mul <|
          continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_)
        by_cases hij : i = j
        · simp [hij, continuous_const]
        · simp only [ite_eq_right hij]; exact (hcont_mean i j).abs
      · refine ContinuousOn.mul continuousOn_const <|
          continuousOn_finsetSum Finset.univ fun l _ ↦ continuousOn_finsetSum E fun p hp ↦ ?_
        exact ((((continuous_apply l).matrix_elem p.1 p.2).sub (hcont_mean p.1 p.2)).pow 2
          |>.continuousOn).div ((hcont_mean p.1 p.2).pow 2).continuousOn fun Ω hΩ ↦
          pow_ne_zero 2 (hmean_ne Ω hΩ p hp)
    refine hcont_smooth.congr fun Ω hΩ ↦ ?_
    rw [mglassoObj_eq_sum_on_support S lam mu
      ((mem_supNormSupportPosDefBall_iff).mp hΩ).2.1 (hmean_ne Ω hΩ), offDiagL1Norm_eq_sum]

/-- Existence and uniqueness of the local Mglasso minimizer `(46)` (`main2.tex:351-353`) on
`supNormSupportPosDefBall Ω₀ E ε` for general radius `0 ≤ ε ≤ C₁ / d`. -/
theorem existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall_of_le {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {L₁ ε lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hlam : 0 ≤ lam) (hmu_nn : 0 ≤ mu) (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁ ε) :
    ∃! Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε ∧
        IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat := by
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  obtain ⟨Ωhat, hΩhat_mem, hΩhat_min⟩ :=
    (isCompact_supNormSupportPosDefBall hsupp hpd hε_le).exists_isMinOn
      ⟨Ω₀, mem_supNormSupportPosDefBall_self hsupp hpd hε_nn⟩
      (continuousOn_mglassoObj_supNormSupportPosDefBall S lam mu hmin)
  exact ⟨Ωhat, ⟨hΩhat_mem, hΩhat_min⟩, fun Ω' ⟨hΩ'_mem, hΩ'_min⟩ ↦
    eq_of_isMinOn_mglassoObj_supNormSupportPosDefBall S hsupp heig hmin hlam hmu_nn hmu_lt
      hΩ'_mem hΩhat_mem hΩ'_min hΩhat_min⟩

/-- Existence and uniqueness of the local Mglasso minimizer `(46)` (`main2.tex:351-353`) on
`supNormSupportPosDefBall Ω₀ E (C₁ / d)`. -/
theorem existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ : ι → Matrix V V ℝ} {E : Finset (V × V)} {L₁ lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hsig : HasMinSignalStrength Ω₀ E) (hlam : 0 ≤ lam) (hmu_nn : 0 ≤ mu)
    (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁
      (constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ))) :
    let ε := constC1 (fun l ↦ (Ω₀ l)⁻¹) E / (maxRowCard E : ℝ)
    ∃! Ωhat : ι → Matrix V V ℝ,
      Ωhat ∈ supNormSupportPosDefBall Ω₀ E ε ∧
        IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωhat := by
  intro ε
  have hpd := arePosDef_of_hasEigenvalueBounds heig
  have hE := nonempty_of_hasCommonSupport_arePosDef hsupp hpd
  have hC₁ := constC1_pos ((arePosDef_iff _).mpr fun l ↦ ((arePosDef_iff Ω₀).mp hpd l).inv) hE
  have hd : (0 : ℝ) < maxRowCard E := Nat.cast_pos.mpr ((hasMinSignalStrength_iff Ω₀ E).mp hsig).1
  have hε_pos : 0 < ε := div_pos hC₁ hd
  have hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2| := fun p hp ↦ by
    linarith [((hasMinSignalStrength_iff Ω₀ E).mp hsig).2 p hp, Real.rpow_pos_of_pos hε_pos (1 / 4)]
  exact existsUnique_isMinOn_mglassoObj_supNormSupportPosDefBall_of_le S hsupp heig
    hε_pos.le le_rfl hmin hlam hmu_nn hmu_lt

end CompactnessAndExistence

/-! ### 3. KKT Optimality on `supNormSupportPosDefBall` `(50)`, `(52)`, `(53)` -/

section KKTOptimality

open scoped MatrixOrder

/-- Canonical off-diagonal sign subgradient `(52)` of `offDiagL1Norm (meanMat Ω)`. -/
def meanSignSubgrad {V ι : Type*} [Fintype ι] [DecidableEq V]
    (Ω : ι → Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if 0 < meanMat Ω i j then 1
    else if meanMat Ω i j < 0 then -1
    else 0

/-- Definitional expansion of `meanSignSubgrad`. -/
lemma meanSignSubgrad_def {V ι : Type*} [Fintype ι] [DecidableEq V]
    (Ω : ι → Matrix V V ℝ) :
    meanSignSubgrad Ω = Matrix.of fun i j ↦
      if i = j then 0
      else if 0 < meanMat Ω i j then 1
      else if meanMat Ω i j < 0 then -1
      else 0 := by rfl

/-- Entrywise evaluation of `meanSignSubgrad`. -/
@[simp, grind =]
lemma meanSignSubgrad_apply {V ι : Type*} [Fintype ι] [DecidableEq V]
    (Ω : ι → Matrix V V ℝ) (i j : V) :
    meanSignSubgrad Ω i j =
      if i = j then 0
      else if 0 < meanMat Ω i j then 1
      else if meanMat Ω i j < 0 then -1
      else 0 := by rfl

/-- Stability of the average sign on `supNormBall Ω₀ ε`: when `ε < |meanMat Ω₀ p.1 p.2|` on `E`,
`meanMat Ω p.1 p.2 ≠ 0` and `meanSignSubgrad Ω` agrees with `meanSignSubgrad Ω₀` on `E`. -/
theorem meanSignSubgrad_eq_on_ball {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Nonempty ι] {Ω₀ Ω : ι → Matrix V V ℝ} {E : Finset (V × V)} {ε : ℝ}
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|) (hΩ : Ω ∈ supNormBall Ω₀ ε)
    {p : V × V} (hp : p ∈ E) :
    meanMat Ω p.1 p.2 ≠ 0 ∧ meanSignSubgrad Ω p.1 p.2 = meanSignSubgrad Ω₀ p.1 p.2 := by
  obtain ⟨l₀⟩ := ‹Nonempty ι›
  have hε_nn : 0 ≤ ε :=
    (Matrix.entryMaxNorm_nonneg (Ω l₀ - Ω₀ l₀)).trans ((mem_supNormBall_iff).mp hΩ l₀)
  have hdiff := abs_le.mp (abs_meanMat_sub_le_of_supNormBall hΩ p.1 p.2)
  have hgt := hmin p hp
  rcases lt_trichotomy 0 (meanMat Ω₀ p.1 p.2) with hpos | hzero | hneg
  · rw [abs_of_pos hpos] at hgt
    have hΩ_pos : 0 < meanMat Ω p.1 p.2 := by linarith
    refine ⟨hΩ_pos.ne', ?_⟩
    rw [meanSignSubgrad_apply, meanSignSubgrad_apply, ite_eq_left hΩ_pos, ite_eq_left hpos]
  · rw [← hzero, abs_zero] at hgt; linarith
  · rw [abs_of_neg hneg] at hgt
    have hΩ_neg : meanMat Ω p.1 p.2 < 0 := by linarith
    refine ⟨hΩ_neg.ne, ?_⟩
    rw [meanSignSubgrad_apply, meanSignSubgrad_apply, ite_eq_right (not_lt.mpr hΩ_neg.le),
      ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hΩ_neg, ite_eq_left hneg]

private lemma strictConvexOn_deriv_zero_lt_sub {g : ℝ → ℝ} {d₀ : ℝ}
    (hg : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hg' : HasDerivAt g d₀ 0) :
    d₀ < g 1 - g 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid := hg.2 h0 h1 zero_ne_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hmid
  have htend : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 d₀) := by
    have hw : HasDerivWithinAt g d₀ (Set.Ioi 0) 0 := hg'.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hw
    simpa [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] using hw
  have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope g 0 s ≤ 2 * (g (1 / 2) - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hconv := hg.convexOn.2 h0 hh (show 0 ≤ (1 - 2 * s : ℝ) by linarith [hs.2])
      (show 0 ≤ (2 * s : ℝ) by linarith [hs.1]) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    rw [show 2 * s * (1 / 2 : ℝ) = s by ring] at hconv
    rw [slope_def_field, sub_zero, div_le_iff₀ hs.1]; linarith
  exact (le_of_tendsto htend hslope_le).trans_lt (by linarith)

private lemma hasDerivAt_neg_log_det_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    {A U : Matrix V V ℝ} (hA : A.PosDef) (hU : U.IsHermitian) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (A + t • U).det) (-(A⁻¹ * U).trace) 0 := by
  let onesMat : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
  have hones : ∀ M : Matrix V V ℝ, onesMat ⊙ M = M := fun M ↦ by
    ext i j; simp [onesMat, Matrix.hadamard_apply]
  have hA_ones : (onesMat ⊙ A).PosDef := (hones A).symm ▸ hA
  have hU_ones : (onesMat ⊙ U).IsHermitian := (hones U).symm ▸ hU
  have hA0 : (onesMat ⊙ (A + (0 : ℝ) • U)).PosDef := by
    simpa only [zero_smul, add_zero] using hA_ones
  have hd := hasDerivAt_neg_log_det_hadamard_line hA_ones hU_ones hA0
  let hM := Matrix.isHermitian_sqrt_mul_mul_sqrt (onesMat ⊙ A)⁻¹ hU_ones
  have hsum : (∑ i : V, hM.eigenvalues i / (1 + 0 * hM.eigenvalues i)) = (A⁻¹ * U).trace := by
    simp only [zero_mul, add_zero, div_one]
    have htr1 : (CFC.sqrt (onesMat ⊙ A)⁻¹ * (onesMat ⊙ U) * CFC.sqrt (onesMat ⊙ A)⁻¹).trace =
        ∑ i : V, hM.eigenvalues i := by simpa using hM.trace_pow_eq_sum_eigenvalues_pow 1
    rw [← htr1, hones A, hones U]
    let R : Matrix V V ℝ := CFC.sqrt A⁻¹
    have hR_sq : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
    calc (R * U * R).trace = (R * (R * U)).trace := Matrix.trace_mul_comm (R * U) R
      _ = ((R * R) * U).trace := by rw [Matrix.mul_assoc]
      _ = (A⁻¹ * U).trace := by rw [hR_sq]
  exact (by simpa only [hsum] using hd : HasDerivAt
    (fun t : ℝ ↦ -Real.log (onesMat ⊙ (A + t • U)).det)
    (-(A⁻¹ * U).trace) 0).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; rw [hones])

private lemma hasDerivAt_hetPenalty_sum_zero {V ι : Type*} [Fintype ι] [Nonempty ι]
    (Ω U : ι → Matrix V V ℝ) (i j : V) (hm : meanMat Ω i j ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ l : ι,
        (Ω l i j + t * U l i j - meanMat (Ω + t • U) i j) ^ 2 /
          (meanMat (Ω + t • U) i j) ^ 2)
      (∑ l : ι, hetPenaltyGrad Ω l i j * U l i j) 0 := by
  let L : ℝ := Fintype.card ι; have hL : L ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let mbar := meanMat Ω i j; let ubar := meanMat U i j
  have hmean_eq : ∀ t : ℝ, meanMat (Ω + t • U) i j = mbar + t * ubar := fun t ↦ by
    have h1 : Ω + t • U = fun l ↦ Ω l + (t • U) l := rfl
    rw [h1, meanMat_add, Matrix.add_apply, show meanMat (t • U) i j = t * ubar by
      change meanMat (fun l ↦ t • U l) i j = t * meanMat U i j
      rw [meanMat_smul, Matrix.smul_apply, smul_eq_mul]]
  have hlin_m : HasDerivAt (fun t : ℝ ↦ mbar + t * ubar) ubar 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ubar).const_add mbar
  have hden : HasDerivAt (fun t : ℝ ↦ (mbar + t * ubar) ^ 2) (2 * mbar * ubar) 0 := by
    simpa [pow_one, mul_assoc] using hlin_m.fun_pow 2
  have hden0 : (mbar + (0 : ℝ) * ubar) ^ 2 ≠ 0 := by
    rw [zero_mul, add_zero]; exact pow_ne_zero 2 hm
  have hterm : ∀ l : ι, HasDerivAt
      (fun t : ℝ ↦ (Ω l i j + t * U l i j - (mbar + t * ubar)) ^ 2 / (mbar + t * ubar) ^ 2)
      (2 * (Ω l i j - mbar) * (U l i j - ubar) / mbar ^ 2 -
        2 * (Ω l i j - mbar) ^ 2 * ubar / mbar ^ 3) 0 := fun l ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Ω l i j + t * U l i j) (U l i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (U l i j)).const_add (Ω l i j)
    have hnum : HasDerivAt (fun t : ℝ ↦ (Ω l i j + t * U l i j - (mbar + t * ubar)) ^ 2)
        (2 * (Ω l i j - mbar) * (U l i j - ubar)) 0 := by
      simpa [pow_one, mul_assoc] using (h1.sub hlin_m).fun_pow 2
    refine (hnum.div hden hden0).congr_deriv ?_
    simp only [zero_mul, add_zero]; field_simp [hm]
  have hsum_zero : ∑ l : ι, (Ω l i j - mbar) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [mbar]; rw [meanMat_apply, ← mul_assoc, mul_inv_cancel₀ hL, one_mul, sub_self]
  have hderiv_sum : (∑ l : ι, (2 * (Ω l i j - mbar) * (U l i j - ubar) / mbar ^ 2 -
        2 * (Ω l i j - mbar) ^ 2 * ubar / mbar ^ 3)) =
      ∑ l : ι, hetPenaltyGrad Ω l i j * U l i j := by
    have hsplit1 : (∑ l : ι, 2 * (Ω l i j - mbar) * (U l i j - ubar) / mbar ^ 2) =
        (∑ l : ι, 2 * (Ω l i j - mbar) * U l i j / mbar ^ 2) -
          (2 * ubar / mbar ^ 2) * (∑ l : ι, (Ω l i j - mbar)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hsplit2 : (∑ l : ι, 2 * (Ω l i j - mbar) ^ 2 * ubar / mbar ^ 3) =
        (2 * (∑ k : ι, (Ω k i j - mbar) ^ 2) / mbar ^ 3) * ubar := by
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_sub_distrib, hsplit1, hsplit2, hsum_zero, mul_zero, sub_zero]
    rw [show ubar = L⁻¹ * ∑ l : ι, U l i j from meanMat_apply U i j, ← mul_assoc,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hetPenaltyGrad_apply]; dsimp only [mbar, L]; ring
  refine (HasDerivAt.fun_sum fun l _ ↦ hterm l).congr_of_eventuallyEq ?_ |>.congr_deriv hderiv_sum
  exact Eventually.of_forall fun t ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hmean_eq t]

private lemma trace_mul_hermitian_eq_sum_support {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) {U : Matrix V V ℝ} {E : Finset (V × V)}
    (hU : U.IsHermitian) (hsupp : HasSupportIn U E) :
    (M * U).trace = ∑ p ∈ E, M p.1 p.2 * U p.1 p.2 := by
  have htr : (M * U).trace = ∑ p : V × V, M p.1 p.2 * U p.1 p.2 := by
    rw [Fintype.sum_prod_type' (fun i j ↦ M i j * U i j)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show U j i = U i j by simpa using hU.apply i j]
  rw [htr]; symm
  exact Finset.sum_subset (Finset.subset_univ E) fun p _ hp ↦ by
    rw [(hasSupportIn_iff U E).mp hsupp p.1 p.2 hp, mul_zero]

/-- Strict optimality on `supNormSupportPosDefBall Ω₀ E ε` from the support-restricted KKT
equations `(50)`. -/
theorem mglassoObj_lt_of_kkt_on_support {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ Ωtilde Ω : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {L₁ ε lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hlam : 0 ≤ lam) (hmu_nn : 0 ≤ mu) (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁ ε)
    (hΩtilde : Ωtilde ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hKKT : ∀ l : ι, ∀ p ∈ E,
      (-(Ωtilde l)⁻¹ + S l) p.1 p.2 +
        (lam / (Fintype.card ι : ℝ)) * meanSignSubgrad Ωtilde p.1 p.2 +
        mu * hetPenaltyGrad Ωtilde l p.1 p.2 = 0)
    (hΩ : Ω ∈ supNormSupportPosDefBall Ω₀ E ε) (hne : Ω ≠ Ωtilde) :
    mglassoObj S lam mu Ωtilde < mglassoObj S lam mu Ω := by
  let B := supNormSupportPosDefBall Ω₀ E ε; let U : ι → Matrix V V ℝ := Ω - Ωtilde
  obtain ⟨hpd_t, hsupp_t, _⟩ := (mem_supNormSupportPosDefBall_iff).mp hΩtilde
  obtain ⟨hpd_o, hsupp_o, _⟩ := (mem_supNormSupportPosDefBall_iff).mp hΩ
  have hU_herm : ∀ l : ι, (U l).IsHermitian := fun l ↦
    ((arePosDef_iff Ω).mp hpd_o l).isHermitian.sub ((arePosDef_iff Ωtilde).mp hpd_t l).isHermitian
  have hU_supp : ∀ l : ι, HasSupportIn (U l) E := fun l ↦
    (hasSupportIn_iff (U l) E).mpr fun i j hij ↦ by
      simp [U, (hasSupportIn_iff (Ω l) E).mp (hsupp_o l) i j hij,
        (hasSupportIn_iff (Ωtilde l) E).mp (hsupp_t l) i j hij]
  have hmean_ne : ∀ Ω' ∈ B, ∀ p ∈ E, meanMat Ω' p.1 p.2 ≠ 0 := fun Ω' hΩ' p hp ↦
    (meanSignSubgrad_eq_on_ball hmin ((mem_supNormSupportPosDefBall_iff).mp hΩ').2.2 hp).1
  let strictCore : (ι → Matrix V V ℝ) → ℝ := fun Ω' ↦
    (∑ l : ι, -Real.log (Ω' l).det) + mu * ∑ p ∈ E, ∑ l : ι,
      (Ω' l p.1 p.2 - meanMat Ω' p.1 p.2) ^ 2 / (meanMat Ω' p.1 p.2) ^ 2
  have hcore_strict : StrictConvexOn ℝ B strictCore :=
    (strictConvexOn_mglassoObj_supNormSupportPosDefBall 0 hsupp heig hmin le_rfl hmu_nn
      hmu_lt).congr fun Ω' hΩ' ↦ by
      rw [mglassoObj_eq_sum_on_support 0 0 mu
        ((mem_supNormSupportPosDefBall_iff).mp hΩ').2.1 (hmean_ne Ω' hΩ')]
      dsimp only [strictCore]; rw [Finset.sum_comm]; simp
  have hg_strict : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ strictCore (Ωtilde + t • U)) :=
    ((strictConvexOn_iff_forall_line.mp hcore_strict).2 Ωtilde hΩtilde U (sub_ne_zero.mpr hne)
      ).subset (fun t ht ↦ by
        change Ωtilde + t • U ∈ B
        rw [show Ωtilde + t • U = (1 - t) • Ωtilde + t • Ω by ext l i j; simp [U]; ring]
        exact convex_supNormSupportPosDefBall Ω₀ E ε hΩtilde hΩ
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)) (convex_Icc 0 1)
  let d₀ : ℝ := (∑ l : ι, ∑ p ∈ E, -(Ωtilde l)⁻¹ p.1 p.2 * U l p.1 p.2) +
    mu * ∑ p ∈ E, ∑ l : ι, hetPenaltyGrad Ωtilde l p.1 p.2 * U l p.1 p.2
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ strictCore (Ωtilde + t • U)) d₀ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ∑ l : ι, -Real.log ((Ωtilde + t • U) l).det)
        (∑ l : ι, ∑ p ∈ E, -(Ωtilde l)⁻¹ p.1 p.2 * U l p.1 p.2) 0 :=
      (HasDerivAt.fun_sum fun l _ ↦ hasDerivAt_neg_log_det_zero_eq
        ((arePosDef_iff Ωtilde).mp hpd_t l) (hU_herm l)).congr_deriv
        (Finset.sum_congr rfl fun l _ ↦ by
          rw [trace_mul_hermitian_eq_sum_support (Ωtilde l)⁻¹ (hU_herm l) (hU_supp l),
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun p _ ↦ by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ ∑ p ∈ E, ∑ l : ι,
          ((Ωtilde + t • U) l p.1 p.2 - meanMat (Ωtilde + t • U) p.1 p.2) ^ 2 /
            (meanMat (Ωtilde + t • U) p.1 p.2) ^ 2)
        (∑ p ∈ E, ∑ l : ι, hetPenaltyGrad Ωtilde l p.1 p.2 * U l p.1 p.2) 0 :=
      HasDerivAt.fun_sum fun p hp ↦
        hasDerivAt_hetPenalty_sum_zero Ωtilde U p.1 p.2 (hmean_ne Ωtilde hΩtilde p hp)
    exact h1.fun_add (h2.const_mul mu)
  have hd₀_lt : d₀ < strictCore Ω - strictCore Ωtilde := by
    have h1 : Ωtilde + (1 : ℝ) • U = Ω := by ext l i j; simp [U]
    have h0 : Ωtilde + (0 : ℝ) • U = Ωtilde := by ext l i j; simp
    simpa only [h1, h0] using strictConvexOn_deriv_zero_lt_sub hg_strict hg_deriv
  have hl1_sub : ∑ l : ι, ∑ p ∈ E,
      (lam / (Fintype.card ι : ℝ)) * meanSignSubgrad Ωtilde p.1 p.2 * U l p.1 p.2 ≤
        lam * (offDiagL1Norm (meanMat Ω) - offDiagL1Norm (meanMat Ωtilde)) := by
    have hsum_all : ∑ p ∈ E,
        meanSignSubgrad Ωtilde p.1 p.2 * (meanMat Ω p.1 p.2 - meanMat Ωtilde p.1 p.2) ≤
          offDiagL1Norm (meanMat Ω) - offDiagL1Norm (meanMat Ωtilde) := by
      have heq_E : (∑ p ∈ E,
            meanSignSubgrad Ωtilde p.1 p.2 * (meanMat Ω p.1 p.2 - meanMat Ωtilde p.1 p.2)) =
          ∑ i : V, ∑ j : V,
            meanSignSubgrad Ωtilde i j * (meanMat Ω i j - meanMat Ωtilde i j) := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_subset (Finset.subset_univ E) fun p _ hp ↦ ?_
        have hdz : meanMat Ω p.1 p.2 - meanMat Ωtilde p.1 p.2 = 0 := by
          rw [show meanMat Ω p.1 p.2 - meanMat Ωtilde p.1 p.2 = meanMat U p.1 p.2 by
            rw [show U = fun l ↦ Ω l - Ωtilde l from rfl, meanMat_sub, Matrix.sub_apply],
            meanMat_apply]
          simp [(hasSupportIn_iff (U _) E).mp (hU_supp _) p.1 p.2 hp]
        rw [hdz, mul_zero]
      rw [heq_E, offDiagL1Norm_eq_sum, offDiagL1Norm_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [ite_eq_right hij, meanSignSubgrad_apply]
        rcases lt_trichotomy 0 (meanMat Ωtilde i j) with hpos | hzero | hneg
        · simp only [hpos, ↓reduceIte, one_mul, abs_of_pos hpos]
          linarith [le_abs_self (meanMat Ω i j)]
        · rw [← hzero]
          simp only [lt_self_iff_false, ↓reduceIte, sub_zero, zero_mul, abs_zero]
          exact abs_nonneg _
        · have hn1 : ¬ (0 < meanMat Ωtilde i j) := not_lt.mpr hneg.le
          simp only [hn1, hneg, ↓reduceIte, neg_one_mul, abs_of_neg hneg]
          linarith [neg_le_abs (meanMat Ω i j)]
    have hlhs_eq : (∑ l : ι, ∑ p ∈ E,
          (lam / (Fintype.card ι : ℝ)) * meanSignSubgrad Ωtilde p.1 p.2 * U l p.1 p.2) =
        lam * ∑ p ∈ E,
          meanSignSubgrad Ωtilde p.1 p.2 * (meanMat Ω p.1 p.2 - meanMat Ωtilde p.1 p.2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hmU : meanMat Ω p.1 p.2 - meanMat Ωtilde p.1 p.2 =
          (Fintype.card ι : ℝ)⁻¹ * ∑ l : ι, U l p.1 p.2 := by
        rw [show meanMat Ω p.1 p.2 - meanMat Ωtilde p.1 p.2 = meanMat U p.1 p.2 by
          rw [show U = fun l ↦ Ω l - Ωtilde l from rfl, meanMat_sub, Matrix.sub_apply],
          meanMat_apply]
      rw [hmU, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hlhs_eq]; exact mul_le_mul_of_nonneg_left hsum_all hlam
  have htr_sub : (∑ l : ι, (S l * Ω l).trace) - (∑ l : ι, (S l * Ωtilde l).trace) =
      ∑ l : ι, ∑ p ∈ E, S l p.1 p.2 * U l p.1 p.2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      exact trace_mul_hermitian_eq_sum_support (S l) (hU_herm l) (hU_supp l)
  have hkkt_sum : d₀ + (∑ l : ι, ∑ p ∈ E, S l p.1 p.2 * U l p.1 p.2) +
      (∑ l : ι, ∑ p ∈ E,
        (lam / (Fintype.card ι : ℝ)) * meanSignSubgrad Ωtilde p.1 p.2 * U l p.1 p.2) = 0 := by
    dsimp only [d₀]; rw [Finset.mul_sum]
    have hmu_swap : (∑ p ∈ E, mu * ∑ l : ι, hetPenaltyGrad Ωtilde l p.1 p.2 * U l p.1 p.2) =
        ∑ l : ι, ∑ p ∈ E, mu * hetPenaltyGrad Ωtilde l p.1 p.2 * U l p.1 p.2 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hmu_swap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have h0 := hKKT l p hp; simp only [Matrix.add_apply, Matrix.neg_apply] at h0
    calc -(Ωtilde l)⁻¹ p.1 p.2 * U l p.1 p.2 + mu * hetPenaltyGrad Ωtilde l p.1 p.2 * U l p.1 p.2 +
          S l p.1 p.2 * U l p.1 p.2 +
          lam / (Fintype.card ι : ℝ) * meanSignSubgrad Ωtilde p.1 p.2 * U l p.1 p.2
        = ((-(Ωtilde l)⁻¹ p.1 p.2 + S l p.1 p.2) +
            lam / (Fintype.card ι : ℝ) * meanSignSubgrad Ωtilde p.1 p.2 +
            mu * hetPenaltyGrad Ωtilde l p.1 p.2) * U l p.1 p.2 := by ring
      _ = 0 := by rw [h0, zero_mul]
  have hQ_eq : ∀ Ω' ∈ B, mglassoObj S lam mu Ω' =
      strictCore Ω' + (∑ l : ι, (S l * Ω' l).trace) + lam * offDiagL1Norm (meanMat Ω') := by
    intro Ω' hΩ'
    rw [mglassoObj_eq_sum_on_support S lam mu
      ((mem_supNormSupportPosDefBall_iff).mp hΩ').2.1 (hmean_ne Ω' hΩ')]
    dsimp only [strictCore]; rw [Finset.sum_add_distrib, Finset.sum_comm]; ring
  rw [hQ_eq Ωtilde hΩtilde, hQ_eq Ω hΩ]; linarith

/-- Minimizer optimality corollary of `mglassoObj_lt_of_kkt_on_support`. -/
theorem isMinOn_mglassoObj_of_kkt_on_support {V ι : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype ι] [Nonempty ι]
    (S : ι → Matrix V V ℝ) {Ω₀ Ωtilde : ι → Matrix V V ℝ} {E : Finset (V × V)}
    {L₁ ε lam mu : ℝ}
    (hsupp : HasCommonSupport Ω₀ E) (heig : HasEigenvalueBounds Ω₀ L₁)
    (hmin : ∀ p ∈ E, ε < |meanMat Ω₀ p.1 p.2|)
    (hlam : 0 ≤ lam) (hmu_nn : 0 ≤ mu) (hmu_lt : mu < localStrictConvexConst Ω₀ E L₁ ε)
    (hΩtilde : Ωtilde ∈ supNormSupportPosDefBall Ω₀ E ε)
    (hKKT : ∀ l : ι, ∀ p ∈ E,
      (-(Ωtilde l)⁻¹ + S l) p.1 p.2 +
        (lam / (Fintype.card ι : ℝ)) * meanSignSubgrad Ωtilde p.1 p.2 +
        mu * hetPenaltyGrad Ωtilde l p.1 p.2 = 0) :
    IsMinOn (mglassoObj S lam mu) (supNormSupportPosDefBall Ω₀ E ε) Ωtilde := fun Ω hΩ ↦ by
  by_cases hne : Ω = Ωtilde
  · subst hne; exact le_rfl
  · exact (mglassoObj_lt_of_kkt_on_support S hsupp heig hmin hlam hmu_nn hmu_lt hΩtilde hKKT
      hΩ hne).le

end KKTOptimality

end Papers.arxiv_2607_23577
