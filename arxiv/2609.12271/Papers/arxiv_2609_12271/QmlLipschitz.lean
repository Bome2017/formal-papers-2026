module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubeyb Gurdogan, Georg Menz, "A Sharp
   Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation",
   arXiv:2609.12271, https://arxiv.org/abs/2609.12271. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12271.WindowStability

import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Papers.arxiv_2609_12271.LogDetGap
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Lipschitz Continuity of Empirical and Limiting QML Objectives

Explicit Lipschitz constants, population second-moment target spectral bounds, quantitative
pointwise and uniform asymptotic Lipschitz continuity of the empirical QML objective, and
continuity and global Lipschitz continuity of the limiting QML objective (`lem:Lipschitz_J`)
under standard Lean axioms, following Section 3 and Subsection 4.2 of Hubeyb Gurdogan and
Georg Menz, *A Sharp Signal-to-Noise Threshold for Quasi-Maximum Likelihood Breakpoint Estimation*
(`arXiv:2609.12271`).

## Main declarations

- `qmlLipschitzConst`, `qmlLipschitzConst_def`, `qmlLipschitzConst_nonneg`,
  `neZero_of_hasRegimeSLLN`
- `popLeftTarget_posSemidef`, `popRightTarget_posSemidef`, `popLeftTarget_minEigenvalue_ge`,
  `popRightTarget_minEigenvalue_ge`, `regime_ridge_floor_pos_and_spec`,
  `hasPosDefSecondMoment_regime_posDef`, `det_add_ridge_ne_zero_of_minEigenvalue`
- `limsup_abs_qmlObj_sub_le`, `continuousOn_popQmlObj`, `abs_popQmlObj_sub_le`,
  `nonempty_lipschitzDefectSet`, `bddAbove_lipschitzDefectSet`, `limsup_sSup_lipschitzDefect_le`,
  `tendsto_sSup_lipschitzDefect_zero`, `limsup_abs_qmlObj_seq_sub_le`

## Source correspondence

`main.tex` (`arXiv:2609.12271`):
`def:population_targets`, `lem:Lipschitz_J`, `equ:J_n_Lipschitz`, `equ:J_infty_Lipschitz`,
`equ:J_n_Lipschitz_uniform`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_12271

/-! ### 1. Explicit Lipschitz Constant and `NeZero q` Extraction -/

/-- Explicit Lipschitz constant `C(q, ε, m, M, W)` appearing in `lem:Lipschitz_J`. -/
def qmlLipschitzConst (q : ℕ) (ε m M W : ℝ) : ℝ :=
  8 * (q : ℝ) * (M + W) / (m + ε) +
    2 * (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)|

/-- Definitional expansion of `qmlLipschitzConst`. -/
theorem qmlLipschitzConst_def (q : ℕ) (ε m M W : ℝ) :
    qmlLipschitzConst q ε m M W = 8 * (q : ℝ) * (M + W) / (m + ε) +
      2 * (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)| := by rfl

/-- Nonnegativity of `qmlLipschitzConst q ε m M W` when `0 ≤ M`, `0 ≤ W`, and `0 < m + ε`. -/
theorem qmlLipschitzConst_nonneg {q : ℕ} {ε m M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hmε : 0 < m + ε) : 0 ≤ qmlLipschitzConst q ε m M W :=
  add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q))
    (add_nonneg hM hW)) hmε.le) (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg q))
    (le_max_of_le_left (abs_nonneg _)))

/-- Assumption `(A2)` rules out `q = 0` because `Σ_≤ ≠ Σ_>` in `Matrix (Fin q) (Fin q) ℝ`. -/
theorem neZero_of_hasRegimeSLLN {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ}
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) : NeZero q := by
  refine ⟨fun hq ↦ ?_⟩; subst hq
  exact ((hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2).2.2.1 (Subsingleton.elim _ _)

/-! ### 2. Lipschitz Continuity of `J_n` and `J_∞` (`lem:Lipschitz_J`) -/

section LipschitzSection

private lemma log_det_term_sub_le {q : ℕ} [NeZero q] {ε m M W η ν d w : ℝ}
    (hmε : 0 < m + ε) (hη : 0 ≤ η) (hK : 0 ≤ M + W) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hd0 : 0 < d) (hwd : w ≤ d) {X₁ X₂ : Matrix (Fin q) (Fin q) ℝ}
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef)
    (hX₁_lo : (m + ε) / 2 ≤ hX₁.isHermitian.minEigenvalue + ε)
    (hX₂_lo : (m + ε) / 2 ≤ hX₂.isHermitian.minEigenvalue + ε)
    (hX₂_up : Matrix.spectralNorm X₂ + ε ≤ 2 * (M + W + ε))
    (hXd : Matrix.spectralNorm (X₂ - X₁) ≤ (2 / d * (M + W) + η) * ν) (hν : 0 ≤ ν) :
    |Real.log (X₂ + ε • 1).det| ≤
        (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)| ∧
      w * |Real.log (X₂ + ε • 1).det - Real.log (X₁ + ε • 1).det| ≤
        (4 * (q : ℝ) * (M + W) / (m + ε) + 2 * (q : ℝ) / (m + ε) * η) * ν := by
  have hhalf : 0 < (m + ε) / 2 := half_pos hmε
  have hpd₁ := (posDef_and_log_det_abs_le_of_eig_sandwich hX₁ hhalf hX₁_lo
    (μMax := Matrix.spectralNorm X₁ + ε) le_rfl).1
  obtain ⟨hpd₂, _, hlog₂⟩ := posDef_and_log_det_abs_le_of_eig_sandwich hX₂ hhalf hX₂_lo hX₂_up
  refine ⟨hlog₂, ?_⟩
  have hdiff : |Real.log (X₂ + ε • 1).det - Real.log (X₁ + ε • 1).det| ≤
      (q : ℝ) * ((m + ε) / 2)⁻¹ * Matrix.spectralNorm (X₂ - X₁) := by
    simpa [add_sub_add_right_eq_sub] using abs_log_det_sub_le_spectralNorm hpd₂ hpd₁
      (spectralNorm_inv_segment_le_of_minEigenvalue hX₂ hX₁ hhalf hX₂_lo hX₁_lo)
  exact ((mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul_of_nonneg_left hXd (by positivity)))
    hw0).trans_eq (by field_simp [hmε.ne', hd0.ne']; ring)).trans
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_right (by positivity)
      ((div_le_one hd0).mpr hwd)) (mul_le_of_le_one_right (by positivity) hw1)) hν)

private lemma abs_qmlObj_sub_bound_of_eig_eta {q : ℕ} [NeZero q]
    {ε m M W η ν₁ ν₂ : ℝ} (hmε : 0 < m + ε) (hη : 0 ≤ η)
    (h0 : 0 < ν₁) (h12 : ν₁ < ν₂) (h2 : ν₂ < 1)
    {A₁ A₂ B₁ B₂ : Matrix (Fin q) (Fin q) ℝ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hA₁_lo : (m + ε) / 2 ≤ hA₁.isHermitian.minEigenvalue + ε)
    (hA₂_lo : (m + ε) / 2 ≤ hA₂.isHermitian.minEigenvalue + ε)
    (hA₂_up : Matrix.spectralNorm A₂ + ε ≤ 2 * (M + W + ε))
    (hB₁_lo : (m + ε) / 2 ≤ hB₁.isHermitian.minEigenvalue + ε)
    (hB₂_lo : (m + ε) / 2 ≤ hB₂.isHermitian.minEigenvalue + ε)
    (hB₂_up : Matrix.spectralNorm B₂ + ε ≤ 2 * (M + W + ε)) (hK : 0 ≤ M + W)
    (hAd : Matrix.spectralNorm (A₂ - A₁) ≤ (2 / ν₂ * (M + W) + η) * |ν₂ - ν₁|)
    (hBd : Matrix.spectralNorm (B₂ - B₁) ≤ (2 / (1 - ν₁) * (M + W) + η) * |ν₂ - ν₁|) :
    |(ν₁ * Real.log (A₁ + ε • 1).det + (1 - ν₁) * Real.log (B₁ + ε • 1).det) -
        (ν₂ * Real.log (A₂ + ε • 1).det + (1 - ν₂) * Real.log (B₂ + ε • 1).det)| ≤
      (qmlLipschitzConst q ε m M W + 4 * (q : ℝ) / (m + ε) * η) * |ν₂ - ν₁| := by
  have h1ν : 0 < 1 - ν₁ := sub_pos.mpr (h12.trans h2)
  obtain ⟨hlogA₂, hb2⟩ := log_det_term_sub_le hmε hη hK h0.le (h12.trans h2).le (h0.trans h12)
    h12.le hA₁ hA₂ hA₁_lo hA₂_lo hA₂_up hAd (abs_nonneg _)
  obtain ⟨hlogB₂, hb3⟩ := log_det_term_sub_le hmε hη hK h1ν.le (by linarith) h1ν le_rfl
    hB₁ hB₂ hB₁_lo hB₂_lo hB₂_up hBd (abs_nonneg _)
  rw [abs_sub_comm, show (ν₂ * Real.log (A₂ + ε • 1).det + (1 - ν₂) * Real.log (B₂ + ε • 1).det) -
      (ν₁ * Real.log (A₁ + ε • 1).det + (1 - ν₁) * Real.log (B₁ + ε • 1).det) =
      (ν₂ - ν₁) * (Real.log (A₂ + ε • 1).det - Real.log (B₂ + ε • 1).det) +
        ν₁ * (Real.log (A₂ + ε • 1).det - Real.log (A₁ + ε • 1).det) +
        (1 - ν₁) * (Real.log (B₂ + ε • 1).det - Real.log (B₁ + ε • 1).det) by ring]
  have htri : |(ν₂ - ν₁) * (Real.log (A₂ + ε • 1).det - Real.log (B₂ + ε • 1).det) +
      ν₁ * (Real.log (A₂ + ε • 1).det - Real.log (A₁ + ε • 1).det) +
      (1 - ν₁) * (Real.log (B₂ + ε • 1).det - Real.log (B₁ + ε • 1).det)| ≤
      |ν₂ - ν₁| * |Real.log (A₂ + ε • 1).det - Real.log (B₂ + ε • 1).det| +
      ν₁ * |Real.log (A₂ + ε • 1).det - Real.log (A₁ + ε • 1).det| +
      (1 - ν₁) * |Real.log (B₂ + ε • 1).det - Real.log (B₁ + ε • 1).det| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_pos h0])) (by rw [abs_mul, abs_of_pos h1ν]))
  have hab : |Real.log (A₂ + ε • 1).det - Real.log (B₂ + ε • 1).det| ≤
      2 * (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)| := by
    linarith [(abs_sub (Real.log (A₂ + ε • 1).det) (Real.log (B₂ + ε • 1).det)).trans
      (add_le_add hlogA₂ hlogB₂), hlogA₂, hlogB₂]
  have hb1 : |ν₂ - ν₁| * |Real.log (A₂ + ε • 1).det - Real.log (B₂ + ε • 1).det| ≤
      2 * (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)| * |ν₂ - ν₁| :=
    (mul_le_mul_of_nonneg_left hab (abs_nonneg (ν₂ - ν₁))).trans_eq (by ring)
  rw [qmlLipschitzConst_def]
  linarith [htri, hb1, hb2, hb3,
    show (8 * (q : ℝ) * (M + W) / (m + ε) +
        2 * (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)| +
        4 * (q : ℝ) / (m + ε) * η) * |ν₂ - ν₁| =
      2 * (q : ℝ) * max |Real.log (2 * (M + W + ε))| |Real.log ((m + ε) / 2)| * |ν₂ - ν₁| +
        (4 * (q : ℝ) * (M + W) / (m + ε) + 2 * (q : ℝ) / (m + ε) * η) * |ν₂ - ν₁| +
        (4 * (q : ℝ) * (M + W) / (m + ε) + 2 * (q : ℝ) / (m + ε) * η) * |ν₂ - ν₁| by
      simp only [add_mul]; ring]

/-- Pointwise asymptotic Lipschitz bound `equ:J_n_Lipschitz` on `(0, 1)`. -/
theorem limsup_abs_qmlObj_sub_le {q : ℕ} [NeZero q]
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) {ν₁ ν₂ : ℝ}
    (hν₁ : ν₁ ∈ Set.Ioo 0 1) (hν₂ : ν₂ ∈ Set.Ioo 0 1) :
    Filter.limsup (fun n ↦ ((|qmlObj y ε n ν₁ - qmlObj y ε n ν₂| : ℝ) : EReal)) Filter.atTop ≤
      ((qmlLipschitzConst q ε (spectralFloor y θ).toReal (spectralCeiling y θ).toReal
        (withinSeparation y θ).toReal * |ν₂ - ν₁| : ℝ) : EReal) := by
  have hlt : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 → Filter.limsup
      (fun n ↦ ((|qmlObj y ε n a - qmlObj y ε n b| : ℝ) : EReal)) Filter.atTop ≤
      ((qmlLipschitzConst q ε (spectralFloor y θ).toReal (spectralCeiling y θ).toReal
        (withinSeparation y θ).toReal * |b - a| : ℝ) : EReal) := fun {a b} ha hab hb ↦ by
    have hMc := (hasBoundedSecondMoment_def y θ).mp hM
    set m := (spectralFloor y θ).toReal; set M := (spectralCeiling y θ).toReal
    set W := (withinSeparation y θ).toReal; set C := qmlLipschitzConst q ε m M W
    have hmε : 0 < m + ε := pos_toReal_floor_add_ridge y hθ hM hε hreg
    have hMW_eq : withinSeparation y θ + spectralCeiling y θ = ((M + W : ℝ) : EReal) := by
      rw [ereal_eq_toReal_of_nonneg_lt_top (withinSeparation_nonneg y hθ) hW,
        ereal_eq_toReal_of_nonneg_lt_top (spectralCeiling_nonneg y hθ) hMc, ← EReal.coe_add,
        add_comm]
    refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hz
    have hdiff_pos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab.ne')
    set t := 4 * ((q : ℝ) / (m + ε)) * |b - a|
    set η := (z - C * |b - a|) / (2 * t + 1)
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hz) (by positivity)
    have hη_bd : 4 * (q : ℝ) / (m + ε) * η * |b - a| < z - C * |b - a| := by
      rw [show 4 * (q : ℝ) / (m + ε) * η * |b - a| = (z - C * |b - a|) * (t / (2 * t + 1)) by
        dsimp [η, t]; ring]
      exact mul_lt_of_lt_one_right (sub_pos.mpr hz) ((div_lt_one (by positivity)).mpr
        (by linarith [show 0 ≤ t by positivity]))
    have hev_of : ∀ {f : ℕ → ℝ} {c : ℝ},
        Filter.limsup (fun n ↦ (f n : EReal)) Filter.atTop ≤
          ((c * |b - a| : ℝ) * (withinSeparation y θ + spectralCeiling y θ)) →
        ∀ᶠ n : ℕ in Filter.atTop, f n ≤ (c * (M + W) + η) * |b - a| := fun {f c} hlim ↦
      (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt (by
        rw [hMW_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
        linarith [mul_pos hη_pos hdiff_pos]))).mono fun _ h ↦ (EReal.coe_lt_coe_iff.mp h).le
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ridge_sandwich_zero_and_one y hθ hM hW hε hreg ⟨ha, hab.trans hb⟩,
      eventually_ridge_sandwich_zero_and_one y hθ hM hW hε hreg ⟨ha.trans hab, hb⟩,
      hev_of (limsup_spectralNorm_empSecondMoment_left_sub_le y hθ ha hab hb),
      hev_of (limsup_spectralNorm_empSecondMoment_right_sub_le y hθ ha hab hb)] with n h1 h2 hL hR
    rw [EReal.coe_le_coe_iff, qmlObj_def, qmlObj_def]
    exact (abs_qmlObj_sub_bound_of_eig_eta hmε hη_pos.le ha hab hb
      (posSemidef_empSecondMoment y n 0 a) (posSemidef_empSecondMoment y n 0 b)
      (posSemidef_empSecondMoment y n a 1) (posSemidef_empSecondMoment y n b 1)
      h1.1.1 h2.1.1 h2.1.2.le h1.2.1 h2.2.1 h2.2.2.le (add_nonneg
        (EReal.toReal_nonneg (spectralCeiling_nonneg y hθ))
        (EReal.toReal_nonneg (withinSeparation_nonneg y hθ))) hL hR).trans (by linarith)
  rcases lt_trichotomy ν₁ ν₂ with h12 | rfl | h21
  · exact hlt hν₁.1 h12 hν₂.2
  · simp [Filter.limsup_const]
  · simpa only [abs_sub_comm] using hlt hν₂.1 h21 hν₁.2

private def popMixWeightL (θ ν : ℝ) : ℝ := if ν ≤ θ then 0 else (ν - θ) / ν

private def popMixWeightR (θ ν : ℝ) : ℝ := if ν < θ then (1 - θ) / (1 - ν) else 1

private lemma popMixWeightL_mem {θ ν : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    popMixWeightL θ ν ∈ Set.Icc 0 1 := by
  dsimp [popMixWeightL]; split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hν0 : 0 < ν := hθ.1.trans (lt_of_not_ge h)
    exact ⟨div_nonneg (sub_nonneg.mpr (lt_of_not_ge h).le) hν0.le,
      (div_le_one hν0).mpr (by linarith [hθ.1])⟩

private lemma popMixWeightR_mem {θ ν : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    popMixWeightR θ ν ∈ Set.Icc 0 1 := by
  dsimp [popMixWeightR]; split_ifs with h
  · have h1ν : 0 < 1 - ν := sub_pos.mpr (h.trans hθ.2)
    exact ⟨div_nonneg (sub_nonneg.mpr hθ.2.le) h1ν.le, (div_le_one h1ν).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma popLeftTarget_eq_mix {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ)
    {θ ν : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    popLeftTarget SigmaLe SigmaGt θ ν =
      (1 - popMixWeightL θ ν) • SigmaLe + popMixWeightL θ ν • SigmaGt := by
  rw [popLeftTarget_def, popMixWeightL]; split_ifs with h
  · simp
  · rw [show 1 - (ν - θ) / ν = θ / ν by field_simp [(hθ.1.trans (lt_of_not_ge h)).ne']; ring]

private lemma popRightTarget_eq_mix {q : ℕ} (SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ)
    {θ ν : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    popRightTarget SigmaLe SigmaGt θ ν =
      (1 - popMixWeightR θ ν) • SigmaLe + popMixWeightR θ ν • SigmaGt := by
  rw [popRightTarget_def, popMixWeightR]; split_ifs with h
  · rw [show 1 - (1 - θ) / (1 - ν) = (θ - ν) / (1 - ν) by
      field_simp [(sub_pos.mpr (h.trans hθ.2)).ne']; ring]
  · simp

private lemma convex_combo_minEigenvalue_ge {q : ℕ} [NeZero q]
    {A B : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    min hA.isHermitian.minEigenvalue hB.isHermitian.minEigenvalue ≤
      ((hA.smul (sub_nonneg.mpr hw.2)).add (hB.smul hw.1)).isHermitian.minEigenvalue := by
  set hC := (hA.smul (sub_nonneg.mpr hw.2)).add (hB.smul hw.1)
  obtain ⟨i₀, hi₀⟩ := hC.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
  set u := (hC.isHermitian.eigenvectorBasis i₀).ofLp
  have hu : u ⬝ᵥ u = 1 := by
    have h := congrArg (· ^ 2) (hC.isHermitian.eigenvectorBasis.orthonormal.1 i₀)
    rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h
    simp_rw [dotProduct, ← sq]; simpa [RCLike.inner_apply, conj_trivial] using h
  have hv : hC.isHermitian.minEigenvalue = (1 - w) * (u ⬝ᵥ A *ᵥ u) + w * (u ⬝ᵥ B *ᵥ u) := by
    rw [← hi₀]; simpa [RCLike.re_to_real, star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul] using hC.isHermitian.eigenvalues_eq i₀
  have h1 := hA.isHermitian.minEigenvalue_mul_dotProduct_le u
  have h2 := hB.isHermitian.minEigenvalue_mul_dotProduct_le u
  rw [hu, mul_one] at h1 h2
  set μ := min hA.isHermitian.minEigenvalue hB.isHermitian.minEigenvalue
  nlinarith [((min_le_left _ _).trans h1 : μ ≤ u ⬝ᵥ A *ᵥ u),
    ((min_le_right _ _).trans h2 : μ ≤ u ⬝ᵥ B *ᵥ u), hw.1, hw.2]

/-- Positive semidefiniteness of the left population target `popLeftTarget` for `θ ∈ (0, 1)`. -/
theorem popLeftTarget_posSemidef {q : ℕ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ}
    (hLe : SigmaLe.PosSemidef) (hGt : SigmaGt.PosSemidef) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) : (popLeftTarget SigmaLe SigmaGt θ ν).PosSemidef :=
  (popLeftTarget_eq_mix SigmaLe SigmaGt hθ).symm ▸
    (hLe.smul (sub_nonneg.mpr (popMixWeightL_mem (ν := ν) hθ).2)).add
      (hGt.smul (popMixWeightL_mem (ν := ν) hθ).1)

/-- Positive semidefiniteness of the right population target `popRightTarget` for `θ ∈ (0, 1)`. -/
theorem popRightTarget_posSemidef {q : ℕ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ}
    (hLe : SigmaLe.PosSemidef) (hGt : SigmaGt.PosSemidef) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) : (popRightTarget SigmaLe SigmaGt θ ν).PosSemidef :=
  (popRightTarget_eq_mix SigmaLe SigmaGt hθ).symm ▸
    (hLe.smul (sub_nonneg.mpr (popMixWeightR_mem (ν := ν) hθ).2)).add
      (hGt.smul (popMixWeightR_mem (ν := ν) hθ).1)

/-- Minimum eigenvalue lower bound for the left population target `popLeftTarget`. -/
theorem popLeftTarget_minEigenvalue_ge {q : ℕ} [NeZero q]
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hLe : SigmaLe.PosSemidef)
    (hGt : SigmaGt.PosSemidef) {θ ν : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    min hLe.isHermitian.minEigenvalue hGt.isHermitian.minEigenvalue ≤
      (popLeftTarget_posSemidef hLe hGt hθ (ν := ν)).isHermitian.minEigenvalue :=
  (convex_combo_minEigenvalue_ge hLe hGt (popMixWeightL_mem hθ)).trans_eq
    (Matrix.IsHermitian.minEigenvalue_congr (popLeftTarget_eq_mix SigmaLe SigmaGt hθ).symm _ _)

/-- Minimum eigenvalue lower bound for the right population target `popRightTarget`. -/
theorem popRightTarget_minEigenvalue_ge {q : ℕ} [NeZero q]
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hLe : SigmaLe.PosSemidef)
    (hGt : SigmaGt.PosSemidef) {θ ν : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    min hLe.isHermitian.minEigenvalue hGt.isHermitian.minEigenvalue ≤
      (popRightTarget_posSemidef hLe hGt hθ (ν := ν)).isHermitian.minEigenvalue :=
  (convex_combo_minEigenvalue_ge hLe hGt (popMixWeightR_mem hθ)).trans_eq
    (Matrix.IsHermitian.minEigenvalue_congr (popRightTarget_eq_mix SigmaLe SigmaGt hθ).symm _ _)

private lemma spectralNorm_mix_le {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ} {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) :
    Matrix.spectralNorm ((1 - w) • A + w • B) ≤
      max (Matrix.spectralNorm A) (Matrix.spectralNorm B) := by
  refine (Matrix.spectralNorm_add_le _ _).trans ?_
  rw [Matrix.spectralNorm_smul, Matrix.spectralNorm_smul,
    abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg hw.1]
  nlinarith [le_max_left A.spectralNorm B.spectralNorm,
    le_max_right A.spectralNorm B.spectralNorm, hw.1, hw.2]

private lemma spectralNorm_mix_sub_le {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℝ}
    {w₁ w₂ r : ℝ} (hr : |w₂ - w₁| ≤ r) :
    Matrix.spectralNorm (((1 - w₂) • A + w₂ • B) - ((1 - w₁) • A + w₁ • B)) ≤
      2 * max (Matrix.spectralNorm A) (Matrix.spectralNorm B) * r := by
  rw [show ((1 - w₂) • A + w₂ • B) - ((1 - w₁) • A + w₁ • B) = (w₂ - w₁) • (B - A) by
    ext i j; simp; ring, Matrix.spectralNorm_smul]
  have hsub : Matrix.spectralNorm (B - A) ≤ 2 * max A.spectralNorm B.spectralNorm :=
    (Matrix.spectralNorm_sub_le B A).trans (by
      linarith [le_max_left A.spectralNorm B.spectralNorm,
        le_max_right A.spectralNorm B.spectralNorm])
  nlinarith [Matrix.spectralNorm_nonneg (B - A), abs_nonneg (w₂ - w₁)]

private lemma popLeftTarget_sub_spectralNorm_le {q : ℕ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} {θ ν₁ ν₂ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (h0 : 0 < ν₁) (h12 : ν₁ < ν₂) :
    Matrix.spectralNorm (popLeftTarget SigmaLe SigmaGt θ ν₂ -
        popLeftTarget SigmaLe SigmaGt θ ν₁) ≤
      2 / ν₂ * max (Matrix.spectralNorm SigmaLe) (Matrix.spectralNorm SigmaGt) * |ν₂ - ν₁| := by
  have hν2 : 0 < ν₂ := h0.trans h12; have hdiff : 0 < ν₂ - ν₁ := sub_pos.mpr h12
  have hw : |popMixWeightL θ ν₂ - popMixWeightL θ ν₁| ≤ (ν₂ - ν₁) / ν₂ := by
    dsimp [popMixWeightL]
    by_cases h2θ : ν₂ ≤ θ <;> by_cases h1θ : ν₁ ≤ θ <;> simp only [h2θ, h1θ, ↓reduceIte]
    · simpa using div_nonneg hdiff.le hν2.le
    · exfalso; linarith
    · rw [sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (lt_of_not_ge h2θ).le) hν2.le)]
      exact div_le_div_of_nonneg_right (by linarith) hν2.le
    · rw [show (ν₂ - θ) / ν₂ - (ν₁ - θ) / ν₁ = (θ / ν₁) * ((ν₂ - ν₁) / ν₂) by
          field_simp [h0.ne', hν2.ne']; ring,
        abs_of_nonneg (mul_nonneg (div_pos hθ.1 h0).le (div_pos hdiff hν2).le)]
      exact mul_le_of_le_one_left (div_nonneg hdiff.le hν2.le)
        ((div_le_one h0).mpr (lt_of_not_ge h1θ).le)
  rw [popLeftTarget_eq_mix SigmaLe SigmaGt hθ, popLeftTarget_eq_mix SigmaLe SigmaGt hθ]
  exact (spectralNorm_mix_sub_le hw).trans_eq (by rw [abs_of_pos hdiff]; ring)

private lemma popRightTarget_sub_spectralNorm_le {q : ℕ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} {θ ν₁ ν₂ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (h12 : ν₁ < ν₂) (h2 : ν₂ < 1) :
    Matrix.spectralNorm (popRightTarget SigmaLe SigmaGt θ ν₂ -
        popRightTarget SigmaLe SigmaGt θ ν₁) ≤
      2 / (1 - ν₁) * max (Matrix.spectralNorm SigmaLe) (Matrix.spectralNorm SigmaGt) *
        |ν₂ - ν₁| := by
  have h1ν1 : 0 < 1 - ν₁ := sub_pos.mpr (h12.trans h2); have h1ν2 : 0 < 1 - ν₂ := sub_pos.mpr h2
  have hdiff : 0 < ν₂ - ν₁ := sub_pos.mpr h12
  have hw : |popMixWeightR θ ν₂ - popMixWeightR θ ν₁| ≤ (ν₂ - ν₁) / (1 - ν₁) := by
    dsimp [popMixWeightR]
    by_cases h2θ : ν₂ < θ <;> by_cases h1θ : ν₁ < θ <;> simp only [h2θ, h1θ, ↓reduceIte]
    · rw [show (1 - θ) / (1 - ν₂) - (1 - θ) / (1 - ν₁) =
          ((1 - θ) / (1 - ν₂)) * ((ν₂ - ν₁) / (1 - ν₁)) by
          field_simp [h1ν1.ne', h1ν2.ne']; ring,
        abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hθ.2.le) h1ν2.le)
          (div_nonneg hdiff.le h1ν1.le))]
      exact mul_le_of_le_one_left (div_nonneg hdiff.le h1ν1.le)
        ((div_le_one h1ν2).mpr (by linarith))
    · exfalso; linarith [le_of_not_gt h1θ]
    · rw [show (1 : ℝ) - (1 - θ) / (1 - ν₁) = (θ - ν₁) / (1 - ν₁) by
          field_simp [h1ν1.ne']; ring,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1θ.le) h1ν1.le)]
      exact div_le_div_of_nonneg_right (by linarith [le_of_not_gt h2θ]) h1ν1.le
    · simpa using div_nonneg hdiff.le h1ν1.le
  rw [popRightTarget_eq_mix SigmaLe SigmaGt hθ, popRightTarget_eq_mix SigmaLe SigmaGt hθ]
  exact (spectralNorm_mix_sub_le hw).trans_eq (by rw [abs_of_pos hdiff]; ring)

/-- Positivity of `(spectralFloor y θ).toReal + ε` and exact regime eigenvalue and spectral-norm
formulas for `spectralFloor` and `spectralCeiling` under `(A2)`. -/
theorem regime_ridge_floor_pos_and_spec {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ}
    {θ ε : ℝ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ) :
    have : NeZero q := neZero_of_hasRegimeSLLN hA2
    let hL := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
    0 < (spectralFloor y θ).toReal + ε ∧
      (spectralFloor y θ).toReal =
        min hL.1.isHermitian.minEigenvalue hL.2.1.isHermitian.minEigenvalue ∧
      (spectralCeiling y θ).toReal =
        max (Matrix.spectralNorm SigmaLe) (Matrix.spectralNorm SigmaGt) :=
  let _ : NeZero q := neZero_of_hasRegimeSLLN hA2
  ⟨pos_toReal_floor_add_ridge y hθ (hasBoundedSecondMoment_of_hasRegimeSLLN y hθ hA2) hε hreg,
    by rw [spectralFloor_eq_of_hasRegimeSLLN y hθ hA2]; rfl,
    by rw [spectralCeiling_eq_of_hasRegimeSLLN y hθ hA2]; rfl⟩

/-- Positive definiteness of the ridge-regularized regime covariance targets `SigmaLe + ε • 1` and
`SigmaGt + ε • 1` under `(A2)`. -/
theorem hasPosDefSecondMoment_regime_posDef {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ}
    {θ ε : ℝ} {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ) :
    (SigmaLe + ε • 1).PosDef ∧ (SigmaGt + ε • 1).PosDef := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨hmε, _, _⟩ := regime_ridge_floor_pos_and_spec hθ hA2 hε hreg
  obtain ⟨hLe, hGt, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  exact ⟨(posDef_and_log_det_abs_le_of_eig_sandwich hLe hmε
      (by linarith [min_le_left hLe.isHermitian.minEigenvalue hGt.isHermitian.minEigenvalue])
      (μMax := Matrix.spectralNorm SigmaLe + ε) le_rfl).1,
    (posDef_and_log_det_abs_le_of_eig_sandwich hGt hmε
      (by linarith [min_le_right hLe.isHermitian.minEigenvalue hGt.isHermitian.minEigenvalue])
      (μMax := Matrix.spectralNorm SigmaGt + ε) le_rfl).1⟩

/-- Nonvanishing determinant of `M₀ + ε • 1` for positive semidefinite `M₀` with `0 < m + ε` and
`m ≤ M₀.isHermitian.minEigenvalue`. -/
theorem det_add_ridge_ne_zero_of_minEigenvalue {q : ℕ} [NeZero q]
    {M₀ : Matrix (Fin q) (Fin q) ℝ} {m ε : ℝ} (hmε : 0 < m + ε) (hM₀ : M₀.PosSemidef)
    (hmin : m ≤ hM₀.isHermitian.minEigenvalue) : (M₀ + ε • 1).det ≠ 0 :=
  (posDef_and_log_det_abs_le_of_eig_sandwich hM₀ hmε (by linarith)
    (μMax := Matrix.spectralNorm M₀ + ε) le_rfl).1.det_pos.ne'

/-- Continuity of `popQmlObj SigmaLe SigmaGt θ ε` on `[0, 1]` under `(A2)` and
`0 < ε ∨ HasPosDefSecondMoment y θ`. -/
theorem continuousOn_popQmlObj {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ) :
    ContinuousOn (popQmlObj SigmaLe SigmaGt θ ε) (Set.Icc 0 1) := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨hmε, hm_eq, _⟩ := regime_ridge_floor_pos_and_spec hθ hA2 hε hreg
  obtain ⟨hLe, hGt, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  have hwL_cont : ContinuousOn (popMixWeightL θ) (Set.Icc 0 1) := by
    simpa [Set.Icc_union_Icc_eq_Icc hθ.1.le hθ.2.le] using
      ((continuousOn_const (c := (0 : ℝ))).congr fun ν (hν : ν ∈ Set.Icc 0 θ) ↦ by
        simp [popMixWeightL, hν.2]).union_of_isClosed
      (((continuousOn_id.sub (continuousOn_const (c := θ))).div continuousOn_id
        fun ν (hν : ν ∈ Set.Icc θ 1) ↦ (hθ.1.trans_le hν.1).ne').congr
        fun ν (hν : ν ∈ Set.Icc θ 1) ↦ by
          rcases eq_or_lt_of_le hν.1 with rfl | hgt <;> simp [popMixWeightL, not_le_of_gt, *])
      isClosed_Icc isClosed_Icc
  have hwR_cont : ContinuousOn (popMixWeightR θ) (Set.Icc 0 1) := by
    simpa [Set.Icc_union_Icc_eq_Icc hθ.1.le hθ.2.le] using
      (((continuousOn_const (c := 1 - θ)).div ((continuousOn_const (c := (1 : ℝ))).sub
        continuousOn_id) fun ν (hν : ν ∈ Set.Icc 0 θ) ↦
          (sub_pos.mpr (hν.2.trans_lt hθ.2)).ne').congr fun ν (hν : ν ∈ Set.Icc 0 θ) ↦ by
        rcases eq_or_lt_of_le hν.2 with rfl | hlt
        · simp [popMixWeightR, div_self (sub_pos.mpr hθ.2).ne']
        · simp [popMixWeightR, hlt]).union_of_isClosed
      ((continuousOn_const (c := (1 : ℝ))).congr fun ν (hν : ν ∈ Set.Icc θ 1) ↦ by
        simp [popMixWeightR, not_lt_of_ge hν.1]) isClosed_Icc isClosed_Icc
  have hmix_cont : ∀ {w : ℝ → ℝ}, ContinuousOn w (Set.Icc 0 1) →
      ContinuousOn (fun ν ↦ ((1 - w ν) • SigmaLe + w ν • SigmaGt) + ε • 1) (Set.Icc 0 1) :=
    fun hw ↦ ((((continuousOn_const (c := (1 : ℝ))).sub hw).smul
      (continuousOn_const (c := SigmaLe))).add (hw.smul
        (continuousOn_const (c := SigmaGt)))).add (continuousOn_const (c := ε • 1))
  refine ((continuousOn_id.mul (ContinuousOn.log (Continuous.comp_continuousOn
    continuous_id.matrix_det ((hmix_cont hwL_cont).congr fun ν _ ↦ by
      rw [popLeftTarget_eq_mix SigmaLe SigmaGt hθ]))
    fun ν _ ↦ det_add_ridge_ne_zero_of_minEigenvalue hmε (popLeftTarget_posSemidef hLe hGt hθ)
      (hm_eq.symm ▸ popLeftTarget_minEigenvalue_ge hLe hGt hθ))).add
    (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).mul (ContinuousOn.log
      (Continuous.comp_continuousOn continuous_id.matrix_det ((hmix_cont hwR_cont).congr
        fun ν _ ↦ by rw [popRightTarget_eq_mix SigmaLe SigmaGt hθ]))
      fun ν _ ↦ det_add_ridge_ne_zero_of_minEigenvalue hmε (popRightTarget_posSemidef hLe hGt hθ)
        (hm_eq.symm ▸ popRightTarget_minEigenvalue_ge hLe hGt hθ)))).congr
    fun ν (hν : ν ∈ Set.Icc 0 1) ↦ ?_
  rcases eq_or_lt_of_le hν.1 with rfl | h0
  · simp [popQmlObj_zero, popRightTarget_def, hθ.1]
  · rcases eq_or_lt_of_le hν.2 with rfl | h1
    · simp [popQmlObj_one, popLeftTarget_def, hθ.2.not_ge]
    · have hnot : ¬ (ν ≤ 0 ∨ 1 ≤ ν) := by push Not; exact ⟨h0, h1⟩
      simp [popQmlObj_def, hnot]

/-- Uniform Lipschitz bound `equ:J_infty_Lipschitz` for `popQmlObj` on `[0, 1]`. -/
theorem abs_popQmlObj_sub_le {q : ℕ} {y : ∀ n : ℕ, Fin n → Fin q → ℝ} {θ ε : ℝ}
    {SigmaLe SigmaGt : Matrix (Fin q) (Fin q) ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hA2 : HasRegimeSLLN y θ SigmaLe SigmaGt) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ have : NeZero q := neZero_of_hasRegimeSLLN hA2; HasPosDefSecondMoment y θ)
    {ν₁ ν₂ : ℝ} (hν₁ : ν₁ ∈ Set.Icc 0 1) (hν₂ : ν₂ ∈ Set.Icc 0 1) :
    |popQmlObj SigmaLe SigmaGt θ ε ν₁ - popQmlObj SigmaLe SigmaGt θ ε ν₂| ≤
      qmlLipschitzConst q ε (have : NeZero q := neZero_of_hasRegimeSLLN hA2;
        (spectralFloor y θ).toReal) (spectralCeiling y θ).toReal
        (withinSeparation y θ).toReal * |ν₂ - ν₁| := by
  have hne : NeZero q := neZero_of_hasRegimeSLLN hA2
  obtain ⟨hmε, _, hM_real⟩ := regime_ridge_floor_pos_and_spec hθ hA2 hε hreg
  obtain ⟨hLe, hGt, _⟩ := (hasRegimeSLLN_def y θ SigmaLe SigmaGt).mp hA2
  have hW_real : (withinSeparation y θ).toReal = 0 := by
    rw [withinSeparation_eq_zero_of_hasRegimeSLLN y hθ hA2]; rfl
  set m := (spectralFloor y θ).toReal; set M := (spectralCeiling y θ).toReal
  set W := (withinSeparation y θ).toReal
  have hMW : (spectralCeiling y θ).toReal + (withinSeparation y θ).toReal =
      max (Matrix.spectralNorm SigmaLe) (Matrix.spectralNorm SigmaGt) := by
    rw [show (spectralCeiling y θ).toReal = M from rfl,
      show (withinSeparation y θ).toReal = W from rfl, hM_real, hW_real, add_zero]
  have hIoo : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      |popQmlObj SigmaLe SigmaGt θ ε a - popQmlObj SigmaLe SigmaGt θ ε b| ≤
        qmlLipschitzConst q ε m M W * |b - a| := fun {a b} ha hab hb ↦ by
    have hna : ¬ (a ≤ 0 ∨ 1 ≤ a) := by push Not; exact ⟨ha, hab.trans hb⟩
    have hnb : ¬ (b ≤ 0 ∨ 1 ≤ b) := by push Not; exact ⟨ha.trans hab, hb⟩
    rw [popQmlObj_def, popQmlObj_def]; simp only [hna, hnb, ite_false]
    have hL_sn := (popLeftTarget_eq_mix SigmaLe SigmaGt hθ).symm ▸
      spectralNorm_mix_le (popMixWeightL_mem (ν := b) hθ)
    have hR_sn := (popRightTarget_eq_mix SigmaLe SigmaGt hθ).symm ▸
      spectralNorm_mix_le (popMixWeightR_mem (ν := b) hθ)
    simpa using abs_qmlObj_sub_bound_of_eig_eta hmε le_rfl ha hab hb
      (popLeftTarget_posSemidef hLe hGt hθ) (popLeftTarget_posSemidef hLe hGt hθ)
      (popRightTarget_posSemidef hLe hGt hθ) (popRightTarget_posSemidef hLe hGt hθ)
      (by linarith [popLeftTarget_minEigenvalue_ge hLe hGt hθ (ν := a)])
      (by linarith [popLeftTarget_minEigenvalue_ge hLe hGt hθ (ν := b)])
      (by linarith [hL_sn, hMW, hε, Matrix.spectralNorm_nonneg SigmaLe,
        le_max_left SigmaLe.spectralNorm SigmaGt.spectralNorm])
      (by linarith [popRightTarget_minEigenvalue_ge hLe hGt hθ (ν := a)])
      (by linarith [popRightTarget_minEigenvalue_ge hLe hGt hθ (ν := b)])
      (by linarith [hR_sn, hMW, hε, Matrix.spectralNorm_nonneg SigmaLe,
        le_max_left SigmaLe.spectralNorm SigmaGt.spectralNorm])
      (add_nonneg (EReal.toReal_nonneg (spectralCeiling_nonneg y hθ))
        (EReal.toReal_nonneg (withinSeparation_nonneg y hθ)))
      (by simpa [hMW] using popLeftTarget_sub_spectralNorm_le hθ ha hab)
      (by simpa [hMW] using popRightTarget_sub_spectralNorm_le hθ hab hb)
  have hIcc_lt : ∀ {a b : ℝ}, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → a < b →
      |popQmlObj SigmaLe SigmaGt θ ε a - popQmlObj SigmaLe SigmaGt θ ε b| ≤
        qmlLipschitzConst q ε m M W * |b - a| := fun {a b} ha hb hab ↦ by
    have hcont := continuousOn_popQmlObj hθ hA2 hε hreg
    have hden : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun _ ↦ by linarith) tendsto_natCast_atTop_atTop
    have hseqL : Filter.Tendsto (fun k : ℕ ↦ a + (b - a) / ((k : ℝ) + 3)) Filter.atTop (nhds a) :=
      by simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := b - a)).div_atTop hden)
    have hseqR : Filter.Tendsto (fun k : ℕ ↦ b - (b - a) / ((k : ℝ) + 3)) Filter.atTop (nhds b) :=
      by simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := b - a)).div_atTop hden)
    have hmem : ∀ k : ℕ, 0 < a + (b - a) / ((k : ℝ) + 3) ∧
        a + (b - a) / ((k : ℝ) + 3) < b - (b - a) / ((k : ℝ) + 3) ∧
        b - (b - a) / ((k : ℝ) + 3) < 1 := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hstep : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) hk
      have hstep3 : 3 * ((b - a) / ((k : ℝ) + 3)) ≤ b - a := by
        rw [div_eq_mul_inv, mul_comm (b - a), ← mul_assoc]
        exact mul_le_of_le_one_left (sub_nonneg.mpr hab.le)
          ((div_le_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      exact ⟨by linarith [ha.1], by linarith, by linarith [hb.2]⟩
    exact le_of_tendsto_of_tendsto
      (((hcont a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseqL
        (Filter.Eventually.of_forall fun k ↦
          ⟨(hmem k).1.le, ((hmem k).2.1.trans (hmem k).2.2).le⟩))).sub
        ((hcont b hb).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseqR
          (Filter.Eventually.of_forall fun k ↦
            ⟨((hmem k).1.trans (hmem k).2.1).le, (hmem k).2.2.le⟩)))).abs
      (tendsto_const_nhds.mul (hseqR.sub hseqL).abs)
      (Filter.Eventually.of_forall fun k ↦ hIoo (hmem k).1 (hmem k).2.1 (hmem k).2.2)
  rcases lt_trichotomy ν₁ ν₂ with h12 | rfl | h21
  · exact hIcc_lt hν₁ hν₂ h12
  · simp
  · simpa only [abs_sub_comm] using hIcc_lt hν₂ hν₁ h21

private def cutLeftLogDet {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ) (ε : ℝ) (n k : ℕ) : ℝ :=
  Real.log (TauCeti.sampleSecondMoment
    (fun t : ↥(Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < k) ↦ y n t.1) + ε • 1).det

private def cutRightLogDet {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ) (ε : ℝ) (n k : ℕ) : ℝ :=
  Real.log (TauCeti.sampleSecondMoment
    (fun t : ↥(Finset.univ.filter fun t : Fin n ↦ k ≤ (t : ℕ)) ↦ y n t.1) + ε • 1).det

/-- For `η ≤ 1 / 2`, the uniform Lipschitz defect set on `[η, 1 - η]` is nonempty
(containing `0` via `ν₁ = ν₂ = η`). -/
theorem nonempty_lipschitzDefectSet {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)
    {ε C η : ℝ} (hη : η ≤ 1 / 2) (n : ℕ) :
    {r : ℝ | ∃ ν₁ ∈ Set.Icc η (1 - η), ∃ ν₂ ∈ Set.Icc η (1 - η),
      r = |qmlObj y ε n ν₁ - qmlObj y ε n ν₂| - C * |ν₂ - ν₁|}.Nonempty :=
  ⟨0, η, ⟨le_rfl, by linarith⟩, η, ⟨le_rfl, by linarith⟩, by simp⟩

/-- For every `n : ℕ` and `η ∈ [0, 1 / 2]`, the uniform Lipschitz defect set on `[η, 1 - η]`
is bounded above because `empSecondMoment` takes only finitely many values on `[0, 1]`. -/
theorem bddAbove_lipschitzDefectSet {q : ℕ} (y : ∀ n : ℕ, Fin n → Fin q → ℝ)
    {ε C η : ℝ} (hη0 : 0 ≤ η) (_hη1 : η ≤ 1 / 2) (n : ℕ) :
    BddAbove {r : ℝ | ∃ ν₁ ∈ Set.Icc η (1 - η), ∃ ν₂ ∈ Set.Icc η (1 - η),
      r = |qmlObj y ε n ν₁ - qmlObj y ε n ν₂| - C * |ν₂ - ν₁|} := by
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun k : Fin (n + 1) ↦ |cutLeftLogDet y ε n k| + |cutRightLogDet y ε n k|)
  have hB_bound : ∀ ν ∈ Set.Icc η (1 - η), |qmlObj y ε n ν| ≤ B := fun ν hν ↦ by
    have hν0 : 0 ≤ ν := hη0.trans hν.1; have hν1 : ν ≤ 1 := hν.2.trans (by linarith)
    set k := Nat.floor (ν * (n : ℝ))
    have hL_eq : Real.log (empSecondMoment y n 0 ν + ε • 1).det = cutLeftLogDet y ε n k := by
      rw [empSecondMoment_def, sampleSecondMoment_finset_congr (y n)
        (T := Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < k)
        (by ext t; simp [mem_macroBlock_iff, k])]; rfl
    have hR_eq : Real.log (empSecondMoment y n ν 1 + ε • 1).det = cutRightLogDet y ε n k := by
      rw [empSecondMoment_def, sampleSecondMoment_finset_congr (y n)
        (T := Finset.univ.filter fun t : Fin n ↦ k ≤ (t : ℕ))
        (by ext t; simp [mem_macroBlock_iff, t.2, k])]; rfl
    have hk_le : k ≤ n := (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg n)
      hν1)).trans_eq (Nat.floor_natCast n)
    have hB_ge : |cutLeftLogDet y ε n k| + |cutRightLogDet y ε n k| ≤ B := Finset.le_sup'
      (f := fun j : Fin (n + 1) ↦ |cutLeftLogDet y ε n j| + |cutRightLogDet y ε n j|)
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk_le⟩ : Fin (n + 1)))
    rw [qmlObj_def, hL_eq, hR_eq]
    have htri := (abs_add_le (ν * cutLeftLogDet y ε n k)
      ((1 - ν) * cutRightLogDet y ε n k)).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hν0, abs_of_nonneg (sub_nonneg.mpr hν1)])
    nlinarith [abs_nonneg (cutLeftLogDet y ε n k), abs_nonneg (cutRightLogDet y ε n k)]
  refine ⟨2 * B + max 0 (-C), ?_⟩
  rintro _ ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩
  have h1 : |qmlObj y ε n ν₁ - qmlObj y ε n ν₂| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hB_bound ν₁ hν₁, hB_bound ν₂ hν₂])
  have h2 : |ν₂ - ν₁| ≤ 1 := abs_le.mpr ⟨by linarith [hη0, hν₁.1, hν₁.2, hν₂.1, hν₂.2],
    by linarith [hη0, hν₁.1, hν₁.2, hν₂.1, hν₂.2]⟩
  nlinarith [le_max_left (0 : ℝ) (-C), le_max_right (0 : ℝ) (-C), abs_nonneg (ν₂ - ν₁)]

/-- Uniform asymptotic Lipschitz defect bound `equ:J_n_Lipschitz_uniform` on `[η, 1 - η]`. -/
theorem limsup_sSup_lipschitzDefect_le {q : ℕ} [NeZero q]
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε η : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hη : η ∈ Set.Ioo 0 (1 / 2)) :
    let C := qmlLipschitzConst q ε (spectralFloor y θ).toReal (spectralCeiling y θ).toReal
      (withinSeparation y θ).toReal
    Filter.limsup (fun n ↦ ((sSup {r : ℝ | ∃ ν₁ ∈ Set.Icc η (1 - η),
      ∃ ν₂ ∈ Set.Icc η (1 - η),
      r = |qmlObj y ε n ν₁ - qmlObj y ε n ν₂| - C * |ν₂ - ν₁|} : ℝ) : EReal))
      Filter.atTop ≤ 0 := by
  classical
  intro C
  set R : ℕ → ℝ := fun n ↦ sSup {r : ℝ | ∃ ν₁ ∈ Set.Icc η (1 - η), ∃ ν₂ ∈ Set.Icc η (1 - η),
    r = |qmlObj y ε n ν₁ - qmlObj y ε n ν₂| - C * |ν₂ - ν₁|}
  change Filter.limsup (fun n ↦ (R n : EReal)) Filter.atTop ≤ 0
  by_contra! hgt
  obtain ⟨α, hα0, hαR⟩ := EReal.exists_between_coe_real hgt
  rw [EReal.coe_pos] at hα0
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := extraction_of_frequently_atTop
    (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hαR)
  have hpair : ∀ k, ∃ p : ℝ × ℝ, p.1 ∈ Set.Icc η (1 - η) ∧ p.2 ∈ Set.Icc η (1 - η) ∧
      α < |qmlObj y ε (φ k) p.1 - qmlObj y ε (φ k) p.2| - C * |p.2 - p.1| := fun k ↦ by
    obtain ⟨_, ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩, hr⟩ := exists_lt_of_lt_csSup
      (nonempty_lipschitzDefectSet y hη.2.le (φ k)) (EReal.coe_lt_coe_iff.mp (hφ_lt k))
    exact ⟨(ν₁, ν₂), hν₁, hν₂, hr⟩
  choose u hu₁ hu₂ hu_gt using hpair
  obtain ⟨⟨ν₁_bar, ν₂_bar⟩, ⟨hν₁_bar, hν₂_bar⟩, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (fun k ↦ ⟨hu₁ k, hu₂ k⟩)
  set τ : ℕ → ℕ := φ ∘ ψ
  have hτ_mono : StrictMono τ := hφ_mono.comp hψ_mono
  have hν₁_Ioo : ν₁_bar ∈ Set.Ioo 0 1 := ⟨hη.1.trans_le hν₁_bar.1, hν₁_bar.2.trans_lt
    (by linarith [hη.1])⟩
  have hν₂_Ioo : ν₂_bar ∈ Set.Ioo 0 1 := ⟨hη.1.trans_le hν₂_bar.1, hν₂_bar.2.trans_lt
    (by linarith [hη.1])⟩
  have hseq_ex : ∀ {v : ℕ → ℝ} {v_bar : ℝ}, v_bar ∈ Set.Ioo 0 1 →
      Filter.Tendsto v Filter.atTop (nhds v_bar) →
      ∃ e : ℕ → ℝ, (∀ k, e (τ k) = v k) ∧
        Filter.Tendsto (fun n ↦ qmlObj y ε n (e n) - qmlObj y ε n v_bar)
          Filter.atTop (nhds 0) := fun {v v_bar} hv_Ioo ht ↦ by
    let e : ℕ → ℝ := fun n ↦ if h : ∃ k, τ k = n then v (Classical.choose h) else v_bar
    have heq : ∀ k, e (τ k) = v k := fun k ↦ by
      dsimp [e]; rw [dite_eq_left ⟨k, rfl⟩]
      exact congrArg v (hτ_mono.injective (Classical.choose_spec (⟨k, rfl⟩ : ∃ j, τ j = τ k)))
    refine ⟨e, heq, tendsto_qmlObj_sub_of_tendsto y hθ hM hW hε hreg hv_Ioo
      (Metric.tendsto_atTop.mpr fun ε' hε' ↦ ?_)⟩
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht ε' hε'
    refine ⟨τ K, fun n hn ↦ ?_⟩
    rcases Classical.em (∃ k, τ k = n) with ⟨k, rfl⟩ | hex
    · rw [heq k]; exact hK k (hτ_mono.le_iff_le.mp hn)
    · dsimp [e]; simp [hex, hε']
  obtain ⟨e₁, he₁_eq, hseq1⟩ := hseq_ex hν₁_Ioo (continuous_fst.continuousAt.tendsto.comp hψ_tend)
  obtain ⟨e₂, he₂_eq, hseq2⟩ := hseq_ex hν₂_Ioo (continuous_snd.continuousAt.tendsto.comp hψ_tend)
  have h_tri : ∀ n, ((|qmlObj y ε n (e₁ n) - qmlObj y ε n (e₂ n)| : ℝ) : EReal) ≤
      ((|qmlObj y ε n (e₁ n) - qmlObj y ε n ν₁_bar| +
        |qmlObj y ε n (e₂ n) - qmlObj y ε n ν₂_bar| : ℝ) : EReal) +
      ((|qmlObj y ε n ν₁_bar - qmlObj y ε n ν₂_bar| : ℝ) : EReal) := fun n ↦ by
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := abs_sub_le (qmlObj y ε n (e₁ n)) (qmlObj y ε n ν₁_bar) (qmlObj y ε n (e₂ n))
    have h2 := abs_sub_le (qmlObj y ε n ν₁_bar) (qmlObj y ε n ν₂_bar) (qmlObj y ε n (e₂ n))
    rw [abs_sub_comm (qmlObj y ε n ν₂_bar) (qmlObj y ε n (e₂ n))] at h2; linarith
  have hlim_e : Filter.limsup (fun n ↦
      ((|qmlObj y ε n (e₁ n) - qmlObj y ε n (e₂ n)| : ℝ) : EReal)) Filter.atTop ≤
      ((C * |ν₂_bar - ν₁_bar| : ℝ) : EReal) := by
    refine (Filter.limsup_le_limsup (Filter.Eventually.of_forall h_tri)).trans
      ((limsup_ereal_add_le_of_nonneg
        (fun _ ↦ EReal.coe_nonneg.mpr (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        (fun _ ↦ EReal.coe_nonneg.mpr (abs_nonneg _))).trans ?_)
    rw [(EReal.tendsto_coe.mpr (by simpa using hseq1.abs.add hseq2.abs)).limsup_eq,
      EReal.coe_zero, zero_add]
    exact limsup_abs_qmlObj_sub_le y hθ hM hW hε hreg hν₁_Ioo hν₂_Ioo
  have hev_lt := (Filter.eventually_lt_of_limsup_lt (hlim_e.trans_lt (EReal.coe_lt_coe_iff.mpr
    (by linarith : C * |ν₂_bar - ν₁_bar| < C * |ν₂_bar - ν₁_bar| + α / 2)))).mono
    fun _ h ↦ EReal.coe_lt_coe_iff.mp h
  have hev_dist := (tendsto_const_nhds.mul
    ((continuous_snd.continuousAt.tendsto.comp hψ_tend).sub
      (continuous_fst.continuousAt.tendsto.comp hψ_tend)).abs).eventually
    (lt_mem_nhds (by linarith : C * |ν₂_bar - ν₁_bar| - α / 2 < C * |ν₂_bar - ν₁_bar|))
  obtain ⟨k, hk1, hk2⟩ := ((hτ_mono.tendsto_atTop.eventually hev_lt).and hev_dist).exists
  have hk3 := hu_gt (ψ k); rw [he₁_eq k, he₂_eq k] at hk1
  dsimp only [Function.comp_apply] at hk1 hk2
  change α < |qmlObj y ε (τ k) (u (ψ k)).1 - qmlObj y ε (τ k) (u (ψ k)).2| -
      C * |(u (ψ k)).2 - (u (ψ k)).1| at hk3; linarith

/-- Convergence to zero of the uniform Lipschitz defect `sSup` on `[η, 1 - η]`. -/
theorem tendsto_sSup_lipschitzDefect_zero {q : ℕ} [NeZero q]
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε η : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hη : η ∈ Set.Ioo 0 (1 / 2)) :
    let C := qmlLipschitzConst q ε (spectralFloor y θ).toReal (spectralCeiling y θ).toReal
      (withinSeparation y θ).toReal
    Filter.Tendsto (fun n ↦ sSup {r : ℝ | ∃ ν₁ ∈ Set.Icc η (1 - η), ∃ ν₂ ∈ Set.Icc η (1 - η),
      r = |qmlObj y ε n ν₁ - qmlObj y ε n ν₂| - C * |ν₂ - ν₁|}) Filter.atTop (nhds 0) := by
  intro C; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
    ((limsup_sSup_lipschitzDefect_le y hθ hM hW hε hreg hη).trans_lt (EReal.coe_pos.mpr hδ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup (bddAbove_lipschitzDefectSet y hη.1.le
    hη.2.le n) ⟨η, ⟨le_rfl, by linarith [hη.2]⟩, η, ⟨le_rfl, by linarith [hη.2]⟩, by simp⟩)]
  exact EReal.coe_lt_coe_iff.mp (hN n hn)

/-- Sequential uniform Lipschitz bound for sequences `ν₁, ν₂ : ℕ → ℝ` eventually in `[η, 1 - η]`.
-/
theorem limsup_abs_qmlObj_seq_sub_le {q : ℕ} [NeZero q]
    (y : ∀ n : ℕ, Fin n → Fin q → ℝ) {θ ε η : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    (hM : HasBoundedSecondMoment y θ) (hW : withinSeparation y θ < ⊤) (hε : 0 ≤ ε)
    (hreg : 0 < ε ∨ HasPosDefSecondMoment y θ) (hη : η ∈ Set.Ioo 0 (1 / 2))
    {ν₁ ν₂ : ℕ → ℝ} (hν₁ : ∀ᶠ n in Filter.atTop, ν₁ n ∈ Set.Icc η (1 - η))
    (hν₂ : ∀ᶠ n in Filter.atTop, ν₂ n ∈ Set.Icc η (1 - η)) :
    let C := qmlLipschitzConst q ε (spectralFloor y θ).toReal (spectralCeiling y θ).toReal
      (withinSeparation y θ).toReal
    Filter.limsup (fun n ↦
        (((|qmlObj y ε n (ν₁ n) - qmlObj y ε n (ν₂ n)| - C * |ν₂ n - ν₁ n|) : ℝ) : EReal))
      Filter.atTop ≤ 0 := by
  intro C
  refine (Filter.limsup_le_limsup ?_).trans (limsup_sSup_lipschitzDefect_le y hθ hM hW hε hreg hη)
  filter_upwards [hν₁, hν₂] with n h1 h2
  rw [EReal.coe_le_coe_iff]
  exact le_csSup (bddAbove_lipschitzDefectSet y hη.1.le hη.2.le n) ⟨ν₁ n, h1, ν₂ n, h2, rfl⟩

end LipschitzSection

end Papers.arxiv_2609_12271
