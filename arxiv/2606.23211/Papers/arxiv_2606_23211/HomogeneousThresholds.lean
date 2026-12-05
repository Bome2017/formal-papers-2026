module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SplittingSchemes

/-!
# Homogeneous-Mode Stability Thresholds and `EV` Sign Classification

Exact homogeneous-mode stability thresholds `\bar h_{hom}^S` (`prop:homogeneous_thresholds`,
Table `\ref{tab:hom_thresholds}`) for all nine reaction integrators (`EE`, `ASE/APE`, `SE/PE`,
and `EVSE/EVPE/EVASE/EVAPE`), together with `sSup` characterizations, the complete `β ∈ ℝ`
characterization for the `EV` families, and compiling counterexamples for the omitted `β > 0`
regime (`arXiv:2606.23211`, Sections `\ref{sec:discrete_turing}` and
`\ref{subsec:benchmarks_homogeneous}`).

## Main declarations

* `gammaG`, `gammaG_def`, `lt_gammaG_iff`, `gammaF`, `gammaF_def`, `lt_gammaF_iff`.
* `homThresholdEE`, `homThresholdEE_def`, `homThresholdASE`, `homThresholdASE_def`,
  `homThresholdSE`, `homThresholdSE_def`, `homThresholdEVPaper`, `homThresholdEVPaper_def`.
* `homThresholdEE_pos`, `homThresholdASE_pos`, `homThresholdSE_pos`, `homThresholdEVPaper_pos`.
* `homThresholdEE_iff`, `homThresholdASE_iff`, `homThresholdSE_iff`,
  `ev_homogeneous_jury_iff_general`, `homThresholdEVPaper_iff`,
  `beta_neg_of_kinetic_of_diag_mul_neg`.
* `prop_homogeneous_thresholds_EE_sSup`, `prop_homogeneous_thresholds_ASE_sSup`,
  `prop_homogeneous_thresholds_SE_sSup`, `prop_homogeneous_thresholds_EV_sSup`.
* `errata_ev_beta_pos_disjoint_witness`, `errata_ev_beta_pos_complex_roots_witness`,
  `errata_exampleOne_ev_threshold_witness`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{prop:homogeneous_thresholds}`, Table `\ref{tab:hom_thresholds}`, and Table
  `\ref{tab:hom_thresholds_section7}`.

## Formalization Notes

- `prop:homogeneous_thresholds` (`tab:hom_thresholds`, `EVSE/EVPE/EVASE/EVAPE` row) assumes only
  `\eqref{eq:conditions_lin}` (`IsKineticStable`), yet omits `β = fᵤ gᵥ + fᵥ gᵤ > 0` (which
  is excluded only under `fᵤ gᵥ < 0`, a continuous-Turing consequence not implied by kinetic
  stability). See `README.md#formalization-notes` and `errata_ev_beta_pos_disjoint_witness` /
  `errata_ev_beta_pos_complex_roots_witness` / `errata_exampleOne_ev_threshold_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

/-! ### 1. Extended Cutoffs and Homogeneous Threshold Definitions (`tab:hom_thresholds`) -/

/-- Extended-real cutoff `γ_g` (`1/gᵥ` if `gᵥ > 0`, `∞` otherwise). -/
def gammaG (gᵥ : ℝ) : WithTop ℝ :=
  if 0 < gᵥ then ((1 / gᵥ : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ)

/-- Definitional unfolding of `gammaG`. -/
theorem gammaG_def (gᵥ : ℝ) :
    gammaG gᵥ = if 0 < gᵥ then ((1 / gᵥ : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ) := rfl

/-- Characterization of `(h_t : WithTop ℝ) < gammaG gᵥ` for real `h_t`. -/
theorem lt_gammaG_iff (h_t gᵥ : ℝ) : (h_t : WithTop ℝ) < gammaG gᵥ ↔ (0 < gᵥ → h_t < 1 / gᵥ) := by
  rw [gammaG_def]
  split_ifs with hg
  · rw [WithTop.coe_lt_coe]
    exact ⟨fun h _ ↦ h, fun h ↦ h hg⟩
  · simp [hg]

/-- Extended-real cutoff `γ_f` (`1/fᵤ` if `fᵤ > 0`, `∞` otherwise). -/
def gammaF (fᵤ : ℝ) : WithTop ℝ :=
  if 0 < fᵤ then ((1 / fᵤ : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ)

/-- Definitional unfolding of `gammaF`. -/
theorem gammaF_def (fᵤ : ℝ) :
    gammaF fᵤ = if 0 < fᵤ then ((1 / fᵤ : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ) := rfl

/-- Characterization of `(h_t : WithTop ℝ) < gammaF fᵤ` for real `h_t`. -/
theorem lt_gammaF_iff (h_t fᵤ : ℝ) : (h_t : WithTop ℝ) < gammaF fᵤ ↔ (0 < fᵤ → h_t < 1 / fᵤ) := by
  rw [gammaF_def]
  split_ifs with hf
  · rw [WithTop.coe_lt_coe]
    exact ⟨fun h _ ↦ h, fun h ↦ h hf⟩
  · simp [hf]

/-- Homogeneous stability threshold `\bar h_{hom}^{EE}` for Explicit Euler reaction. -/
def homThresholdEE (τ δ : ℝ) : ℝ :=
  if 4 * δ ≤ τ ^ 2 then (-τ - Real.sqrt (τ ^ 2 - 4 * δ)) / δ else -τ / δ

/-- Definitional unfolding of `homThresholdEE`. -/
theorem homThresholdEE_def (τ δ : ℝ) :
    homThresholdEE τ δ =
      if 4 * δ ≤ τ ^ 2 then (-τ - Real.sqrt (τ ^ 2 - 4 * δ)) / δ else -τ / δ := rfl

/-- Homogeneous stability threshold `\bar h_{hom}^{ASE}` for `ASE/APE` reaction. -/
def homThresholdASE (fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  let δ := fᵤ * gᵥ - fᵥ * gᵤ
  let r := (fᵤ - gᵥ + Real.sqrt ((fᵤ - gᵥ) ^ 2 + 4 * δ)) / δ
  if 0 < gᵥ then min (1 / gᵥ) r else r

/-- Definitional unfolding of `homThresholdASE`. -/
theorem homThresholdASE_def (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    homThresholdASE fᵤ fᵥ gᵤ gᵥ =
      let δ := fᵤ * gᵥ - fᵥ * gᵤ
      let r := (fᵤ - gᵥ + Real.sqrt ((fᵤ - gᵥ) ^ 2 + 4 * δ)) / δ
      if 0 < gᵥ then min (1 / gᵥ) r else r := rfl

/-- Homogeneous stability threshold `\bar h_{hom}^{SE}` for `SE/PE` reaction. -/
def homThresholdSE (fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  let δ := fᵤ * gᵥ - fᵥ * gᵤ
  let r := (gᵥ - fᵤ + Real.sqrt ((gᵥ - fᵤ) ^ 2 + 4 * δ)) / δ
  if 0 < fᵤ then min (1 / fᵤ) r else r

/-- Definitional unfolding of `homThresholdSE`. -/
theorem homThresholdSE_def (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    homThresholdSE fᵤ fᵥ gᵤ gᵥ =
      let δ := fᵤ * gᵥ - fᵥ * gᵤ
      let r := (gᵥ - fᵤ + Real.sqrt ((gᵥ - fᵤ) ^ 2 + 4 * δ)) / δ
      if 0 < fᵤ then min (1 / fᵤ) r else r := rfl

/-- Homogeneous stability threshold `\bar h_{hom}^{EV}` for `EV` schemes when `β ≤ 0`. -/
def homThresholdEVPaper (fᵤ fᵥ gᵤ gᵥ : ℝ) : ℝ :=
  let τ := fᵤ + gᵥ
  let β := fᵤ * gᵥ + fᵥ * gᵤ
  if β < 0 then (-τ - Real.sqrt (τ ^ 2 - 4 * β)) / β else -2 / τ

/-- Definitional unfolding of `homThresholdEVPaper`. -/
theorem homThresholdEVPaper_def (fᵤ fᵥ gᵤ gᵥ : ℝ) :
    homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ =
      let τ := fᵤ + gᵥ
      let β := fᵤ * gᵥ + fᵥ * gᵤ
      if β < 0 then (-τ - Real.sqrt (τ ^ 2 - 4 * β)) / β else -2 / τ := rfl

/-- Order characterization `h_t < homThresholdASE fᵤ fᵥ gᵤ gᵥ` via `gammaG`. -/
theorem lt_homThresholdASE_iff (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    h_t < homThresholdASE fᵤ fᵥ gᵤ gᵥ ↔
      (h_t : WithTop ℝ) < gammaG gᵥ ∧
        h_t < (fᵤ - gᵥ + Real.sqrt ((fᵤ - gᵥ) ^ 2 + 4 * (fᵤ * gᵥ - fᵥ * gᵤ))) /
          (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rw [homThresholdASE_def, lt_gammaG_iff]
  dsimp only
  split_ifs with hg
  · rw [lt_min_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1 hg, h2⟩⟩
  · exact ⟨fun h2 ↦ ⟨fun hg' ↦ False.elim (hg hg'), h2⟩, fun ⟨_, h2⟩ ↦ h2⟩

/-- Order characterization `h_t < homThresholdSE fᵤ fᵥ gᵤ gᵥ` via `gammaF`. -/
theorem lt_homThresholdSE_iff (h_t fᵤ fᵥ gᵤ gᵥ : ℝ) :
    h_t < homThresholdSE fᵤ fᵥ gᵤ gᵥ ↔
      (h_t : WithTop ℝ) < gammaF fᵤ ∧
        h_t < (gᵥ - fᵤ + Real.sqrt ((gᵥ - fᵤ) ^ 2 + 4 * (fᵤ * gᵥ - fᵥ * gᵤ))) /
          (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rw [homThresholdSE_def, lt_gammaF_iff]
  dsimp only
  split_ifs with hf
  · rw [lt_min_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1 hf, h2⟩⟩
  · exact ⟨fun h2 ↦ ⟨fun hf' ↦ False.elim (hf hf'), h2⟩, fun ⟨_, h2⟩ ↦ h2⟩

/-! ### 2. Positivity and Exact Homogeneous Jury Characterizations -/

/-- Strictly positive homogeneous threshold for `EE` under `τ < 0` and `δ > 0`. -/
theorem homThresholdEE_pos {τ δ : ℝ} (hτ : τ < 0) (hδ : 0 < δ) : 0 < homThresholdEE τ δ := by
  rw [homThresholdEE_def]
  split_ifs with h
  · have hlt : Real.sqrt (τ ^ 2 - 4 * δ) < -τ := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    exact div_pos (by linarith) hδ
  · exact div_pos (by linarith) hδ

/-- Strictly positive homogeneous threshold for `ASE/APE` under `δ* > 0`. -/
theorem homThresholdASE_pos {fᵤ fᵥ gᵤ gᵥ : ℝ} (hδ : 0 < fᵤ * gᵥ - fᵥ * gᵤ) :
    0 < homThresholdASE fᵤ fᵥ gᵤ gᵥ := by
  rw [homThresholdASE_def]; dsimp only
  set δ := fᵤ * gᵥ - fᵥ * gᵤ
  have hlt : -(fᵤ - gᵥ) < Real.sqrt ((fᵤ - gᵥ) ^ 2 + 4 * δ) := by
    have hsq : -(fᵤ - gᵥ) ≤ |fᵤ - gᵥ| := neg_le_abs _
    have hs : |fᵤ - gᵥ| < Real.sqrt ((fᵤ - gᵥ) ^ 2 + 4 * δ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith
  have hr : 0 < (fᵤ - gᵥ + Real.sqrt ((fᵤ - gᵥ) ^ 2 + 4 * δ)) / δ :=
    div_pos (by linarith) hδ
  split_ifs with hg
  · exact lt_min (div_pos one_pos hg) hr
  · exact hr

/-- Strictly positive homogeneous threshold for `SE/PE` under `δ* > 0`. -/
theorem homThresholdSE_pos {fᵤ fᵥ gᵤ gᵥ : ℝ} (hδ : 0 < fᵤ * gᵥ - fᵥ * gᵤ) :
    0 < homThresholdSE fᵤ fᵥ gᵤ gᵥ := by
  rw [homThresholdSE_def]; dsimp only
  set δ := fᵤ * gᵥ - fᵥ * gᵤ
  have hlt : -(gᵥ - fᵤ) < Real.sqrt ((gᵥ - fᵤ) ^ 2 + 4 * δ) := by
    have hsq : -(gᵥ - fᵤ) ≤ |gᵥ - fᵤ| := neg_le_abs _
    have hs : |gᵥ - fᵤ| < Real.sqrt ((gᵥ - fᵤ) ^ 2 + 4 * δ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith
  have hr : 0 < (gᵥ - fᵤ + Real.sqrt ((gᵥ - fᵤ) ^ 2 + 4 * δ)) / δ :=
    div_pos (by linarith) hδ
  split_ifs with hf
  · exact lt_min (div_pos one_pos hf) hr
  · exact hr

/-- Strictly positive homogeneous threshold for `EV` under `τ* < 0`. -/
theorem homThresholdEVPaper_pos {fᵤ fᵥ gᵤ gᵥ : ℝ} (hτ : fᵤ + gᵥ < 0) :
    0 < homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ := by
  rw [homThresholdEVPaper_def]; dsimp only
  set τ := fᵤ + gᵥ
  set β := fᵤ * gᵥ + fᵥ * gᵤ
  split_ifs with hneg
  · have hlt : -τ < Real.sqrt (τ ^ 2 - 4 * β) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -τ), neg_sq]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    exact div_pos_of_neg_of_neg (by linarith) hneg
  · exact div_pos_of_neg_of_neg (by norm_num) hτ

/-- Exact homogeneous Jury characterization for `EE`. -/
theorem homThresholdEE_iff {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hh : 0 < h_t) :
    IsStableOnMode (reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ) ↔
      h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ) := by
  rw [isStableOnMode_iff_jury, juryOne_def, juryTwo_def, juryThree_def,
    reactionJacobian_ee_trace, reactionJacobian_ee_det]
  set τ := fᵤ + gᵥ
  set δ := fᵤ * gᵥ - fᵥ * gᵤ
  have hτ : τ < 0 := hkin.1
  have hδ : 0 < δ := hkin.2
  have hJ1 : 0 < 1 - (2 + h_t * τ) + (1 + h_t * τ + h_t ^ 2 * δ) := by
    have : 1 - (2 + h_t * τ) + (1 + h_t * τ + h_t ^ 2 * δ) = h_t ^ 2 * δ := by ring
    rw [this]; exact mul_pos (sq_pos_of_pos hh) hδ
  have hJ3 : 0 < 1 - (1 + h_t * τ + h_t ^ 2 * δ) ↔ h_t < -τ / δ := by
    have : 1 - (1 + h_t * τ + h_t ^ 2 * δ) = h_t * (-τ - δ * h_t) := by ring
    rw [this, mul_pos_iff_of_pos_left hh, lt_div_iff₀ hδ]; constructor <;> intro h <;> linarith
  rw [homThresholdEE_def]
  split_ifs with hdisc
  · set s := Real.sqrt (τ ^ 2 - 4 * δ)
    have hs_sq : s ^ 2 = τ ^ 2 - 4 * δ := Real.sq_sqrt (by linarith)
    have hs_lt : s < -τ := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hbd : (-τ - s) / δ ≤ -τ / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    constructor
    · rintro ⟨_, h2, h3⟩
      have hh3 := hJ3.mp h3
      have hfac : (δ * h_t + τ + s) * (δ * h_t + τ - s) > 0 := by
        have hid : (δ * h_t + τ + s) * (δ * h_t + τ - s) =
            δ * (1 + (2 + h_t * τ) + (1 + h_t * τ + h_t ^ 2 * δ)) := by
          linear_combination -hs_sq
        rw [hid]; exact mul_pos hδ h2
      have hneg2 : δ * h_t + τ - s < 0 := by
        have hlt : δ * h_t < -τ := by linarith [(lt_div_iff₀ hδ).mp hh3]
        linarith
      have hneg1 : δ * h_t + τ + s < 0 := neg_of_mul_pos_left hfac hneg2.le
      exact (lt_div_iff₀ hδ).mpr (by linarith)
    · intro hlt
      have hJ3' := hJ3.mpr (hlt.trans_le hbd)
      refine ⟨hJ1, ?_, hJ3'⟩
      have h1 : δ * h_t + τ + s < 0 := by linarith [(lt_div_iff₀ hδ).mp hlt]
      have h2 : δ * h_t + τ - s < 0 := by linarith
      have hid : δ * (1 + (2 + h_t * τ) + (1 + h_t * τ + h_t ^ 2 * δ)) =
          (δ * h_t + τ + s) * (δ * h_t + τ - s) := by
        linear_combination hs_sq
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
  · push Not at hdisc
    have hJ2 : 0 < 1 + (2 + h_t * τ) + (1 + h_t * τ + h_t ^ 2 * δ) := by
      have hid : δ * (1 + (2 + h_t * τ) + (1 + h_t * τ + h_t ^ 2 * δ)) =
          (δ * h_t + τ) ^ 2 + (4 * δ - τ ^ 2) := by ring
      nlinarith [sq_nonneg (δ * h_t + τ)]
    constructor
    · rintro ⟨_, _, h3⟩; exact hJ3.mp h3
    · intro hlt; exact ⟨hJ1, hJ2, hJ3.mpr hlt⟩

/-- Exact homogeneous Jury characterization for `ASE` and `APE` away from the implicit pole
`1 - h_t * gᵥ = 0`. -/
theorem homThresholdASE_iff (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hh : 0 < h_t) (hsg : 1 - h_t * gᵥ ≠ 0) :
    IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) ↔
      h_t < homThresholdASE fᵤ fᵥ gᵤ gᵥ := by
  have hrj : reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .ase h_t fᵤ fᵥ gᵤ gᵥ := by
    rcases hs with rfl | rfl <;> simp
  rw [hrj, isStableOnMode_iff_jury, juryOne_def, juryTwo_def, juryThree_def,
    reactionJacobian_ase_trace hsg, reactionJacobian_ase_det hsg]
  set τ := fᵤ + gᵥ
  set δ := fᵤ * gᵥ - fᵥ * gᵤ
  have hτ : τ < 0 := hkin.1
  have hδ : 0 < δ := hkin.2
  have hJ1eq : 1 - (2 + h_t * (fᵤ - gᵥ) - h_t ^ 2 * δ) / (1 - h_t * gᵥ) +
      (1 + h_t * fᵤ) / (1 - h_t * gᵥ) = h_t ^ 2 * δ / (1 - h_t * gᵥ) := by
    field_simp [hsg]; ring
  have hJ2eq : 1 + (2 + h_t * (fᵤ - gᵥ) - h_t ^ 2 * δ) / (1 - h_t * gᵥ) +
      (1 + h_t * fᵤ) / (1 - h_t * gᵥ) =
      (-δ * h_t ^ 2 + 2 * (fᵤ - gᵥ) * h_t + 4) / (1 - h_t * gᵥ) := by
    field_simp [hsg]; ring
  have hJ3eq : 1 - (1 + h_t * fᵤ) / (1 - h_t * gᵥ) = -h_t * τ / (1 - h_t * gᵥ) := by
    field_simp [hsg]; dsimp [τ]; ring
  rw [hJ1eq, hJ2eq, hJ3eq, lt_homThresholdASE_iff, lt_gammaG_iff]
  have hsg_iff : (0 < 1 - h_t * gᵥ) ↔ (0 < gᵥ → h_t < 1 / gᵥ) := by
    constructor
    · intro hp hg; exact (lt_div_iff₀ hg).mpr (by linarith)
    · intro h
      by_cases hg : 0 < gᵥ
      · have := (lt_div_iff₀ hg).mp (h hg); linarith
      · push Not at hg; linarith [mul_nonpos_of_nonneg_of_nonpos hh.le hg]
  set S := Real.sqrt ((fᵤ - gᵥ) ^ 2 + 4 * δ)
  have hSsq : S ^ 2 = (fᵤ - gᵥ) ^ 2 + 4 * δ := Real.sq_sqrt (by positivity)
  have hSpos : fᵤ - gᵥ < S := by
    have h1 : fᵤ - gᵥ ≤ |fᵤ - gᵥ| := le_abs_self _
    have h2 : |fᵤ - gᵥ| < S := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith
  have hquad_iff : 0 < -δ * h_t ^ 2 + 2 * (fᵤ - gᵥ) * h_t + 4 ↔
      h_t < (fᵤ - gᵥ + S) / δ := by
    have hid : δ * (-δ * h_t ^ 2 + 2 * (fᵤ - gᵥ) * h_t + 4) =
        -((δ * h_t - (fᵤ - gᵥ) - S) * (δ * h_t - (fᵤ - gᵥ) + S)) := by
      linear_combination -hSsq
    have hdh : 0 < δ * h_t := mul_pos hδ hh
    have hp2 : 0 < δ * h_t - (fᵤ - gᵥ) + S := by linarith [hdh, hSpos]
    constructor
    · intro hq
      have hmul : (δ * h_t - (fᵤ - gᵥ) - S) * (δ * h_t - (fᵤ - gᵥ) + S) < 0 := by nlinarith
      have h1 : δ * h_t - (fᵤ - gᵥ) - S < 0 := neg_of_mul_neg_left hmul hp2.le
      exact (lt_div_iff₀ hδ).mpr (by linarith)
    · intro hlt
      have h1 : δ * h_t - (fᵤ - gᵥ) - S < 0 := by linarith [(lt_div_iff₀ hδ).mp hlt]
      have hmul : (δ * h_t - (fᵤ - gᵥ) - S) * (δ * h_t - (fᵤ - gᵥ) + S) < 0 :=
        mul_neg_of_neg_of_pos h1 hp2
      nlinarith
  have hnum1 : 0 < h_t ^ 2 * δ := mul_pos (sq_pos_of_pos hh) hδ
  have hnum3 : 0 < -h_t * τ := mul_pos_of_neg_of_neg (by linarith) hτ
  have hcore : (0 < h_t ^ 2 * δ / (1 - h_t * gᵥ) ∧
      0 < (-δ * h_t ^ 2 + 2 * (fᵤ - gᵥ) * h_t + 4) / (1 - h_t * gᵥ) ∧
      0 < -h_t * τ / (1 - h_t * gᵥ)) ↔
      (0 < 1 - h_t * gᵥ ∧ h_t < (fᵤ - gᵥ + S) / δ) := by
    constructor
    · rintro ⟨h1, h2, _⟩
      have hden : 0 < 1 - h_t * gᵥ := by
        rw [div_pos_iff] at h1
        rcases h1 with ⟨_, hd⟩ | ⟨ha, _⟩
        · exact hd
        · linarith
      exact ⟨hden, hquad_iff.mp ((div_pos_iff_of_pos_right hden).mp h2)⟩
    · rintro ⟨hden, hr⟩
      exact ⟨div_pos hnum1 hden, div_pos (hquad_iff.mpr hr) hden, div_pos hnum3 hden⟩
  rw [hcore, hsg_iff]

/-- Exact homogeneous Jury characterization for `SE` and `PE` away from the implicit pole
`1 - h_t * fᵤ = 0`. -/
theorem homThresholdSE_iff (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hh : 0 < h_t) (hsf : 1 - h_t * fᵤ ≠ 0) :
    IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) ↔
      h_t < homThresholdSE fᵤ fᵥ gᵤ gᵥ := by
  have hrj : reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .se h_t fᵤ fᵥ gᵤ gᵥ := by
    rcases hs with rfl | rfl <;> simp
  rw [hrj, isStableOnMode_iff_jury, juryOne_def, juryTwo_def, juryThree_def,
    reactionJacobian_se_trace hsf, reactionJacobian_se_det hsf]
  set τ := fᵤ + gᵥ
  set δ := fᵤ * gᵥ - fᵥ * gᵤ
  have hτ : τ < 0 := hkin.1
  have hδ : 0 < δ := hkin.2
  have hJ1eq : 1 - (2 + h_t * (gᵥ - fᵤ) - h_t ^ 2 * δ) / (1 - h_t * fᵤ) +
      (1 + h_t * gᵥ) / (1 - h_t * fᵤ) = h_t ^ 2 * δ / (1 - h_t * fᵤ) := by
    field_simp [hsf]; ring
  have hJ2eq : 1 + (2 + h_t * (gᵥ - fᵤ) - h_t ^ 2 * δ) / (1 - h_t * fᵤ) +
      (1 + h_t * gᵥ) / (1 - h_t * fᵤ) =
      (-δ * h_t ^ 2 + 2 * (gᵥ - fᵤ) * h_t + 4) / (1 - h_t * fᵤ) := by
    field_simp [hsf]; ring
  have hJ3eq : 1 - (1 + h_t * gᵥ) / (1 - h_t * fᵤ) = -h_t * τ / (1 - h_t * fᵤ) := by
    field_simp [hsf]; dsimp [τ]; ring
  rw [hJ1eq, hJ2eq, hJ3eq, lt_homThresholdSE_iff, lt_gammaF_iff]
  have hsf_iff : (0 < 1 - h_t * fᵤ) ↔ (0 < fᵤ → h_t < 1 / fᵤ) := by
    constructor
    · intro hp hf; exact (lt_div_iff₀ hf).mpr (by linarith)
    · intro h
      by_cases hf : 0 < fᵤ
      · have := (lt_div_iff₀ hf).mp (h hf); linarith
      · push Not at hf; linarith [mul_nonpos_of_nonneg_of_nonpos hh.le hf]
  set S := Real.sqrt ((gᵥ - fᵤ) ^ 2 + 4 * δ)
  have hSsq : S ^ 2 = (gᵥ - fᵤ) ^ 2 + 4 * δ := Real.sq_sqrt (by positivity)
  have hSpos : gᵥ - fᵤ < S := by
    have h1 : gᵥ - fᵤ ≤ |gᵥ - fᵤ| := le_abs_self _
    have h2 : |gᵥ - fᵤ| < S := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith
  have hquad_iff : 0 < -δ * h_t ^ 2 + 2 * (gᵥ - fᵤ) * h_t + 4 ↔
      h_t < (gᵥ - fᵤ + S) / δ := by
    have hid : δ * (-δ * h_t ^ 2 + 2 * (gᵥ - fᵤ) * h_t + 4) =
        -((δ * h_t - (gᵥ - fᵤ) - S) * (δ * h_t - (gᵥ - fᵤ) + S)) := by
      linear_combination -hSsq
    have hdh : 0 < δ * h_t := mul_pos hδ hh
    have hp2 : 0 < δ * h_t - (gᵥ - fᵤ) + S := by linarith [hdh, hSpos]
    constructor
    · intro hq
      have hmul : (δ * h_t - (gᵥ - fᵤ) - S) * (δ * h_t - (gᵥ - fᵤ) + S) < 0 := by nlinarith
      have h1 : δ * h_t - (gᵥ - fᵤ) - S < 0 := neg_of_mul_neg_left hmul hp2.le
      exact (lt_div_iff₀ hδ).mpr (by linarith)
    · intro hlt
      have h1 : δ * h_t - (gᵥ - fᵤ) - S < 0 := by linarith [(lt_div_iff₀ hδ).mp hlt]
      have hmul : (δ * h_t - (gᵥ - fᵤ) - S) * (δ * h_t - (gᵥ - fᵤ) + S) < 0 :=
        mul_neg_of_neg_of_pos h1 hp2
      nlinarith
  have hnum1 : 0 < h_t ^ 2 * δ := mul_pos (sq_pos_of_pos hh) hδ
  have hnum3 : 0 < -h_t * τ := mul_pos_of_neg_of_neg (by linarith) hτ
  have hcore : (0 < h_t ^ 2 * δ / (1 - h_t * fᵤ) ∧
      0 < (-δ * h_t ^ 2 + 2 * (gᵥ - fᵤ) * h_t + 4) / (1 - h_t * fᵤ) ∧
      0 < -h_t * τ / (1 - h_t * fᵤ)) ↔
      (0 < 1 - h_t * fᵤ ∧ h_t < (gᵥ - fᵤ + S) / δ) := by
    constructor
    · rintro ⟨h1, h2, _⟩
      have hden : 0 < 1 - h_t * fᵤ := by
        rw [div_pos_iff] at h1
        rcases h1 with ⟨_, hd⟩ | ⟨ha, _⟩
        · exact hd
        · linarith
      exact ⟨hden, hquad_iff.mp ((div_pos_iff_of_pos_right hden).mp h2)⟩
    · rintro ⟨hden, hr⟩
      exact ⟨div_pos hnum1 hden, div_pos (hquad_iff.mpr hr) hden, div_pos hnum3 hden⟩
  rw [hcore, hsf_iff]

/-- General exact Jury characterization for the `EV` families (`evse`, `evpe`, `evase`, `evape`)
valid for all `β ∈ ℝ` under `IsKineticStable`. -/
theorem ev_homogeneous_jury_iff_general (s : ReactionScheme)
    (hs : s = .evse ∨ s = .evpe ∨ s = .evase ∨ s = .evape)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) (hh : 0 < h_t) :
    IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) ↔
      0 < (fᵤ * gᵥ + fᵥ * gᵤ) * h_t ^ 2 + 2 * (fᵤ + gᵥ) * h_t + 4 ∧
        (fᵤ * gᵥ ≤ 0 ∨ h_t < -(fᵤ + gᵥ) / (fᵤ * gᵥ)) := by
  have hrj : reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ ∨
      reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ = reactionJacobian .evase h_t fᵤ fᵥ gᵤ gᵥ := by
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  have htr : (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).trace =
      2 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * fᵥ * gᵤ := by
    rcases hrj with h | h <;> rw [h] <;> simp
  have hdet : (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ).det =
      (1 + h_t * fᵤ) * (1 + h_t * gᵥ) := by
    rcases hrj with h | h <;> rw [h] <;> simp
  rw [isStableOnMode_iff_jury, juryOne_def, juryTwo_def, juryThree_def, htr, hdet]
  have hid1 : 1 - (2 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * fᵥ * gᵤ) +
      (1 + h_t * fᵤ) * (1 + h_t * gᵥ) = h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) := by ring
  have hid2 : 1 + (2 + h_t * (fᵤ + gᵥ) + h_t ^ 2 * fᵥ * gᵤ) +
      (1 + h_t * fᵤ) * (1 + h_t * gᵥ) =
      (fᵤ * gᵥ + fᵥ * gᵤ) * h_t ^ 2 + 2 * (fᵤ + gᵥ) * h_t + 4 := by ring
  have hid3 : 1 - (1 + h_t * fᵤ) * (1 + h_t * gᵥ) =
      h_t * (-(fᵤ + gᵥ) - h_t * (fᵤ * gᵥ)) := by ring
  rw [hid1, hid2, hid3]
  have hJ1 : 0 < h_t ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) := mul_pos (sq_pos_of_pos hh) hkin.2
  have hJ3 : 0 < h_t * (-(fᵤ + gᵥ) - h_t * (fᵤ * gᵥ)) ↔
      (fᵤ * gᵥ ≤ 0 ∨ h_t < -(fᵤ + gᵥ) / (fᵤ * gᵥ)) := by
    rw [mul_pos_iff_of_pos_left hh]
    by_cases hp : fᵤ * gᵥ ≤ 0
    · exact ⟨fun _ ↦ Or.inl hp, fun _ ↦ by
        have h1 : h_t * (fᵤ * gᵥ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hp
        linarith [hkin.1]⟩
    · have hpos : 0 < fᵤ * gᵥ := lt_of_not_ge hp
      rw [or_iff_right hp, lt_div_iff₀ hpos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hJ3]
  exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨hJ1, h2, h3⟩⟩

/-- Repaired `EV` homogeneous threshold under `IsKineticStable` and `β ≤ 0` (covering every
case where `fᵤ * gᵥ < 0`): `IsStableOnMode (reactionJacobian s h_t ...)` holds iff
`h_t < homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ`. -/
theorem homThresholdEVPaper_iff (s : ReactionScheme)
    (hs : s = .evse ∨ s = .evpe ∨ s = .evase ∨ s = .evape)
    {h_t fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hβ : fᵤ * gᵥ + fᵥ * gᵤ ≤ 0) (hh : 0 < h_t) :
    IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ) ↔
      h_t < homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ := by
  rw [ev_homogeneous_jury_iff_general s hs hkin hh, homThresholdEVPaper_def]
  dsimp only
  set τ := fᵤ + gᵥ
  set β := fᵤ * gᵥ + fᵥ * gᵤ
  have hτ : τ < 0 := hkin.1
  have h2t : -2 / τ = 2 / (-τ) := by field_simp [hτ.ne]
  have himp_j3 : h_t < -2 / τ → fᵤ * gᵥ ≤ 0 ∨ h_t < -τ / (fᵤ * gᵥ) := by
    intro hlt
    by_cases hp : fᵤ * gᵥ ≤ 0
    · exact Or.inl hp
    · right
      have hpos : 0 < fᵤ * gᵥ := lt_of_not_ge hp
      have hamgm : 4 * (fᵤ * gᵥ) ≤ τ ^ 2 := by
        dsimp [τ]; nlinarith [sq_nonneg (fᵤ - gᵥ)]
      have hcmp : -2 / τ ≤ -τ / (fᵤ * gᵥ) := by
        rw [h2t, div_le_div_iff₀ (by linarith) hpos]
        nlinarith
      exact hlt.trans_le hcmp
  by_cases hneg : β < 0
  · simp only [hneg, ↓reduceIte]
    set S := Real.sqrt (τ ^ 2 - 4 * β)
    have hSsq : S ^ 2 = τ ^ 2 - 4 * β := Real.sq_sqrt (by nlinarith)
    have hSgt : -τ < S := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -τ), neg_sq]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hlt2 : (-τ - S) / β < -2 / τ := by
      have hSdiff : S - τ ≠ 0 := by linarith
      have heq_rat : (-τ - S) / β = 4 / (S - τ) := by
        field_simp [hneg.ne, hSdiff]
        linear_combination -hSsq
      have h4t : -2 / τ = 4 / (2 * (-τ)) := by
        rw [h2t]; field_simp [show (2 : ℝ) * (-τ) ≠ 0 by linarith]; ring
      rw [heq_rat, h4t]
      exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have hquad : 0 < β * h_t ^ 2 + 2 * τ * h_t + 4 ↔ h_t < (-τ - S) / β := by
      have hid : β * (β * h_t ^ 2 + 2 * τ * h_t + 4) =
          (β * h_t + τ + S) * (β * h_t + τ - S) := by
        linear_combination hSsq
      have hneg2 : β * h_t + τ - S < 0 := by
        have : β * h_t < 0 := mul_neg_of_neg_of_pos hneg hh
        linarith
      have hlt_iff : 0 < β * h_t + τ + S ↔ h_t < (-τ - S) / β := by
        rw [lt_div_iff_of_neg hneg]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [← hlt_iff]
      constructor
      · intro hp
        have hmul : (β * h_t + τ + S) * (β * h_t + τ - S) < 0 := by nlinarith
        exact pos_of_mul_neg_left hmul hneg2.le
      · intro hp1
        have hmul : (β * h_t + τ + S) * (β * h_t + τ - S) < 0 := mul_neg_of_pos_of_neg hp1 hneg2
        nlinarith
    constructor
    · rintro ⟨hq, _⟩; exact hquad.mp hq
    · intro hlt; exact ⟨hquad.mpr hlt, himp_j3 (hlt.trans hlt2)⟩
  · have hβ0 : β = 0 := le_antisymm hβ (not_lt.mp hneg)
    simp only [hneg, ↓reduceIte]
    simp only [hβ0, zero_mul, zero_add]
    have hlin : 0 < 2 * τ * h_t + 4 ↔ h_t < -2 / τ := by
      rw [h2t, lt_div_iff₀ (by linarith)]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hlin]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, himp_j3 h⟩⟩

/-- When `fᵤ * gᵥ < 0`, necessarily `β = fᵤ * gᵥ + fᵥ * gᵤ < 0` under `IsKineticStable`. -/
theorem beta_neg_of_kinetic_of_diag_mul_neg {fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ)
    (hmul : fᵤ * gᵥ < 0) : fᵤ * gᵥ + fᵥ * gᵤ < 0 := by
  have hdet := hkin.2; linarith

/-! ### 3. Exact `sSup` Homogeneous-Mode Threshold Formulations -/

private lemma sSup_Ioo_zero {T : ℝ} (hT : 0 < T) :
    sSup {h_t : ℝ | 0 < h_t ∧ h_t < T} = T := by
  have hne : ({h_t : ℝ | 0 < h_t ∧ h_t < T}).Nonempty := ⟨T / 2, by linarith, by linarith⟩
  have hbdd : BddAbove ({h_t : ℝ | 0 < h_t ∧ h_t < T}) := ⟨T, fun _ hx ↦ hx.2.le⟩
  refine le_antisymm (csSup_le hne fun _ hx ↦ hx.2.le) ?_
  by_contra hlt
  push Not at hlt
  set S := sSup {h_t : ℝ | 0 < h_t ∧ h_t < T}
  set m := (max S 0 + T) / 2
  have hS0 : 0 ≤ max S 0 := le_max_right S 0
  have hSS : S ≤ max S 0 := le_max_left S 0
  have hmax : max S 0 < T := max_lt hlt hT
  have hm1 : 0 < m := by dsimp [m]; linarith
  have hm2 : m < T := by dsimp [m]; linarith
  have hm_le : m ≤ S := le_csSup hbdd ⟨hm1, hm2⟩
  dsimp [m] at hm_le
  linarith

/-- Exact `sSup` threshold characterization for `EE`. -/
theorem prop_homogeneous_thresholds_EE_sSup {fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    sSup {h_t : ℝ | 0 < h_t ∧ IsStableOnMode (reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ)} =
      homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ) := by
  have hset : {h_t : ℝ | 0 < h_t ∧ IsStableOnMode (reactionJacobian .ee h_t fᵤ fᵥ gᵤ gᵥ)} =
      {h_t : ℝ | 0 < h_t ∧ h_t < homThresholdEE (fᵤ + gᵥ) (fᵤ * gᵥ - fᵥ * gᵤ)} := by
    ext h_t
    exact ⟨fun ⟨hh, hs⟩ ↦ ⟨hh, (homThresholdEE_iff hkin hh).mp hs⟩,
      fun ⟨hh, hl⟩ ↦ ⟨hh, (homThresholdEE_iff hkin hh).mpr hl⟩⟩
  rw [hset]
  exact sSup_Ioo_zero (homThresholdEE_pos hkin.1 hkin.2)

/-- Exact `sSup` threshold characterization for `ASE/APE` away from the implicit pole
`1 - h_t * gᵥ = 0`. -/
theorem prop_homogeneous_thresholds_ASE_sSup (s : ReactionScheme) (hs : s = .ase ∨ s = .ape)
    {fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    sSup {h_t : ℝ | 0 < h_t ∧ 1 - h_t * gᵥ ≠ 0 ∧
        IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)} =
      homThresholdASE fᵤ fᵥ gᵤ gᵥ := by
  have hset : {h_t : ℝ | 0 < h_t ∧ 1 - h_t * gᵥ ≠ 0 ∧
        IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)} =
      {h_t : ℝ | 0 < h_t ∧ h_t < homThresholdASE fᵤ fᵥ gᵤ gᵥ} := by
    ext h_t
    constructor
    · rintro ⟨hh, hsg, hst⟩
      exact ⟨hh, (homThresholdASE_iff s hs hkin hh hsg).mp hst⟩
    · rintro ⟨hh, hlt⟩
      have hsg : 1 - h_t * gᵥ ≠ 0 := by
        have hg := (lt_homThresholdASE_iff h_t fᵤ fᵥ gᵤ gᵥ).mp hlt |>.1
        rw [lt_gammaG_iff] at hg
        by_cases hgpos : 0 < gᵥ
        · have : h_t * gᵥ < 1 := (lt_div_iff₀ hgpos).mp (hg hgpos)
          linarith
        · push Not at hgpos
          have : h_t * gᵥ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hgpos
          linarith
      exact ⟨hh, hsg, (homThresholdASE_iff s hs hkin hh hsg).mpr hlt⟩
  rw [hset]
  exact sSup_Ioo_zero (homThresholdASE_pos hkin.2)

/-- Exact `sSup` threshold characterization for `SE/PE` away from the implicit pole
`1 - h_t * fᵤ = 0`. -/
theorem prop_homogeneous_thresholds_SE_sSup (s : ReactionScheme) (hs : s = .se ∨ s = .pe)
    {fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) :
    sSup {h_t : ℝ | 0 < h_t ∧ 1 - h_t * fᵤ ≠ 0 ∧
        IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)} =
      homThresholdSE fᵤ fᵥ gᵤ gᵥ := by
  have hset : {h_t : ℝ | 0 < h_t ∧ 1 - h_t * fᵤ ≠ 0 ∧
        IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)} =
      {h_t : ℝ | 0 < h_t ∧ h_t < homThresholdSE fᵤ fᵥ gᵤ gᵥ} := by
    ext h_t
    constructor
    · rintro ⟨hh, hsf, hst⟩
      exact ⟨hh, (homThresholdSE_iff s hs hkin hh hsf).mp hst⟩
    · rintro ⟨hh, hlt⟩
      have hsf : 1 - h_t * fᵤ ≠ 0 := by
        have hf := (lt_homThresholdSE_iff h_t fᵤ fᵥ gᵤ gᵥ).mp hlt |>.1
        rw [lt_gammaF_iff] at hf
        by_cases hfpos : 0 < fᵤ
        · have : h_t * fᵤ < 1 := (lt_div_iff₀ hfpos).mp (hf hfpos)
          linarith
        · push Not at hfpos
          have : h_t * fᵤ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le hfpos
          linarith
      exact ⟨hh, hsf, (homThresholdSE_iff s hs hkin hh hsf).mpr hlt⟩
  rw [hset]
  exact sSup_Ioo_zero (homThresholdSE_pos hkin.2)

/-- Exact `sSup` threshold characterization for `EV` under `β ≤ 0`. -/
theorem prop_homogeneous_thresholds_EV_sSup (s : ReactionScheme)
    (hs : s = .evse ∨ s = .evpe ∨ s = .evase ∨ s = .evape)
    {fᵤ fᵥ gᵤ gᵥ : ℝ} (hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ) (hβ : fᵤ * gᵥ + fᵥ * gᵤ ≤ 0) :
    sSup {h_t : ℝ | 0 < h_t ∧ IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)} =
      homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ := by
  have hset : {h_t : ℝ | 0 < h_t ∧ IsStableOnMode (reactionJacobian s h_t fᵤ fᵥ gᵤ gᵥ)} =
      {h_t : ℝ | 0 < h_t ∧ h_t < homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ} := by
    ext h_t
    exact ⟨fun ⟨hh, hs'⟩ ↦ ⟨hh, (homThresholdEVPaper_iff s hs hkin hβ hh).mp hs'⟩,
      fun ⟨hh, hl⟩ ↦ ⟨hh, (homThresholdEVPaper_iff s hs hkin hβ hh).mpr hl⟩⟩
  rw [hset]
  exact sSup_Ioo_zero (homThresholdEVPaper_pos hkin.1)

/-! ### 4. Source Discrepancy Counterexamples (`EV` `β > 0` Regime) -/

/-- Counterexample 1 for `EV` homogeneous thresholds: under `IsKineticStable` without `fᵤ gᵥ < 0`,
`β > 0` can arise and yield a disconnected homogeneous stability set `(0, r₋) ∪ (r₊, -τ*/(fᵤ gᵥ))`,
so stability holds at `h_t = 1` despite failing at `h_t = 1/2`. -/
theorem errata_ev_beta_pos_disjoint_witness :
    let fᵤ : ℝ := -1; let fᵥ : ℝ := 89 / 10; let gᵤ : ℝ := 1; let gᵥ : ℝ := -9
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
      0 < fᵤ * gᵥ + fᵥ * gᵤ ∧
      4 * (fᵤ * gᵥ + fᵥ * gᵤ) < (fᵤ + gᵥ) ^ 2 ∧
      IsStableOnMode (reactionJacobian .evse (1 / 20) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .evse (1 / 2) fᵤ fᵥ gᵤ gᵥ) ∧
      IsStableOnMode (reactionJacobian .evse 1 fᵤ fᵥ gᵤ gᵥ) := by
  dsimp only
  have hkin : IsKineticStable (-1) (89 / 10) 1 (-9) := by rw [isKineticStable_iff]; norm_num
  refine ⟨hkin, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [ev_homogeneous_jury_iff_general .evse (Or.inl rfl) hkin (by norm_num)]; norm_num
  · rw [ev_homogeneous_jury_iff_general .evse (Or.inl rfl) hkin (by norm_num)]; norm_num
  · rw [ev_homogeneous_jury_iff_general .evse (Or.inl rfl) hkin (by norm_num)]; norm_num

/-- Counterexample 2 for `EV` homogeneous thresholds: under `IsKineticStable`, `β > 0` can satisfy
`(τ*)^2 < 4 β` (`J₂(0) > 0` everywhere), so the active bound is `-τ*/(fᵤ gᵥ) = 2`. -/
theorem errata_ev_beta_pos_complex_roots_witness :
    let fᵤ : ℝ := -1; let fᵥ : ℝ := 1; let gᵤ : ℝ := 1 / 2; let gᵥ : ℝ := -1
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
      0 < fᵤ * gᵥ + fᵥ * gᵤ ∧
      (fᵤ + gᵥ) ^ 2 < 4 * (fᵤ * gᵥ + fᵥ * gᵤ) ∧
      (∀ h_t > 0, IsStableOnMode (reactionJacobian .evse h_t fᵤ fᵥ gᵤ gᵥ) ↔ h_t < 2) := by
  dsimp only
  have hkin : IsKineticStable (-1) 1 (1 / 2) (-1) := by rw [isKineticStable_iff]; norm_num
  refine ⟨hkin, by norm_num, by norm_num, fun h_t hh ↦ ?_⟩
  rw [ev_homogeneous_jury_iff_general .evse (Or.inl rfl) hkin hh]
  have hq : 0 < (-1 * -1 + 1 * (1 / 2)) * h_t ^ 2 + 2 * (-1 + -1) * h_t + 4 := by
    nlinarith [sq_nonneg (3 * h_t - 4)]
  constructor
  · rintro ⟨_, hle | hlt⟩
    · exfalso; norm_num at hle
    · linarith
  · intro hlt; refine ⟨hq, Or.inr (by linarith)⟩

/-- Counterexample for the Example 1 `EV` table entry: `exampleOneGM` has `β = 186/43 > 0`, and its
reported value `4.05e-1` matches `-2/τ*` (`172/425`), whereas at `h_t = 9/20 = 0.45 > 0.405` the
`EV` families remain Schur stable (and become unstable by `h_t = 11/20 = 0.55`). -/
theorem errata_exampleOne_ev_threshold_witness :
    let J := gmReactionJacobian exampleOneGM
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
      fᵤ * gᵥ + fᵥ * gᵤ = 186 / 43 ∧
      homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ = 172 / 425 ∧
      (405 / 1000 : ℝ) < 9 / 20 ∧
      IsStableOnMode (reactionJacobian .evse (9 / 20) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .evse (11 / 20) fᵤ fᵥ gᵤ gᵥ) := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  rw [h00, h01, h10, h11]
  have hkin : IsKineticStable (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2) := by
    rw [isKineticStable_iff]; norm_num
  refine ⟨hkin, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · rw [homThresholdEVPaper_def]
    simp only [show ¬ (-148 / 43 * (-3 / 2) + -72 / 9245 * (215 / 2) : ℝ) < 0 by norm_num,
      ↓reduceIte]
    norm_num
  · rw [ev_homogeneous_jury_iff_general .evse (Or.inl rfl) hkin (by norm_num)]
    norm_num
  · rw [ev_homogeneous_jury_iff_general .evse (Or.inl rfl) hkin (by norm_num)]
    norm_num

end Papers.arxiv_2606_23211
