module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Shariat, Matt Hoogsteder-Riera, Marco
   Tomamichel, "Monotonicity of the Rényi channel capacity under non-signaling assisted channel
   simulation", arXiv:2609.34213 (v2), https://arxiv.org/abs/2609.34213. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RenyiCapacity.Product
public import Papers.arxiv_2609_34213.MainTheorem
public import Papers.arxiv_2609_34213.NonSignaling

/-!
# Applications: Error Exponent Curves and Strong Converse for Non-Signaling Assisted Codes

Formalization of Section 4 (`sec8Application.tex`):
1. Section 4.1: Gallager's $E_0$ function (`\eqref{eq:E0}`), Csiszár's
   equivalence with Rényi capacity (`\eqref{eq:csiszar}`), the random coding exponent
   $E_{\mathrm{r}}$ (`\eqref{eq:Er}`), sphere-packing exponent $E_{\mathrm{sp}}$ (`\eqref{eq:Esp}`),
   and strong converse exponent $E_{\mathrm{sc}}$ (`\eqref{eq:Esc}`), and Corollary 1
   (`\label{cor:curves}`, `\eqref{eq:cor-curves}`) showing monotonicity of all three exponent curves
   under non-signaling simulation.
2. Section 4.2: Non-signaling assisted $(n, M, \bar\varepsilon)$ codes
   (`NonSignalingAssistedCode`, `\eqref{eq:code-success}`), Corollary 2 (`\label{prop:sc}`,
   `\eqref{eq:prop-sc}`–`\eqref{eq:prop-sc-exp}`) establishing the finite-blocklength strong
   converse bound $1 - \bar\varepsilon(W') \le \exp(-n E_{\mathrm{sc}}(R, W))$ for non-signaling
   assisted codes, and Corollary 3 (`\label{cor:alphainf-code}`, `\eqref{eq:sc-inf}`) giving the
   closed-form order-$\infty$ bound.

## Main declarations

- `Papers.arxiv_2609_34213.gallagerE0`: Gallager's error-exponent function $E_0(\rho, P, W)$
  (`\eqref{eq:E0}`).
- `Papers.arxiv_2609_34213.gallagerE0_eq_mul_channelSibsonMutualInfo`,
  `Papers.arxiv_2609_34213.csiszar_gallager_eq_renyiCapacity`: Csiszár's relation
  (`\eqref{eq:csiszar}`).
- `Papers.arxiv_2609_34213.randomCodingExponent`,
  `Papers.arxiv_2609_34213.spherePackingExponent`,
  `Papers.arxiv_2609_34213.strongConverseExponent`: the three classical exponent curves
  (`\eqref{eq:Er}`–`\eqref{eq:Esc}`).
- `Papers.arxiv_2609_34213.exponent_curves_monotone_of_nonSignalingSimulable`: Corollary 1.
- `Papers.arxiv_2609_34213.NonSignalingAssistedCode`,
  `Papers.arxiv_2609_34213.nsCodeAvgSuccess`: non-signaling assisted $(n, M, \bar\varepsilon)$
  code and its average success probability (`\eqref{eq:code-success}`).
- `Papers.arxiv_2609_34213.nonSignaling_strong_converse_of_one_lt`,
  `Papers.arxiv_2609_34213.nonSignaling_strong_converse_exponent`: Corollary 2.
- `Papers.arxiv_2609_34213.nonSignaling_strong_converse_top`: Corollary 3.

## Source correspondence

- `sec8Application.tex` (Section 4):
  - `\eqref{eq:E0}`–`\eqref{eq:csiszar}`: `gallagerE0`,
    `gallagerE0_eq_mul_channelSibsonMutualInfo`, `csiszar_gallager_eq_renyiCapacity`.
  - `\eqref{eq:Er}`–`\eqref{eq:Esc}`: `randomCodingExponent`, `spherePackingExponent`,
    `strongConverseExponent`.
  - Corollary 1 (`\label{cor:curves}`, `\eqref{eq:cor-curves}`):
    `exponent_curves_monotone_of_nonSignalingSimulable`.
  - `\eqref{eq:code-success}`–`\eqref{eq:sibson}`: `NonSignalingAssistedCode`, `nsCodeAvgSuccess`.
  - Corollary 2 (`\label{prop:sc}`, `\eqref{eq:prop-sc}`–`\eqref{eq:prop-sc-exp}`):
    `nonSignaling_strong_converse_of_one_lt`, `nonSignaling_strong_converse_exponent`.
  - Corollary 3 (`\label{cor:alphainf-code}`, `\eqref{eq:sc-inf}`):
    `nonSignaling_strong_converse_top`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory

namespace Papers.arxiv_2609_34213

/-! ### Section 4.1: Gallager's $E_0$, Csiszár's identity, and error exponent curves -/

section ErrorExponents

/-- Gallager's error-exponent function (`\eqref{eq:E0}`) of a discrete channel
`W : DiscreteChannel X Y` and input distribution `P : PMF X` for $\rho > -1$:
$$E_0(\rho, P, W) := -\log \sum_{y \in Y}
  \left(\sum_{x \in X} P(x)\, W(y \mid x)^{1/(1 + \rho)}\right)^{1 + \rho}.$$ -/
def gallagerE0 {X Y : Type*} [Fintype X] [Fintype Y]
    (ρ : ℝ) (P : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  -Real.log (∑ y : Y,
    (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))

/-- Definitional unfolding of `gallagerE0`. -/
lemma gallagerE0_def {X Y : Type*} [Fintype X] [Fintype Y]
    (ρ : ℝ) (P : PMF X) (W : DiscreteChannel X Y) :
    gallagerE0 ρ P W =
      -Real.log (∑ y : Y,
        (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ)) := rfl

/-- Exact relation $E_0(\rho, P, W) = \rho\, I_{1/(1+\rho)}(P, W)$ between Gallager's function
and channel Sibson mutual information for $\rho > -1$, $\rho \ne 0$. -/
theorem gallagerE0_eq_mul_channelSibsonMutualInfo {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ : ℝ} (hρ_gt : -1 < ρ) (hρ_ne : ρ ≠ 0) (P : PMF X) (W : DiscreteChannel X Y) :
    gallagerE0 ρ P W = ρ * channelSibsonMutualInfo (ENNReal.ofReal (1 / (1 + ρ))) P W := by
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hα_pos : 0 < 1 / (1 + ρ) := div_pos zero_lt_one h1ρ_pos
  have hα_ne : 1 / (1 + ρ) ≠ 1 := by
    intro hEq
    rw [div_eq_iff h1ρ_pos.ne', one_mul] at hEq
    apply hρ_ne
    linarith
  rw [gallagerE0_def, channelSibsonMutualInfo_ofReal_eq hα_pos hα_ne, sibsonPartitionSum_def]
  have hexp_eq : (1 / (1 + ρ))⁻¹ = 1 + ρ := by rw [one_div, inv_inv]
  simp_rw [hexp_eq]
  have hcoeff : ρ * ((1 / (1 + ρ)) / (1 / (1 + ρ) - 1)) = -1 := by
    have h1 : 1 + ρ ≠ 0 := h1ρ_pos.ne'
    field_simp [h1, hρ_ne]
    ring
  rw [← mul_assoc, hcoeff, neg_one_mul]

/-- At $\rho = 0$, Gallager's function vanishes identically: $E_0(0, P, W) = 0$. -/
@[simp]
theorem gallagerE0_zero {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF X) (W : DiscreteChannel X Y) :
    gallagerE0 0 P W = 0 := by
  rw [gallagerE0_def]
  simp only [add_zero, div_one, Real.rpow_one]
  have hsum : ∑ y : Y, ∑ x : X, (P x).toReal * (W x y).toReal = 1 := by
    rw [Finset.sum_comm]
    have hW1 : ∀ x : X, ∑ y : Y, (W x y).toReal = 1 := fun x ↦ by
      rw [← ENNReal.toReal_sum fun _ _ ↦ (W x).apply_ne_top _,
        (tsum_fintype (fun y : Y ↦ (W x) y)).symm.trans (W x).tsum_coe, ENNReal.toReal_one]
    have hP1 : ∑ x : X, (P x).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun _ _ ↦ P.apply_ne_top _,
        (tsum_fintype (fun x : X ↦ P x)).symm.trans P.tsum_coe, ENNReal.toReal_one]
    simp_rw [← Finset.mul_sum, hW1, mul_one, hP1]
  rw [hsum, Real.log_one, neg_zero]

/-- Csiszár's identity (`\eqref{eq:csiszar}`):
$$\rho\, R_{1/(1+\rho)}(W) = \begin{cases}
  \sup_{P \in \mathrm{PMF}(X)} E_0(\rho, P, W), & \rho > 0, \\
  \inf_{P \in \mathrm{PMF}(X)} E_0(\rho, P, W), & -1 < \rho < 0.
\end{cases}$$ -/
theorem csiszar_gallager_eq_renyiCapacity {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {ρ : ℝ} (hρ_gt : -1 < ρ) (hρ_ne : ρ ≠ 0) (W : DiscreteChannel X Y) :
    ρ * renyiCapacity (ENNReal.ofReal (1 / (1 + ρ))) W =
      if 0 < ρ then ⨆ P : PMF X, gallagerE0 ρ P W
      else ⨅ P : PMF X, gallagerE0 ρ P W := by
  let α : ℝ := 1 / (1 + ρ)
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hα_pos : 0 < α := div_pos zero_lt_one h1ρ_pos
  have hα_ne : α ≠ 1 := by
    dsimp [α]
    intro hEq
    rw [div_eq_iff h1ρ_pos.ne', one_mul] at hEq
    apply hρ_ne
    linarith
  obtain ⟨Pstar, _, hPstar⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα_pos hα_ne W
  have hle_I : ∀ P : PMF X,
      channelSibsonMutualInfo (ENNReal.ofReal α) P W ≤
        renyiCapacity (ENNReal.ofReal α) W := fun P ↦
    channelSibsonMutualInfo_le_renyiCapacity (ENNReal.ofReal α) P W
  split_ifs with hρ_pos
  · have hbdd : BddAbove (Set.range fun P : PMF X ↦ gallagerE0 ρ P W) := by
      refine ⟨ρ * renyiCapacity (ENNReal.ofReal α) W, ?_⟩
      rintro _ ⟨P, rfl⟩
      dsimp only
      rw [gallagerE0_eq_mul_channelSibsonMutualInfo hρ_gt hρ_ne]
      exact mul_le_mul_of_nonneg_left (hle_I P) hρ_pos.le
    refine le_antisymm ?_ (ciSup_le fun P ↦ ?_)
    · refine le_ciSup_of_le hbdd Pstar ?_
      rw [gallagerE0_eq_mul_channelSibsonMutualInfo hρ_gt hρ_ne, hPstar]
    · rw [gallagerE0_eq_mul_channelSibsonMutualInfo hρ_gt hρ_ne]
      exact mul_le_mul_of_nonneg_left (hle_I P) hρ_pos.le
  · have hρ_neg : ρ < 0 := lt_of_le_of_ne (not_lt.1 hρ_pos) hρ_ne
    have hbdd : BddBelow (Set.range fun P : PMF X ↦ gallagerE0 ρ P W) := by
      refine ⟨ρ * renyiCapacity (ENNReal.ofReal α) W, ?_⟩
      rintro _ ⟨P, rfl⟩
      dsimp only
      rw [gallagerE0_eq_mul_channelSibsonMutualInfo hρ_gt hρ_ne]
      exact mul_le_mul_of_nonpos_left (hle_I P) hρ_neg.le
    refine le_antisymm (le_ciInf fun P ↦ ?_) ?_
    · rw [gallagerE0_eq_mul_channelSibsonMutualInfo hρ_gt hρ_ne]
      exact mul_le_mul_of_nonpos_left (hle_I P) hρ_neg.le
    · refine ciInf_le_of_le hbdd Pstar ?_
      rw [gallagerE0_eq_mul_channelSibsonMutualInfo hρ_gt hρ_ne, hPstar]

/-- Random coding exponent (`\eqref{eq:Er}`):
$$E_{\mathrm{r}}(R, W) :=
  \sup_{\alpha \in [1/2, 1)} \frac{1 - \alpha}{\alpha}\bigl(R_\alpha(W) - R\bigr).$$ -/
def randomCodingExponent {X Y : Type*}
    (R : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  ⨆ α : {α : ℝ // (1 / 2 : ℝ) ≤ α ∧ α < 1},
    ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R)

/-- Definitional unfolding of `randomCodingExponent`. -/
lemma randomCodingExponent_def {X Y : Type*}
    (R : ℝ) (W : DiscreteChannel X Y) :
    randomCodingExponent R W =
      ⨆ α : {α : ℝ // (1 / 2 : ℝ) ≤ α ∧ α < 1},
        ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R) := rfl

/-- Sphere-packing exponent (`\eqref{eq:Esp}`) valued in `WithTop ℝ` (taking value `⊤` when
$R < R_0(W)$):
$$E_{\mathrm{sp}}(R, W) :=
  \sup_{\alpha \in (0, 1)} \frac{1 - \alpha}{\alpha}\bigl(R_\alpha(W) - R\bigr).$$ -/
def spherePackingExponent {X Y : Type*}
    (R : ℝ) (W : DiscreteChannel X Y) : WithTop ℝ :=
  let S : Set ℝ := Set.range fun α : {α : ℝ // 0 < α ∧ α < 1} ↦
    ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R)
  @ite (WithTop ℝ) (BddAbove S) (Classical.propDecidable _)
    ((sSup S : ℝ) : WithTop ℝ) ⊤

/-- Definitional unfolding of `spherePackingExponent`. -/
lemma spherePackingExponent_def {X Y : Type*}
    (R : ℝ) (W : DiscreteChannel X Y) :
    spherePackingExponent R W =
      let S : Set ℝ := Set.range fun α : {α : ℝ // 0 < α ∧ α < 1} ↦
        ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R)
      @ite (WithTop ℝ) (BddAbove S) (Classical.propDecidable _)
        ((sSup S : ℝ) : WithTop ℝ) ⊤ := rfl

/-- Strong converse exponent (`\eqref{eq:Esc}`):
$$E_{\mathrm{sc}}(R, W) :=
  \sup_{\alpha \in (1, \infty)} \frac{\alpha - 1}{\alpha}\bigl(R - R_\alpha(W)\bigr).$$ -/
def strongConverseExponent {X Y : Type*}
    (R : ℝ) (W : DiscreteChannel X Y) : ℝ :=
  ⨆ α : {α : ℝ // 1 < α},
    ((α.1 - 1) / α.1) * (R - renyiCapacity (ENNReal.ofReal α.1) W)

/-- Definitional unfolding of `strongConverseExponent`. -/
lemma strongConverseExponent_def {X Y : Type*}
    (R : ℝ) (W : DiscreteChannel X Y) :
    strongConverseExponent R W =
      ⨆ α : {α : ℝ // 1 < α},
        ((α.1 - 1) / α.1) * (R - renyiCapacity (ENNReal.ofReal α.1) W) := rfl

private lemma bddAbove_randomCodingExponent {X Y : Type*} [Finite X] [Finite Y]
    (R : ℝ) (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun α : {α : ℝ // (1 / 2 : ℝ) ≤ α ∧ α < 1} ↦
      ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R)) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  refine ⟨max 0 (Real.log (Fintype.card X) - R), ?_⟩
  rintro _ ⟨⟨α, hα_lo, hα_hi⟩, rfl⟩
  have hα_pos : 0 < α := by linarith
  have hcoeff_nn : 0 ≤ (1 - α) / α := div_nonneg (sub_nonneg.2 hα_hi.le) hα_pos.le
  have hcoeff_le1 : (1 - α) / α ≤ 1 := by
    rw [div_le_one hα_pos]
    linarith
  have hcap_le : renyiCapacity (ENNReal.ofReal α) W ≤ Real.log (Fintype.card X) := by
    rcases isEmpty_or_nonempty X with _ | _
    · simp
    · rw [renyiCapacity_def]
      refine csSup_le ⟨channelSibsonMutualInfo (ENNReal.ofReal α) (PMF.uniformFintype X) W,
        ⟨PMF.uniformFintype X, rfl⟩⟩ ?_
      rintro _ ⟨p, rfl⟩
      exact channelSibsonMutualInfo_le_log_card_left _ p W
  have hdiff_le : renyiCapacity (ENNReal.ofReal α) W - R ≤ max 0 (Real.log (Fintype.card X) - R) :=
    (sub_le_sub_right hcap_le R).trans (le_max_right _ _)
  calc ((1 - α) / α) * (renyiCapacity (ENNReal.ofReal α) W - R)
      ≤ ((1 - α) / α) * max 0 (Real.log (Fintype.card X) - R) :=
        mul_le_mul_of_nonneg_left hdiff_le hcoeff_nn
    _ ≤ 1 * max 0 (Real.log (Fintype.card X) - R) :=
        mul_le_mul_of_nonneg_right hcoeff_le1 (le_max_left 0 _)
    _ = max 0 (Real.log (Fintype.card X) - R) := one_mul _

private lemma bddAbove_strongConverseExponent {X Y : Type*} [Finite X] [Finite Y]
    (R : ℝ) (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun α : {α : ℝ // 1 < α} ↦
      ((α.1 - 1) / α.1) * (R - renyiCapacity (ENNReal.ofReal α.1) W)) := by
  refine ⟨max 0 R, ?_⟩
  rintro _ ⟨⟨α, hα⟩, rfl⟩
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hcoeff_nn : 0 ≤ (α - 1) / α := div_nonneg (sub_nonneg.2 hα.le) hα_pos.le
  have hcoeff_le1 : (α - 1) / α ≤ 1 := by
    rw [div_le_one hα_pos]
    linarith
  have hdiff_le : R - renyiCapacity (ENNReal.ofReal α) W ≤ max 0 R :=
    (sub_le_self R (renyiCapacity_nonneg _ W)).trans (le_max_right 0 R)
  calc ((α - 1) / α) * (R - renyiCapacity (ENNReal.ofReal α) W)
      ≤ ((α - 1) / α) * max 0 R :=
        mul_le_mul_of_nonneg_left hdiff_le hcoeff_nn
    _ ≤ 1 * max 0 R :=
        mul_le_mul_of_nonneg_right hcoeff_le1 (le_max_left 0 R)
    _ = max 0 R := one_mul _

/-- **Monotonicity of the rate–reliability error exponent curves** (Corollary 1,
`\eqref{eq:cor-curves}`): if `W'` is non-signaling simulable from `W`, then
at every rate $R \in \mathbb{R}$ (in particular every $R \ge 0$),
$$E_{\mathrm{r}}(R, W') \le E_{\mathrm{r}}(R, W), \qquad
  E_{\mathrm{sp}}(R, W') \le E_{\mathrm{sp}}(R, W), \qquad
  E_{\mathrm{sc}}(R, W') \ge E_{\mathrm{sc}}(R, W).$$ -/
theorem exponent_curves_monotone_of_nonSignalingSimulable {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Nonempty Y]
    {W' : DiscreteChannel X' Y'} {W : DiscreteChannel X Y}
    (h : NonSignalingSimulable W' W) (R : ℝ) :
    randomCodingExponent R W' ≤ randomCodingExponent R W ∧
      spherePackingExponent R W' ≤ spherePackingExponent R W ∧
      strongConverseExponent R W ≤ strongConverseExponent R W' := by
  let _ : Nonempty {α : ℝ // (1 / 2 : ℝ) ≤ α ∧ α < 1} := ⟨⟨1 / 2, le_rfl, by norm_num⟩⟩
  let _ : Nonempty {α : ℝ // 1 < α} := ⟨⟨2, by norm_num⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [randomCodingExponent_def, randomCodingExponent_def]
    refine ciSup_le fun α ↦ ?_
    have hα_pos : 0 < α.1 := by linarith [α.2.1]
    have hcoeff_nn : 0 ≤ (1 - α.1) / α.1 := div_nonneg (sub_nonneg.2 α.2.2.le) hα_pos.le
    have hterm : ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W' - R) ≤
        ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right (renyiCapacity_le_of_nonSignalingSimulable h _) R) hcoeff_nn
    exact hterm.trans (le_ciSup (bddAbove_randomCodingExponent R W) α)
  · rw [spherePackingExponent_def, spherePackingExponent_def]
    dsimp only
    let S' : Set ℝ := Set.range fun α : {α : ℝ // 0 < α ∧ α < 1} ↦
      ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W' - R)
    let S : Set ℝ := Set.range fun α : {α : ℝ // 0 < α ∧ α < 1} ↦
      ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R)
    have hpt : ∀ α : {α : ℝ // 0 < α ∧ α < 1},
        ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W' - R) ≤
          ((1 - α.1) / α.1) * (renyiCapacity (ENNReal.ofReal α.1) W - R) := fun α ↦ by
      have hcoeff_nn : 0 ≤ (1 - α.1) / α.1 := div_nonneg (sub_nonneg.2 α.2.2.le) α.2.1.le
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_right (renyiCapacity_le_of_nonSignalingSimulable h _) R) hcoeff_nn
    by_cases hbdd : BddAbove S
    · have hbdd' : BddAbove S' := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨M, ?_⟩
        rintro _ ⟨α, rfl⟩
        exact (hpt α).trans (hM ⟨α, rfl⟩)
      rw [ite_eq_left hbdd', ite_eq_left hbdd, WithTop.coe_le_coe]
      let α₀ : {α : ℝ // 0 < α ∧ α < 1} := ⟨1 / 2, by norm_num, by norm_num⟩
      refine csSup_le ⟨_, ⟨α₀, rfl⟩⟩ ?_
      rintro _ ⟨α, rfl⟩
      exact (hpt α).trans (le_csSup hbdd ⟨α, rfl⟩)
    · rw [ite_eq_right hbdd]
      exact le_top
  · rw [strongConverseExponent_def, strongConverseExponent_def]
    refine ciSup_le fun α ↦ ?_
    have hα_pos : 0 < α.1 := zero_lt_one.trans α.2
    have hcoeff_nn : 0 ≤ (α.1 - 1) / α.1 := div_nonneg (sub_nonneg.2 α.2.le) hα_pos.le
    have hterm : ((α.1 - 1) / α.1) * (R - renyiCapacity (ENNReal.ofReal α.1) W) ≤
        ((α.1 - 1) / α.1) * (R - renyiCapacity (ENNReal.ofReal α.1) W') :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_left (renyiCapacity_le_of_nonSignalingSimulable h _) R) hcoeff_nn
    exact hterm.trans (le_ciSup (bddAbove_strongConverseExponent R W') α)

end ErrorExponents

/-! ### Section 4.2: Strong converse for non-signaling assisted codes -/

section NonSignalingStrongConverse

/-- A **non-signaling assisted $(n, M)$ code** for a discrete channel `W : DiscreteChannel X Y`
is a non-signaling box simulating an effective $M$-ary identity-like channel $W'$ on
$\mathrm{Fin}\, M$ from the $n$-fold memoryless product channel $W^{\otimes n}$. -/
abbrev NonSignalingAssistedCode (X Y : Type*) [Fintype X] [Fintype Y] (n M : ℕ) :=
  NonSignalingBox (Fin n → X) (Fin n → Y) (Fin M) (Fin M)

/-- Average success probability $1 - \bar\varepsilon(W') = \frac{1}{M} \sum_{m=1}^M W'(m \mid m)$
of a non-signaling assisted $(n, M)$ code (`\eqref{eq:code-success}`). -/
def nsCodeAvgSuccess {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] {n M : ℕ}
    (W : DiscreteChannel X Y) (B : NonSignalingAssistedCode X Y n M) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (B.simulatedChannel (dmcExtend n W) m m).toReal

/-- Definitional unfolding of `nsCodeAvgSuccess`. -/
lemma nsCodeAvgSuccess_def {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] {n M : ℕ}
    (W : DiscreteChannel X Y) (B : NonSignalingAssistedCode X Y n M) :
    nsCodeAvgSuccess W B =
      (1 / (M : ℝ)) * ∑ m : Fin M, (B.simulatedChannel (dmcExtend n W) m m).toReal := rfl

/-- Nonnegativity of `nsCodeAvgSuccess`. -/
theorem nsCodeAvgSuccess_nonneg {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] {n M : ℕ}
    (W : DiscreteChannel X Y) (B : NonSignalingAssistedCode X Y n M) :
    0 ≤ nsCodeAvgSuccess W B :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- **Finite-blocklength strong converse bound for non-signaling assisted codes**
(Corollary 2, `\eqref{eq:prop-sc}`): for every non-signaling assisted
$(n, M, \bar\varepsilon)$ code $W'$ for $W$ ($M \ge 1$) and every $\alpha > 1$,
$$1 - \bar\varepsilon(W') \le
  \exp\Big(-\frac{\alpha - 1}{\alpha}\bigl(\log M - n\, R_\alpha(W)\bigr)\Big).$$ -/
theorem nonSignaling_strong_converse_of_one_lt {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    {n M : ℕ} [NeZero M] (W : DiscreteChannel X Y)
    (B : NonSignalingAssistedCode X Y n M) {α : ℝ} (hα : 1 < α) :
    nsCodeAvgSuccess W B ≤
      Real.exp (-((α - 1) / α) * (Real.log M - (n : ℝ) * renyiCapacity (ENNReal.ofReal α) W)) := by
  let W' : DiscreteChannel (Fin M) (Fin M) := B.simulatedChannel (dmcExtend n W)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hpref_pos : 0 < α / (α - 1) := div_pos hα_pos hα1_pos
  rcases (nsCodeAvgSuccess_nonneg W B).eq_or_lt with hzero | hsucc_pos
  · rw [← hzero]
    exact (Real.exp_pos _).le
  have hsim : NonSignalingSimulable W' (dmcExtend n W) := ⟨B, rfl⟩
  have hcap_le : renyiCapacity (ENNReal.ofReal α) W' ≤
      (n : ℝ) * renyiCapacity (ENNReal.ofReal α) W := by
    calc renyiCapacity (ENNReal.ofReal α) W'
        ≤ renyiCapacity (ENNReal.ofReal α) (dmcExtend n W) :=
          renyiCapacity_le_of_nonSignalingSimulable hsim (ENNReal.ofReal α)
      _ = (n : ℝ) * renyiCapacity (ENNReal.ofReal α) W :=
          renyiCapacity_dmcExtend n (ENNReal.ofReal α) W
  let UM : PMF (Fin M) := PMF.uniformFintype (Fin M)
  have hUM_apply : ∀ m : Fin M, (UM m).toReal = 1 / (M : ℝ) := fun m ↦ by
    simp [UM, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hZ_ge : (M : ℝ) ^ (-(1 / α)) * ∑ m : Fin M, (W' m m).toReal ≤
      sibsonPartitionSum α UM W' := by
    rw [sibsonPartitionSum_def]
    have hdiag : ∀ y' : Fin M,
        ((1 / (M : ℝ)) * (W' y' y').toReal ^ α) ^ α⁻¹ ≤
          (∑ x' : Fin M, (UM x').toReal * (W' x' y').toReal ^ α) ^ α⁻¹ := by
      intro y'
      refine Real.rpow_le_rpow (by positivity) ?_ (inv_nonneg.2 hα_pos.le)
      have hterm : (1 / (M : ℝ)) * (W' y' y').toReal ^ α =
          (UM y').toReal * (W' y' y').toReal ^ α := by rw [hUM_apply]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun x' : Fin M ↦ (UM x').toReal * (W' x' y').toReal ^ α)
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg ENNReal.toReal_nonneg α))
        (Finset.mem_univ y')
    have hterm_eq : ∀ y' : Fin M,
        ((1 / (M : ℝ)) * (W' y' y').toReal ^ α) ^ α⁻¹ =
          (M : ℝ) ^ (-(1 / α)) * (W' y' y').toReal := by
      intro y'
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg α),
        ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one,
        one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hM_pos.le, neg_one_mul, one_div]
    calc (M : ℝ) ^ (-(1 / α)) * ∑ m : Fin M, (W' m m).toReal
        = ∑ m : Fin M, (M : ℝ) ^ (-(1 / α)) * (W' m m).toReal := Finset.mul_sum _ _ _
      _ = ∑ m : Fin M, ((1 / (M : ℝ)) * (W' m m).toReal ^ α) ^ α⁻¹ :=
          Finset.sum_congr rfl fun m _ ↦ (hterm_eq m).symm
      _ ≤ ∑ y' : Fin M, (∑ x' : Fin M, (UM x').toReal * (W' x' y').toReal ^ α) ^ α⁻¹ :=
          Finset.sum_le_sum fun m _ ↦ hdiag m
  have hsum_eq : ∑ m : Fin M, (W' m m).toReal = (M : ℝ) * nsCodeAvgSuccess W B := by
    rw [nsCodeAvgSuccess_def]
    have hne : (M : ℝ) ≠ 0 := hM_pos.ne'
    field_simp [hne]
    rfl
  have hprod_pos : 0 < (M : ℝ) ^ (-(1 / α)) * ((M : ℝ) * nsCodeAvgSuccess W B) :=
    mul_pos (Real.rpow_pos_of_pos hM_pos _) (mul_pos hM_pos hsucc_pos)
  have hI_ge : Real.log M + (α / (α - 1)) * Real.log (nsCodeAvgSuccess W B) ≤
      channelSibsonMutualInfo (ENNReal.ofReal α) UM W' := by
    rw [channelSibsonMutualInfo_ofReal_eq hα_pos hα.ne']
    have hlog_le := Real.log_le_log hprod_pos (hsum_eq ▸ hZ_ge)
    rw [Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne' (mul_pos hM_pos hsucc_pos).ne',
      Real.log_rpow hM_pos, Real.log_mul hM_pos.ne' hsucc_pos.ne'] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le hpref_pos.le
    refine (le_of_eq ?_).trans hmul
    have h1 : α ≠ 0 := hα_pos.ne'
    have h2 : α - 1 ≠ 0 := hα1_pos.ne'
    field_simp [h1, h2]
    ring
  have hchain : Real.log M + (α / (α - 1)) * Real.log (nsCodeAvgSuccess W B) ≤
      (n : ℝ) * renyiCapacity (ENNReal.ofReal α) W :=
    hI_ge.trans ((channelSibsonMutualInfo_le_renyiCapacity _ UM W').trans hcap_le)
  have hlog_succ : Real.log (nsCodeAvgSuccess W B) ≤
      -((α - 1) / α) * (Real.log M - (n : ℝ) * renyiCapacity (ENNReal.ofReal α) W) := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (α / (α - 1)) * Real.log (nsCodeAvgSuccess W B) ≤
        (n : ℝ) * renyiCapacity (ENNReal.ofReal α) W - Real.log M by linarith)
      (div_nonneg hα1_pos.le hα_pos.le)
    have h1 : α ≠ 0 := hα_pos.ne'
    have h2 : α - 1 ≠ 0 := hα1_pos.ne'
    have hcancel : (α - 1) / α * (α / (α - 1)) = 1 := by field_simp [h1, h2]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    linarith
  rw [← Real.exp_log hsucc_pos, Real.exp_le_exp]
  exact hlog_succ

/-- **Strong converse exponent bound for non-signaling assisted codes**
(Corollary 2, `\eqref{eq:prop-sc-exp}`): for every non-signaling assisted
$(n, M, \bar\varepsilon)$ code $W'$ for $W$ ($n \ge 1$, $M \ge 1$) with rate
$R = \frac{1}{n}\log M$,
$$1 - \bar\varepsilon(W') \le \exp\bigl(-n\, E_{\mathrm{sc}}(R, W)\bigr).$$ -/
theorem nonSignaling_strong_converse_exponent {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    {n M : ℕ} [NeZero n] [NeZero M] (W : DiscreteChannel X Y)
    (B : NonSignalingAssistedCode X Y n M) :
    nsCodeAvgSuccess W B ≤
      Real.exp (-(n : ℝ) * strongConverseExponent (Real.log M / (n : ℝ)) W) := by
  rcases (nsCodeAvgSuccess_nonneg W B).eq_or_lt with hzero | hsucc_pos
  · rw [← hzero]
    exact (Real.exp_pos _).le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [← Real.exp_log hsucc_pos, Real.exp_le_exp]
  have hle_sup : (n : ℝ) * strongConverseExponent (Real.log M / (n : ℝ)) W ≤
      -Real.log (nsCodeAvgSuccess W B) := by
    rw [strongConverseExponent_def, ← le_div_iff₀' hn_pos]
    refine ciSup_le fun α ↦ ?_
    rw [le_div_iff₀' hn_pos]
    have hα_pos : 0 < α.1 := zero_lt_one.trans α.2
    have h1 : α.1 ≠ 0 := hα_pos.ne'
    have h2 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsc := nonSignaling_strong_converse_of_one_lt W B α.2
    rw [← Real.exp_log hsucc_pos, Real.exp_le_exp] at hsc
    have hmul_eq : (n : ℝ) * (((α.1 - 1) / α.1) *
        (Real.log M / (n : ℝ) - renyiCapacity (ENNReal.ofReal α.1) W)) =
        ((α.1 - 1) / α.1) * (Real.log M - (n : ℝ) * renyiCapacity (ENNReal.ofReal α.1) W) := by
      field_simp [h1, h2]
    linarith
  linarith

/-- **Order-$\infty$ closed-form strong converse bound for non-signaling assisted codes**
(Corollary 3, `\eqref{eq:sc-inf}`): for every non-signaling
assisted $(n, M, \bar\varepsilon)$ code $W'$ for $W$ ($M \ge 1$),
$$1 - \bar\varepsilon(W') \le \frac{1}{M}\Big(\sum_{y \in Y} \max_{x \in X} W(y \mid x)\Big)^n.$$ -/
theorem nonSignaling_strong_converse_top {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {n M : ℕ} [NeZero M] (W : DiscreteChannel X Y)
    (B : NonSignalingAssistedCode X Y n M) :
    nsCodeAvgSuccess W B ≤
      (1 / (M : ℝ)) *
        (∑ y : Y, Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ (W x y).toReal)) ^ n := by
  let W' : DiscreteChannel (Fin M) (Fin M) := B.simulatedChannel (dmcExtend n W)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  rcases (nsCodeAvgSuccess_nonneg W B).eq_or_lt with hzero | hsucc_pos
  · rw [← hzero]
    exact mul_nonneg (by positivity)
      (pow_nonneg (Finset.sum_nonneg fun y _ ↦
        ENNReal.toReal_nonneg.trans
          (Finset.le_sup' (fun x : X ↦ (W x y).toReal)
            (Finset.mem_univ (Classical.arbitrary X)))) n)
  have hsim : NonSignalingSimulable W' (dmcExtend n W) := ⟨B, rfl⟩
  have hcap_le : renyiCapacity ⊤ W' ≤ (n : ℝ) * renyiCapacity ⊤ W := by
    calc renyiCapacity ⊤ W'
        ≤ renyiCapacity ⊤ (dmcExtend n W) :=
          renyiCapacity_le_of_nonSignalingSimulable hsim ⊤
      _ = (n : ℝ) * renyiCapacity ⊤ W :=
          renyiCapacity_dmcExtend n ⊤ W
  have hsum_le : (M : ℝ) * nsCodeAvgSuccess W B ≤ colMaxSum W' := by
    rw [nsCodeAvgSuccess_def, colMaxSum_def]
    have hmul_eq : (M : ℝ) * ((1 / (M : ℝ)) * ∑ m : Fin M, (W' m m).toReal) =
        ∑ m : Fin M, (W' m m).toReal := by
      have hne : (M : ℝ) ≠ 0 := hM_pos.ne'
      field_simp [hne]
    rw [hmul_eq]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    exact Finset.le_sup' (fun x' : Fin M ↦ (W' x' m).toReal) (Finset.mem_univ m)
  have hlog_le : Real.log ((M : ℝ) * nsCodeAvgSuccess W B) ≤
      Real.log (colMaxSum W ^ n) := by
    calc Real.log ((M : ℝ) * nsCodeAvgSuccess W B)
        ≤ Real.log (colMaxSum W') := Real.log_le_log (mul_pos hM_pos hsucc_pos) hsum_le
      _ = renyiCapacity ⊤ W' := (renyiCapacity_top_eq_log_colMaxSum W').symm
      _ ≤ (n : ℝ) * renyiCapacity ⊤ W := hcap_le
      _ = (n : ℝ) * Real.log (colMaxSum W) := by rw [renyiCapacity_top_eq_log_colMaxSum]
      _ = Real.log (colMaxSum W ^ n) := (Real.log_pow (colMaxSum W) n).symm
  have hexp_le := (Real.log_le_log_iff (mul_pos hM_pos hsucc_pos)
    (pow_pos (colMaxSum_pos W) n)).1 hlog_le
  rw [colMaxSum_def] at hexp_le
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hM_pos]
  exact hexp_le

end NonSignalingStrongConverse

end Papers.arxiv_2609_34213

end
