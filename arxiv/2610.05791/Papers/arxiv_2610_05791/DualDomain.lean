module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamdi Joudeh, Vincent Y. F. Tan, "On the
   Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity",
   arXiv:2610.05791 (v1), https://arxiv.org/abs/2610.05791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05791.EndpointInterval
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Sion
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channel Capacity Positivity Threshold, Dual Representation, and Convexity of $K_{\mathrm{DK}}$

This module formalizes the Section I capacity positivity threshold and the complete Section II-A
dual-domain analysis from Hamdi Joudeh and Vincent Y. F. Tan,
*"On the Tightness of Omura's Strong Converse Exponent and Critical Rates Above Capacity"*
(`arXiv:2610.05791v1`):

- Section I (Positivity above capacity, `main.tex:121`):
  - `Papers.arxiv_2610_05791.exists_channelMutualInfoNat_eq_channelCapacityNat`:
    attainment of the natural-base channel capacity $C(W) = \max_P I(P, W)$.
  - `Papers.arxiv_2610_05791.dueckKornerExponent_eq_zero_iff`,
    `Papers.arxiv_2610_05791.dueckKornerExponent_pos_iff`,
    `Papers.arxiv_2610_05791.omuraExponent_eq_zero_iff`,
    `Papers.arxiv_2610_05791.omuraExponent_pos_iff`:
    $K_{\mathrm{DK}}(R) > 0 \iff R > C(W)$ and $K_{\mathrm{O}}(R) > 0 \iff R > C(W)$.
- Section II-A (Joint convexity and Sion minimax swap):
  - `Papers.arxiv_2610_05791.convexOn_jointTableCondKLDiv`:
    joint convexity of $J \mapsto D_{\mathrm{joint}}(J \Vert W)$ on `absContJointTableSet W`.
  - `Papers.arxiv_2610_05791.convexOn_jointTableCondKLDiv_add_mul_jointTableMutualInfo`:
    joint convexity of $D(V \Vert W \mid P) + \rho I(P, V)$ in $P \times V$ for every
    $\rho \in [-1, 0]$ (`main.tex:253`).
  - `Papers.arxiv_2610_05791.dueckKornerExponent_eq_sSup_sInf_dual`:
    minimax swap (`\label{eq:dual_maxmin}`, `main.tex:256`) via Sion's minimax theorem.
- Section II-A (Inner minimization, dual representation, and convexity of $K_{\mathrm{DK}}$):
  - `Papers.arxiv_2610_05791.sInf_condKLDivReal_add_mul_channelMutualInfoNat`:
    inner minimization identity (`\label{eq:inner_min}`, `main.tex:259-269`) for all
    $\rho \in [-1, 0]$:
    $\inf_{(P, V) \ll W} \{ D(V \Vert W \mid P) + \rho I(P, V) \} = \inf_P E_0(\rho, P)$.
  - `Papers.arxiv_2610_05791.dueckKornerExponent_eq_arimotoExponent`,
    `Papers.arxiv_2610_05791.exists_mem_Icc_arimoto_eq_dueckKornerExponent`:
    dual representation $K_{\mathrm{DK}}(R) = K_{\mathrm{A}}(R)$
    (`\label{eq:dual_representation}`, `main.tex:155, 269`) and attainment of the maximum over
    $\rho \in [-1, 0]$.
  - `Papers.arxiv_2610_05791.convexOn_dueckKornerExponent`:
    convexity of $R \mapsto K_{\mathrm{DK}}(R)$ (`main.tex:279, 470`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_05791

variable {X Y : Type*}

/-! ### Section I: Attainment of $C(W)$ and positivity above capacity -/

private lemma channelCapacityNat_bddAbove [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    BddAbove (Set.range fun P : PMF X ↦ channelMutualInfoNat P W) := by
  refine ⟨Real.log (Fintype.card X : ℝ), ?_⟩
  rintro _ ⟨P, rfl⟩
  exact channelMutualInfoNat_le_log_card_left P W

/-- For any input distribution `P : PMF X`, `channelMutualInfoNat P W ≤ channelCapacityNat W`. -/
theorem channelMutualInfoNat_le_channelCapacityNat [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (P : PMF X) :
    channelMutualInfoNat P W ≤ channelCapacityNat W := by
  rw [channelCapacityNat_def]
  exact le_csSup (channelCapacityNat_bddAbove W) ⟨P, rfl⟩

/-- Attainment of the natural-base channel capacity $C(W) = \max_P I(P, W)$ on a finite nonempty
input alphabet `X`. -/
theorem exists_channelMutualInfoNat_eq_channelCapacityNat [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ∃ P₀ : PMF X, channelMutualInfoNat P₀ W = channelCapacityNat W := by
  let S : Set (X → ℝ) := {p | (∀ x : X, 0 ≤ p x) ∧ (∑ x : X, p x) = 1}
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ x : X, {p : X → ℝ | 0 ≤ p x}) ∩ {p : X → ℝ | (∑ x : X, p x) = 1} := by
      ext p
      simp [S]
    rw [hS_eq]
    exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (show Continuous fun p : X → ℝ ↦ ∑ x : X, p x by fun_prop) continuous_const)
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : X ↦ Set.Icc (0 : ℝ) 1) := by
    intro p ⟨hp0, hp1⟩ x _
    refine ⟨hp0 x, ?_⟩
    rw [← hp1]
    exact Finset.single_le_sum (fun x' _ ↦ hp0 x') (Finset.mem_univ x)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hS_ne : S.Nonempty :=
    ⟨fun x ↦ (PMF.pure x₀ x).toReal,
      ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one (PMF.pure x₀)⟩⟩
  let toJ : (X → ℝ) → (X × Y → ℝ) := fun p q ↦ p q.1 * (W q.1 q.2).toReal
  have htoJ_cont : Continuous toJ :=
    continuous_pi fun q ↦ (continuous_apply q.1).mul continuous_const
  have hf_cont : Continuous (fun p : X → ℝ ↦ jointTableMutualInfo (toJ p)) :=
    continuous_jointTableMutualInfo.comp htoJ_cont
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hS_compact.exists_isMaxOn hS_ne hf_cont.continuousOn
  have hp₀_sum : ∑ x : X, ENNReal.ofReal (p₀ x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp₀_mem.1 x), hp₀_mem.2, ENNReal.ofReal_one]
  let P₀ : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (p₀ x)) hp₀_sum
  have hP₀_toReal : ∀ x : X, (P₀ x).toReal = p₀ x := fun x ↦
    ENNReal.toReal_ofReal (hp₀_mem.1 x)
  have hJ₀ : jointTable P₀ W = toJ p₀ := by
    ext ⟨x, y⟩
    rw [jointTable_apply, hP₀_toReal]
  refine ⟨P₀, le_antisymm (channelMutualInfoNat_le_channelCapacityNat W P₀) ?_⟩
  rw [channelCapacityNat_def]
  refine csSup_le ⟨channelMutualInfoNat P₀ W, ⟨P₀, rfl⟩⟩ ?_
  rintro _ ⟨P, rfl⟩
  have hP_mem : (fun x : X ↦ (P x).toReal) ∈ S :=
    ⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one P⟩
  have hJP : jointTable P W = toJ (fun x ↦ (P x).toReal) := by
    ext ⟨x, y⟩
    rw [jointTable_apply]
  have hle : jointTableMutualInfo (toJ (fun x ↦ (P x).toReal)) ≤ jointTableMutualInfo (toJ p₀) :=
    hp₀_max hP_mem
  rwa [← hJP, ← hJ₀, jointTableMutualInfo_jointTable, jointTableMutualInfo_jointTable] at hle

/-- If `IsCondAbsCont P V W` and `condKLDivReal P V W = 0`, then `(P, V)` and `(P, W)` induce the
same joint distribution and hence the same mutual information: `I(P, V) = I(P, W)`. -/
theorem channelMutualInfoNat_eq_of_condKLDivReal_eq_zero [Fintype X] [Fintype Y]
    {P : PMF X} {V W : DiscreteChannel X Y}
    (hA : IsCondAbsCont P V W) (h0 : condKLDivReal P V W = 0) :
    channelMutualInfoNat P V = channelMutualInfoNat P W := by
  have hterm_nn : ∀ x : X,
      0 ≤ (P x).toReal * discreteKLDiv (fun y ↦ (V x y).toReal) (fun y ↦ (W x y).toReal) := by
    intro x
    by_cases hPx : P x = 0
    · simp [hPx]
    · refine mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_nonneg
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
        (PMF.sum_toReal_eq_one (V x)) (PMF.sum_toReal_eq_one (W x)) fun y hWy ↦ ?_)
      have hWy0 : W x y = 0 :=
        (ENNReal.toReal_eq_zero_iff (W x y)).mp hWy |>.resolve_right ((W x).apply_ne_top y)
      have hVy0 : V x y = 0 := by
        by_contra hVy
        exact isCondAbsCont_iff.mp hA x y hPx hVy hWy0
      simp [hVy0]
  rw [condKLDivReal_def] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ hterm_nn x)).mp h0
  have hjoint : jointTable P V = jointTable P W := by
    ext ⟨x, y⟩
    rw [jointTable_apply, jointTable_apply]
    by_cases hPx : P x = 0
    · simp [hPx]
    · have hPx_pos : 0 < (P x).toReal := ENNReal.toReal_pos hPx (P.apply_ne_top x)
      have hkl0 : discreteKLDiv (fun y' ↦ (V x y').toReal) (fun y' ↦ (W x y').toReal) = 0 :=
        (mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left hPx_pos.ne'
      have hsupp : ∀ y' : Y, (W x y').toReal = 0 → (V x y').toReal = 0 := by
        intro y' hWy'
        have hWy0 : W x y' = 0 :=
          (ENNReal.toReal_eq_zero_iff (W x y')).mp hWy' |>.resolve_right ((W x).apply_ne_top y')
        have hVy0 : V x y' = 0 := by
          by_contra hVy
          exact isCondAbsCont_iff.mp hA x y' hPx hVy hWy0
        simp [hVy0]
      have hVx : V x = W x := (discreteKLDiv_toReal_eq_zero_iff hsupp).mp hkl0
      rw [hVx]
  rw [← jointTableMutualInfo_jointTable P V, ← jointTableMutualInfo_jointTable P W, hjoint]

/-- Zero characterization of `dueckKornerExponent W R`:
$K_{\mathrm{DK}}(R) = 0 \iff R \le C(W)$ (Section I, `main.tex:121`). -/
theorem dueckKornerExponent_eq_zero_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    dueckKornerExponent W R = 0 ↔ R ≤ channelCapacityNat W := by
  constructor
  · intro h0
    obtain ⟨P₀, V₀, hA₀, hmin⟩ := exists_dueckKornerObjReal_eq_dueckKornerExponent W R
    rw [h0, dueckKornerObjReal_def] at hmin
    have hkl_nn : 0 ≤ condKLDivReal P₀ V₀ W := condKLDivReal_nonneg hA₀
    have hmax_nn : 0 ≤ max 0 (R - channelMutualInfoNat P₀ V₀) := le_max_left 0 _
    have hkl0 : condKLDivReal P₀ V₀ W = 0 := by linarith
    have hmax0 : max 0 (R - channelMutualInfoNat P₀ V₀) = 0 := by linarith
    have hR_le : R ≤ channelMutualInfoNat P₀ V₀ := by
      have : R - channelMutualInfoNat P₀ V₀ ≤ 0 := by
        linarith [le_max_right (0 : ℝ) (R - channelMutualInfoNat P₀ V₀)]
      linarith
    rw [channelMutualInfoNat_eq_of_condKLDivReal_eq_zero hA₀ hkl0] at hR_le
    exact hR_le.trans (channelMutualInfoNat_le_channelCapacityNat W P₀)
  · intro hR
    obtain ⟨P₀, hP₀⟩ := exists_channelMutualInfoNat_eq_channelCapacityNat W
    refine le_antisymm ?_ (dueckKornerExponent_nonneg W R)
    have hle := dueckKornerExponent_le_dueckKornerObjReal R (isCondAbsCont_self P₀ W)
    rw [dueckKornerObjReal_self, hP₀, max_eq_left (sub_nonpos.mpr hR)] at hle
    exact hle

/-- Positivity threshold of Dueck and Körner's strong converse exponent:
$K_{\mathrm{DK}}(R) > 0 \iff R > C(W)$ (Section I, `main.tex:121`). -/
theorem dueckKornerExponent_pos_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    0 < dueckKornerExponent W R ↔ channelCapacityNat W < R := by
  have hnn : 0 ≤ dueckKornerExponent W R := dueckKornerExponent_nonneg W R
  rw [← not_le (a := R), ← dueckKornerExponent_eq_zero_iff W R]
  exact ⟨fun h h0 ↦ h.ne' h0, fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-- Zero characterization of Omura's strong converse exponent:
$K_{\mathrm{O}}(R) = 0 \iff R \le C(W)$ (Section I, `main.tex:121`). -/
theorem omuraExponent_eq_zero_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    omuraExponent W R = 0 ↔ R ≤ channelCapacityNat W := by
  constructor
  · intro h0
    have hDK_le : (dueckKornerExponent W R : EReal) ≤ 0 := by
      rw [← h0]
      exact dueckKornerExponent_le_omuraExponent W R
    have hDK0 : dueckKornerExponent W R = 0 :=
      le_antisymm (EReal.coe_le_coe_iff.mp hDK_le) (dueckKornerExponent_nonneg W R)
    exact (dueckKornerExponent_eq_zero_iff W R).mp hDK0
  · intro hR
    obtain ⟨P₀, hP₀⟩ := exists_channelMutualInfoNat_eq_channelCapacityNat W
    refine le_antisymm ?_ (omuraExponent_nonneg W R)
    have hle := omuraExponent_le_condKLDivReal W (hP₀.symm ▸ hR) (isCondAbsCont_self P₀ W)
    simpa [condKLDivReal_self] using hle

/-- **Section I positivity threshold** (`main.tex:121`):
Omura's strong converse exponent is strictly positive if and only if $R > C(W)$. -/
theorem omuraExponent_pos_iff [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    0 < omuraExponent W R ↔ channelCapacityNat W < R := by
  have hnn : 0 ≤ omuraExponent W R := omuraExponent_nonneg W R
  rw [← not_le (a := R), ← omuraExponent_eq_zero_iff W R]
  exact ⟨fun h h0 ↦ h.ne' h0, fun hne ↦ lt_of_le_of_ne hnn (Ne.symm hne)⟩

/-! ### Section II-A: Joint convexity of $D(V \Vert W \mid P) + \rho I(P, V)$ in $P \times V$ -/

/-- Two-term log-sum inequality for `a log(a / b)`: for nonnegative `a₀, a₁, b₀, b₁` and
`s, t ≥ 0` with `s + t = 1` and `(bᵢ = 0 → aᵢ = 0)`,
$$(s a_0 + t a_1) \log \frac{s a_0 + t a_1}{s b_0 + t b_1} \le
s a_0 \log \frac{a_0}{b_0} + t a_1 \log \frac{a_1}{b_1}.$$ -/
private lemma mul_log_div_convex_comb_le
    {a₀ a₁ b₀ b₁ s t : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (h₀ : b₀ = 0 → a₀ = 0) (h₁ : b₁ = 0 → a₁ = 0)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s * a₀ + t * a₁) * Real.log ((s * a₀ + t * a₁) / (s * b₀ + t * b₁)) ≤
      s * (a₀ * Real.log (a₀ / b₀)) + t * (a₁ * Real.log (a₁ / b₁)) := by
  by_cases hsb : s * b₀ + t * b₁ = 0
  · have hsb₀ : s * b₀ = 0 := by nlinarith
    have hsb₁ : t * b₁ = 0 := by nlinarith
    have hsa₀ : s * a₀ = 0 := by
      rcases mul_eq_zero.mp hsb₀ with rfl | hb0
      · simp
      · simp [h₀ hb0]
    have hsa₁ : t * a₁ = 0 := by
      rcases mul_eq_zero.mp hsb₁ with rfl | hb1
      · simp
      · simp [h₁ hb1]
    have hL : s * a₀ + t * a₁ = 0 := by linarith
    have hR0 : s * (a₀ * Real.log (a₀ / b₀)) = 0 := by
      calc s * (a₀ * Real.log (a₀ / b₀)) = (s * a₀) * Real.log (a₀ / b₀) := by ring
        _ = 0 := by rw [hsa₀, zero_mul]
    have hR1 : t * (a₁ * Real.log (a₁ / b₁)) = 0 := by
      calc t * (a₁ * Real.log (a₁ / b₁)) = (t * a₁) * Real.log (a₁ / b₁) := by ring
        _ = 0 := by rw [hsa₁, zero_mul]
    rw [hL, hR0, hR1, zero_mul, add_zero]
  · have hB_pos : 0 < s * b₀ + t * b₁ :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsb)
    by_cases hsb₀ : s * b₀ = 0
    · have hsa₀ : s * a₀ = 0 := by
        rcases mul_eq_zero.mp hsb₀ with rfl | hb0
        · simp
        · simp [h₀ hb0]
      have ht_pos : 0 < t := by
        by_contra ht0
        have ht0' : t = 0 := le_antisymm (not_lt.mp ht0) ht
        rw [ht0', zero_mul, hsb₀, add_zero] at hB_pos
        exact lt_irrefl 0 hB_pos
      have hR0 : s * (a₀ * Real.log (a₀ / b₀)) = 0 := by
        calc s * (a₀ * Real.log (a₀ / b₀)) = (s * a₀) * Real.log (a₀ / b₀) := by ring
          _ = 0 := by rw [hsa₀, zero_mul]
      rw [hsa₀, hsb₀, zero_add, zero_add, hR0, zero_add,
        mul_div_mul_left _ _ ht_pos.ne', mul_assoc]
    · by_cases hsb₁ : t * b₁ = 0
      · have hsa₁ : t * a₁ = 0 := by
          rcases mul_eq_zero.mp hsb₁ with rfl | hb1
          · simp
          · simp [h₁ hb1]
        have hs_pos : 0 < s := by
          by_contra hs0
          have hs0' : s = 0 := le_antisymm (not_lt.mp hs0) hs
          rw [hs0', zero_mul, hsb₁, add_zero] at hB_pos
          exact lt_irrefl 0 hB_pos
        have hR1 : t * (a₁ * Real.log (a₁ / b₁)) = 0 := by
          calc t * (a₁ * Real.log (a₁ / b₁)) = (t * a₁) * Real.log (a₁ / b₁) := by ring
            _ = 0 := by rw [hsa₁, zero_mul]
        rw [hsa₁, hsb₁, add_zero, add_zero, hR1, add_zero,
          mul_div_mul_left _ _ hs_pos.ne', mul_assoc]
      · have hsb₀_pos : 0 < s * b₀ := lt_of_le_of_ne (by positivity) (Ne.symm hsb₀)
        have hsb₁_pos : 0 < t * b₁ := lt_of_le_of_ne (by positivity) (Ne.symm hsb₁)
        have hb₀_pos : 0 < b₀ := pos_of_mul_pos_right hsb₀_pos hs
        have hb₁_pos : 0 < b₁ := pos_of_mul_pos_right hsb₁_pos ht
        set w₀ := (s * b₀) / (s * b₀ + t * b₁)
        set w₁ := (t * b₁) / (s * b₀ + t * b₁)
        have hw₀ : 0 ≤ w₀ := div_nonneg hsb₀_pos.le hB_pos.le
        have hw₁ : 0 ≤ w₁ := div_nonneg hsb₁_pos.le hB_pos.le
        have hw01 : w₀ + w₁ = 1 := by
          dsimp [w₀, w₁]
          rw [← add_div, div_self hB_pos.ne']
        have hconv := Real.convexOn_mul_log.2
          (show a₀ / b₀ ∈ Set.Ici (0 : ℝ) from div_nonneg ha₀ hb₀_pos.le)
          (show a₁ / b₁ ∈ Set.Ici (0 : ℝ) from div_nonneg ha₁ hb₁_pos.le)
          hw₀ hw₁ hw01
        have hcomb : w₀ * (a₀ / b₀) + w₁ * (a₁ / b₁) = (s * a₀ + t * a₁) / (s * b₀ + t * b₁) := by
          dsimp [w₀, w₁]
          field_simp [hb₀_pos.ne', hb₁_pos.ne', hB_pos.ne']
        dsimp only [smul_eq_mul] at hconv
        rw [hcomb] at hconv
        have hmul := mul_le_mul_of_nonneg_left hconv hB_pos.le
        have hL_eq :
            (s * b₀ + t * b₁) *
              ((s * a₀ + t * a₁) / (s * b₀ + t * b₁) *
                Real.log ((s * a₀ + t * a₁) / (s * b₀ + t * b₁))) =
              (s * a₀ + t * a₁) * Real.log ((s * a₀ + t * a₁) / (s * b₀ + t * b₁)) := by
          field_simp [hB_pos.ne']
        have hR_eq :
            (s * b₀ + t * b₁) *
              (w₀ * (a₀ / b₀ * Real.log (a₀ / b₀)) + w₁ * (a₁ / b₁ * Real.log (a₁ / b₁))) =
              s * (a₀ * Real.log (a₀ / b₀)) + t * (a₁ * Real.log (a₁ / b₁)) := by
          dsimp [w₀, w₁]
          field_simp [hb₀_pos.ne', hb₁_pos.ne', hB_pos.ne']
        linarith

/-- Rewriting `jointTableCondKLDiv W J` via `J(x, y) log(J(x, y) / J_X(x))` for nonnegative
joint tables `J`. -/
private lemma jointTableCondKLDiv_eq_sum_log_div [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {J : X × Y → ℝ} (hJ : ∀ p : X × Y, 0 ≤ J p) :
    jointTableCondKLDiv W J =
      (∑ x : X, ∑ y : Y, J (x, y) * Real.log (J (x, y) / (∑ y' : Y, J (x, y')))) -
        (∑ x : X, ∑ y : Y, J (x, y) * Real.log (W x y).toReal) := by
  rw [jointTableCondKLDiv_def, Fintype.sum_prod_type]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrow_nn : 0 ≤ ∑ y : Y, J (x, y) := Finset.sum_nonneg fun y _ ↦ hJ (x, y)
  by_cases hrow0 : (∑ y : Y, J (x, y)) = 0
  · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ hJ (x, y))).mp hrow0
    have hL : Real.negMulLog (∑ y : Y, J (x, y)) - ∑ y : Y, Real.negMulLog (J (x, y)) = 0 := by
      rw [hrow0, Real.negMulLog_zero, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun y _ ↦ by rw [hall0 y (Finset.mem_univ y), Real.negMulLog_zero]
    have hR : (∑ y : Y, J (x, y) * Real.log (J (x, y) / (∑ y' : Y, J (x, y')))) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by rw [hall0 y (Finset.mem_univ y), zero_mul]
    rw [hL, hR]
  · have hrow_pos : 0 < ∑ y : Y, J (x, y) := lt_of_le_of_ne hrow_nn (Ne.symm hrow0)
    have hpoint : ∀ y : Y,
        J (x, y) * Real.log (J (x, y) / (∑ y' : Y, J (x, y'))) =
          -Real.negMulLog (J (x, y)) - J (x, y) * Real.log (∑ y' : Y, J (x, y')) := by
      intro y
      by_cases hxy0 : J (x, y) = 0
      · simp [hxy0]
      · rw [Real.log_div hxy0 hrow_pos.ne', Real.negMulLog]
        ring
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      Real.negMulLog]
    ring

/-- Joint convexity of `jointTableCondKLDiv W` on `absContJointTableSet W`. -/
theorem convexOn_jointTableCondKLDiv [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ConvexOn ℝ (absContJointTableSet W) (jointTableCondKLDiv W) := by
  refine ⟨convex_absContJointTableSet W, fun J₀ hJ₀ J₁ hJ₁ s t hs ht hst ↦ ?_⟩
  have hJ₀_nn : ∀ p, 0 ≤ J₀ p := (mem_absContJointTableSet_iff.mp hJ₀).1
  have hJ₁_nn : ∀ p, 0 ≤ J₁ p := (mem_absContJointTableSet_iff.mp hJ₁).1
  have hcomb_nn : ∀ p, 0 ≤ (s • J₀ + t • J₁) p := fun p ↦ by
    change 0 ≤ s * J₀ p + t * J₁ p
    exact add_nonneg (mul_nonneg hs (hJ₀_nn p)) (mul_nonneg ht (hJ₁_nn p))
  rw [jointTableCondKLDiv_eq_sum_log_div W hcomb_nn,
    jointTableCondKLDiv_eq_sum_log_div W hJ₀_nn,
    jointTableCondKLDiv_eq_sum_log_div W hJ₁_nn]
  have hlin :
      (∑ x : X, ∑ y : Y, (s • J₀ + t • J₁) (x, y) * Real.log (W x y).toReal) =
        s * (∑ x : X, ∑ y : Y, J₀ (x, y) * Real.log (W x y).toReal) +
          t * (∑ x : X, ∑ y : Y, J₁ (x, y) * Real.log (W x y).toReal) := by
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have hlogsum :
      (∑ x : X, ∑ y : Y,
        (s • J₀ + t • J₁) (x, y) *
          Real.log ((s • J₀ + t • J₁) (x, y) / (∑ y' : Y, (s • J₀ + t • J₁) (x, y')))) ≤
        s * (∑ x : X, ∑ y : Y, J₀ (x, y) * Real.log (J₀ (x, y) / (∑ y' : Y, J₀ (x, y')))) +
          t * (∑ x : X, ∑ y : Y, J₁ (x, y) * Real.log (J₁ (x, y) / (∑ y' : Y, J₁ (x, y')))) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    have hrow : (∑ y' : Y, (s • J₀ + t • J₁) (x, y')) =
        s * (∑ y' : Y, J₀ (x, y')) + t * (∑ y' : Y, J₁ (x, y')) := by
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (s * J₀ (x, y) + t * J₁ (x, y)) *
        Real.log ((s * J₀ (x, y) + t * J₁ (x, y)) / (∑ y' : Y, (s • J₀ + t • J₁) (x, y'))) ≤ _
    rw [hrow]
    refine mul_log_div_convex_comb_le (hJ₀_nn (x, y)) (hJ₁_nn (x, y))
      (Finset.sum_nonneg fun y' _ ↦ hJ₀_nn (x, y'))
      (Finset.sum_nonneg fun y' _ ↦ hJ₁_nn (x, y'))
      (fun h0 ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ ↦ hJ₀_nn (x, y'))).mp h0 y
        (Finset.mem_univ y))
      (fun h1 ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ ↦ hJ₁_nn (x, y'))).mp h1 y
        (Finset.mem_univ y))
      hs ht hst
  dsimp only [smul_eq_mul]
  linarith

/-- **Section II-A joint convexity** (`main.tex:253`):
for every $\rho \in [-1, 0]$, the functional
$J \mapsto D_{\mathrm{joint}}(J \Vert W) + \rho I_{\mathrm{joint}}(J)$ is convex on
`absContJointTableSet W`. -/
theorem convexOn_jointTableCondKLDiv_add_mul_jointTableMutualInfo [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 0) :
    ConvexOn ℝ (absContJointTableSet W)
      (fun J ↦ jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) := by
  refine ⟨convex_absContJointTableSet W, fun J₀ hJ₀ J₁ hJ₁ s t hs ht hst ↦ ?_⟩
  have hD := convexOn_jointTableCondKLDiv W |>.2 hJ₀ hJ₁ hs ht hst
  have hs_eq : s = 1 - t := by linarith
  have hsub := jointTableCondKLDiv_sub_jointTableMutualInfo_convex_comb_le W
    (mem_absContJointTableSet_iff.mp hJ₀).1 (mem_absContJointTableSet_iff.mp hJ₁).1
    ht (by linarith : t ≤ 1)
  dsimp only [smul_eq_mul] at hD ⊢
  have hdecomp : ∀ J : X × Y → ℝ,
      jointTableCondKLDiv W J + ρ * jointTableMutualInfo J =
        (1 + ρ) * jointTableCondKLDiv W J +
          (-ρ) * (jointTableCondKLDiv W J - jointTableMutualInfo J) := fun J ↦ by ring
  have h1ρ : 0 ≤ 1 + ρ := by linarith [hρ.1]
  have hnρ : 0 ≤ -ρ := by linarith [hρ.2]
  have hcomb_eq : s • J₀ + t • J₁ = fun p ↦ (1 - t) * J₀ p + t * J₁ p := by
    ext p
    simp [hs_eq]
  have hsub' :
      jointTableCondKLDiv W (s • J₀ + t • J₁) - jointTableMutualInfo (s • J₀ + t • J₁) ≤
        s * (jointTableCondKLDiv W J₀ - jointTableMutualInfo J₀) +
          t * (jointTableCondKLDiv W J₁ - jointTableMutualInfo J₁) := by
    rw [hcomb_eq, hs_eq]
    exact hsub
  rw [hdecomp (s • J₀ + t • J₁), hdecomp J₀, hdecomp J₁]
  nlinarith

/-! ### Section II-A: Minimax swap via Sion's minimax theorem -/

/-- **Section II-A minimax swap** (`\label{eq:dual_maxmin}`, `main.tex:256`):
for every rate $R \in \mathbb{R}$,
$$K_{\mathrm{DK}}(R) = \max_{\rho \in [-1, 0]} \Bigl\{ -\rho R +
\min_{(P, V) \ll W} \bigl( D(V \Vert W \mid P) + \rho I(P, V) \bigr) \Bigr\},$$
and the outer maximum over $\rho \in [-1, 0]$ is attained. -/
theorem dueckKornerExponent_eq_sSup_sInf_dual [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    dueckKornerExponent W R =
      sSup ((fun ρ : ℝ ↦
        -ρ * R + sInf ((fun J : X × Y → ℝ ↦
          jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) '' absContJointTableSet W)) ''
        Set.Icc (-1 : ℝ) 0) ∧
      ∃ ρ₀ ∈ Set.Icc (-1 : ℝ) 0,
        dueckKornerExponent W R =
          -ρ₀ * R + sInf ((fun J : X × Y → ℝ ↦
            jointTableCondKLDiv W J + ρ₀ * jointTableMutualInfo J) '' absContJointTableSet W) := by
  let S : Set (X × Y → ℝ) := absContJointTableSet W
  let T : Set ℝ := Set.Icc (-1 : ℝ) 0
  let f : (X × Y → ℝ) → ℝ → ℝ := fun J ρ ↦
    jointTableCondKLDiv W J + ρ * (jointTableMutualInfo J - R)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hS_ne : S.Nonempty :=
    ⟨jointTable (PMF.pure x₀) W,
      jointTable_mem_absContJointTableSet (isCondAbsCont_self (PMF.pure x₀) W)⟩
  have hS_conv : Convex ℝ S := convex_absContJointTableSet W
  have hS_comp : IsCompact S := isCompact_absContJointTableSet W
  have hT_ne : T.Nonempty := ⟨0, by norm_num, le_rfl⟩
  have hT_conv : Convex ℝ T := convex_Icc (-1 : ℝ) 0
  have hT_comp : IsCompact T := isCompact_Icc
  have hf_lsc : ∀ ρ ∈ T, LowerSemicontinuousOn (fun J ↦ f J ρ) S := fun ρ _ ↦ by
    have hcont : Continuous (fun J ↦ f J ρ) :=
      (continuous_jointTableCondKLDiv W).add
        (continuous_const.mul (continuous_jointTableMutualInfo.sub continuous_const))
    exact hcont.lowerSemicontinuous.lowerSemicontinuousOn S
  have hf_qconv : ∀ ρ ∈ T, QuasiconvexOn ℝ S (fun J ↦ f J ρ) := fun ρ hρ ↦ by
    have hbase := convexOn_jointTableCondKLDiv_add_mul_jointTableMutualInfo W hρ
    have hconv : ConvexOn ℝ S (fun J ↦ f J ρ) := by
      refine ⟨hS_conv, fun J₀ hJ₀ J₁ hJ₁ s t hs ht hst ↦ ?_⟩
      have hle := hbase.2 hJ₀ hJ₁ hs ht hst
      dsimp only [f, smul_eq_mul] at hle ⊢
      have hconst : (s + t) * (ρ * R) = ρ * R := by rw [hst, one_mul]
      linarith
    exact hconv.quasiconvexOn
  have hf_usc : ∀ J ∈ S, UpperSemicontinuousOn (fun ρ ↦ f J ρ) T := fun J _ ↦ by
    have hcont : Continuous (fun ρ ↦ f J ρ) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact hcont.upperSemicontinuous.upperSemicontinuousOn T
  have hf_qconc : ∀ J ∈ S, QuasiconcaveOn ℝ T (fun ρ ↦ f J ρ) := fun J _ ↦ by
    have hconc : ConcaveOn ℝ T (fun ρ ↦ f J ρ) := by
      refine ⟨hT_conv, fun ρ₀ _ ρ₁ _ s t _ _ hst ↦ ?_⟩
      dsimp only [f, smul_eq_mul]
      have hEq :
          jointTableCondKLDiv W J + (s * ρ₀ + t * ρ₁) * (jointTableMutualInfo J - R) =
            s * (jointTableCondKLDiv W J + ρ₀ * (jointTableMutualInfo J - R)) +
              t * (jointTableCondKLDiv W J + ρ₁ * (jointTableMutualInfo J - R)) := by
        calc
          jointTableCondKLDiv W J + (s * ρ₀ + t * ρ₁) * (jointTableMutualInfo J - R)
            = (s + t) * jointTableCondKLDiv W J +
                (s * ρ₀ + t * ρ₁) * (jointTableMutualInfo J - R) := by rw [hst, one_mul]
          _ = _ := by ring
      exact hEq.ge
    exact hconc.quasiconcaveOn
  obtain ⟨J₀, hJ₀_S, ρ₀, hρ₀_T, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn' (ne_X := hS_ne) (cX := hS_conv) (kX := hS_comp)
      (hfy := hf_lsc) (hfy' := hf_qconv) (cY := hT_conv) (ne_Y := hT_ne) (kY := hT_comp)
      (hfx := hf_usc) (hfx' := hf_qconc)
  have hinner : ∀ ρ : ℝ,
      sInf ((fun J ↦ f J ρ) '' S) =
        -ρ * R + sInf ((fun J ↦ jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) '' S) := by
    intro ρ
    have hcont : Continuous (fun J ↦ jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) :=
      (continuous_jointTableCondKLDiv W).add (continuous_const.mul continuous_jointTableMutualInfo)
    obtain ⟨Jρ, hJρ_S, hJρ_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    have hEq1 : sInf ((fun J ↦ jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) '' S) =
        jointTableCondKLDiv W Jρ + ρ * jointTableMutualInfo Jρ :=
      IsLeast.csInf_eq ⟨⟨Jρ, hJρ_S, rfl⟩, by
        rintro _ ⟨J, hJ, rfl⟩
        exact isMinOn_iff.mp hJρ_min J hJ⟩
    have hEq2 : sInf ((fun J ↦ f J ρ) '' S) = f Jρ ρ := by
      refine IsLeast.csInf_eq ⟨⟨Jρ, hJρ_S, rfl⟩, ?_⟩
      rintro _ ⟨J, hJ, rfl⟩
      have hle : jointTableCondKLDiv W Jρ + ρ * jointTableMutualInfo Jρ ≤
          jointTableCondKLDiv W J + ρ * jointTableMutualInfo J :=
        isMinOn_iff.mp hJρ_min J hJ
      dsimp only [f] at *
      linarith
    rw [hEq1, hEq2]
    dsimp only [f]
    ring
  have hsup_J : ∀ J ∈ S, sSup ((fun ρ ↦ f J ρ) '' T) =
      jointTableCondKLDiv W J + max 0 (R - jointTableMutualInfo J) := by
    intro J _
    rw [max_zero_eq_sSup_Icc]
    have hfun : (fun ρ : ℝ ↦ -ρ * (R - jointTableMutualInfo J)) =
        fun ρ : ℝ ↦ ρ * (jointTableMutualInfo J - R) := by
      funext ρ
      ring
    rw [hfun]
    have hcont : Continuous (fun ρ : ℝ ↦ ρ * (jointTableMutualInfo J - R)) :=
      continuous_id.mul continuous_const
    obtain ⟨ρm, hρm_T, hρm_max⟩ := hT_comp.exists_isMaxOn hT_ne hcont.continuousOn
    have h1 : sSup ((fun ρ : ℝ ↦ ρ * (jointTableMutualInfo J - R)) '' T) =
        ρm * (jointTableMutualInfo J - R) :=
      IsGreatest.csSup_eq ⟨⟨ρm, hρm_T, rfl⟩, by
        rintro _ ⟨ρ, hρ, rfl⟩
        exact isMaxOn_iff.mp hρm_max ρ hρ⟩
    have h2 : sSup ((fun ρ : ℝ ↦ f J ρ) '' T) = f J ρm := by
      refine IsGreatest.csSup_eq ⟨⟨ρm, hρm_T, rfl⟩, ?_⟩
      rintro _ ⟨ρ, hρ, rfl⟩
      have hle : ρ * (jointTableMutualInfo J - R) ≤ ρm * (jointTableMutualInfo J - R) :=
        isMaxOn_iff.mp hρm_max ρ hρ
      dsimp only [f] at *
      linarith
    rw [h1, h2]
  have hDK_eq_f : dueckKornerExponent W R = f J₀ ρ₀ := by
    apply le_antisymm
    · have hJ₀_im : J₀ ∈ (fun PV : PMF X × DiscreteChannel X Y ↦ jointTable PV.1 PV.2) ''
          {PV | IsCondAbsCont PV.1 PV.2 W} := by
        rwa [image_jointTable_isCondAbsCont W]
      rcases hJ₀_im with ⟨⟨P₀, V₀⟩, hA₀, hJV₀⟩
      dsimp only at hA₀ hJV₀
      have hle := dueckKornerExponent_le_dueckKornerObjReal R hA₀
      rw [dueckKornerObjReal_def, ← jointTableCondKLDiv_jointTable hA₀,
        ← jointTableMutualInfo_jointTable, hJV₀, ← hsup_J J₀ hJ₀_S] at hle
      refine hle.trans ?_
      refine csSup_le ⟨f J₀ ρ₀, ⟨ρ₀, hρ₀_T, rfl⟩⟩ ?_
      rintro _ ⟨ρ, hρ, rfl⟩
      exact hsaddle J₀ hJ₀_S ρ hρ
    · obtain ⟨P₁, V₁, hA₁, hDK₁⟩ := exists_dueckKornerObjReal_eq_dueckKornerExponent W R
      rw [← hDK₁, dueckKornerObjReal_def, ← jointTableCondKLDiv_jointTable hA₁,
        ← jointTableMutualInfo_jointTable,
        ← hsup_J (jointTable P₁ V₁) (jointTable_mem_absContJointTableSet hA₁)]
      have hle1 : f J₀ ρ₀ ≤ f (jointTable P₁ V₁) ρ₀ :=
        hsaddle (jointTable P₁ V₁) (jointTable_mem_absContJointTableSet hA₁) ρ₀ hρ₀_T
      have hbdd : BddAbove ((fun ρ ↦ f (jointTable P₁ V₁) ρ) '' T) := by
        have hcont : Continuous (fun ρ ↦ f (jointTable P₁ V₁) ρ) :=
          continuous_const.add (continuous_id.mul continuous_const)
        exact (hT_comp.image hcont).bddAbove
      exact hle1.trans (le_csSup hbdd ⟨ρ₀, hρ₀_T, rfl⟩)
  have hinf_at_ρ₀ : sInf ((fun J ↦ f J ρ₀) '' S) = f J₀ ρ₀ :=
    IsLeast.csInf_eq ⟨⟨J₀, hJ₀_S, rfl⟩, by
      rintro _ ⟨J, hJ, rfl⟩
      exact hsaddle J hJ ρ₀ hρ₀_T⟩
  have hinf_le : ∀ ρ ∈ T, sInf ((fun J ↦ f J ρ) '' S) ≤ f J₀ ρ₀ := fun ρ hρ ↦ by
    have hcont : Continuous (fun J ↦ f J ρ) :=
      (continuous_jointTableCondKLDiv W).add
        (continuous_const.mul (continuous_jointTableMutualInfo.sub continuous_const))
    have hbdd : BddBelow ((fun J ↦ f J ρ) '' S) := (hS_comp.image hcont).bddBelow
    exact (csInf_le hbdd ⟨J₀, hJ₀_S, rfl⟩).trans (hsaddle J₀ hJ₀_S ρ hρ)
  refine ⟨?_, ⟨ρ₀, hρ₀_T, ?_⟩⟩
  · rw [hDK_eq_f]
    refine (IsGreatest.csSup_eq ?_).symm
    refine ⟨⟨ρ₀, hρ₀_T, ?_⟩, ?_⟩
    · dsimp only
      rw [← hinner ρ₀, hinf_at_ρ₀]
    · rintro _ ⟨ρ, hρ, rfl⟩
      dsimp only
      rw [← hinner ρ]
      exact hinf_le ρ hρ
  · rw [hDK_eq_f, ← hinner ρ₀, hinf_at_ρ₀]

/-! ### Section II-A: Inner minimization for all $\rho \in [-1, 0]$ -/

/-- At $\rho = 0$, `gallagerE0 W 0 P = 0` for every input distribution `P`. -/
@[simp]
theorem gallagerE0_zero [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) (P : PMF X) :
    gallagerE0 W 0 P = 0 := by
  rw [gallagerE0_def]
  have h0 : (0 : ℝ) ≠ -1 := by norm_num
  simp only [h0, ↓reduceIte, add_zero, div_one, Real.rpow_one]
  have hsum : (∑ y : Y, ∑ x : X, (P x).toReal * (W x y).toReal) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
  rw [hsum, Real.log_one, neg_zero]

/-- For $\rho \in (-1, 0)$, the inner tilted expression
$Z(\rho, P) := \sum_y (\sum_x P(x) W(y \mid x)^{1/(1+\rho)})^{1+\rho}$ is strictly positive. -/
private lemma gallagerSum_pos [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {ρ : ℝ} (hρ_gt : -1 < ρ) (P : PMF X) :
    0 < ∑ y : Y,
      (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  have hα : 0 < 1 + ρ := by linarith
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  obtain ⟨y₀, hy₀⟩ := (W x₀).support_nonempty
  have hPx₀ : 0 < (P x₀).toReal := ENNReal.toReal_pos hx₀ (P.apply_ne_top x₀)
  have hWy₀ : 0 < (W x₀ y₀).toReal := ENNReal.toReal_pos hy₀ ((W x₀).apply_ne_top y₀)
  have hinner : 0 < ∑ x : X, (P x).toReal * (W x y₀).toReal ^ (1 / (1 + ρ)) :=
    lt_of_lt_of_le (mul_pos hPx₀ (Real.rpow_pos_of_pos hWy₀ _))
      (Finset.single_le_sum
        (f := fun x : X ↦ (P x).toReal * (W x y₀).toReal ^ (1 / (1 + ρ)))
        (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Finset.mem_univ x₀))
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hinner _)
    (Finset.single_le_sum
      (f := fun y : Y ↦ (∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ))
      (fun y _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun x _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)) _)
      (Finset.mem_univ y₀))

/-- Exact KL-divergence lower bound for $\rho \in (-1, 0)$: for every $(P, V)$ with
`IsCondAbsCont P V W`,
$$E_0(\rho, P) \le D(V \Vert W \mid P) + \rho I(P, V).$$ -/
theorem gallagerE0_le_condKLDivReal_add_mul_channelMutualInfoNat [Fintype X] [Fintype Y]
    {W : DiscreteChannel X Y} {ρ : ℝ} (hρ_gt : -1 < ρ) (hρ_le : ρ ≤ 0)
    {P : PMF X} {V : DiscreteChannel X Y} (hA : IsCondAbsCont P V W) :
    gallagerE0 W ρ P ≤ condKLDivReal P V W + ρ * channelMutualInfoNat P V := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    rw [gallagerE0_zero, zero_mul, add_zero]
    exact condKLDivReal_nonneg hA
  have hα : 0 < 1 + ρ := by linarith
  have hρ_neg : ρ < 0 := lt_of_le_of_ne hρ_le hρ0
  have hρ_ne : ρ ≠ -1 := ne_of_gt hρ_gt
  set α : ℝ := 1 + ρ
  set b : Y → ℝ := fun y ↦ ∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / α)
  set Z : ℝ := ∑ y : Y, (b y) ^ α
  have hb_nn : ∀ y : Y, 0 ≤ b y := fun y ↦
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hZ_pos : 0 < Z := gallagerSum_pos W hρ_gt P
  let Q' : Y → ℝ := fun y ↦ (b y) ^ α / Z
  let r : X × Y → ℝ := fun p ↦
    if b p.2 = 0 then 0
    else (P p.1).toReal * (W p.1 p.2).toReal ^ (1 / α) * (b p.2) ^ (α - 1) / Z
  have hQ'_nn : ∀ y : Y, 0 ≤ Q' y := fun y ↦ div_nonneg (Real.rpow_nonneg (hb_nn y) _) hZ_pos.le
  have hQ'_sum : ∑ y : Y, Q' y = 1 := by
    dsimp [Q']
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hr_nn : ∀ p : X × Y, 0 ≤ r p := fun p ↦ by
    dsimp [r]
    split_ifs with hb
    · exact le_rfl
    · exact div_nonneg
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (Real.rpow_nonneg (hb_nn p.2) _)) hZ_pos.le
  have hr_col : ∀ y : Y, (∑ x : X, r (x, y)) = Q' y := fun y ↦ by
    dsimp [r, Q']
    split_ifs with hb
    · rw [Finset.sum_const_zero, hb, Real.zero_rpow hα.ne', zero_div]
    · have hb_pos : 0 < b y := lt_of_le_of_ne (hb_nn y) (Ne.symm hb)
      simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      change b y * (b y) ^ (α - 1) / Z = (b y) ^ α / Z
      rw [← Real.rpow_one_add' hb_pos.le (by linarith : 1 + (α - 1) ≠ 0)]
      ring_nf
  have hr_sum : ∑ p : X × Y, r p = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hr_col, hQ'_sum]
  have hQ'_supp : ∀ y : Y, Q' y = 0 → (channelOutputPMF P V y).toReal = 0 := by
    intro y hQy
    have hby0 : b y = 0 := by
      dsimp [Q'] at hQy
      have hpow0 : (b y) ^ α = 0 := (div_eq_zero_iff.mp hQy).resolve_right hZ_pos.ne'
      exact (Real.rpow_eq_zero (hb_nn y) hα.ne').mp hpow0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp hby0
    rw [toReal_channelOutputPMF_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases mul_eq_zero.mp (hall x (Finset.mem_univ x)) with hPx0 | hWpow0
    · simp [hPx0]
    · have hW0 : (W x y).toReal = 0 :=
        (Real.rpow_eq_zero ENNReal.toReal_nonneg (one_div_pos.mpr hα).ne').mp hWpow0
      have hWy0 : W x y = 0 :=
        (ENNReal.toReal_eq_zero_iff (W x y)).mp hW0 |>.resolve_right ((W x).apply_ne_top y)
      by_cases hPx : P x = 0
      · simp [hPx]
      · have hVy0 : V x y = 0 := by
          by_contra hVy
          exact isCondAbsCont_iff.mp hA x y hPx hVy hWy0
        simp [hVy0]
  have hr_supp : ∀ p : X × Y, r p = 0 → jointTable P V p = 0 := by
    rintro ⟨x, y⟩ hr0
    rw [jointTable_apply]
    by_contra hne
    have hPx_ne : P x ≠ 0 := fun h ↦ hne (by simp [h])
    have hVy_ne : V x y ≠ 0 := fun h ↦ hne (by simp [h])
    have hWy_ne : W x y ≠ 0 := isCondAbsCont_iff.mp hA x y hPx_ne hVy_ne
    have hPx_pos : 0 < (P x).toReal := ENNReal.toReal_pos hPx_ne (P.apply_ne_top x)
    have hWy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hWy_ne ((W x).apply_ne_top y)
    have hterm_pos : 0 < (P x).toReal * (W x y).toReal ^ (1 / α) :=
      mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _)
    have hb_pos : 0 < b y := lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun x' : X ↦ (P x').toReal * (W x' y).toReal ^ (1 / α))
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        (Finset.mem_univ x))
    dsimp [r] at hr0
    simp only [hb_pos.ne', ↓reduceIte] at hr0
    have hr_pos : 0 < (P x).toReal * (W x y).toReal ^ (1 / α) * (b y) ^ (α - 1) / Z :=
      div_pos (mul_pos hterm_pos (Real.rpow_pos_of_pos hb_pos _)) hZ_pos
    exact hr_pos.ne' hr0
  have hKL_r : 0 ≤ discreteKLDiv (jointTable P V) r :=
    discreteKLDiv_nonneg (jointTable_nonneg P V) hr_nn (sum_jointTable P V) hr_sum hr_supp
  have hKL_Q : 0 ≤ discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal) Q' :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hQ'_nn
      (PMF.sum_toReal_eq_one _) hQ'_sum hQ'_supp
  -- Algebraic identity: α * D(PV ‖ r) + (-ρ) * D(Q ‖ Q') = D(V ‖ W | P) + ρ * I(P, V) + log Z
  have hKL_Q_expand :
      discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal) Q' =
        ∑ x : X, ∑ y : Y,
          (P x).toReal * (V x y).toReal *
            Real.log ((channelOutputPMF P V y).toReal / Q' y) := by
    rw [discreteKLDiv_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply]
  have hMI_expand :
      channelMutualInfoNat P V =
        ∑ x : X, ∑ y : Y,
          (P x).toReal * (V x y).toReal *
            Real.log ((V x y).toReal / (channelOutputPMF P V y).toReal) := by
    rw [channelMutualInfoNat_def]
  have hD_expand :
      condKLDivReal P V W =
        ∑ x : X, ∑ y : Y,
          (P x).toReal * (V x y).toReal * Real.log ((V x y).toReal / (W x y).toReal) := by
    rw [condKLDivReal_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hident :
      α * discreteKLDiv (jointTable P V) r + (-ρ) *
          discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal) Q' =
        condKLDivReal P V W + ρ * channelMutualInfoNat P V + Real.log Z := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, hKL_Q_expand, hD_expand, hMI_expand]
    have hlogZ : Real.log Z =
        ∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal * Real.log Z := by
      simp_rw [← Finset.sum_mul]
      have h1 : (∑ x : X, ∑ y : Y, (P x).toReal * (V x y).toReal) = 1 := by
        simpa [Fintype.sum_prod_type, jointTable_apply] using sum_jointTable P V
      rw [h1, one_mul]
    rw [hlogZ]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [jointTable_apply]
    by_cases hPV0 : (P x).toReal * (V x y).toReal = 0
    · have h0' : (P x).toReal * (V x y).toReal = 0 := hPV0
      simp [h0']
    · have hPx_ne : P x ≠ 0 := fun h ↦ hPV0 (by simp [h])
      have hVy_ne : V x y ≠ 0 := fun h ↦ hPV0 (by simp [h])
      have hWy_ne : W x y ≠ 0 := isCondAbsCont_iff.mp hA x y hPx_ne hVy_ne
      have hPx_pos : 0 < (P x).toReal := ENNReal.toReal_pos hPx_ne (P.apply_ne_top x)
      have hVy_pos : 0 < (V x y).toReal := ENNReal.toReal_pos hVy_ne ((V x).apply_ne_top y)
      have hWy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hWy_ne ((W x).apply_ne_top y)
      have hQ_pos : 0 < (channelOutputPMF P V y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact lt_of_lt_of_le (mul_pos hPx_pos hVy_pos)
          (Finset.single_le_sum (f := fun x' : X ↦ (P x').toReal * (V x' y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ x))
      have hb_pos : 0 < b y := lt_of_lt_of_le
        (mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _))
        (Finset.single_le_sum (f := fun x' : X ↦ (P x').toReal * (W x' y).toReal ^ (1 / α))
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (Finset.mem_univ x))
      have hr_eq : r (x, y) =
          (P x).toReal * (W x y).toReal ^ (1 / α) * (b y) ^ (α - 1) / Z := by
        dsimp [r]
        simp only [hb_pos.ne', ↓reduceIte]
      have hQ'_eq : Q' y = (b y) ^ α / Z := rfl
      have hlog_r :
          Real.log (((P x).toReal * (V x y).toReal) / r (x, y)) =
            Real.log (V x y).toReal + Real.log Z - (1 / α) * Real.log (W x y).toReal -
              (α - 1) * Real.log (b y) := by
        rw [hr_eq, Real.log_div (mul_pos hPx_pos hVy_pos).ne'
            (div_pos (mul_pos (mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _))
              (Real.rpow_pos_of_pos hb_pos _)) hZ_pos).ne',
          Real.log_mul hPx_pos.ne' hVy_pos.ne',
          Real.log_div (mul_pos (mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _))
            (Real.rpow_pos_of_pos hb_pos _)).ne' hZ_pos.ne',
          Real.log_mul (mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _)).ne'
            (Real.rpow_pos_of_pos hb_pos _).ne',
          Real.log_mul hPx_pos.ne' (Real.rpow_pos_of_pos hWy_pos _).ne',
          Real.log_rpow hWy_pos, Real.log_rpow hb_pos]
        ring
      have hlog_Q' :
          Real.log ((channelOutputPMF P V y).toReal / Q' y) =
            Real.log (channelOutputPMF P V y).toReal + Real.log Z - α * Real.log (b y) := by
        rw [hQ'_eq, Real.log_div hQ_pos.ne' (div_pos (Real.rpow_pos_of_pos hb_pos _) hZ_pos).ne',
          Real.log_div (Real.rpow_pos_of_pos hb_pos _).ne' hZ_pos.ne',
          Real.log_rpow hb_pos]
        ring
      rw [hlog_r, hlog_Q', Real.log_div hVy_pos.ne' hWy_pos.ne',
        Real.log_div hVy_pos.ne' hQ_pos.ne']
      have hα_ne : α ≠ 0 := hα.ne'
      have hρ_eq : ρ = α - 1 := by dsimp [α]; ring
      rw [hρ_eq]
      field_simp [hα_ne]
      ring
  have hE0 : gallagerE0 W ρ P = -Real.log Z := by
    rw [gallagerE0_def]
    simp only [hρ_ne, ↓reduceIte]
    rfl
  rw [hE0]
  have hnn_sum : 0 ≤ α * discreteKLDiv (jointTable P V) r +
      (-ρ) * discreteKLDiv (fun y ↦ (channelOutputPMF P V y).toReal) Q' :=
    add_nonneg (mul_nonneg hα.le hKL_r) (mul_nonneg (by linarith) hKL_Q)
  linarith

/-- Tilted-pair upper bound for $\rho \in (-1, 0)$: for every input distribution `P : PMF X`,
there exists a pair `(P', V')` with `IsCondAbsCont P' V' W` such that
$$D(V' \Vert W \mid P') + \rho I(P', V') \le E_0(\rho, P).$$ -/
theorem exists_condKLDivReal_add_mul_channelMutualInfoNat_le_gallagerE0 [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {ρ : ℝ} (hρ_gt : -1 < ρ) (hρ_le : ρ ≤ 0) (P : PMF X) :
    ∃ (P' : PMF X) (V' : DiscreteChannel X Y),
      IsCondAbsCont P' V' W ∧
        condKLDivReal P' V' W + ρ * channelMutualInfoNat P' V' ≤ gallagerE0 W ρ P := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    refine ⟨P, W, isCondAbsCont_self P W, ?_⟩
    rw [condKLDivReal_self, zero_mul, add_zero, gallagerE0_zero]
  have hα : 0 < 1 + ρ := by linarith
  have hρ_ne : ρ ≠ -1 := ne_of_gt hρ_gt
  set α : ℝ := 1 + ρ
  set b : Y → ℝ := fun y ↦ ∑ x : X, (P x).toReal * (W x y).toReal ^ (1 / α)
  set Z : ℝ := ∑ y : Y, (b y) ^ α
  have hb_nn : ∀ y : Y, 0 ≤ b y := fun y ↦
    Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hZ_pos : 0 < Z := gallagerSum_pos W hρ_gt P
  let Q' : Y → ℝ := fun y ↦ (b y) ^ α / Z
  let r : X × Y → ℝ := fun p ↦
    if b p.2 = 0 then 0
    else (P p.1).toReal * (W p.1 p.2).toReal ^ (1 / α) * (b p.2) ^ (α - 1) / Z
  have hr_nn : ∀ p : X × Y, 0 ≤ r p := fun p ↦ by
    dsimp [r]
    split_ifs with hb
    · exact le_rfl
    · exact div_nonneg
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          (Real.rpow_nonneg (hb_nn p.2) _)) hZ_pos.le
  have hr_col : ∀ y : Y, (∑ x : X, r (x, y)) = Q' y := fun y ↦ by
    dsimp [r, Q']
    split_ifs with hb
    · rw [Finset.sum_const_zero, hb, Real.zero_rpow hα.ne', zero_div]
    · have hb_pos : 0 < b y := lt_of_le_of_ne (hb_nn y) (Ne.symm hb)
      simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      change b y * (b y) ^ (α - 1) / Z = (b y) ^ α / Z
      rw [← Real.rpow_one_add' hb_pos.le (by linarith : 1 + (α - 1) ≠ 0)]
      ring_nf
  have hr_sum : ∑ p : X × Y, r p = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hr_col]
    dsimp [Q']
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hr_mem : r ∈ absContJointTableSet W := by
    rw [mem_absContJointTableSet_iff]
    refine ⟨hr_nn, hr_sum, fun x y hW0 ↦ ?_⟩
    dsimp [r]
    split_ifs with hb
    · rfl
    · rw [hW0, ENNReal.toReal_zero, Real.zero_rpow (one_div_pos.mpr hα).ne', mul_zero, zero_mul,
        zero_div]
  rw [← image_jointTable_isCondAbsCont W] at hr_mem
  rcases hr_mem with ⟨⟨P', V'⟩, hA, hJV⟩
  dsimp only at hA hJV
  refine ⟨P', V', hA, ?_⟩
  have hP'_supp : ∀ x : X, (P x).toReal = 0 → (P' x).toReal = 0 := by
    intro x hPx0
    rw [← sum_snd_jointTable P' V' x, hJV]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    dsimp [r]
    split_ifs with hb
    · rfl
    · rw [hPx0, zero_mul, zero_mul, zero_div]
  have hKL_P : 0 ≤ discreteKLDiv (fun x ↦ (P' x).toReal) (fun x ↦ (P x).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one P') (PMF.sum_toReal_eq_one P) hP'_supp
  have hQ_eq : ∀ y : Y, (channelOutputPMF P' V' y).toReal = Q' y := fun y ↦ by
    rw [← sum_fst_jointTable P' V' y, hJV, hr_col y]
  have hKL_P_expand :
      discreteKLDiv (fun x ↦ (P' x).toReal) (fun x ↦ (P x).toReal) =
        ∑ x : X, ∑ y : Y,
          (P' x).toReal * (V' x y).toReal * Real.log ((P' x).toReal / (P x).toReal) := by
    rw [discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul : (P' x).toReal * Real.log ((P' x).toReal / (P x).toReal) =
        (P' x).toReal * (∑ y : Y, (V' x y).toReal) * Real.log ((P' x).toReal / (P x).toReal) := by
      rw [PMF.sum_toReal_eq_one (V' x), mul_one]
    rw [hmul, Finset.mul_sum, Finset.sum_mul]
  have hD_expand :
      condKLDivReal P' V' W =
        ∑ x : X, ∑ y : Y,
          (P' x).toReal * (V' x y).toReal * Real.log ((V' x y).toReal / (W x y).toReal) := by
    rw [condKLDivReal_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hMI_expand :
      channelMutualInfoNat P' V' =
        ∑ x : X, ∑ y : Y,
          (P' x).toReal * (V' x y).toReal *
            Real.log ((V' x y).toReal / (channelOutputPMF P' V' y).toReal) := by
    rw [channelMutualInfoNat_def]
  have hident :
      condKLDivReal P' V' W + ρ * channelMutualInfoNat P' V' +
          α * discreteKLDiv (fun x ↦ (P' x).toReal) (fun x ↦ (P x).toReal) =
        -Real.log Z := by
    rw [hD_expand, hMI_expand, hKL_P_expand]
    have hlogZ : -Real.log Z =
        ∑ x : X, ∑ y : Y, (P' x).toReal * (V' x y).toReal * (-Real.log Z) := by
      simp_rw [← Finset.sum_mul]
      have h1 : (∑ x : X, ∑ y : Y, (P' x).toReal * (V' x y).toReal) = 1 := by
        simpa [Fintype.sum_prod_type, jointTable_apply] using sum_jointTable P' V'
      rw [h1, one_mul]
    rw [hlogZ]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hPV0 : (P' x).toReal * (V' x y).toReal = 0
    · simp [hPV0]
    · have hr_eq' : (P' x).toReal * (V' x y).toReal = r (x, y) := by
        simpa [jointTable_apply] using congr_fun hJV (x, y)
      have hPx'_ne : P' x ≠ 0 := fun h ↦ hPV0 (by simp [h])
      have hVy'_ne : V' x y ≠ 0 := fun h ↦ hPV0 (by simp [h])
      have hWy_ne : W x y ≠ 0 := isCondAbsCont_iff.mp hA x y hPx'_ne hVy'_ne
      have hPx'_pos : 0 < (P' x).toReal := ENNReal.toReal_pos hPx'_ne (P'.apply_ne_top x)
      have hVy'_pos : 0 < (V' x y).toReal := ENNReal.toReal_pos hVy'_ne ((V' x).apply_ne_top y)
      have hWy_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hWy_ne ((W x).apply_ne_top y)
      have hb_pos : 0 < b y := by
        by_contra hb0
        have hb0' : b y = 0 := le_antisymm (not_lt.mp hb0) (hb_nn y)
        have : r (x, y) = 0 := by dsimp [r]; simp [hb0']
        exact hPV0 (hr_eq'.trans this)
      have hPx_pos : 0 < (P x).toReal := by
        by_contra hPx0
        have hPx0' : (P x).toReal = 0 := le_antisymm (not_lt.mp hPx0) ENNReal.toReal_nonneg
        have : r (x, y) = 0 := by dsimp [r]; simp [hb_pos.ne', hPx0']
        exact hPV0 (hr_eq'.trans this)
      have hr_val :
          (P' x).toReal * (V' x y).toReal =
            (P x).toReal * (W x y).toReal ^ (1 / α) * (b y) ^ (α - 1) / Z := by
        rw [hr_eq']
        dsimp [r]
        simp only [hb_pos.ne', ↓reduceIte]
      have hV'_val :
          (V' x y).toReal =
            ((P x).toReal * (W x y).toReal ^ (1 / α) * (b y) ^ (α - 1) / Z) / (P' x).toReal := by
        rw [← hr_val, mul_div_cancel_left₀ _ hPx'_pos.ne']
      have hlog_V' :
          Real.log (V' x y).toReal =
            Real.log (P x).toReal + (1 / α) * Real.log (W x y).toReal +
              (α - 1) * Real.log (b y) - Real.log Z - Real.log (P' x).toReal := by
        rw [hV'_val,
          Real.log_div (div_pos (mul_pos (mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _))
            (Real.rpow_pos_of_pos hb_pos _)) hZ_pos).ne' hPx'_pos.ne',
          Real.log_div (mul_pos (mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _))
            (Real.rpow_pos_of_pos hb_pos _)).ne' hZ_pos.ne',
          Real.log_mul (mul_pos hPx_pos (Real.rpow_pos_of_pos hWy_pos _)).ne'
            (Real.rpow_pos_of_pos hb_pos _).ne',
          Real.log_mul hPx_pos.ne' (Real.rpow_pos_of_pos hWy_pos _).ne',
          Real.log_rpow hWy_pos, Real.log_rpow hb_pos]
      have hQ_val : (channelOutputPMF P' V' y).toReal = (b y) ^ α / Z := hQ_eq y
      have hQ_pos : 0 < (channelOutputPMF P' V' y).toReal := by
        rw [hQ_val]
        exact div_pos (Real.rpow_pos_of_pos hb_pos _) hZ_pos
      have hlog_Q :
          Real.log (channelOutputPMF P' V' y).toReal = α * Real.log (b y) - Real.log Z := by
        rw [hQ_val, Real.log_div (Real.rpow_pos_of_pos hb_pos _).ne' hZ_pos.ne',
          Real.log_rpow hb_pos]
      rw [Real.log_div hVy'_pos.ne' hWy_pos.ne', Real.log_div hVy'_pos.ne' hQ_pos.ne',
        Real.log_div hPx'_pos.ne' hPx_pos.ne', hlog_V', hlog_Q]
      have hα_ne : α ≠ 0 := hα.ne'
      have hρ_eq : ρ = α - 1 := by dsimp [α]; ring
      rw [hρ_eq]
      field_simp [hα_ne]
      ring
  have hE0 : gallagerE0 W ρ P = -Real.log Z := by
    rw [gallagerE0_def]
    simp only [hρ_ne, ↓reduceIte]
    rfl
  rw [hE0]
  have hnn : 0 ≤ α * discreteKLDiv (fun x ↦ (P' x).toReal) (fun x ↦ (P x).toReal) :=
    mul_nonneg hα.le hKL_P
  linarith

/-- **Section II-A inner minimization identity** (`\label{eq:inner_min}`, `main.tex:259-269`):
for every $\rho \in [-1, 0]$,
$$\min_{(P, V) \ll W} \bigl( D(V \Vert W \mid P) + \rho I(P, V) \bigr) =
\min_{P \in \mathrm{PMF}(\mathcal{X})} E_0(\rho, P).$$ -/
theorem sInf_condKLDivReal_add_mul_channelMutualInfoNat [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 0) :
    sInf ((fun J : X × Y → ℝ ↦
        jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) '' absContJointTableSet W) =
      sInf (Set.range (gallagerE0 W ρ)) := by
  by_cases hρ1 : ρ = -1
  · subst hρ1
    rw [sInf_gallagerE0_neg_one W]
    have hset :
        ((fun J : X × Y → ℝ ↦
            jointTableCondKLDiv W J + (-1 : ℝ) * jointTableMutualInfo J) ''
          absContJointTableSet W) =
        ((fun PV : PMF X × DiscreteChannel X Y ↦
            condKLDivReal PV.1 PV.2 W - channelMutualInfoNat PV.1 PV.2) ''
          {PV | IsCondAbsCont PV.1 PV.2 W}) := by
      ext v
      constructor
      · rintro ⟨J, hJ, rfl⟩
        rw [← image_jointTable_isCondAbsCont W] at hJ
        rcases hJ with ⟨⟨P, V⟩, hA, rfl⟩
        refine ⟨(P, V), hA, ?_⟩
        dsimp only
        rw [jointTableCondKLDiv_jointTable hA, jointTableMutualInfo_jointTable]
        ring
      · rintro ⟨⟨P, V⟩, hA, rfl⟩
        refine ⟨jointTable P V, jointTable_mem_absContJointTableSet hA, ?_⟩
        dsimp only
        rw [jointTableCondKLDiv_jointTable hA, jointTableMutualInfo_jointTable]
        ring
    rw [hset, sInf_condKLDivReal_sub_channelMutualInfoNat W]
  · have hρ_gt : -1 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ1)
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hS_ne : ((fun J : X × Y → ℝ ↦
        jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) '' absContJointTableSet W).Nonempty :=
      ⟨_, ⟨jointTable (PMF.pure x₀) W,
        jointTable_mem_absContJointTableSet (isCondAbsCont_self (PMF.pure x₀) W), rfl⟩⟩
    have hE_ne : (Set.range (gallagerE0 W ρ)).Nonempty := ⟨gallagerE0 W ρ (PMF.pure x₀), ⟨_, rfl⟩⟩
    have hE_bdd : BddBelow (Set.range (gallagerE0 W ρ)) := by
      refine ⟨-renyiCapacityInf W, ?_⟩
      rintro _ ⟨P, rfl⟩
      exact neg_renyiCapacityInf_le_gallagerE0 W hρ P
    have hS_bdd : BddBelow ((fun J : X × Y → ℝ ↦
        jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) '' absContJointTableSet W) := by
      have hcont : Continuous (fun J : X × Y → ℝ ↦
          jointTableCondKLDiv W J + ρ * jointTableMutualInfo J) :=
        (continuous_jointTableCondKLDiv W).add
          (continuous_const.mul continuous_jointTableMutualInfo)
      exact ((isCompact_absContJointTableSet W).image hcont).bddBelow
    apply le_antisymm
    · refine le_csInf hE_ne ?_
      rintro _ ⟨P, rfl⟩
      obtain ⟨P', V', hA, hle⟩ :=
        exists_condKLDivReal_add_mul_channelMutualInfoNat_le_gallagerE0 W hρ_gt hρ.2 P
      refine (csInf_le hS_bdd ⟨jointTable P' V', jointTable_mem_absContJointTableSet hA, ?_⟩).trans
        hle
      dsimp only
      rw [jointTableCondKLDiv_jointTable hA, jointTableMutualInfo_jointTable]
    · refine le_csInf hS_ne ?_
      rintro _ ⟨J, hJ, rfl⟩
      rw [← image_jointTable_isCondAbsCont W] at hJ
      rcases hJ with ⟨⟨P, V⟩, hA, rfl⟩
      dsimp only
      rw [jointTableCondKLDiv_jointTable hA, jointTableMutualInfo_jointTable]
      exact (csInf_le hE_bdd ⟨P, rfl⟩).trans
        (gallagerE0_le_condKLDivReal_add_mul_channelMutualInfoNat hρ_gt hρ.2 hA)

/-! ### Section II-A: Dual representation $K_{\mathrm{DK}}(R) = K_{\mathrm{A}}(R)$ and convexity -/

/-- **Section II-A dual representation** (`\label{eq:dual_representation}`, `main.tex:155, 269`):
for every rate $R \in \mathbb{R}$, Dueck and Körner's strong converse exponent equals Arimoto's
exponent:
$$K_{\mathrm{DK}}(R) = K_{\mathrm{A}}(R) =
\max_{\rho \in [-1, 0]} \bigl\{ -\rho R + \min_P E_0(\rho, P) \bigr\}.$$ -/
theorem dueckKornerExponent_eq_arimotoExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    dueckKornerExponent W R = arimotoExponent W R := by
  rw [(dueckKornerExponent_eq_sSup_sInf_dual W R).1, arimotoExponent_def]
  congr 1
  ext v
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, hρ, by dsimp only; rw [sInf_condKLDivReal_add_mul_channelMutualInfoNat W hρ]⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, hρ, by dsimp only; rw [sInf_condKLDivReal_add_mul_channelMutualInfoNat W hρ]⟩

/-- Attainment of the outer maximum in Arimoto's dual representation: for every rate $R$, there
exists $\rho_0 \in [-1, 0]$ such that
$K_{\mathrm{DK}}(R) = K_{\mathrm{A}}(R) = -\rho_0 R + \min_P E_0(\rho_0, P)$. -/
theorem exists_mem_Icc_arimoto_eq_dueckKornerExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) :
    ∃ ρ₀ ∈ Set.Icc (-1 : ℝ) 0,
      dueckKornerExponent W R = -ρ₀ * R + sInf (Set.range (gallagerE0 W ρ₀)) := by
  obtain ⟨ρ₀, hρ₀, hEq⟩ := (dueckKornerExponent_eq_sSup_sInf_dual W R).2
  exact ⟨ρ₀, hρ₀, by rwa [sInf_condKLDivReal_add_mul_channelMutualInfoNat W hρ₀] at hEq⟩

/-- Every $\rho \in [-1, 0]$ yields a lower bound
$-\rho R + \min_P E_0(\rho, P) \le K_{\mathrm{A}}(R) = K_{\mathrm{DK}}(R)$. -/
theorem neg_mul_add_sInf_gallagerE0_le_dueckKornerExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (R : ℝ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 0) :
    -ρ * R + sInf (Set.range (gallagerE0 W ρ)) ≤ dueckKornerExponent W R := by
  rw [dueckKornerExponent_eq_arimotoExponent, arimotoExponent_def]
  have hbdd : BddAbove
      ((fun ρ' : ℝ ↦ -ρ' * R + sInf (Set.range (gallagerE0 W ρ'))) '' Set.Icc (-1 : ℝ) 0) := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨|R| + 0, ?_⟩
    rintro _ ⟨ρ', hρ', rfl⟩
    have h1 : -ρ' * R ≤ |R| := by
      have hle : |-ρ'| ≤ 1 := by
        rw [abs_neg, abs_le]
        exact ⟨hρ'.1, hρ'.2.trans zero_le_one⟩
      calc -ρ' * R ≤ |-ρ' * R| := le_abs_self _
        _ = |-ρ'| * |R| := abs_mul _ _
        _ ≤ 1 * |R| := mul_le_mul_of_nonneg_right hle (abs_nonneg R)
        _ = |R| := one_mul _
    have h2 : sInf (Set.range (gallagerE0 W ρ')) ≤ 0 := by
      have hE_bdd : BddBelow (Set.range (gallagerE0 W ρ')) := by
        refine ⟨-renyiCapacityInf W, ?_⟩
        rintro _ ⟨P, rfl⟩
        exact neg_renyiCapacityInf_le_gallagerE0 W hρ' P
      refine (csInf_le hE_bdd ⟨PMF.pure x₀, rfl⟩).trans ?_
      by_cases hρ1 : ρ' = -1
      · subst hρ1
        rw [gallagerE0_def]
        simp only [↓reduceIte, neg_nonpos]
        have hsum : ∑ y : Y, (⨆ x : {x : X // PMF.pure x₀ x ≠ 0}, W x.1 y).toReal = 1 := by
          have hsub : ∀ y : Y, (⨆ x : {x : X // PMF.pure x₀ x ≠ 0}, W x.1 y) = W x₀ y := by
            intro y
            apply le_antisymm
            · refine iSup_le fun ⟨x, hx⟩ ↦ ?_
              have hxeq : x = x₀ := by
                by_contra hne
                exact hx (by simp [PMF.pure_apply, hne])
              subst hxeq
              exact le_rfl
            · exact le_iSup (fun x : {x : X // PMF.pure x₀ x ≠ 0} ↦ W x.1 y) ⟨x₀, by simp⟩
          simp_rw [hsub, PMF.sum_toReal_eq_one]
        rw [hsum, Real.log_one]
      · have hα : 0 < 1 + ρ' := lt_of_le_of_ne (by linarith [hρ'.1])
          (Ne.symm (by intro h; apply hρ1; linarith))
        rw [gallagerE0_def]
        simp only [hρ1, ↓reduceIte, neg_nonpos]
        have hsum :
            ∑ y : Y,
              (∑ x : X, (PMF.pure x₀ x).toReal * (W x y).toReal ^ (1 / (1 + ρ'))) ^ (1 + ρ') =
              1 := by
          have hinner : ∀ y : Y,
              (∑ x : X, (PMF.pure x₀ x).toReal * (W x y).toReal ^ (1 / (1 + ρ'))) ^ (1 + ρ') =
                (W x₀ y).toReal := by
            intro y
            rw [Finset.sum_eq_single x₀]
            · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
              rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hα.ne', Real.rpow_one]
            · intro x _ hx
              simp [PMF.pure_apply, hx]
            · intro habs
              exact False.elim (habs (Finset.mem_univ x₀))
          simp_rw [hinner, PMF.sum_toReal_eq_one]
        rw [hsum, Real.log_one]
    linarith
  exact le_csSup hbdd ⟨ρ, hρ, rfl⟩

/-- **Section II-A convexity of $K_{\mathrm{DK}}$** (`main.tex:279, 470`):
as the pointwise maximum of the affine functions $R \mapsto -\rho R + \min_P E_0(\rho, P)$ over
$\rho \in [-1, 0]$, the Dueck–Körner strong converse exponent $K_{\mathrm{DK}}$ is convex on
$\mathbb{R}$. -/
theorem convexOn_dueckKornerExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ConvexOn ℝ Set.univ (dueckKornerExponent W) := by
  refine ⟨convex_univ, fun R₁ _ R₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨ρ₀, hρ₀, hEq⟩ := exists_mem_Icc_arimoto_eq_dueckKornerExponent W (a * R₁ + b * R₂)
  have h1 := neg_mul_add_sInf_gallagerE0_le_dueckKornerExponent W R₁ hρ₀
  have h2 := neg_mul_add_sInf_gallagerE0_le_dueckKornerExponent W R₂ hρ₀
  have hconst : (a + b) * sInf (Set.range (gallagerE0 W ρ₀)) =
      sInf (Set.range (gallagerE0 W ρ₀)) := by
    rw [hab, one_mul]
  dsimp only [smul_eq_mul]
  rw [hEq]
  nlinarith

/-- Convexity of $K_{\mathrm{DK}}$ on $[0, \infty)$ (`main.tex:279, 470`). -/
theorem convexOn_Ici_dueckKornerExponent [Fintype X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) :
    ConvexOn ℝ (Set.Ici 0) (dueckKornerExponent W) :=
  (convexOn_dueckKornerExponent W).subset (Set.subset_univ _) (convex_Ici 0)

end Papers.arxiv_2610_05791
