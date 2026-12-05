module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Papers.arxiv_2603_02533.ThreeBins
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Data.List.SignVariations
/-!
# Small-Support Regimes and Gamma Thresholds (`arXiv:2603.02533`, Sections 4.3–4.4)

Sections 4.3–4.4 and Appendices C.3–C.7 of Jaimin Shah, Martina Cardone, and Alex Dytso,
*Functional Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
* `AISTATS_arXiv_v2.tex` (ll. 829–930, 1599–1816): Proposition 11
  (`prop:binary_regime`, `app:binary_regime`), Conjecture 1 (`conj:S3`), Proposition 12
  (`prop:ternary_regime`, `app:ternary_regime`), Appendix C.5 (`app:N4WithOversuppression`),
  Proposition 13 (`prop:SuffCond1Pa=0`, Eqs. (44)–(45)), Proposition 14 (`thm:SuffCondGammaMajor`,
  `app:SuffCondGammaMajor`, Remark ll. 1716–1718), and Proposition 15 (`prop:SuffCond1Positive`,
  Eq. (46), `app:SuffCond1Positive`).
* Uniform boundary refinements (`README.md#formalization-notes`): strict $d_2 < 0$,
  $p_{\min} < p_{\gamma,a}$, and $p_{\gamma,b} < p_{\max}$ ($d_1 > 0$) require non-uniformity. -/
@[expose] public section
noncomputable section
open Filter Set SignType
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2603_02533
variable {X Y : Type*} {γ : ℝ} {P : PMF X}
private lemma dite_true_of {Q : Prop} [Decidable Q] {α : Type*} (a : Q → α) (b : ¬ Q → α) (h : Q) :
    dite Q a b = a h := by split_ifs; rfl
private lemma log_le_of_pow_le {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : (0 : ℝ) < q)
    (h : x ^ q ≤ (2.7182818283 : ℝ) ^ p) : Real.log x ≤ (p : ℝ) / q := by
  rw [le_div_iff₀' hq, ← Real.exp_le_exp, Real.exp_nat_mul, Real.exp_log hx, ← mul_one (p : ℝ),
    Real.exp_nat_mul]; exact h.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le p)
private lemma le_log_of_le_pow {x : ℝ} (hx : 0 < x) {p q : ℕ} (hq : (0 : ℝ) < q)
    (h : (2.7182818286 : ℝ) ^ p ≤ x ^ q) : (p : ℝ) / q ≤ Real.log x := by
  rw [div_le_iff₀' hq, ← Real.exp_le_exp, Real.exp_nat_mul, Real.exp_log hx, ← mul_one (p : ℝ),
    Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le p).trans h
private lemma nontrivial_of_two_le_card (hS : P.support.Finite) (h : 2 ≤ hS.toFinset.card) :
    P.support.Nontrivial := let ⟨x₁, h₁, x₂, h₂, hne⟩ := Finset.one_lt_card.mp (by omega)
  ⟨x₁, hS.mem_toFinset.mp h₁, x₂, hS.mem_toFinset.mp h₂, hne⟩
private lemma card_ge_two_of_nontrivial (hS : P.support.Finite) (hN : P.support.Nontrivial) :
    2 ≤ hS.toFinset.card := let ⟨x₁, h₁, x₂, h₂, hne⟩ := hN
  Finset.one_lt_card.mpr ⟨x₁, hS.mem_toFinset.mpr h₁, x₂, hS.mem_toFinset.mpr h₂, hne⟩
private lemma nontrivial_of_min_lt_max (hS : P.support.Finite)
    (hlt : supportMinProb P hS < supportMaxProb P hS) : P.support.Nontrivial :=
  let ⟨x₁, h₁, x₂, h₂, hne⟩ := (supportMinProb_lt_supportMaxProb_iff P hS).mp hlt
  ⟨x₁, h₁, x₂, h₂, fun e ↦ hne (congrArg P e)⟩
private lemma supportSortedProb_idx_eq_min {k : ℕ} (hS : P.support.Finite)
    (hk : k + 1 = hS.toFinset.card) :
    supportSortedProb P hS ⟨k, by omega⟩ = supportMinProb P hS := by
  convert supportSortedProb_last_eq_min P hS (by omega) using 2; ext; dsimp; omega
private lemma min_eq_max_of_not_nonuniform (hS : P.support.Finite)
    (hnu : ¬ ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂) :
    supportMinProb P hS = supportMaxProb P hS :=
  le_antisymm ((supportMinProb_le_inv_card P hS).trans (inv_card_le_supportMaxProb P hS))
    (not_lt.mp (mt (supportMinProb_lt_supportMaxProb_iff P hS).mp hnu))
private lemma supportProb_mem_Ioo (hS : P.support.Finite) (hN : P.support.Nontrivial) :
    supportMinProb P hS ∈ Ioo 0 1 ∧ supportMaxProb P hS ∈ Ioo 0 1 := by
  have hpos := Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)
  have hmax := supportSortedProb_zero_eq_max P hS hpos ▸ supportSortedProb_lt_one hS hN ⟨0, hpos⟩
  have hle := (supportMinProb_le_inv_card P hS).trans (inv_card_le_supportMaxProb P hS)
  exact ⟨⟨supportMinProb_pos P hS, hle.trans_lt hmax⟩,
    ⟨(supportMinProb_pos P hS).trans_le hle, hmax⟩⟩
private lemma noOversuppression_bounds (hγ : 0 < γ) (hS : P.support.Finite)
    (hlt : supportMinProb P hS < supportMaxProb P hS)
    (ha : focalLowerRoot γ P < supportMinProb P hS) :
    focalUpperRoot γ P < supportMaxProb P hS ∧ 0 < supportDiffVec γ P hS
      ⟨0, Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)⟩ ∧
      supportDiffVec γ P hS ⟨hS.toFinset.card - 1, Nat.sub_lt
        (Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)) zero_lt_one⟩ < 0 := by
  have hN := nontrivial_of_min_lt_max hS hlt
  have hpos := Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)
  have hd_ne : supportDiffVec γ P hS ≠ 0 :=
    mt (supportDiffVec_eq_zero_iff hγ.le P hS).mp fun heq ↦ by
      obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := (supportMinProb_lt_supportMaxProb_iff P hS).mp hlt
      have hub : ∀ x ∈ P.support, (P x).toReal = focalUpperRoot γ P := fun x hx ↦
        ((focalPointwiseDiff_eq_zero_iff hγ hN hx).mp
          (by simp [focalPointwiseDiff_def, heq])).resolve_left
          fun ⟨_, hxa⟩ ↦ (ha.trans_le (supportMinProb_le_toReal P hS hx)).ne' hxa
      exact hne ((ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top _) (P.apply_ne_top _)).mp
        ((hub x₁ hx₁).trans (hub x₂ hx₂).symm))
  have ⟨i, hi_pos⟩ : ∃ i, 0 < supportDiffVec γ P hS i := by
    by_contra! h; exact hd_ne (funext fun k ↦ (Finset.sum_eq_zero_iff_of_nonpos fun l _ ↦ h l).mp
      (sum_supportDiffVec hγ.le P hS) k (Finset.mem_univ k))
  obtain ⟨x, hx, _, _, hdx⟩ := exists_mem_support_eq_supportSortedProb hγ.le P hS i
  have hb_lt : focalUpperRoot γ P < supportMaxProb P hS :=
    (((focalPointwiseDiff_pos_iff hγ hN hx).mp (hdx.symm ▸ hi_pos)).resolve_left
      (ha.trans_le (supportMinProb_le_toReal P hS hx)).not_gt).trans_le
      (toReal_le_supportMaxProb P hS hx)
  have ⟨j, hj_neg⟩ : ∃ j, supportDiffVec γ P hS j < 0 := by
    by_contra! h; exact hd_ne (funext fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ h l).mp
      (sum_supportDiffVec hγ.le P hS) k (Finset.mem_univ k))
  have hj_lt_b : supportSortedProb P hS j < focalUpperRoot γ P := by
    by_contra! hge; exact hj_neg.not_ge (supportDiffVec_nonneg_of_upperRoot_le hγ hS hN hge)
  exact ⟨hb_lt, supportDiffVec_pos_of_upperRoot_lt hγ hS hN
    (hb_lt.trans_eq (supportSortedProb_zero_eq_max P hS hpos).symm),
    supportDiffVec_neg_of_mem_Ioo hγ hS hN ⟨supportSortedProb_last_eq_min P hS hpos ▸ ha,
      (supportSortedProb_antitone P hS (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2))).trans_lt
        hj_lt_b⟩⟩
private lemma sum_fin2 {m : ℕ} (h : m = 2) (v : Fin m → ℝ) :
    ∑ i, v i = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by subst h; exact Fin.sum_univ_two v
private lemma sum_fin3 {m : ℕ} (h : m = 3) (v : Fin m → ℝ) :
    ∑ i, v i = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ := by
  subst h; exact Fin.sum_univ_three v
private lemma sum_fin4 {m : ℕ} (h : m = 4) (v : Fin m → ℝ) :
    ∑ i, v i = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ := by
  subst h; exact Fin.sum_univ_four v
private lemma ofFn_fin4 {m : ℕ} (h : m = 4) (v : Fin m → ℝ) :
    List.ofFn v = [v ⟨0, by omega⟩, v ⟨1, by omega⟩, v ⟨2, by omega⟩, v ⟨3, by omega⟩] := by
  subst h; rfl
private lemma mem_map_support {f : X → Y} {x : X} (hx : x ∈ P.support) :
    f x ∈ (P.map f).support := (PMF.support_map f P).symm ▸ ⟨x, hx, rfl⟩
private lemma pmf_map_apply_of_injOn {f : X → Y} (hf : Set.InjOn f P.support) {x : X}
    (hx : x ∈ P.support) : (P.map f) (f x) = P x := by
  rw [PMF.map_apply]; refine (tsum_eq_single x fun a hax ↦ ?_).trans (by simp)
  split_ifs with hfa; exacts [(P.apply_eq_zero_iff a).mpr fun ha ↦ hax (hf ha hx hfa.symm), rfl]
private lemma map_support_nontrivial_iff {f : X → Y} (hf : Set.InjOn f P.support) :
    (P.map f).support.Nontrivial ↔ P.support.Nontrivial := by
  rw [PMF.support_map]; exact ⟨fun ⟨_, ⟨x₁, h₁, rfl⟩, _, ⟨x₂, h₂, rfl⟩, hne⟩ ↦
    ⟨x₁, h₁, x₂, h₂, fun e ↦ hne (congrArg f e)⟩, fun ⟨x₁, h₁, x₂, h₂, hne⟩ ↦
    ⟨f x₁, ⟨x₁, h₁, rfl⟩, f x₂, ⟨x₂, h₂, rfl⟩, fun e ↦ hne (hf h₁ h₂ e)⟩⟩
private lemma focalNormFunc_eq_tsum_support {Z : Type*} (γ : ℝ) (Q : PMF Z) (α : ℝ) :
    focalNormFunc γ Q α = ∑' z : Q.support, focalLossDerivInvExt γ (-α / (Q z.1).toReal) := by
  classical rw [focalNormFunc_def,
    tsum_subtype Q.support (fun z ↦ focalLossDerivInvExt γ (-α / (Q z).toReal))]
  exact tsum_congr fun z ↦ by by_cases hz : z ∈ Q.support <;> simp [Set.indicator, hz]
private lemma focalNormFunc_map_of_injOn (γ : ℝ) {f : X → Y} (hf : Set.InjOn f P.support) (α : ℝ) :
    focalNormFunc γ (P.map f) α = focalNormFunc γ P α := by
  classical
  have hp : ∀ y ∈ (P.map f).support, ∃ x ∈ P.support, f x = y := by simp [PMF.support_map]
  let e : P.support ≃ (P.map f).support := ⟨fun x ↦ ⟨f x.1, mem_map_support x.2⟩,
    fun y ↦ ⟨(hp y.1 y.2).choose, (hp y.1 y.2).choose_spec.1⟩,
    fun x ↦ Subtype.ext (hf (hp _ (mem_map_support x.2)).choose_spec.1 x.2
      (hp _ (mem_map_support x.2)).choose_spec.2), fun y ↦ Subtype.ext (hp y.1 y.2).choose_spec.2⟩
  rw [focalNormFunc_eq_tsum_support, ← e.tsum_eq, focalNormFunc_eq_tsum_support]
  exact tsum_congr fun x ↦ by simp [e, pmf_map_apply_of_injOn hf x.2]
/-- Invariance of $\alpha_\gamma^\star$ under `PMF.map` along a map injective on `P.support`. -/
theorem focalAlphaStar_map_of_injOn (γ : ℝ) {f : X → Y} (hf : Set.InjOn f P.support) :
    focalAlphaStar γ (P.map f) = focalAlphaStar γ P := by
  classical
  by_cases h : 0 ≤ γ ∧ P.support.Nontrivial
  · refine (focalAlphaStar_unique h.1 ((map_support_nontrivial_iff hf).mpr h.2)
      (focalAlphaStar_pos h.1 h.2) ?_).symm
    rw [focalNormFunc_map_of_injOn γ hf, focalNormFunc_focalAlphaStar h.1 h.2]
  · have h' : ¬ (0 ≤ γ ∧ (P.map f).support.Nontrivial) :=
      fun ⟨hγ, hN⟩ ↦ h ⟨hγ, (map_support_nontrivial_iff hf).mp hN⟩
    rw [focalAlphaStar_def, dite_eq_right_iff.mpr fun c ↦ absurd c h',
      focalAlphaStar_def, dite_eq_right_iff.mpr fun c ↦ absurd c h]
/-- Invariance of $p_{\gamma,a}$ under `PMF.map` along a map injective on `P.support`. -/
theorem focalLowerRoot_map_of_injOn (γ : ℝ) {f : X → Y} (hf : Set.InjOn f P.support) :
    focalLowerRoot γ (P.map f) = focalLowerRoot γ P := by
  classical simp only [focalLowerRoot_def, map_support_nontrivial_iff hf,
    focalAlphaStar_map_of_injOn γ hf]
/-- Invariance of $p_{\gamma,b}$ under `PMF.map` along a map injective on `P.support`. -/
theorem focalUpperRoot_map_of_injOn (γ : ℝ) {f : X → Y} (hf : Set.InjOn f P.support) :
    focalUpperRoot γ (P.map f) = focalUpperRoot γ P := by
  classical simp only [focalUpperRoot_def, map_support_nontrivial_iff hf,
    focalAlphaStar_map_of_injOn γ hf]
/-- Equivariance of `focalOptim` under `PMF.map` along a map injective on `P.support`. -/
theorem focalOptim_map_of_injOn (hγ : 0 ≤ γ) {f : X → Y} (hf : Set.InjOn f P.support) :
    focalOptim γ (P.map f) = (focalOptim γ P).map f := by
  by_cases hN : P.support.Nontrivial
  · have hf_opt : Set.InjOn f (focalOptim γ P).support := by rwa [focalOptim_support hγ P]
    ext y; by_cases hy : y ∈ (P.map f).support
    · obtain ⟨x, hx, rfl⟩ := (PMF.support_map f P).symm ▸ hy
      rw [pmf_map_apply_of_injOn hf_opt ((focalOptim_support hγ P).symm ▸ hx)]
      refine (ENNReal.toReal_eq_toReal_iff' ((focalOptim γ (P.map f)).apply_ne_top _)
        ((focalOptim γ P).apply_ne_top _)).mp ?_
      rw [toReal_focalOptim_of_mem_support hγ ((map_support_nontrivial_iff hf).mpr hN) hy,
        toReal_focalOptim_of_mem_support hγ hN hx, focalAlphaStar_map_of_injOn γ hf,
        pmf_map_apply_of_injOn hf hx]
    · rw [focalOptim_apply_of_not_mem_support γ (P.map f) hy,
        ((focalOptim γ P).map f).apply_eq_zero_iff y |>.mpr
          (by rwa [PMF.support_map, focalOptim_support hγ P, ← PMF.support_map])]
  · rw [focalOptim_of_subsingleton γ
      (not_nontrivial_iff.mp (mt (map_support_nontrivial_iff hf).mp hN)),
      focalOptim_of_subsingleton γ (not_nontrivial_iff.mp hN)]
/-- Invariance of $p_{\min}$ under `PMF.map` along a map injective on `P.support`. -/
theorem supportMinProb_map_of_injOn {f : X → Y} (hf : Set.InjOn f P.support) (hS : P.support.Finite)
    (hSf : (P.map f).support.Finite := by rw [PMF.support_map]; exact hS.image f) :
    supportMinProb (P.map f) hSf = supportMinProb P hS := by
  refine le_antisymm (Finset.le_inf' _ _ fun x hx ↦ ?_) (Finset.le_inf' _ _ fun y hy ↦ ?_)
  · exact (supportMinProb_le_toReal (P.map f) hSf
      (mem_map_support (hS.mem_toFinset.mp hx))).trans_eq
      (congrArg ENNReal.toReal (pmf_map_apply_of_injOn hf (hS.mem_toFinset.mp hx)))
  · obtain ⟨x, hxS, rfl⟩ := (PMF.support_map f P).symm ▸ hSf.mem_toFinset.mp hy
    exact (supportMinProb_le_toReal P hS hxS).trans_eq
      (congrArg ENNReal.toReal (pmf_map_apply_of_injOn hf hxS).symm)
/-- When $\gamma > 0$ and $1 \le \alpha_\gamma^\star$, $p_{\gamma,b} < 1 / 2$. -/
theorem focalUpperRoot_lt_half_of_one_le_alpha (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (h1 : 1 ≤ focalAlphaStar γ P) : focalUpperRoot γ P < 1 / 2 :=
  ((phiFocal_strictAntiOn_Ico hγ).lt_iff_gt
    ⟨((phiFocalPeak_lt_wConst hγ).trans wConst_mem_Ioo.2).le, by norm_num⟩
    ⟨phiFocalPeak_le_focalUpperRoot hγ hN, focalUpperRoot_lt_one hγ hN⟩).mp
    ((phiFocal_half_lt_one hγ).trans_le (h1.trans_eq (phiFocal_focalUpperRoot hγ hN).symm))
/-- On any binary support ($|\mathcal{S}| = 2$) with $\gamma > 0$, $p_{\gamma,a} < p_{\min}$. -/
theorem binary_lowerRoot_lt_min (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : hS.toFinset.card = 2) : focalLowerRoot γ P < supportMinProb P hS := by
  have hN := nontrivial_of_two_le_card hS (by omega); by_contra! hle
  have h1 := ((focalLowerRoot_pos_iff hγ hN).mp ((supportMinProb_pos P hS).trans_le hle)).le
  have hM : 1 / 2 ≤ supportSortedProb P hS ⟨0, by omega⟩ := by
    simpa [hcard, supportSortedProb_zero_eq_max P hS (by omega)] using
      inv_card_le_supportMaxProb P hS
  have hd0 := supportDiffVec_pos_of_upperRoot_lt hγ hS hN
    ((focalUpperRoot_lt_half_of_one_le_alpha hγ hN h1).trans_le hM)
  have hd1 := supportDiffVec_nonneg_of_le_lowerRoot hγ hS hN
    (supportSortedProb_idx_eq_min hS (k := 1) (by omega) ▸ hle)
  linarith [(sum_fin2 hcard (supportDiffVec γ P hS)).symm.trans (sum_supportDiffVec hγ.le P hS)]
/-- On non-uniform binary support ($|\mathcal{S}| = 2$, $\gamma > 0$), $d_1 > 0$ and $d_2 < 0$. -/
theorem binary_regime_strict_of_nonuniform (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : hS.toFinset.card = 2) (hnu : ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂) :
    0 < supportDiffVec γ P hS ⟨0, by omega⟩ ∧ supportDiffVec γ P hS ⟨1, by omega⟩ < 0 := by
  obtain ⟨_, hd0, hd1⟩ := noOversuppression_bounds hγ hS
    ((supportMinProb_lt_supportMaxProb_iff P hS).mpr hnu) (binary_lowerRoot_lt_min hγ hS hcard)
  exact ⟨hd0, by convert hd1 using 2; ext; dsimp; omega⟩
/-- On any binary support ($|\mathcal{S}| = 2$) with $\gamma > 0$, $0 \le d_1$ and $d_2 \le 0$. -/
theorem binary_regime_diff_nonneg (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : hS.toFinset.card = 2) :
    0 ≤ supportDiffVec γ P hS ⟨0, by omega⟩ ∧ supportDiffVec γ P hS ⟨1, by omega⟩ ≤ 0 := by
  by_cases hnu : ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂
  · obtain ⟨h0, h1⟩ := binary_regime_strict_of_nonuniform hγ hS hcard hnu; exact ⟨h0.le, h1.le⟩
  · push Not at hnu; rw [(supportDiffVec_eq_zero_of_zero_or_uniform hγ.le hS (Or.inr hnu)).1]; simp
/-- Conjecture: $p_{\gamma,a} < p_{\min}$ for all full-support `PMF (Fin 3)` and $\gamma > 0$. -/
def ternaryNoOversuppressionConjecture : Prop := ∀ (P : PMF (Fin 3)), P.support = Set.univ →
  ∀ γ : ℝ, 0 < γ → focalLowerRoot γ P < supportMinProb P (Set.toFinite _)
theorem ternaryNoOversuppressionConjecture_def : ternaryNoOversuppressionConjecture =
  (∀ (P : PMF (Fin 3)), P.support = Set.univ →
    ∀ γ : ℝ, 0 < γ → focalLowerRoot γ P < supportMinProb P (Set.toFinite _)) := rfl
/-- Universe-polymorphic characterization of `ternaryNoOversuppressionConjecture` on card $3$. -/
theorem ternaryNoOversuppressionConjecture_iff_forall : ternaryNoOversuppressionConjecture ↔
    ∀ (X : Type*) (P : PMF X) (hS : P.support.Finite),
      hS.toFinset.card = 3 → ∀ γ : ℝ, 0 < γ → focalLowerRoot γ P < supportMinProb P hS := by
  refine ⟨fun hconj X P hS hcard γ hγ ↦ ?_, fun hall P hsupp γ hγ ↦ ?_⟩
  · classical
    let f : X → Fin 3 := fun x ↦
      if hx : x ∈ hS.toFinset then finCongr hcard (hS.toFinset.equivFin ⟨x, hx⟩) else 0
    have hf : Set.InjOn f P.support := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      dsimp only [f] at heq; rw [dite_true_of _ _ (hS.mem_toFinset.mpr hx₁),
        dite_true_of _ _ (hS.mem_toFinset.mpr hx₂)] at heq; simpa using heq
    have hsupp : (P.map f).support = Set.univ := by
      rw [PMF.support_map, Set.eq_univ_iff_forall]; intro i
      let y := hS.toFinset.equivFin.symm (finCongr hcard.symm i)
      refine ⟨y.1, hS.mem_toFinset.mp y.2, ?_⟩; dsimp only [f]; rw [dite_true_of _ _ y.2]; simp [y]
    rw [← focalLowerRoot_map_of_injOn γ hf, ← supportMinProb_map_of_injOn hf hS (Set.toFinite _)]
    exact hconj (P.map f) hsupp γ hγ
  · let f : Fin 3 → ULift (Fin 3) := ULift.up; have hSf : (P.map f).support.Finite := Set.toFinite _
    have hf : Set.InjOn f P.support := ULift.up_injective.injOn
    have hs : (P.map f).support = Set.univ := by
      rw [PMF.support_map, hsupp, Set.image_univ]; exact Equiv.ulift.symm.surjective.range_eq
    have hc : hSf.toFinset.card = 3 := by
      rw [show hSf.toFinset = Finset.univ by ext x; rw [hSf.mem_toFinset, hs]; simp]; simp
    rw [← focalLowerRoot_map_of_injOn γ hf, ← supportMinProb_map_of_injOn hf (Set.toFinite _) hSf]
    exact hall (ULift (Fin 3)) (P.map f) hSf hc γ hγ
/-- When $\gamma > 0$ and $1 \le \alpha_\gamma^\star$, $p_{\gamma,b} < (1 - p_{\gamma,a}) / 2$. -/
theorem focalUpperRoot_lt_one_sub_lowerRoot_div_two (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (h1 : 1 ≤ focalAlphaStar γ P) : focalUpperRoot γ P < (1 - focalLowerRoot γ P) / 2 := by
  rcases eq_or_lt_of_le h1 with heq | hgt
  · rw [(focalLowerRoot_eq_zero_iff hγ hN).mpr heq.symm.le, sub_zero]
    exact focalUpperRoot_lt_half_of_one_le_alpha hγ hN h1
  · set a := focalLowerRoot γ P; have ha_pos : 0 < a := (focalLowerRoot_pos_iff hγ hN).mpr hgt
    have hpk := (phiFocalPeak_lt_wConst hγ).trans wConst_mem_Ioo_fifth_fourth.2
    have ha_lt : a < 1 / 4 := (focalLowerRoot_le_phiFocalPeak hγ hN).trans_lt hpk
    exact ((phiFocal_strictAntiOn_Ico hγ).lt_iff_gt ⟨by linarith, by linarith⟩
      ⟨phiFocalPeak_le_focalUpperRoot hγ hN, focalUpperRoot_lt_one hγ hN⟩).mp
      ((phiFocal_one_sub_div_two_lt hγ ha_pos (by linarith)).trans_eq
        ((phiFocal_focalLowerRoot hγ hN hgt).trans (phiFocal_focalUpperRoot hγ hN).symm))
/-- On any ternary support ($|\mathcal{S}| = 3$) with $\gamma > 0$, $0 \le d_1$. -/
theorem ternary_regime_first_diff_nonneg (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : hS.toFinset.card = 3) : 0 ≤ supportDiffVec γ P hS ⟨0, by omega⟩ := by
  let s := supportSortedProb P hS; let d := supportDiffVec γ P hS
  have hN := nontrivial_of_two_le_card hS (by omega); by_contra! hd0_neg
  have hsp := (sum_fin3 hcard s).symm.trans (sum_supportSortedProb P hS)
  have hsd := (sum_fin3 hcard d).symm.trans (sum_supportDiffVec hγ.le P hS)
  have hp0 : s ⟨0, by omega⟩ < focalUpperRoot γ P := by
    by_contra! hge; exact hd0_neg.not_ge (supportDiffVec_nonneg_of_upperRoot_le hγ hS hN hge)
  have hp10 : s ⟨1, by omega⟩ ≤ s ⟨0, by omega⟩ := supportSortedProb_antitone P hS (by simp)
  have hp21 : s ⟨2, by omega⟩ ≤ s ⟨1, by omega⟩ := supportSortedProb_antitone P hS (by simp)
  have hp2a : s ⟨2, by omega⟩ ≤ focalLowerRoot γ P := by
    by_contra! ha; linarith [supportDiffVec_neg_of_mem_Ioo hγ hS hN
      ⟨ha.trans_le hp21, hp10.trans_lt hp0⟩, supportDiffVec_neg_of_mem_Ioo hγ hS hN
      ⟨ha, (hp21.trans hp10).trans_lt hp0⟩]
  have h1 := (focalLowerRoot_pos_iff hγ hN).mp ((supportSortedProb_pos P hS _).trans_le hp2a)
  linarith [focalUpperRoot_lt_one_sub_lowerRoot_div_two hγ hN h1.le]
/-- On uniform ternary support ($|\mathcal{S}| = 3$, $\gamma > 0$), $p_{\gamma,a} < p_{\min}$. -/
theorem ternary_lowerRoot_lt_min_of_uniform (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : hS.toFinset.card = 3) (hunif : ∀ x₁ ∈ P.support, ∀ x₂ ∈ P.support, P x₁ = P x₂) :
    focalLowerRoot γ P < supportMinProb P hS := by
  have hN := nontrivial_of_two_le_card hS (by omega); have h3 : 1 / 3 ≤ supportMinProb P hS := by
    simpa [hcard, min_eq_max_of_not_nonuniform hS fun ⟨x₁, h₁, x₂, h₂, hne⟩ ↦
      hne (hunif x₁ h₁ x₂ h₂)] using inv_card_le_supportMaxProb P hS
  linarith [(focalLowerRoot_le_phiFocalPeak hγ hN).trans_lt
    ((phiFocalPeak_lt_wConst hγ).trans wConst_mem_Ioo_fifth_fourth.2)]
/-- For non-uniform $|\mathcal{S}| = 3$ and $\gamma > 0$, $p_{\gamma,a} < p_{\min} \iff d_3 < 0$. -/
theorem ternary_lowerRoot_lt_min_iff_third_diff_neg (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : hS.toFinset.card = 3) (hnu : ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂) :
    focalLowerRoot γ P < supportMinProb P hS ↔ supportDiffVec γ P hS ⟨2, by omega⟩ < 0 := by
  have hN := nontrivial_of_two_le_card hS (by omega); refine ⟨fun ha ↦ ?_, fun hd2 ↦ ?_⟩
  · convert (noOversuppression_bounds hγ hS
      ((supportMinProb_lt_supportMaxProb_iff P hS).mpr hnu) ha).2.2 using 2; ext; dsimp; omega
  · by_contra! hle; exact hd2.not_ge (supportDiffVec_nonneg_of_le_lowerRoot hγ hS hN
      (supportSortedProb_idx_eq_min hS (k := 2) (by omega) ▸ hle))
/-- On any non-uniform ternary support ($|\mathcal{S}| = 3$) with $\gamma > 0$ and $0 \le d_2$,
$p_{\gamma,a} < p_{\min}$ and $d_3 < 0$. -/
theorem ternary_lowerRoot_lt_min_of_second_diff_nonneg (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : hS.toFinset.card = 3) (hnu : ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂)
    (hd1 : 0 ≤ supportDiffVec γ P hS ⟨1, by omega⟩) :
    focalLowerRoot γ P < supportMinProb P hS ∧ supportDiffVec γ P hS ⟨2, by omega⟩ < 0 := by
  have hd0 := ternary_regime_first_diff_nonneg hγ hS hcard
  have hsd := (sum_fin3 hcard (supportDiffVec γ P hS)).symm.trans (sum_supportDiffVec hγ.le P hS)
  have hd2 : supportDiffVec γ P hS ⟨2, by omega⟩ < 0 := by
    by_contra! hd2_nn; obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnu
    have hd_zero : supportDiffVec γ P hS = 0 := funext fun i ↦ by
      rw [Pi.zero_apply]; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => linarith | ⟨_ + 3, _⟩ => omega
    have heq := (supportDiffVec_eq_zero_iff hγ.le P hS).mp hd_zero
    exact hne ((((focalOptim_eq_self_iff_uniform_of_encard_le_three hγ.le
      (hS.encard_eq_coe_toFinset_card.trans_le (by simp [hcard]))).mp heq).resolve_left hγ.ne')
      x₁ hx₁ x₂ hx₂)
  exact ⟨(ternary_lowerRoot_lt_min_iff_third_diff_neg hγ hS hcard hnu).mpr hd2, hd2⟩
private lemma phiFocal_one_fifth_pow_five {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (phiFocal (1 / 5) p) ^ 5 = ((1 - p) ^ 4)⁻¹ * (p / 5 * Real.log (1 / p) + (1 - p)) ^ 5 := by
  have hsub := sub_pos.mpr hp.2; rw [phiFocal_eq hp.1.ne', mul_pow, ← Real.rpow_mul_natCast hsub.le,
    show ((1 / 5 : ℝ) - 1) * (5 : ℕ) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hsub.le, Real.rpow_natCast]; congr 1; ring
private lemma phi5_lt_of_pow {p B : ℝ} (hp : p ∈ Ioo 0 1) {a b : ℕ} (hb : (0 : ℝ) < b)
    (hpw : (1 / p) ^ b ≤ (2.7182818283 : ℝ) ^ a)
    (hB : ((1 - p) ^ 4)⁻¹ * (p / 5 * ((a : ℝ) / b) + (1 - p)) ^ 5 < B) :
    (phiFocal (1 / 5) p) ^ 5 < B := by
  obtain ⟨hp1, hp2⟩ := hp; have hL := log_le_of_pow_le (one_div_pos.mpr hp1) hb hpw
  have hlog : 0 < Real.log (1 / p) := logLoss_pos hp1 hp2; have hsub := sub_pos.mpr hp2
  rw [phiFocal_one_fifth_pow_five ⟨hp1, hp2⟩]; exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by nlinarith) 5) (by positivity)).trans_lt hB
private lemma lt_phi5_of_pow {p A : ℝ} (hp : p ∈ Ioo 0 1) {a b : ℕ} (hb : (0 : ℝ) < b)
    (hpw : (2.7182818286 : ℝ) ^ a ≤ (1 / p) ^ b)
    (hA : A ≤ ((1 - p) ^ 4)⁻¹ * (p / 5 * ((a : ℝ) / b) + (1 - p)) ^ 5) :
    A ≤ (phiFocal (1 / 5) p) ^ 5 := by
  obtain ⟨hp1, hp2⟩ := hp; have hL := le_log_of_le_pow (one_div_pos.mpr hp1) hb hpw
  have hsub := sub_pos.mpr hp2; rw [phiFocal_one_fifth_pow_five ⟨hp1, hp2⟩]
  exact hA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) 5)
    (by positivity))
/-- Normalization $\sum_{i=0}^3 w_i = 1$ for the weights $(20/51, 20/51, 10/51, 1/51)$. -/
theorem oversuppressionExample_sum_eq_one :
    ∑ i : Fin 4, (![20 / 51, 20 / 51, 10 / 51, 1 / 51] : Fin 4 → ℝ≥0∞) i = 1 := by
  rw [Fin.sum_univ_four]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv,
    ← add_mul]; change ((20 + 20 + 10 + 1 : ℝ≥0∞)) * 51⁻¹ = 1; norm_num
  exact ENNReal.mul_inv_cancel (a := 51) (by norm_num) (by norm_num)
/-- PMF $(20/51, 20/51, 10/51, 1/51)$ witnessing $p_{\min} < p_{\gamma,a}$ at $\gamma = 1/5$. -/
def oversuppressionExamplePMF : PMF (Fin 4) :=
  PMF.ofFintype ![20 / 51, 20 / 51, 10 / 51, 1 / 51] oversuppressionExample_sum_eq_one
theorem oversuppressionExamplePMF_def : oversuppressionExamplePMF =
  PMF.ofFintype ![20 / 51, 20 / 51, 10 / 51, 1 / 51] oversuppressionExample_sum_eq_one := rfl
/-- Full support of `oversuppressionExamplePMF` on `Fin 4`. -/
@[simp] theorem oversuppressionExamplePMF_support :
    oversuppressionExamplePMF.support = Set.univ := by
  ext i; simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, oversuppressionExamplePMF,
    PMF.ofFintype_apply]; fin_cases i <;> simp
private abbrev wEx : Fin 4 → ℝ := ![20 / 51, 20 / 51, 10 / 51, 1 / 51]
private abbrev PEx : PMF (Fin 4) := oversuppressionExamplePMF
private lemma oversuppressionExample_toReal (i : Fin 4) : (PEx i).toReal = wEx i := by
  fin_cases i <;> simp [PEx, wEx, oversuppressionExamplePMF, PMF.ofFintype_apply,
    ENNReal.toReal_div]
private lemma decSort_comp_finCongr {m n : ℕ} (h : m = n) (v : Fin m → ℝ) :
    TauCeti.decSort v ∘ finCongr h.symm = TauCeti.decSort (v ∘ finCongr h.symm) := by subst h; rfl
private lemma oversuppressionExample_sorted (hS : PEx.support.Finite) :
    ∃ hcard : hS.toFinset.card = 4,
      ∀ k : Fin 4, supportSortedProb PEx hS (finCongr hcard.symm k) = wEx k := by
  have hfin : hS.toFinset = Finset.univ := by ext i; simp [PEx, oversuppressionExamplePMF_support]
  have hcard : hS.toFinset.card = 4 := by rw [hfin]; simp
  refine ⟨hcard, fun k ↦ ?_⟩; have ha : Antitone wEx := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (revert hij; norm_num [wEx])
  let u : Fin hS.toFinset.card → ℝ := fun j ↦ (PEx (hS.toFinset.equivFin.symm j)).toReal
  let σ : Equiv.Perm (Fin 4) := ⟨fun j ↦ (hS.toFinset.equivFin.symm (finCongr hcard.symm j)).1,
    fun j ↦ finCongr hcard (hS.toFinset.equivFin ⟨j, hfin ▸ Finset.mem_univ j⟩),
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  have h : Equiv.refl _ = Tuple.sortDesc wEx := Tuple.eq_sortDesc_iff.mpr ⟨ha, fun _ _ e _ ↦ e⟩
  have hself : TauCeti.decSort wEx = wEx := by rw [TauCeti.decSort_eq_comp_sortDesc, ← h]; rfl
  change (TauCeti.decSort u ∘ finCongr hcard.symm) k = wEx k
  rw [decSort_comp_finCongr hcard u, show u ∘ finCongr hcard.symm = wEx ∘ σ from
    funext fun j ↦ oversuppressionExample_toReal (σ j), TauCeti.decSort_comp_perm, hself]
private lemma oversuppressionExample_phi_bounds :
    phiFocal (1 / 5) (1 / 51) < phiFocal (1 / 5) (20 / 51) ∧
      phiFocal (1 / 5) (20 / 51) < focalAlphaStar (1 / 5) PEx := by
  have hp1 : (1 / 51 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hp20 : (20 / 51 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h20_ub : (phiFocal (1 / 5) (20 / 51)) ^ 5 < 1.079 :=
    phi5_lt_of_pow hp20 (a := 16) (b := 17) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨lt_of_pow_lt_pow_left₀ 5 (phiFocal_pos (by norm_num) hp20).le
    ((phi5_lt_of_pow (B := 1.068) hp1 (a := 4) (b := 1) (by norm_num) (by norm_num)
      (by norm_num)).trans_le (lt_phi5_of_pow (A := 1.068) hp20 (a := 14) (b := 15)
        (by norm_num) (by norm_num) (by norm_num))), ?_⟩
  set α₀ := phiFocal (1 / 5) (20 / 51); have hα₀ : 0 < α₀ := phiFocal_pos (by norm_num) hp20
  have hN : PEx.support.Nontrivial := ⟨0, by simp [PEx], 1, by simp [PEx], by decide⟩
  rw [lt_focalAlphaStar_iff (by norm_num) hN hα₀, focalNormFunc_def]; classical
  have htsum : (∑' i : Fin 4, if i ∈ PEx.support then
        focalLossDerivInvExt (1 / 5) (-α₀ / (PEx i).toReal) else (0 : ℝ)) =
      ∑ i : Fin 4, focalLossDerivInvExt (1 / 5) (-α₀ / wEx i) :=
    (tsum_fintype _).trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (oversuppressionExamplePMF_support ▸ mem_univ i) hn,
        oversuppressionExample_toReal i])
  rw [htsum, Fin.sum_univ_four]; simp only [wEx, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  have h_inv : ∀ {p q : ℝ} {a b : ℕ}, p ∈ Ioo 0 1 → q ∈ Ioo 0 1 → (0 : ℝ) < b →
      (2.7182818286 : ℝ) ^ a ≤ (1 / q) ^ b →
      q ^ 5 * 1.079 < p ^ 5 * (((1 - q) ^ 4)⁻¹ * (q / 5 * ((a : ℝ) / b) + (1 - q)) ^ 5) →
      q < focalLossDerivInvExt (1 / 5) (-α₀ / p) := fun {p q a b} hp ⟨hq1, hq2⟩ hb hpw hnum ↦ by
    have hpow : (q * α₀) ^ 5 < (p * phiFocal (1 / 5) q) ^ 5 := by
      rw [mul_pow, mul_pow]; exact (mul_lt_mul_of_pos_left h20_ub (pow_pos hq1 5)).trans
        (hnum.trans_le (mul_le_mul_of_nonneg_left (lt_phi5_of_pow ⟨hq1, hq2⟩ hb hpw le_rfl)
          (pow_nonneg hp.1.le 5)))
    have hmul := lt_of_pow_lt_pow_left₀ 5
      (mul_nonneg hp.1.le (phiFocal_pos (by norm_num) ⟨hq1, hq2⟩).le) hpow
    have hderiv : focalLossDeriv (1 / 5) q < -α₀ / p := by
      rw [phiFocal_def] at hmul; rw [lt_div_iff₀ hp.1]; nlinarith
    have ht : -α₀ / p < focalDerivUpper (1 / 5) := by
      rw [focalDerivUpper_of_pos (by norm_num)]; exact div_neg_of_neg_of_pos (by linarith) hp.1
    rw [focalLossDerivInvExt_of_lt ht,
      ← focalLossDerivInv_focalLossDeriv (γ := 1 / 5) (by norm_num) ⟨hq1, hq2⟩]
    exact focalLossDerivInv_strictMonoOn (by norm_num)
      (mapsTo_focalLossDeriv (by norm_num) ⟨hq1, hq2⟩) ht hderiv
  have h20 : focalLossDerivInvExt (1 / 5) (-α₀ / (20 / 51)) = 20 / 51 := by
    rw [show -α₀ / (20 / 51) = focalLossDeriv (1 / 5) (20 / 51) by
        dsimp [α₀]; rw [phiFocal_def]; ring,
      focalLossDerivInvExt_of_lt (mapsTo_focalLossDeriv (by norm_num) hp20),
      focalLossDerivInv_focalLossDeriv (by norm_num) hp20]
  linarith [h_inv (p := 10 / 51) (q := 67 / 340) (a := 8) (b := 5) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num),
    h_inv (p := 1 / 51) (q := 19 / 1020) (a := 3) (b := 1) hp1 ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num) (by norm_num)]
/-- Sign pattern $(+, +, -, +)$ of `supportDiffVec` for `oversuppressionExamplePMF` at $1/5$. -/
theorem oversuppressionExample_diff_signs
    (hS : oversuppressionExamplePMF.support.Finite := Set.toFinite _) :
    ∃ hcard : hS.toFinset.card = 4,
      0 < supportDiffVec (1 / 5) oversuppressionExamplePMF hS ⟨0, by omega⟩ ∧
      0 < supportDiffVec (1 / 5) oversuppressionExamplePMF hS ⟨1, by omega⟩ ∧
      supportDiffVec (1 / 5) oversuppressionExamplePMF hS ⟨2, by omega⟩ < 0 ∧
      0 < supportDiffVec (1 / 5) oversuppressionExamplePMF hS ⟨3, by omega⟩ := by
  obtain ⟨h12, h20⟩ := oversuppressionExample_phi_bounds
  have hN : PEx.support.Nontrivial := ⟨0, by simp [PEx], 1, by simp [PEx], by decide⟩
  obtain ⟨hcard, hsort⟩ := oversuppressionExample_sorted hS; refine ⟨hcard, ?_⟩
  have hp : ∀ (k : Fin 4) (ik : Fin hS.toFinset.card), ik = finCongr hcard.symm k →
      phiFocal (1 / 5) (wEx k) < focalAlphaStar (1 / 5) PEx →
      0 < supportDiffVec (1 / 5) PEx hS ik := fun k ik hik hphi ↦ by
    obtain ⟨x, hx, hpx, _, hdx⟩ := exists_mem_support_eq_supportSortedProb
      (by norm_num : (0 : ℝ) ≤ 1 / 5) PEx hS ik
    rwa [← hdx, focalPointwiseDiff_pos_iff_phiFocal (by norm_num) hN hx, hpx, hik, hsort k]
  have d0 := hp 0 ⟨0, by omega⟩ (by ext; simp) h20; have d1 := hp 1 ⟨1, by omega⟩ (by ext; simp) h20
  have d3 := hp 3 ⟨3, by omega⟩ (by ext; simp) (h12.trans h20)
  refine ⟨d0, d1, ?_, d3⟩; linarith [(sum_fin4 hcard (supportDiffVec (1 / 5) PEx hS)).symm.trans
    (sum_supportDiffVec (by norm_num) PEx hS)]
/-- `oversuppressionExamplePMF` has $2$ sign variations in `supportDiffVec` at $\gamma = 1/5$. -/
theorem oversuppressionExample_signVariations
    (hS : oversuppressionExamplePMF.support.Finite := Set.toFinite _) :
    (List.ofFn (supportDiffVec (1 / 5) oversuppressionExamplePMF hS)).signVariations = 2 := by
  obtain ⟨hcard, hd0, hd1, hd2, hd3⟩ := oversuppressionExample_diff_signs hS; rw [ofFn_fin4 hcard]
  simp only [List.signVariations_cons, List.signVariations_nil, List.firstSign_nil,
    List.firstSign_cons_of_ne_zero _ hd1.ne', List.firstSign_cons_of_ne_zero _ hd2.ne,
    List.firstSign_cons_of_ne_zero _ hd3.ne', sign_pos hd0, sign_pos hd1, sign_neg hd2,
    sign_pos hd3]; decide
/-- For `oversuppressionExamplePMF` at $\gamma = 1/5$, $p_{\min} < p_{1/5, a}$. -/
theorem oversuppressionExample_min_lt_lowerRoot
    (hS : oversuppressionExamplePMF.support.Finite := Set.toFinite _) :
    supportMinProb oversuppressionExamplePMF hS <
      focalLowerRoot (1 / 5) oversuppressionExamplePMF := by
  obtain ⟨hcard, _, _, hd2, hd3⟩ := oversuppressionExample_diff_signs hS
  have hN : PEx.support.Nontrivial := ⟨0, by simp [PEx], 1, by simp [PEx], by decide⟩
  obtain ⟨x, hx, hpx, _, hdx⟩ := exists_mem_support_eq_supportSortedProb
    (by norm_num : (0 : ℝ) ≤ 1 / 5) PEx hS ⟨3, by omega⟩
  rw [← supportSortedProb_idx_eq_min hS (k := 3) (by omega), ← hpx]
  refine ((focalPointwiseDiff_pos_iff (by norm_num) hN hx).mp (hdx.symm ▸ hd3)).resolve_right
    fun hb ↦ hd2.not_gt (supportDiffVec_pos_of_upperRoot_lt (by norm_num) hS hN (hb.trans_le ?_))
  exact hpx ▸ supportSortedProb_antitone PEx hS (Fin.mk_le_mk.mpr (by omega) :
    (⟨2, by omega⟩ : Fin hS.toFinset.card) ≤ ⟨3, by omega⟩)
/-- If $p_{\max} (-\mathsf{L}_\gamma'(1 / |\mathcal{S}|)) < 1$ with $\gamma > 0$, then
$\alpha_\gamma^\star < 1$, $p_{\gamma,a} = 0$, and $p_{\gamma,a} < p_{\min}$. -/
theorem focalLowerRoot_eq_zero_of_max_mul_deriv_lt_one (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial)
    (hlt : supportMaxProb P hS * (-focalLossDeriv γ (1 / (hS.toFinset.card : ℝ))) < 1) :
    focalAlphaStar γ P < 1 ∧ focalLowerRoot γ P = 0 ∧ focalLowerRoot γ P < supportMinProb P hS := by
  have hα := (focalAlphaStar_le_supportMaxProb_mul hγ.le hS hN).trans_lt hlt
  have ha0 := focalLowerRoot_eq_zero_of_lt_one hα; exact ⟨hα, ha0, ha0 ▸ supportMinProb_pos P hS⟩
/-- If $-\mathsf{L}_\gamma'(1 / |\mathcal{S}|) < 1$ and $\gamma > 0$, then $p_{\gamma,a} = 0$. -/
theorem focalLowerRoot_eq_zero_of_neg_deriv_lt_one (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) (hlt : -focalLossDeriv γ (1 / (hS.toFinset.card : ℝ)) < 1) :
    focalLowerRoot γ P = 0 := by
  have hc : (1 : ℝ) < hS.toFinset.card := Nat.one_lt_cast.mpr (card_ge_two_of_nontrivial hS hN)
  have hp := neg_pos.mpr (focalLossDeriv_neg hγ.le
    ⟨one_div_pos.mpr (zero_lt_one.trans hc), (div_lt_one (zero_lt_one.trans hc)).mpr hc⟩)
  exact (focalLowerRoot_eq_zero_of_max_mul_deriv_lt_one hγ hS hN
    ((mul_le_of_le_one_left hp.le (supportMaxProb_le_one P hS)).trans_lt hlt)).2.1
/-- For every $N \ge 2$, there exists $\bar{\gamma} > 0$ depending only on $N$ such that for all
$\gamma > \bar{\gamma}$, $-\mathsf{L}_\gamma'(1 / N) < 1$ and $p_{\gamma,a} = 0$ on card $N$. -/
theorem exists_gamma_threshold_lowerRoot_eq_zero (N : ℕ) (hN : 2 ≤ N) :
    ∃ γBar : ℝ, 0 < γBar ∧ ∀ γ : ℝ, γBar < γ → -focalLossDeriv γ (1 / (N : ℝ)) < 1 ∧
      ∀ (P : PMF X) (hS : P.support.Finite), hS.toFinset.card = N →
        focalLowerRoot γ P = 0 ∧ focalLowerRoot γ P < supportMinProb P hS := by
  set p : ℝ := 1 / (N : ℝ); have hN1 : (1 : ℝ) < N := Nat.one_lt_cast.mpr (by omega)
  have hp : p ∈ Ioo 0 1 := ⟨by positivity, (div_lt_one (by linarith)).mpr hN1⟩
  have hsub : 0 < 1 - p := sub_pos.mpr hp.2; set a : ℝ := -Real.log (1 - p)
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hsub (by linarith [hp.1]))
  have hlog : 0 < Real.log (1 / p) := logLoss_pos hp.1 hp.2
  set K : ℝ := Real.log (1 / p) + (1 - p) / p; have hK : 0 < K := add_pos hlog (div_pos hsub hp.1)
  refine ⟨max 1 (4 * K / ((1 - p) * a ^ 2)), by positivity, fun γ hγ_gt ↦ ?_⟩
  have hγ1 : 1 < γ := (le_max_left _ _).trans_lt hγ_gt; have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hγK : 4 * K / ((1 - p) * a ^ 2) < γ := (le_max_right _ _).trans_lt hγ_gt
  have hexp : a ^ 2 * γ ^ 2 / 4 < Real.exp (a * γ) := by
    rw [show a ^ 2 * γ ^ 2 / 4 = (a * γ / 2) ^ 2 by ring,
      show a * γ = a * γ / 2 + a * γ / 2 by ring, Real.exp_add, ← sq]
    exact pow_lt_pow_left₀ (by linarith [Real.add_one_le_exp (a * γ / 2)]) (by positivity) (by simp)
  have hrpow : (1 - p) ^ γ < 4 / (a ^ 2 * γ ^ 2) := by
    rw [Real.rpow_def_of_pos hsub, show Real.log (1 - p) * γ = -(a * γ) by dsimp [a]; ring,
      Real.exp_neg, inv_eq_one_div, one_div_lt (Real.exp_pos _) (by positivity)]; linarith
  have hd : -focalLossDeriv γ p < 1 := by
    rw [show -focalLossDeriv γ p = (1 - p) ^ γ / (1 - p) * (γ * Real.log (1 / p) + (1 - p) / p) by
      rw [focalLossDeriv_def, Real.rpow_sub hsub, Real.rpow_one]; ring]
    refine (mul_lt_mul'' (div_lt_div_of_pos_right hrpow hsub)
      (by dsimp [K]; nlinarith [div_pos hsub hp.1] : _ < γ * K) (by positivity)
      (by positivity)).trans ?_
    rw [show (4 / (a ^ 2 * γ ^ 2)) / (1 - p) * (γ * K) = (4 * K / ((1 - p) * a ^ 2)) / γ by
      field_simp [hsub.ne', ha.ne', hγ0.ne']]; exact (div_lt_one hγ0).mpr hγK
  refine ⟨hd, fun P hS hcard ↦ ?_⟩; have ha0 := focalLowerRoot_eq_zero_of_neg_deriv_lt_one hγ0 hS
    (nontrivial_of_two_le_card hS (by omega)) (by simpa [hcard, p] using hd)
  exact ⟨ha0, ha0 ▸ supportMinProb_pos P hS⟩
/-- When $\gamma > \kappa(p_{\min})$ and $\gamma > 0$, $p_{\gamma,a} < p_{\min}$. -/
theorem focalLowerRoot_lt_supportMinProb_of_kappa_lt (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) (hκ : kappaFocal (supportMinProb P hS) < γ) :
    focalLowerRoot γ P < supportMinProb P hS := by
  refine (focalLowerRoot_le_phiFocalPeak hγ hN).trans_lt (by_contra fun h ↦ ?_)
  have hm := kappaFocal_strictAntiOn.antitoneOn (supportProb_mem_Ioo hS hN).1
    (phiFocalPeak_mem_Ioo hγ) (not_lt.mp h); linarith [kappaFocal_phiFocalPeak hγ]
/-- For $\gamma > \kappa(p_{\min})$ on non-uniform support, $d$ has a single sign cutoff $k$. -/
theorem exists_cutoff_supportDiffVec_of_kappa_lt (hγ : 0 < γ) (hS : P.support.Finite)
    (hlt : supportMinProb P hS < supportMaxProb P hS) (hκ : kappaFocal (supportMinProb P hS) < γ) :
    ∃ k : Fin hS.toFinset.card, k.1 + 1 < hS.toFinset.card ∧
      (∀ i : Fin hS.toFinset.card, i ≤ k → 0 ≤ supportDiffVec γ P hS i) ∧
      (∀ i : Fin hS.toFinset.card, k < i → supportDiffVec γ P hS i < 0) := by
  have hN := nontrivial_of_min_lt_max hS hlt
  have hpos := Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)
  have ha := focalLowerRoot_lt_supportMinProb_of_kappa_lt hγ hS hN hκ
  obtain ⟨_, hd0, hd_last⟩ := noOversuppression_bounds hγ hS hlt ha; classical
  let S := Finset.univ.filter fun i : Fin hS.toFinset.card ↦ 0 ≤ supportDiffVec γ P hS i
  have hSne : S.Nonempty := ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0.le⟩⟩
  let k := S.max' hSne; have hk := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hne : k ≠ ⟨hS.toFinset.card - 1, Nat.sub_lt hpos zero_lt_one⟩ := fun e ↦
    hd_last.not_ge (e ▸ hk)
  have hk_lt := lt_of_le_of_ne (Nat.le_sub_one_of_lt k.2) (Fin.val_ne_of_ne hne)
  refine ⟨k, by omega, fun i hik ↦ ?_, fun i hik ↦ by_contra fun hnn ↦
    hik.not_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hnn⟩))⟩
  have hbk : focalUpperRoot γ P ≤ supportSortedProb P hS k := by_contra fun hb ↦
    (supportDiffVec_neg_of_mem_Ioo hγ hS hN ⟨ha.trans_le ((supportSortedProb_last_eq_min P hS
      hpos).symm.trans_le (supportSortedProb_antitone P hS
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2)))), not_le.mp hb⟩).not_ge hk
  exact supportDiffVec_nonneg_of_upperRoot_le hγ hS hN
    (hbk.trans (supportSortedProb_antitone P hS hik))
/-- If $0 < \gamma < \kappa(p_{\max})$ on non-degenerate support, $p_{\max} < p_{\gamma,b}$. -/
theorem supportMaxProb_lt_focalUpperRoot_of_lt_kappa (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) (hκ : γ < kappaFocal (supportMaxProb P hS)) :
    supportMaxProb P hS < focalUpperRoot γ P := by
  refine lt_of_lt_of_le ?_ (phiFocalPeak_le_focalUpperRoot hγ hN); by_contra! hge
  have h := kappaFocal_strictAntiOn.antitoneOn (phiFocalPeak_mem_Ioo hγ)
    (supportProb_mem_Ioo hS hN).2 hge; linarith [kappaFocal_phiFocalPeak hγ]
/-- Whenever $0 < \gamma < \kappa(p_{\max})$ and $p_{\min} < p_{\max}$,
$p_{\min} < p_{\gamma,a} < p_{\max} < p_{\gamma,b}$ and $d_{|\mathcal{S}|} > 0$. -/
theorem supportMinProb_lt_focalLowerRoot_of_lt_kappa (hγ : 0 < γ) (hS : P.support.Finite)
    (hlt : supportMinProb P hS < supportMaxProb P hS) (hκ : γ < kappaFocal (supportMaxProb P hS)) :
    supportMinProb P hS < focalLowerRoot γ P ∧ focalLowerRoot γ P < supportMaxProb P hS ∧
      supportMaxProb P hS < focalUpperRoot γ P ∧ 0 < supportDiffVec γ P hS
        ⟨hS.toFinset.card - 1, Nat.sub_lt
          (Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)) zero_lt_one⟩ := by
  have hN := nontrivial_of_min_lt_max hS hlt; obtain ⟨hm, hM⟩ := supportProb_mem_Ioo hS hN
  obtain ⟨haM, hMb⟩ := (focalAlphaStar_lt_phiFocal_iff hγ hN hM).mp
    (focalAlphaStar_lt_phiFocal_supportMaxProb hγ hS hlt hκ)
  have hma := ((phiFocal_lt_focalAlphaStar_iff hγ hN hm).mp
    (phiFocal_supportMinProb_lt_focalAlphaStar hγ hS hlt hκ)).resolve_right (by linarith)
  have hpos := Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)
  exact ⟨hma, haM, hMb, supportDiffVec_pos_of_lt_lowerRoot hγ hS hN
    ((supportSortedProb_last_eq_min P hS hpos).trans_lt hma)⟩
/-- Logarithmic cardinality parameter $n(N) = \log(N / (N - 1))$ used in $\gamma_0(N)$. -/
def focalCardLog (N : ℕ) : ℝ := Real.log ((N : ℝ) / ((N : ℝ) - 1))
theorem focalCardLog_def (N : ℕ) : focalCardLog N = Real.log ((N : ℝ) / ((N : ℝ) - 1)) := rfl
/-- Lambert $W_{-1}$ threshold $\gamma_0(N) = -1 - \frac{1}{n} W_{-1}(-n e^{-n})$. -/
def focalGammaZero (N : ℕ) : ℝ :=
  -1 - (1 / focalCardLog N) * Real.lambertWNeg (-focalCardLog N * Real.exp (-focalCardLog N))
theorem focalGammaZero_def (N : ℕ) : focalGammaZero N = -1 - (1 / focalCardLog N) *
  Real.lambertWNeg (-focalCardLog N * Real.exp (-focalCardLog N)) := rfl
private lemma focalCardLog_bounds {N : ℕ} (hN : 2 ≤ N) :
    0 < focalCardLog N ∧ focalCardLog N ≤ Real.log 2 ∧ focalCardLog N < 1 := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hgt1 : 1 < (N : ℝ) / ((N : ℝ) - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hle : focalCardLog N ≤ Real.log 2 :=
    Real.log_le_log (zero_lt_one.trans hgt1) ((div_le_iff₀ (by linarith)).mpr (by linarith))
  exact ⟨Real.log_pos hgt1, hle, hle.trans_lt ((Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]))⟩
/-- For $N \ge 2$, $-e^{-1} < -n \exp(-n) < 0$ where $n = \log(N / (N - 1))$. -/
theorem neg_focalCardLog_mul_exp_mem_Ioo {N : ℕ} (hN : 2 ≤ N) :
    -Real.exp (-1) < -focalCardLog N * Real.exp (-focalCardLog N) ∧
      -focalCardLog N * Real.exp (-focalCardLog N) < 0 :=
  ⟨lt_of_le_of_ne (Real.neg_exp_neg_one_le_mul_exp _) fun heq ↦ by
      linarith [(Real.mul_exp_eq_neg_exp_neg_one_iff _).mp heq.symm, (focalCardLog_bounds hN).2.2],
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (focalCardLog_bounds hN).1) (Real.exp_pos _)⟩
/-- Principal Lambert branch $W_0$ yields $-1 - \frac{1}{n} W_0(-n e^{-n}) = 0$ for $N \ge 2$. -/
theorem focalGammaZero_principalBranch_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    -1 - (1 / focalCardLog N) *
      Real.lambertW (-focalCardLog N * Real.exp (-focalCardLog N)) = 0 := by
  obtain ⟨hpos, _, hlt1⟩ := focalCardLog_bounds hN
  rw [Real.lambertW_mul_exp_self (by linarith)]; field_simp [hpos.ne']; ring
private lemma lambertWNeg_log_two :
    Real.lambertWNeg (-Real.log 2 * Real.exp (-Real.log 2)) = -2 * Real.log 2 := by
  have hgt : 1 / 2 < Real.log 2 := lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < (3 : ℕ) / (5 : ℕ))
    (le_log_of_le_pow zero_lt_two (p := 3) (q := 5) (by norm_num) (by norm_num))
  rw [show -Real.log 2 * Real.exp (-Real.log 2) = (-2 * Real.log 2) * Real.exp (-2 * Real.log 2) by
    rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, Real.exp_neg,
      Real.exp_log zero_lt_two]; ring, Real.lambertWNeg_mul_exp_self (by linarith)]
/-- At support size $N = 2$, the threshold equals $\gamma_0(2) = 1$. -/
theorem focalGammaZero_two : focalGammaZero 2 = 1 := by
  have hn : focalCardLog 2 = Real.log 2 := by rw [focalCardLog_def]; norm_num
  rw [focalGammaZero_def, hn, lambertWNeg_log_two]; field_simp [(Real.log_pos one_lt_two).ne']; ring
/-- For every support cardinality $N \ge 2$, $1 \le \gamma_0(N)$. -/
theorem one_le_focalGammaZero {N : ℕ} (hN : 2 ≤ N) : 1 ≤ focalGammaZero N := by
  obtain ⟨hn_pos, hn_le, hn_lt1⟩ := focalCardLog_bounds hN
  have hn2 : focalCardLog 2 = Real.log 2 := by rw [focalCardLog_def]; norm_num
  set n := focalCardLog N; set tN := -n * Real.exp (-n)
  set t₂ := -Real.log 2 * Real.exp (-Real.log 2)
  have ht₂ : -Real.exp (-1) < t₂ ∧ t₂ < 0 := by
    simpa [t₂, hn2] using neg_focalCardLog_mul_exp_mem_Ioo (le_refl 2)
  have htN := neg_focalCardLog_mul_exp_mem_Ioo hN; have hle : t₂ ≤ tN := by_contra fun h ↦ by
    have hm := Real.lambertW_strictMonoOn htN.1.le ht₂.1.le (not_le.mp h)
    have hl2 : Real.log 2 < 1 := hn2 ▸ (focalCardLog_bounds (le_refl 2)).2.2
    rw [Real.lambertW_mul_exp_self (by linarith : -1 ≤ -n), show t₂ = (-Real.log 2) *
      Real.exp (-Real.log 2) by rfl, Real.lambertW_mul_exp_self (by linarith)] at hm; linarith
  rw [focalGammaZero_def]; have hdiv : 2 ≤ -(1 / n) * Real.lambertWNeg tN := by
    rw [neg_mul, le_neg, one_div_mul_eq_div, div_le_iff₀ hn_pos]
    linarith [Real.lambertWNeg_antiOn ⟨ht₂.1.le, ht₂.2⟩ ⟨htN.1.le, htN.2⟩ hle, lambertWNeg_log_two]
  linarith
/-- Strict positivity $0 < \gamma_0(N)$ for all $N \ge 2$. -/
theorem focalGammaZero_pos {N : ℕ} (hN : 2 ≤ N) : 0 < focalGammaZero N :=
  zero_lt_one.trans_le (one_le_focalGammaZero hN)
/-- Root identity $(1 / (\gamma_0(N) + 1))^{1 / \gamma_0(N)} = (N - 1) / N$ for $N \ge 2$. -/
theorem rpow_focalGammaZero_eq {N : ℕ} (hN : 2 ≤ N) :
    (1 / (focalGammaZero N + 1)) ^ (1 / focalGammaZero N) = ((N : ℝ) - 1) / (N : ℝ) := by
  set γ₀ := focalGammaZero N; set n := focalCardLog N
  have hγ₀ : 0 < γ₀ := focalGammaZero_pos hN; have hn : 0 < n := (focalCardLog_bounds hN).1
  have ht := neg_focalCardLog_mul_exp_mem_Ioo hN; set w := Real.lambertWNeg (-n * Real.exp (-n))
  have hw : w = -n * (γ₀ + 1) := by
    rw [show γ₀ = -1 - (1 / n) * w from focalGammaZero_def N]; field_simp [hn.ne']; ring
  have hmul : w * Real.exp w = -n * Real.exp (-n) := Real.lambertWNeg_mul_exp ht.1.le ht.2
  rw [hw, show -n * (γ₀ + 1) = -n + (-n * γ₀) by ring, Real.exp_add] at hmul
  have hinv : 1 / (γ₀ + 1) = Real.exp (-n * γ₀) := (div_eq_iff (by positivity)).mpr
    (mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hn.ne') (Real.exp_pos (-n)).ne')
      (by linear_combination hmul.symm))
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  rw [hinv, ← Real.exp_mul, show -n * γ₀ * (1 / γ₀) = -n by field_simp [hγ₀.ne']]; dsimp only [n]
  rw [focalCardLog_def, Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith))]
  field_simp [show (N : ℝ) ≠ 0 by linarith, show (N : ℝ) - 1 ≠ 0 by linarith]
/-- Strict monotonicity of $\gamma \mapsto (1 / (\gamma + 1))^{1 / \gamma}$ on $(0, \infty)$. -/
theorem strictMonoOn_inv_add_one_rpow_inv :
    StrictMonoOn (fun γ : ℝ ↦ (1 / (γ + 1)) ^ (1 / γ)) (Ioi 0) := by
  have hd : ∀ γ ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Real.log (t + 1) / t)
      ((γ / (γ + 1) - Real.log (γ + 1)) / γ ^ 2) γ := fun γ hγ ↦ by
    rw [mem_Ioi] at hγ; refine ((((hasDerivAt_id γ).fun_add (hasDerivAt_const γ (1 : ℝ))).log
      (by dsimp; linarith)).fun_div (hasDerivAt_id γ) hγ.ne').congr_deriv ?_
    dsimp; field_simp [hγ.ne', show γ + 1 ≠ 0 by linarith]; ring
  have hanti : StrictAntiOn (fun t : ℝ ↦ Real.log (t + 1) / t) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun γ hγ ↦ (hd γ hγ).continuousAt.continuousWithinAt) fun γ hγ ↦ ?_
    rw [interior_Ioi] at hγ; rw [(hd γ hγ).deriv]; rw [mem_Ioi] at hγ
    have hl := Real.log_lt_sub_one_of_pos (one_div_pos.mpr (by linarith : 0 < γ + 1))
      fun heq ↦ by rw [div_eq_iff (by linarith : γ + 1 ≠ 0)] at heq; linarith
    rw [one_div, Real.log_inv] at hl; exact div_neg_of_neg_of_pos
      (by linarith [show (γ + 1)⁻¹ - 1 = -(γ / (γ + 1)) by field_simp; ring]) (sq_pos_of_pos hγ)
  intro γ₁ h₁ γ₂ h₂ h; rw [mem_Ioi] at h₁ h₂
  have heq : ∀ γ > 0, (1 / (γ + 1)) ^ (1 / γ) = Real.exp (-(Real.log (γ + 1) / γ)) := fun γ hγ ↦ by
    rw [Real.rpow_def_of_pos (one_div_pos.mpr (by linarith)), one_div, Real.log_inv]; ring_nf
  dsimp only; rw [heq γ₁ h₁, heq γ₂ h₂]; exact Real.exp_strictMono (neg_lt_neg (hanti h₁ h₂ h))
private lemma focalUpperRoot_lt_inv_card_of_one_le_alpha_of_gammaZero_lt (hS : P.support.Finite)
    (hcard : 2 ≤ hS.toFinset.card) (h1 : 1 ≤ focalAlphaStar γ P)
    (hγ0 : focalGammaZero hS.toFinset.card < γ) :
    focalUpperRoot γ P < 1 / (hS.toFinset.card : ℝ) := by
  set N := hS.toFinset.card; have hγ := (focalGammaZero_pos hcard).trans hγ0
  have hN := nontrivial_of_two_le_card hS hcard; set b := focalUpperRoot γ P
  have hb : b ∈ Ioo 0 1 := ⟨focalUpperRoot_pos hγ hN, focalUpperRoot_lt_one hγ hN⟩
  have hbu := phiFocal_focalUpperRoot hγ hN
  have hle : 1 ≤ (1 - b) ^ γ * (γ + 1) := by linarith [phiFocal_le_rpow_mul_one_add hγ.le hb]
  have hrp : (1 / (γ + 1)) ^ (1 / γ) ≤ 1 - b :=
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by linarith)).mpr hle)
      (by positivity)).trans_eq ((Real.rpow_mul (sub_pos.mpr hb.2).le γ (1 / γ)).symm.trans
        (by rw [mul_one_div_cancel hγ.ne', Real.rpow_one]))
  have hgt : ((N : ℝ) - 1) / (N : ℝ) < (1 / (γ + 1)) ^ (1 / γ) := rpow_focalGammaZero_eq hcard ▸
    strictMonoOn_inv_add_one_rpow_inv (focalGammaZero_pos hcard) hγ hγ0
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  linarith [show 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) by field_simp [hNp.ne']; ring]
/-- If $p_{\min} < p_{\max}$ and $\gamma > \gamma_0(|\mathcal{S}|)$, $p_{\gamma,b} < p_{\max}$. -/
theorem focalUpperRoot_lt_supportMaxProb_of_gammaZero_lt (hS : P.support.Finite)
    (hlt : supportMinProb P hS < supportMaxProb P hS) (hγ0 : focalGammaZero hS.toFinset.card < γ) :
    focalUpperRoot γ P < supportMaxProb P hS := by
  have hcard := card_ge_two_of_nontrivial hS (nontrivial_of_min_lt_max hS hlt)
  by_cases h1 : 1 ≤ focalAlphaStar γ P
  · exact (focalUpperRoot_lt_inv_card_of_one_le_alpha_of_gammaZero_lt hS hcard h1 hγ0).trans_le
      (inv_card_le_supportMaxProb P hS)
  · exact (noOversuppression_bounds ((focalGammaZero_pos hcard).trans hγ0) hS hlt
      (focalLowerRoot_eq_zero_of_lt_one (not_le.mp h1) ▸ supportMinProb_pos P hS)).1
/-- If $p_{\min} < p_{\max}$ and $\gamma > \gamma_0(|\mathcal{S}|)$, then $d_1 > 0$. -/
theorem first_diff_pos_of_gammaZero_lt (hS : P.support.Finite)
    (hlt : supportMinProb P hS < supportMaxProb P hS) (hγ0 : focalGammaZero hS.toFinset.card < γ) :
    0 < supportDiffVec γ P hS
      ⟨0, Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)⟩ := by
  have hN := nontrivial_of_min_lt_max hS hlt; refine supportDiffVec_pos_of_upperRoot_lt
    ((focalGammaZero_pos (card_ge_two_of_nontrivial hS hN)).trans hγ0) hS hN
    ((focalUpperRoot_lt_supportMaxProb_of_gammaZero_lt hS hlt hγ0).trans_eq
      (supportSortedProb_zero_eq_max P hS
        (Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty))).symm)
/-- On finite support of cardinality $|\mathcal{S}| \ge 2$ with $\gamma > \gamma_0(|\mathcal{S}|)$,
$p_{\gamma,b} \le p_{\max}$ and $0 \le d_1$. -/
theorem focalUpperRoot_le_supportMaxProb_of_gammaZero_lt (hS : P.support.Finite)
    (hcard : 2 ≤ hS.toFinset.card) (hγ0 : focalGammaZero hS.toFinset.card < γ) :
    focalUpperRoot γ P ≤ supportMaxProb P hS ∧ 0 ≤ supportDiffVec γ P hS ⟨0, by omega⟩ := by
  by_cases hlt : supportMinProb P hS < supportMaxProb P hS
  · exact ⟨(focalUpperRoot_lt_supportMaxProb_of_gammaZero_lt hS hlt hγ0).le,
      (first_diff_pos_of_gammaZero_lt hS hlt hγ0).le⟩
  · have hN := nontrivial_of_two_le_card hS hcard; have hγ := (focalGammaZero_pos hcard).trans hγ0
    have hd0 := (supportDiffVec_eq_zero_of_zero_or_uniform hγ.le hS (Or.inr fun x₁ h₁ x₂ h₂ ↦
      by_contra fun hne ↦ hlt ((supportMinProb_lt_supportMaxProb_iff P hS).mpr
        ⟨x₁, h₁, x₂, h₂, hne⟩))).1
    refine ⟨?_, by rw [hd0]; simp⟩; by_cases h1 : 1 ≤ focalAlphaStar γ P
    · exact (focalUpperRoot_lt_inv_card_of_one_le_alpha_of_gammaZero_lt hS hcard h1 hγ0).le.trans
        (inv_card_le_supportMaxProb P hS)
    · push Not at h1; by_contra! hgt; have hneg := supportDiffVec_neg_of_mem_Ioo hγ hS hN
        (i := ⟨0, by omega⟩) ⟨focalLowerRoot_eq_zero_of_lt_one h1 ▸ supportSortedProb_pos P hS _,
          (supportSortedProb_zero_eq_max P hS (by omega)).trans_lt hgt⟩
      rw [hd0] at hneg; exact lt_irrefl (0 : ℝ) hneg
end Papers.arxiv_2603_02533
end
end
