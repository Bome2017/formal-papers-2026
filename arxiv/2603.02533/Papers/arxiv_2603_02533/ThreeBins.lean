module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaimin Shah, Martina Cardone, Alex Dytso,
   "Functional Properties of the Focal-Entropy", arXiv:2603.02533 (v1),
   https://arxiv.org/abs/2603.02533v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2603_02533/README.md. -/
public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.SignVariations
public import Papers.arxiv_2603_02533.FocalMinimizerBounds
import Mathlib.Data.List.FinRange
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.List.SignVariations
/-!
# The Three Bins Property and Sign Variations (`arXiv:2603.02533`, Section 4.2)

Section 4.2 and Appendix C.2 of Jaimin Shah, Martina Cardone, and Alex Dytso, *Functional
Properties of the Focal-Entropy* (`arXiv:2603.02533v1`), proved in Lean under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
* `AISTATS_arXiv_v2.tex` (Section 4.2, ll. 750–828; Appendix C.2,
  ll. 1581–1598): Eq. (38) (`eq:di def`) via `supportDiffVec`, Lemma 1
  (`lem:minimum_num_sign_change`) via `one_le_signVariations_supportDiffVec`, Lemma 2
  (`lemma:Roots`) via `focalLowerRoot`, `focalUpperRoot`, and
  `roots_phiFocal_sub_focalAlphaStar_eq`, Theorem 2 (`thm:Signdi`) via
  `focalPointwiseDiff_nonneg_iff`, `focalPointwiseDiff_neg_iff`,
  `supportDiffVec_nonneg_of_le_lowerRoot`, `supportDiffVec_neg_of_mem_Ioo`, and
  `supportDiffVec_nonneg_of_upperRoot_le`, and Corollary 2 (`cor:NumberOfSignChanges`) via
  `signVariations_supportDiffVec_bounds` and `signVariations_focalPointwiseDiff_infinite_bounds`.
* Errata note (`README.md#formalization-notes`): in Lemma 1 and Corollary 2 of `arXiv:2603.02533v1`,
  having $\ge 1$
  sign change requires $P_\gamma^\star \ne P_X$. -/
@[expose] public section
noncomputable section
open Filter Set SignType
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2603_02533
section Helpers
variable {X : Type*}
private lemma ite_true_of {Q : Prop} [Decidable Q] {α : Type*} (a b : α) (h : Q) :
    (if Q then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma ite_false_of {Q : Prop} [Decidable Q] {α : Type*} (a b : α) (h : ¬ Q) :
    (if Q then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma pmf_summable_toReal (P : PMF X) : Summable (fun x : X ↦ (P x).toReal) :=
  ENNReal.summable_toReal (P.tsum_coe ▸ ENNReal.one_ne_top)
private lemma pmf_tsum_toReal (P : PMF X) : (∑' x : X, (P x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]
private lemma pmf_toReal_pos {P : PMF X} {x : X} (hx : x ∈ P.support) : 0 < (P x).toReal :=
  ENNReal.toReal_pos ((P.mem_support_iff x).mp hx) (P.apply_ne_top x)
private lemma pmf_toReal_lt_one {P : PMF X} (hN : P.support.Nontrivial) (x : X) :
    (P x).toReal < 1 := by
  classical
  by_cases hx : x ∈ P.support
  · obtain ⟨y, hy, hyx⟩ := hN.exists_ne x; have h := (pmf_summable_toReal P).sum_le_tsum {x, y}
      fun _ _ ↦ ENNReal.toReal_nonneg
    rw [Finset.sum_pair hyx.symm, pmf_tsum_toReal P] at h; linarith [pmf_toReal_pos hy]
  · rw [(P.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; exact zero_lt_one
private lemma pmf_mem_Ioo {P : PMF X} (hN : P.support.Nontrivial) {x : X} (hx : x ∈ P.support) :
    (P x).toReal ∈ Ioo 0 1 := ⟨pmf_toReal_pos hx, pmf_toReal_lt_one hN x⟩
private lemma sum_toFinset_toReal_eq_one (P : PMF X) (hS : P.support.Finite) :
    ∑ x ∈ hS.toFinset, (P x).toReal = 1 := by
  have h : (∑' x : X, (P x).toReal) = ∑ x ∈ hS.toFinset, (P x).toReal := tsum_eq_sum fun x hx ↦ by
    rw [(P.apply_eq_zero_iff x).mpr (by simpa [hS.mem_toFinset] using hx), ENNReal.toReal_zero]
  rw [← h, pmf_tsum_toReal P]
private lemma neg_focalAlphaStar_div_lt_upper {γ : ℝ} (hγ : 0 ≤ γ) {P : PMF X}
    (hN : P.support.Nontrivial) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    -focalAlphaStar γ P / p < focalDerivUpper γ :=
  (eq_or_lt_of_le hγ).elim (fun h0 ↦ by
    rw [← h0, focalAlphaStar_zero hN, focalDerivUpper_zero, div_lt_iff₀ hp.1]; linarith [hp.2])
    fun hγ_pos ↦ focalDerivUpper_of_pos hγ_pos ▸
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (focalAlphaStar_pos hγ_pos.le hN)) hp.1
private lemma surjOn_phiFocalExt_left {γ : ℝ} (hγ : 0 < γ) :
    SurjOn (phiFocalExt γ) (Icc 0 (phiFocalPeak γ)) (Icc 1 (phiFocal γ (phiFocalPeak γ))) := by
  have hp := phiFocalPeak_mem_Ioo hγ; have h := intermediate_value_Icc hp.1.le
    ((continuousOn_phiFocalExt hγ.le).mono (Icc_subset_Icc_right hp.2.le))
  rwa [phiFocalExt_zero, phiFocalExt_of_mem_Ioo hp] at h
private lemma surjOn_phiFocalExt_right {γ : ℝ} (hγ : 0 < γ) :
    SurjOn (phiFocalExt γ) (Icc (phiFocalPeak γ) 1) (Icc 0 (phiFocal γ (phiFocalPeak γ))) := by
  have hp := phiFocalPeak_mem_Ioo hγ; have h := intermediate_value_Icc' hp.2.le
    ((continuousOn_phiFocalExt hγ.le).mono (Icc_subset_Icc_left hp.1.le))
  rwa [phiFocalExt_one_of_pos hγ, phiFocalExt_of_mem_Ioo hp] at h
private lemma firstSign_nonneg : ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.firstSign
  | [], _ => by simp
  | a :: tl, hl => if ha : a = 0 then
      by simpa [ha] using firstSign_nonneg fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    else by rw [List.firstSign_cons_of_ne_zero _ ha, sign_nonneg_iff]; exact hl a List.mem_cons_self
private lemma signVariations_eq_zero_of_forall_nonneg :
    ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → l.signVariations = 0
  | [], _ => rfl
  | a :: tl, hl => by
    rw [List.signVariations_cons, signVariations_eq_zero_of_forall_nonneg
      fun x hx ↦ hl x (List.mem_cons_of_mem a hx), add_zero, ite_eq_right_iff]; intro hm
    have ha := sign_nonneg_iff.mpr (hl a List.mem_cons_self)
    have hf := firstSign_nonneg fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    revert ha hf hm; cases sign a <;> cases tl.firstSign <;> decide
private lemma signVariations_eq_zero_of_forall_nonpos {l : List ℝ} (hl : ∀ x ∈ l, x ≤ 0) :
    l.signVariations = 0 :=
  List.signVariations_map_of_sign_eq_neg Left.sign_neg l ▸ signVariations_eq_zero_of_forall_nonneg
    fun _ hy ↦ let ⟨x, hx, heq⟩ := List.mem_map.mp hy; heq ▸ neg_nonneg.mpr (hl x hx)
private lemma eq_of_destutter_len_le_one : ∀ {m : List SignType},
    (m.destutter (· ≠ ·)).length ≤ 1 → ∀ u ∈ m, ∀ v ∈ m, u = v
  | [], _, _, hu, _, _ => nomatch hu
  | [_], _, _, hu, _, hv => (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm
  | a :: b :: tl, hlen, u, hu, v, hv => by
    by_cases hab : a ≠ b
    · rw [List.destutter_cons_cons, ite_true_of _ _ hab] at hlen
      exact absurd (List.length_eq_zero_iff.mp (by simpa using hlen))
        (List.destutter'_ne_nil tl (· ≠ ·))
    · rw [List.destutter_cons_cons, ite_false_of _ _ hab, ← List.destutter_cons'] at hlen
      have hm : ∀ z ∈ a :: b :: tl, z ∈ a :: tl := fun z hz ↦ (List.mem_cons.mp hz).elim
        (· ▸ List.mem_cons_self) fun h ↦ (List.mem_cons.mp h).elim
          (· ▸ of_not_not hab ▸ List.mem_cons_self) (List.mem_cons_of_mem a)
      exact eq_of_destutter_len_le_one hlen u (hm u hu) v (hm v hv)
private lemma one_le_signVariations_of_exists_pos_neg {l : List ℝ}
    (hpos : ∃ x ∈ l, 0 < x) (hneg : ∃ y ∈ l, y < 0) : 1 ≤ l.signVariations := by
  obtain ⟨x, hx, hx0⟩ := hpos; obtain ⟨y, hy, hy0⟩ := hneg; by_contra! hlt
  exact absurd (eq_of_destutter_len_le_one (Nat.le_of_sub_eq_zero (Nat.lt_one_iff.mp hlt))
    1 (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, hx, sign_pos hx0⟩, by decide⟩)
    (-1) (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨y, hy, sign_neg hy0⟩, by decide⟩)) (by decide)
private lemma exists_split_of_pairwise {ι : Type*} {R : ι → ι → Prop} {Q : ι → Prop}
    (hQR : ∀ {i j}, R i j → Q j → Q i) {idx : List ι} (hpw : idx.Pairwise R) :
    ∃ idx₁ idx₂ : List ι, idx = idx₁ ++ idx₂ ∧ (∀ i ∈ idx₁, Q i) ∧ (∀ i ∈ idx₂, ¬ Q i) ∧
      idx₂.Pairwise R := by
  induction idx with
  | nil => exact ⟨[], [], rfl, by simp, by simp, List.Pairwise.nil⟩
  | cons a tl ih =>
    obtain ⟨hrel, htl⟩ := List.pairwise_cons.mp hpw; by_cases ha : Q a
    · obtain ⟨l₁, l₂, rfl, h1, h2, hpw2⟩ := ih htl; exact ⟨a :: l₁, l₂, List.cons_append,
        fun i hi ↦ (List.mem_cons.mp hi).elim (· ▸ ha) (h1 i), h2, hpw2⟩
    · exact ⟨[], a :: tl, rfl, by simp, fun i hi ↦ (List.mem_cons.mp hi).elim (· ▸ ha)
        fun hi' hQi ↦ ha (hQR (hrel i hi') hQi), hpw⟩
private lemma signVariations_map_le_succ_of_split {ι : Type*} {R : ι → ι → Prop} {Q : ι → Prop}
    (hQR : ∀ {i j}, R i j → Q j → Q i) {idx : List ι} (hpw : idx.Pairwise R) (d : ι → ℝ) {k : ℕ}
    (hQ : ∀ i ∈ idx, Q i → 0 ≤ d i)
    (hnQ : ∀ idx₂ : List ι, idx₂.Pairwise R → (∀ i ∈ idx₂, i ∈ idx ∧ ¬ Q i) →
      (idx₂.map d).signVariations ≤ k) : (idx.map d).signVariations ≤ k + 1 := by
  obtain ⟨idx₁, idx₂, rfl, h1, h2, hpw₂⟩ := exists_split_of_pairwise @hQR hpw
  rw [List.map_append, List.signVariations_append]
  have hv1 := signVariations_eq_zero_of_forall_nonneg (l := idx₁.map d) fun _ hy ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; exact hQ i (List.mem_append_left _ hi) (h1 i hi)
  have hv2 := hnQ idx₂ hpw₂ fun i hi ↦ ⟨List.mem_append_right _ hi, h2 i hi⟩; split_ifs <;> omega
private lemma signVariations_le_one_of_two_blocks {ι : Type*} (idx : List ι) (p d : ι → ℝ) (b : ℝ)
    (hpw : idx.Pairwise (fun i j ↦ p j ≤ p i)) (hge : ∀ i ∈ idx, b ≤ p i → 0 ≤ d i)
    (hlt : ∀ i ∈ idx, p i < b → d i ≤ 0) : (idx.map d).signVariations ≤ 1 :=
  signVariations_map_le_succ_of_split (Q := fun i ↦ b ≤ p i) (fun hji hbj ↦ hbj.trans hji) hpw d
    hge fun _ _ h2 ↦ (signVariations_eq_zero_of_forall_nonpos fun _ hy ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; exact hlt i (h2 i hi).1 (not_le.mp (h2 i hi).2)).le
private lemma signVariations_le_two_of_three_blocks {ι : Type*} (idx : List ι) (p d : ι → ℝ)
    (a b : ℝ) (hpw : idx.Pairwise (fun i j ↦ p j ≤ p i)) (hge : ∀ i ∈ idx, b ≤ p i → 0 ≤ d i)
    (hmid : ∀ i ∈ idx, p i ∈ Ioo a b → d i ≤ 0) (hle : ∀ i ∈ idx, p i ≤ a → 0 ≤ d i) :
    (idx.map d).signVariations ≤ 2 :=
  signVariations_map_le_succ_of_split (Q := fun i ↦ b ≤ p i) (fun hji hbj ↦ hbj.trans hji) hpw d
    hge fun idx₂ hpw₂ h2 ↦ by
      rw [← List.signVariations_map_of_sign_eq_neg Left.sign_neg (idx₂.map d), List.map_map]
      exact signVariations_map_le_succ_of_split (Q := fun i ↦ a < p i)
        (fun hji haj ↦ haj.trans_le hji) hpw₂ (fun i ↦ -d i)
        (fun i hi ha ↦ neg_nonneg.mpr (hmid i (h2 i hi).1 ⟨ha, not_le.mp (h2 i hi).2⟩))
        fun _ _ h3 ↦ (signVariations_eq_zero_of_forall_nonpos fun _ hy ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
          exact neg_nonpos.mpr (hle i (h2 i (h3 i hi).1).1 (not_lt.mp (h3 i hi).2))).le
end Helpers
section Roots
variable {X : Type*} {γ : ℝ} {P : PMF X}
/-- For $\gamma > 0$ and non-degenerate $P_X$, $\alpha_\gamma^\star \le \phi_\gamma(p_\gamma^+)$. -/
theorem focalAlphaStar_le_phiFocalPeak (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    focalAlphaStar γ P ≤ phiFocal γ (phiFocalPeak γ) :=
  (focalAlphaStar_le_sSup_phiFocal hγ.le hN).trans (csSup_le
    ⟨phiFocal γ (phiFocalPeak γ), phiFocalPeak γ, phiFocalPeak_mem_Ioo hγ, rfl⟩
    fun _ ⟨_, hp, heq⟩ ↦ heq ▸ isMaxOn_phiFocal_phiFocalPeak hγ hp)
/-- If some $p_x \ne p_\gamma^+$, then $\alpha_\gamma^\star < \phi_\gamma(p_\gamma^+)$. -/
theorem focalAlphaStar_lt_phiFocalPeak_of_exists_ne (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (hex : ∃ x ∈ P.support, (P x).toReal ≠ phiFocalPeak γ) :
    focalAlphaStar γ P < phiFocal γ (phiFocalPeak γ) := by
  classical
  set M := phiFocal γ (phiFocalPeak γ); obtain ⟨x₀, hx₀, hne₀⟩ := hex
  have hM := zero_lt_one.trans (one_lt_phiFocal_phiFocalPeak hγ)
  have hId : ∀ p ∈ Ioo (0 : ℝ) 1, focalLossDerivInvExt γ (focalLossDeriv γ p) = p := fun _ hp ↦
    (focalLossDerivInvExt_of_lt (mapsTo_focalLossDeriv hγ.le hp)).trans
      (focalLossDerivInv_focalLossDeriv hγ.le hp)
  rw [focalAlphaStar_lt_iff hγ.le hN hM, focalNormFunc_def, ← pmf_tsum_toReal P]
  refine (summable_focalNormFunc hγ.le P hM).tsum_lt_tsum (fun x ↦ ?_) (i := x₀) ?_
    (pmf_summable_toReal P)
  · by_cases hx : x ∈ P.support
    · rw [ite_true_of _ _ hx]; have hp := pmf_mem_Ioo hN hx
      have hphi : phiFocal γ (P x).toReal ≤ M := isMaxOn_phiFocal_phiFocalPeak hγ hp
      rw [phiFocal_def] at hphi; exact (focalLossDerivInvExt_monotone hγ.le
        ((div_le_iff₀ hp.1).mpr (by linarith))).trans_eq (hId _ hp)
    · rw [ite_false_of _ _ hx]; exact ENNReal.toReal_nonneg
  · rw [ite_true_of _ _ hx₀]; have hp₀ := pmf_mem_Ioo hN hx₀
    have hphi : phiFocal γ (P x₀).toReal < M := phiFocal_lt_phiFocalPeak_of_ne hγ hp₀ hne₀
    rw [phiFocal_def] at hphi; have hlt : -M / (P x₀).toReal < focalLossDeriv γ (P x₀).toReal :=
      (div_lt_iff₀ hp₀.1).mpr (by linarith)
    exact (focalLossDerivInvExt_strictMono_of_lt hγ.le
      (hlt.trans (mapsTo_focalLossDeriv hγ.le hp₀)) hlt).trans_eq (hId _ hp₀)
/-- For $\gamma > 0$ and non-uniform $P_X$, $\alpha_\gamma^\star < \phi_\gamma(p_\gamma^+)$. -/
theorem focalAlphaStar_lt_phiFocalPeak_of_nonuniform (hγ : 0 < γ)
    (hnu : ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂) :
    focalAlphaStar γ P < phiFocal γ (phiFocalPeak γ) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnu; refine focalAlphaStar_lt_phiFocalPeak_of_exists_ne hγ
    ⟨x₁, hx₁, x₂, hx₂, fun h ↦ hne (congrArg P h)⟩ (if h1 : (P x₁).toReal = phiFocalPeak γ then
      ⟨x₂, hx₂, fun h2 ↦ hne ((ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x₁)
        (P.apply_ne_top x₂)).mp (h1.trans h2.symm))⟩ else ⟨x₁, hx₁, h1⟩)
/-- Smaller root $p_{\gamma,a} \in [0, p_\gamma^+]$ of $\phi_\gamma(p) = \alpha_\gamma^\star$. -/
def focalLowerRoot (γ : ℝ) (P : PMF X) : ℝ := by
  classical exact if 0 < γ ∧ P.support.Nontrivial ∧ 1 ≤ focalAlphaStar γ P then
    Function.invFunOn (phiFocalExt γ) (Icc 0 (phiFocalPeak γ)) (focalAlphaStar γ P) else 0
theorem focalLowerRoot_def (γ : ℝ) (P : PMF X) : focalLowerRoot γ P = by
  classical exact if 0 < γ ∧ P.support.Nontrivial ∧ 1 ≤ focalAlphaStar γ P then
    Function.invFunOn (phiFocalExt γ) (Icc 0 (phiFocalPeak γ)) (focalAlphaStar γ P) else 0 := rfl
/-- Larger root $p_{\gamma,b} \in [p_\gamma^+, 1)$ of $\phi_\gamma(p) = \alpha_\gamma^\star$. -/
def focalUpperRoot (γ : ℝ) (P : PMF X) : ℝ := by
  classical exact if 0 < γ ∧ P.support.Nontrivial then
    Function.invFunOn (phiFocalExt γ) (Icc (phiFocalPeak γ) 1) (focalAlphaStar γ P) else 0
theorem focalUpperRoot_def (γ : ℝ) (P : PMF X) : focalUpperRoot γ P = by
  classical exact if 0 < γ ∧ P.support.Nontrivial then
    Function.invFunOn (phiFocalExt γ) (Icc (phiFocalPeak γ) 1) (focalAlphaStar γ P) else 0 := rfl
/-- When $\alpha_\gamma^\star < 1$, the lower root $p_{\gamma,a}$ equals $0$. -/
theorem focalLowerRoot_eq_zero_of_lt_one (hlt : focalAlphaStar γ P < 1) :
    focalLowerRoot γ P = 0 := by
  classical exact focalLowerRoot_def γ P ▸ ite_false_of _ _ fun ⟨_, _, hge⟩ ↦ not_le.mpr hlt hge
private lemma focalLowerRoot_mem_Icc_of_one_le (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (h1 : 1 ≤ focalAlphaStar γ P) : focalLowerRoot γ P ∈ Icc 0 (phiFocalPeak γ) := by
  classical
  rw [focalLowerRoot_def, ite_true_of _ _ ⟨hγ, hN, h1⟩]; exact Function.invFunOn_mem
    (surjOn_phiFocalExt_left hγ ⟨h1, focalAlphaStar_le_phiFocalPeak hγ hN⟩)
private lemma focalUpperRoot_mem_Icc (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    focalUpperRoot γ P ∈ Icc (phiFocalPeak γ) 1 := by
  classical
  rw [focalUpperRoot_def, ite_true_of _ _ ⟨hγ, hN⟩]; exact Function.invFunOn_mem
    (surjOn_phiFocalExt_right hγ ⟨(focalAlphaStar_pos hγ.le hN).le,
      focalAlphaStar_le_phiFocalPeak hγ hN⟩)
private lemma phiFocalExt_focalUpperRoot (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    phiFocalExt γ (focalUpperRoot γ P) = focalAlphaStar γ P := by
  classical
  rw [focalUpperRoot_def, ite_true_of _ _ ⟨hγ, hN⟩]; exact Function.invFunOn_eq
    (surjOn_phiFocalExt_right hγ ⟨(focalAlphaStar_pos hγ.le hN).le,
      focalAlphaStar_le_phiFocalPeak hγ hN⟩)
/-- Nonnegativity $0 \le p_{\gamma,a}$ for $\gamma > 0$ and non-degenerate $P_X$. -/
theorem focalLowerRoot_nonneg (hγ : 0 < γ) (hN : P.support.Nontrivial) : 0 ≤ focalLowerRoot γ P :=
  if h1 : 1 ≤ focalAlphaStar γ P then (focalLowerRoot_mem_Icc_of_one_le hγ hN h1).1
  else (focalLowerRoot_eq_zero_of_lt_one (not_le.mp h1)).ge
/-- Upper bound $p_{\gamma,a} \le p_\gamma^+$ for $\gamma > 0$ and non-degenerate $P_X$. -/
theorem focalLowerRoot_le_phiFocalPeak (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    focalLowerRoot γ P ≤ phiFocalPeak γ :=
  if h1 : 1 ≤ focalAlphaStar γ P then (focalLowerRoot_mem_Icc_of_one_le hγ hN h1).2
  else (focalLowerRoot_eq_zero_of_lt_one (not_le.mp h1)).trans_le (phiFocalPeak_mem_Ioo hγ).1.le
/-- Lower bound $p_\gamma^+ \le p_{\gamma,b}$ for $\gamma > 0$ and non-degenerate $P_X$. -/
theorem phiFocalPeak_le_focalUpperRoot (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    phiFocalPeak γ ≤ focalUpperRoot γ P := (focalUpperRoot_mem_Icc hγ hN).1
/-- Strict positivity $0 < p_{\gamma,b}$ for $\gamma > 0$ and non-degenerate $P_X$. -/
theorem focalUpperRoot_pos (hγ : 0 < γ) (hN : P.support.Nontrivial) : 0 < focalUpperRoot γ P :=
  (phiFocalPeak_mem_Ioo hγ).1.trans_le (phiFocalPeak_le_focalUpperRoot hγ hN)
/-- Strict upper bound $p_{\gamma,b} < 1$ for $\gamma > 0$ and non-degenerate $P_X$. -/
theorem focalUpperRoot_lt_one (hγ : 0 < γ) (hN : P.support.Nontrivial) : focalUpperRoot γ P < 1 :=
  lt_of_le_of_ne (focalUpperRoot_mem_Icc hγ hN).2 fun heq ↦ (focalAlphaStar_pos hγ.le hN).ne'
    ((phiFocalExt_focalUpperRoot hγ hN).symm.trans (heq ▸ phiFocalExt_one_of_pos hγ))
/-- Ordering $p_{\gamma,a} \le p_{\gamma,b}$ for $\gamma > 0$ and non-degenerate $P_X$. -/
theorem focalLowerRoot_le_focalUpperRoot (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    focalLowerRoot γ P ≤ focalUpperRoot γ P :=
  (focalLowerRoot_le_phiFocalPeak hγ hN).trans (phiFocalPeak_le_focalUpperRoot hγ hN)
/-- Extended root equation at $p_{\gamma,a}$ when $1 \le \alpha_\gamma^\star$. -/
theorem phiFocalExt_focalLowerRoot (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (h1 : 1 ≤ focalAlphaStar γ P) : phiFocalExt γ (focalLowerRoot γ P) = focalAlphaStar γ P := by
  classical
  rw [focalLowerRoot_def, ite_true_of _ _ ⟨hγ, hN, h1⟩]; exact Function.invFunOn_eq
    (surjOn_phiFocalExt_left hγ ⟨h1, focalAlphaStar_le_phiFocalPeak hγ hN⟩)
theorem focalLowerRoot_eq_zero_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    focalLowerRoot γ P = 0 ↔ focalAlphaStar γ P ≤ 1 :=
  ⟨fun h0 ↦ not_lt.mp fun hgt ↦ hgt.ne
    ((phiFocalExt_zero γ).symm.trans (h0 ▸ phiFocalExt_focalLowerRoot hγ hN hgt.le)),
   fun hle ↦ hle.eq_or_lt.elim (fun heq ↦ (phiFocalExt_strictMonoOn_Icc hγ).injOn
      (focalLowerRoot_mem_Icc_of_one_le hγ hN heq.symm.le) ⟨le_rfl, (phiFocalPeak_mem_Ioo hγ).1.le⟩
      ((phiFocalExt_focalLowerRoot hγ hN heq.symm.le).trans (heq.trans (phiFocalExt_zero γ).symm)))
    focalLowerRoot_eq_zero_of_lt_one⟩
theorem focalLowerRoot_pos_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    0 < focalLowerRoot γ P ↔ 1 < focalAlphaStar γ P := by
  rw [lt_iff_le_and_ne, and_iff_right (focalLowerRoot_nonneg hγ hN), ne_comm, ← not_le,
    not_iff_not, focalLowerRoot_eq_zero_iff hγ hN]
/-- Interior root equation at $p_{\gamma,a}$ when $1 < \alpha_\gamma^\star$. -/
theorem phiFocal_focalLowerRoot (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (h1 : 1 < focalAlphaStar γ P) : phiFocal γ (focalLowerRoot γ P) = focalAlphaStar γ P :=
  (phiFocalExt_of_mem_Ioo ⟨(focalLowerRoot_pos_iff hγ hN).mpr h1,
    (focalLowerRoot_le_phiFocalPeak hγ hN).trans_lt (phiFocalPeak_mem_Ioo hγ).2⟩).symm.trans
    (phiFocalExt_focalLowerRoot hγ hN h1.le)
/-- Interior root equation $\phi_\gamma(p_{\gamma,b}) = \alpha_\gamma^\star$. -/
theorem phiFocal_focalUpperRoot (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    phiFocal γ (focalUpperRoot γ P) = focalAlphaStar γ P :=
  (phiFocalExt_of_mem_Ioo ⟨focalUpperRoot_pos hγ hN, focalUpperRoot_lt_one hγ hN⟩).symm.trans
    (phiFocalExt_focalUpperRoot hγ hN)
/-- Strict bound $p_{\gamma,a} < p_\gamma^+$ if $\alpha_\gamma^\star < \phi_\gamma(p_\gamma^+)$. -/
theorem focalLowerRoot_lt_phiFocalPeak (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (hlt : focalAlphaStar γ P < phiFocal γ (phiFocalPeak γ)) :
    focalLowerRoot γ P < phiFocalPeak γ :=
  lt_of_le_of_ne (focalLowerRoot_le_phiFocalPeak hγ hN) fun heq ↦
    if h1 : 1 ≤ focalAlphaStar γ P then
      hlt.ne' ((phiFocalExt_of_mem_Ioo (phiFocalPeak_mem_Ioo hγ)).symm.trans
        (heq ▸ phiFocalExt_focalLowerRoot hγ hN h1))
    else (phiFocalPeak_mem_Ioo hγ).1.ne'
      (heq.symm.trans (focalLowerRoot_eq_zero_of_lt_one (not_le.mp h1)))
/-- Strict bound $p_\gamma^+ < p_{\gamma,b}$ if $\alpha_\gamma^\star < \phi_\gamma(p_\gamma^+)$. -/
theorem phiFocalPeak_lt_focalUpperRoot (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (hlt : focalAlphaStar γ P < phiFocal γ (phiFocalPeak γ)) :
    phiFocalPeak γ < focalUpperRoot γ P :=
  lt_of_le_of_ne (phiFocalPeak_le_focalUpperRoot hγ hN) fun heq ↦
    hlt.ne ((phiFocal_focalUpperRoot hγ hN).symm.trans (congrArg (phiFocal γ) heq.symm))
/-- Separation $p_{\gamma,a} < p_{\gamma,b}$ if $\alpha_\gamma^\star < \phi_\gamma(p_\gamma^+)$. -/
theorem focalLowerRoot_lt_focalUpperRoot (hγ : 0 < γ) (hN : P.support.Nontrivial)
    (hlt : focalAlphaStar γ P < phiFocal γ (phiFocalPeak γ)) :
    focalLowerRoot γ P < focalUpperRoot γ P :=
  (focalLowerRoot_lt_phiFocalPeak hγ hN hlt).trans (phiFocalPeak_lt_focalUpperRoot hγ hN hlt)
/-- Root characterization of $\phi_\gamma(p) = \alpha_\gamma^\star$ on $(0, 1)$. -/
theorem phiFocal_eq_focalAlphaStar_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {p : ℝ}
    (hp : p ∈ Ioo 0 1) : phiFocal γ p = focalAlphaStar γ P ↔
      (1 < focalAlphaStar γ P ∧ p = focalLowerRoot γ P) ∨ p = focalUpperRoot γ P := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h.elim (fun ⟨h1, e⟩ ↦ e ▸ phiFocal_focalLowerRoot hγ hN h1)
    fun e ↦ e ▸ phiFocal_focalUpperRoot hγ hN⟩
  rcases le_total p (phiFocalPeak γ) with hple | hpge
  · have h1 : 1 < focalAlphaStar γ P := phiFocalExt_zero γ ▸ heq ▸ phiFocalExt_of_mem_Ioo hp ▸
      phiFocalExt_strictMonoOn_Icc hγ ⟨le_rfl, (phiFocalPeak_mem_Ioo hγ).1.le⟩ ⟨hp.1.le, hple⟩ hp.1
    exact Or.inl ⟨h1, (phiFocalExt_strictMonoOn_Icc hγ).injOn ⟨hp.1.le, hple⟩
      (focalLowerRoot_mem_Icc_of_one_le hγ hN h1.le)
      ((phiFocalExt_of_mem_Ioo hp).trans (heq.trans (phiFocalExt_focalLowerRoot hγ hN h1.le).symm))⟩
  · exact Or.inr ((phiFocalExt_strictAntiOn_Icc hγ).injOn ⟨hpge, hp.2.le⟩
      (focalUpperRoot_mem_Icc hγ hN)
      ((phiFocalExt_of_mem_Ioo hp).trans (heq.trans (phiFocalExt_focalUpperRoot hγ hN).symm)))
theorem focalAlphaStar_lt_phiFocal_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    focalAlphaStar γ P < phiFocal γ p ↔ p ∈ Ioo (focalLowerRoot γ P) (focalUpperRoot γ P) := by
  rw [← phiFocalExt_of_mem_Ioo hp]; have hp_pk := phiFocalPeak_mem_Ioo hγ
  have ha_pk := focalLowerRoot_le_phiFocalPeak hγ hN
  have hb_pk := phiFocalPeak_le_focalUpperRoot hγ hN
  rcases le_total p (phiFocalPeak γ) with hple | hpge
  · by_cases h1 : 1 ≤ focalAlphaStar γ P
    · have hleft := phiFocalExt_focalLowerRoot hγ hN h1 ▸
        (phiFocalExt_strictMonoOn_Icc hγ).lt_iff_lt
          (focalLowerRoot_mem_Icc_of_one_le hγ hN h1) ⟨hp.1.le, hple⟩
      rw [hleft, mem_Ioo]; refine ⟨fun ha ↦ ⟨ha, lt_of_le_of_ne (hple.trans hb_pk) fun e ↦ ?_⟩,
        And.left⟩; have hpk := le_antisymm hple (e ▸ hb_pk)
      exact (phiFocalPeak_lt_focalUpperRoot hγ hN (by
        rw [← hpk, ← phiFocalExt_of_mem_Ioo hp, hleft]; exact ha)).ne (hpk.symm.trans e)
    · push Not at h1; rw [focalLowerRoot_eq_zero_of_lt_one h1, mem_Ioo]
      have hgt1 := phiFocalExt_zero γ ▸ phiFocalExt_strictMonoOn_Icc hγ
        ⟨le_rfl, hp_pk.1.le⟩ ⟨hp.1.le, hple⟩ hp.1
      exact ⟨fun _ ↦ ⟨hp.1, hple.trans_lt (phiFocalPeak_lt_focalUpperRoot hγ hN
        (h1.trans (one_lt_phiFocal_phiFocalPeak hγ)))⟩, fun _ ↦ h1.trans hgt1⟩
  · have hright := phiFocalExt_focalUpperRoot hγ hN ▸
      (phiFocalExt_strictAntiOn_Icc hγ).lt_iff_gt (focalUpperRoot_mem_Icc hγ hN) ⟨hpge, hp.2.le⟩
    rw [hright, mem_Ioo]; refine ⟨fun hb ↦ ⟨lt_of_le_of_ne (ha_pk.trans hpge) fun e ↦ ?_, hb⟩,
      And.right⟩; have hpk := le_antisymm (e ▸ ha_pk) hpge
    exact (focalLowerRoot_lt_phiFocalPeak hγ hN (by
      rw [← hpk, ← phiFocalExt_of_mem_Ioo hp, hright]; exact hb)).ne (e.trans hpk)
/-- Sublevel-set characterization of $\phi_\gamma(p) \le \alpha_\gamma^\star$ on $(0, 1)$. -/
theorem phiFocal_le_focalAlphaStar_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    phiFocal γ p ≤ focalAlphaStar γ P ↔ p ≤ focalLowerRoot γ P ∨ focalUpperRoot γ P ≤ p := by
  rw [← not_lt, focalAlphaStar_lt_phiFocal_iff hγ hN hp, mem_Ioo, not_and_or, not_lt, not_lt]
theorem phiFocal_lt_focalAlphaStar_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {p : ℝ}
    (hp : p ∈ Ioo 0 1) :
    phiFocal γ p < focalAlphaStar γ P ↔ p < focalLowerRoot γ P ∨ focalUpperRoot γ P < p := by
  rw [lt_iff_le_and_ne, phiFocal_le_focalAlphaStar_iff hγ hN hp, ne_eq,
    phiFocal_eq_focalAlphaStar_iff hγ hN hp]; have hab := focalLowerRoot_le_focalUpperRoot hγ hN
  by_cases h1 : 1 < focalAlphaStar γ P
  · simp only [h1, true_and, not_or]; exact ⟨fun ⟨h, hna, hnb⟩ ↦ h.imp
      (fun hle ↦ lt_of_le_of_ne hle hna) (fun hge ↦ lt_of_le_of_ne hge (Ne.symm hnb)),
      fun h ↦ h.elim (fun hlt ↦ ⟨Or.inl hlt.le, hlt.ne, by linarith⟩)
        fun hgt ↦ ⟨Or.inr hgt.le, by linarith, hgt.ne'⟩⟩
  · have ha0 := (focalLowerRoot_eq_zero_iff hγ hN).mpr (not_lt.mp h1)
    simp only [h1, false_and, false_or, ha0]; exact ⟨fun ⟨h, hnb⟩ ↦ h.elim
      (fun h0 ↦ absurd h0 (not_le.mpr hp.1)) fun hge ↦ Or.inr (lt_of_le_of_ne hge (Ne.symm hnb)),
      fun h ↦ h.elim (fun h0 ↦ absurd h0 (not_lt.mpr hp.1.le)) fun hgt ↦ ⟨Or.inr hgt.le, hgt.ne'⟩⟩
/-- Explicit root set of $\phi_\gamma(p) - \alpha_\gamma^\star = 0$ on $(0, 1)$. -/
theorem roots_phiFocal_sub_focalAlphaStar_eq (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    {p ∈ Ioo 0 1 | phiFocal γ p = focalAlphaStar γ P} =
      if 1 < focalAlphaStar γ P then {focalLowerRoot γ P, focalUpperRoot γ P}
      else {focalUpperRoot γ P} := by
  ext p; have hb := (⟨focalUpperRoot_pos hγ hN, focalUpperRoot_lt_one hγ hN⟩ :
    focalUpperRoot γ P ∈ Ioo 0 1)
  by_cases h1 : 1 < focalAlphaStar γ P
  · rw [ite_true_of _ _ h1]; have ha : focalLowerRoot γ P ∈ Ioo 0 1 :=
      ⟨(focalLowerRoot_pos_iff hγ hN).mpr h1,
        (focalLowerRoot_le_phiFocalPeak hγ hN).trans_lt (phiFocalPeak_mem_Ioo hγ).2⟩
    exact ⟨fun ⟨hp, heq⟩ ↦ ((phiFocal_eq_focalAlphaStar_iff hγ hN hp).mp heq).imp_left And.right,
      fun h ↦ h.elim (· ▸ ⟨ha, phiFocal_focalLowerRoot hγ hN h1⟩)
        (· ▸ ⟨hb, phiFocal_focalUpperRoot hγ hN⟩)⟩
  · rw [ite_false_of _ _ h1]; exact ⟨fun ⟨hp, heq⟩ ↦
      ((phiFocal_eq_focalAlphaStar_iff hγ hN hp).mp heq).resolve_left (h1 ∘ And.left),
      (· ▸ ⟨hb, phiFocal_focalUpperRoot hγ hN⟩)⟩
/-- Finiteness of the root set $\{p \in (0, 1) \mid \phi_\gamma(p) = \alpha_\gamma^\star\}$. -/
theorem roots_phiFocal_sub_focalAlphaStar_finite (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    {p ∈ Ioo 0 1 | phiFocal γ p = focalAlphaStar γ P}.Finite :=
  roots_phiFocal_sub_focalAlphaStar_eq hγ hN ▸ by
    split_ifs <;> [exact (Set.finite_singleton _).insert _; exact Set.finite_singleton _]
/-- Cardinality bounds $1 \le \mathrm{ncard} \le 2$ on the interior roots of $\phi_\gamma$. -/
theorem roots_phiFocal_sub_focalAlphaStar_ncard (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    1 ≤ {p ∈ Ioo 0 1 | phiFocal γ p = focalAlphaStar γ P}.ncard ∧
      {p ∈ Ioo 0 1 | phiFocal γ p = focalAlphaStar γ P}.ncard ≤ 2 := by
  rw [roots_phiFocal_sub_focalAlphaStar_eq hγ hN]; split_ifs
  · exact ⟨Set.one_le_ncard_insert _ _ (Set.finite_singleton _),
      (Set.ncard_insert_le (focalLowerRoot γ P) {focalUpperRoot γ P}).trans (by simp)⟩
  · simp
/-- Extended-cardinality bounds on $\{p \in (0, 1) \mid \phi_\gamma(p) = \alpha_\gamma^\star\}$. -/
theorem roots_phiFocal_sub_focalAlphaStar_encard (hγ : 0 < γ) (hN : P.support.Nontrivial) :
    1 ≤ {p ∈ Ioo 0 1 | phiFocal γ p = focalAlphaStar γ P}.encard ∧
      {p ∈ Ioo 0 1 | phiFocal γ p = focalAlphaStar γ P}.encard ≤ 2 :=
  let ⟨h1, h2⟩ := roots_phiFocal_sub_focalAlphaStar_ncard hγ hN
  (roots_phiFocal_sub_focalAlphaStar_finite hγ hN).cast_ncard_eq ▸ ⟨Nat.cast_le.mpr h1,
    Nat.cast_le.mpr h2⟩
end Roots
section Differences
variable {X : Type*} {γ : ℝ} {P : PMF X}
/-- Pointwise probability difference $P_X(x) - P_\gamma^\star(x)$. -/
def focalPointwiseDiff (γ : ℝ) (P : PMF X) (x : X) : ℝ := (P x).toReal - (focalOptim γ P x).toReal
theorem focalPointwiseDiff_def (γ : ℝ) (P : PMF X) (x : X) :
    focalPointwiseDiff γ P x = (P x).toReal - (focalOptim γ P x).toReal := rfl
theorem focalPointwiseDiff_nonneg_iff_phiFocal (hγ : 0 ≤ γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) :
    0 ≤ focalPointwiseDiff γ P x ↔ phiFocal γ (P x).toReal ≤ focalAlphaStar γ P := by
  have hp := pmf_mem_Ioo hN hx; have hm := focalLossDerivInv_focalLossDeriv hγ hp ▸
    (focalLossDerivInv_strictMonoOn hγ).le_iff_le
      (neg_focalAlphaStar_div_lt_upper hγ hN hp) (mapsTo_focalLossDeriv hγ hp)
  rw [focalPointwiseDiff_def, sub_nonneg, toReal_focalOptim_of_mem_support hγ hN hx, hm,
    div_le_iff₀ hp.1, phiFocal_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem focalPointwiseDiff_pos_iff_phiFocal (hγ : 0 ≤ γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) :
    0 < focalPointwiseDiff γ P x ↔ phiFocal γ (P x).toReal < focalAlphaStar γ P := by
  have hp := pmf_mem_Ioo hN hx; have hm := focalLossDerivInv_focalLossDeriv hγ hp ▸
    (focalLossDerivInv_strictMonoOn hγ).lt_iff_lt
      (neg_focalAlphaStar_div_lt_upper hγ hN hp) (mapsTo_focalLossDeriv hγ hp)
  rw [focalPointwiseDiff_def, sub_pos, toReal_focalOptim_of_mem_support hγ hN hx, hm,
    div_lt_iff₀ hp.1, phiFocal_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem focalPointwiseDiff_neg_iff_phiFocal (hγ : 0 ≤ γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) :
    focalPointwiseDiff γ P x < 0 ↔ focalAlphaStar γ P < phiFocal γ (P x).toReal := by
  rw [← not_le, focalPointwiseDiff_nonneg_iff_phiFocal hγ hN hx, not_le]
theorem focalPointwiseDiff_eq_zero_iff_phiFocal (hγ : 0 ≤ γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) :
    focalPointwiseDiff γ P x = 0 ↔ phiFocal γ (P x).toReal = focalAlphaStar γ P := by
  rw [le_antisymm_iff, le_antisymm_iff, ← focalPointwiseDiff_nonneg_iff_phiFocal hγ hN hx,
    ← not_lt, focalPointwiseDiff_pos_iff_phiFocal hγ hN hx, not_lt, and_comm]
/-- Pointwise Three Bins characterization of $P_X(x) - P_\gamma^\star(x) \ge 0$ on `P.support`. -/
theorem focalPointwiseDiff_nonneg_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) : 0 ≤ focalPointwiseDiff γ P x ↔
      (P x).toReal ≤ focalLowerRoot γ P ∨ focalUpperRoot γ P ≤ (P x).toReal :=
  (focalPointwiseDiff_nonneg_iff_phiFocal hγ.le hN hx).trans
    (phiFocal_le_focalAlphaStar_iff hγ hN (pmf_mem_Ioo hN hx))
theorem focalPointwiseDiff_pos_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) : 0 < focalPointwiseDiff γ P x ↔
      (P x).toReal < focalLowerRoot γ P ∨ focalUpperRoot γ P < (P x).toReal :=
  (focalPointwiseDiff_pos_iff_phiFocal hγ.le hN hx).trans
    (phiFocal_lt_focalAlphaStar_iff hγ hN (pmf_mem_Ioo hN hx))
/-- Pointwise Three Bins characterization of $P_X(x) - P_\gamma^\star(x) < 0$ on `P.support`. -/
theorem focalPointwiseDiff_neg_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) : focalPointwiseDiff γ P x < 0 ↔
      (P x).toReal ∈ Ioo (focalLowerRoot γ P) (focalUpperRoot γ P) :=
  (focalPointwiseDiff_neg_iff_phiFocal hγ.le hN hx).trans
    (focalAlphaStar_lt_phiFocal_iff hγ hN (pmf_mem_Ioo hN hx))
theorem focalPointwiseDiff_eq_zero_iff (hγ : 0 < γ) (hN : P.support.Nontrivial) {x : X}
    (hx : x ∈ P.support) : focalPointwiseDiff γ P x = 0 ↔
      (1 < focalAlphaStar γ P ∧ (P x).toReal = focalLowerRoot γ P) ∨
        (P x).toReal = focalUpperRoot γ P :=
  (focalPointwiseDiff_eq_zero_iff_phiFocal hγ.le hN hx).trans
    (phiFocal_eq_focalAlphaStar_iff hγ hN (pmf_mem_Ioo hN hx))
/-- Nonincreasing rearrangement $p_{(i)}$ of the support probabilities of $P_X$. -/
def supportSortedProb (P : PMF X) (hS : P.support.Finite) : Fin hS.toFinset.card → ℝ :=
  TauCeti.decSort (fun i ↦ (P (hS.toFinset.equivFin.symm i)).toReal)
theorem supportSortedProb_def (P : PMF X) (hS : P.support.Finite) : supportSortedProb P hS =
    TauCeti.decSort (fun i ↦ (P (hS.toFinset.equivFin.symm i)).toReal) := rfl
/-- Nonincreasing rearrangement $p_{(i)}^\star$ of the support probabilities of $P_\gamma^\star$. -/
def supportSortedOptimProb (γ : ℝ) (P : PMF X) (hS : P.support.Finite) :
    Fin hS.toFinset.card → ℝ :=
  TauCeti.decSort (fun i ↦ (focalOptim γ P (hS.toFinset.equivFin.symm i)).toReal)
theorem supportSortedOptimProb_def (γ : ℝ) (P : PMF X) (hS : P.support.Finite) :
    supportSortedOptimProb γ P hS =
      TauCeti.decSort (fun i ↦ (focalOptim γ P (hS.toFinset.equivFin.symm i)).toReal) := rfl
/-- Ordered probability-difference vector $d_i = p_{(i)} - p_{(i)}^\star$ on a finite support. -/
def supportDiffVec (γ : ℝ) (P : PMF X) (hS : P.support.Finite) : Fin hS.toFinset.card → ℝ :=
  fun i ↦ supportSortedProb P hS i - supportSortedOptimProb γ P hS i
theorem supportDiffVec_def (γ : ℝ) (P : PMF X) (hS : P.support.Finite) : supportDiffVec γ P hS =
    fun i ↦ supportSortedProb P hS i - supportSortedOptimProb γ P hS i := rfl
@[simp, grind =] theorem supportDiffVec_apply (γ : ℝ) (P : PMF X) (hS : P.support.Finite)
    (i : Fin hS.toFinset.card) :
    supportDiffVec γ P hS i = supportSortedProb P hS i - supportSortedOptimProb γ P hS i := rfl
/-- Antitonicity of the sorted support probabilities $p_{(i)}$. -/
theorem supportSortedProb_antitone (P : PMF X) (hS : P.support.Finite) :
    Antitone (supportSortedProb P hS) := TauCeti.decSort_antitone _
/-- Antitonicity of the sorted focal-minimizer probabilities $p_{(i)}^\star$. -/
theorem supportSortedOptimProb_antitone (γ : ℝ) (P : PMF X) (hS : P.support.Finite) :
    Antitone (supportSortedOptimProb γ P hS) := TauCeti.decSort_antitone _
/-- Strict positivity $0 < p_{(i)}$ of every sorted support probability. -/
theorem supportSortedProb_pos (P : PMF X) (hS : P.support.Finite) (i : Fin hS.toFinset.card) :
    0 < supportSortedProb P hS i := by
  rw [supportSortedProb_def, TauCeti.decSort_eq_comp_sortDesc]
  exact pmf_toReal_pos (hS.mem_toFinset.mp (hS.toFinset.equivFin.symm _).2)
/-- Strict upper bound $p_{(i)} < 1$ when `P.support.Nontrivial`. -/
theorem supportSortedProb_lt_one (hS : P.support.Finite) (hN : P.support.Nontrivial)
    (i : Fin hS.toFinset.card) : supportSortedProb P hS i < 1 := by
  rw [supportSortedProb_def, TauCeti.decSort_eq_comp_sortDesc]; exact pmf_toReal_lt_one hN _
@[simp, grind =] theorem sum_supportSortedProb (P : PMF X) (hS : P.support.Finite) :
    ∑ i, supportSortedProb P hS i = 1 := by
  rw [supportSortedProb_def, TauCeti.sum_decSort,
    Equiv.sum_comp hS.toFinset.equivFin.symm (fun x : hS.toFinset ↦ (P x).toReal),
    Finset.sum_coe_sort hS.toFinset (fun x ↦ (P x).toReal), sum_toFinset_toReal_eq_one P hS]
/-- Normalization $\sum_i p_{(i)}^\star = 1$ for $\gamma \ge 0$ on a finite support. -/
theorem sum_supportSortedOptimProb (hγ : 0 ≤ γ) (P : PMF X) (hS : P.support.Finite) :
    ∑ i, supportSortedOptimProb γ P hS i = 1 := by
  have hS_opt : (focalOptim γ P).support.Finite := focalOptim_support hγ P ▸ hS
  have hfin : hS.toFinset = hS_opt.toFinset := by ext; simp [focalOptim_support hγ P]
  rw [supportSortedOptimProb_def, TauCeti.sum_decSort,
    Equiv.sum_comp hS.toFinset.equivFin.symm (fun x : hS.toFinset ↦ (focalOptim γ P x).toReal),
    Finset.sum_coe_sort hS.toFinset (fun x ↦ (focalOptim γ P x).toReal), hfin,
    sum_toFinset_toReal_eq_one (focalOptim γ P) hS_opt]
/-- Zero-sum identity $\sum_i d_i = 0$ for $\gamma \ge 0$ on a finite support. -/
theorem sum_supportDiffVec (hγ : 0 ≤ γ) (P : PMF X) (hS : P.support.Finite) :
    ∑ i, supportDiffVec γ P hS i = 0 := by
  simp [Finset.sum_sub_distrib, sum_supportSortedProb, sum_supportSortedOptimProb hγ]
/-- The largest sorted entry $p_{(1)}$ equals $p_{\max}$ (`supportMaxProb`). -/
theorem supportSortedProb_zero_eq_max (P : PMF X) (hS : P.support.Finite)
    (hpos : 0 < hS.toFinset.card) : supportSortedProb P hS ⟨0, hpos⟩ = supportMaxProb P hS := by
  set u : Fin hS.toFinset.card → ℝ := fun i ↦ (P (hS.toFinset.equivFin.symm i)).toReal
  refine le_antisymm (by rw [supportSortedProb_def, TauCeti.decSort_eq_comp_sortDesc]; exact
    toReal_le_supportMaxProb P hS (hS.mem_toFinset.mp (hS.toFinset.equivFin.symm _).2))
    (Finset.sup'_le _ _ fun x hx ↦ show (P x).toReal ≤ supportSortedProb P hS ⟨0, hpos⟩ by
      rw [show (P x).toReal = u (hS.toFinset.equivFin ⟨x, hx⟩) by simp [u]]
      exact TauCeti.le_decSort_zero u hpos _)
/-- The smallest sorted entry $p_{(|\mathcal{S}|)}$ equals $p_{\min}$ (`supportMinProb`). -/
theorem supportSortedProb_last_eq_min (P : PMF X) (hS : P.support.Finite)
    (hpos : 0 < hS.toFinset.card) :
    supportSortedProb P hS ⟨hS.toFinset.card - 1, Nat.sub_lt hpos zero_lt_one⟩ =
      supportMinProb P hS := by
  set u : Fin hS.toFinset.card → ℝ := fun i ↦ (P (hS.toFinset.equivFin.symm i)).toReal
  have hrev : Fin.rev (⟨hS.toFinset.card - 1, Nat.sub_lt hpos zero_lt_one⟩ :
      Fin hS.toFinset.card) = ⟨0, hpos⟩ := by ext; simp
  refine le_antisymm (Finset.le_inf' _ _ fun x hx ↦ ?_)
    (by rw [supportSortedProb_def, TauCeti.decSort_eq_comp_sortDesc]; exact
      supportMinProb_le_toReal P hS (hS.mem_toFinset.mp (hS.toFinset.equivFin.symm _).2))
  rw [show (P x).toReal = u (hS.toFinset.equivFin ⟨x, hx⟩) by simp [u],
    supportSortedProb_def, TauCeti.decSort_def, Function.comp_apply, hrev]
  exact TauCeti.incSort_zero_le u hpos (hS.toFinset.equivFin ⟨x, hx⟩)
/-- Order-preserving formula for $p_{(i)}^\star$ in terms of $p_{(i)}$ (`focalLossDerivInv`). -/
theorem supportSortedOptimProb_apply (hγ : 0 ≤ γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) (i : Fin hS.toFinset.card) : supportSortedOptimProb γ P hS i =
      focalLossDerivInv γ (-focalAlphaStar γ P / supportSortedProb P hS i) := by
  set α := focalAlphaStar γ P; have hα := focalAlphaStar_pos hγ hN
  let g : ℝ → ℝ := fun p ↦ if p ≤ 0 then 0 else focalLossDerivInvExt γ (-α / p)
  have hg_mono : Monotone g := fun p₁ p₂ hp₁₂ ↦ by
    dsimp only [g]; by_cases hp₁ : p₁ ≤ 0
    · rw [ite_true_of _ _ hp₁]; by_cases hp₂ : p₂ ≤ 0
      · rw [ite_true_of _ _ hp₂]
      · rw [ite_false_of _ _ hp₂, focalLossDerivInvExt_def]
        split_ifs with ht <;> [exact focalLossDerivInv_nonneg hγ ht; exact zero_le_one]
    · rw [ite_false_of _ _ hp₁, ite_false_of _ _ (not_le.mpr ((not_le.mp hp₁).trans_le hp₁₂))]
      have hdiv := div_le_div_of_nonneg_left hα.le (not_le.mp hp₁) hp₁₂
      exact focalLossDerivInvExt_monotone hγ
        (by linarith [show -α / p₁ = -(α / p₁) by ring, show -α / p₂ = -(α / p₂) by ring])
  set u : Fin hS.toFinset.card → ℝ := fun j ↦ (P (hS.toFinset.equivFin.symm j)).toReal
  have hgu : (fun j ↦ (focalOptim γ P (hS.toFinset.equivFin.symm j)).toReal) = g ∘ u := funext
    fun j ↦ by
      have hyS := hS.mem_toFinset.mp (hS.toFinset.equivFin.symm j).2
      have huj := pmf_mem_Ioo hN hyS; dsimp only [Function.comp_apply, g]
      rw [toReal_focalOptim_of_mem_support hγ hN hyS, ite_false_of _ _ (not_le.mpr huj.1),
        focalLossDerivInvExt_of_lt (neg_focalAlphaStar_div_lt_upper hγ hN huj)]
  have hpi : supportSortedProb P hS i ∈ Ioo 0 1 :=
    ⟨supportSortedProb_pos P hS i, supportSortedProb_lt_one hS hN i⟩
  rw [supportSortedOptimProb_def, hgu, TauCeti.decSort_comp_monotone hg_mono u,
    Function.comp_apply, ← supportSortedProb_def]; dsimp only [g]
  rw [ite_false_of _ _ (not_le.mpr hpi.1),
    focalLossDerivInvExt_of_lt (neg_focalAlphaStar_div_lt_upper hγ hN hpi)]
/-- Every sorted index $i$ is realized by a common support element $x \in \mathrm{supp}(P_X)$. -/
theorem exists_mem_support_eq_supportSortedProb (hγ : 0 ≤ γ) (P : PMF X) (hS : P.support.Finite)
    (i : Fin hS.toFinset.card) : ∃ x ∈ P.support, (P x).toReal = supportSortedProb P hS i ∧
      (focalOptim γ P x).toReal = supportSortedOptimProb γ P hS i ∧
      focalPointwiseDiff γ P x = supportDiffVec γ P hS i := by
  set u : Fin hS.toFinset.card → ℝ := fun j ↦ (P (hS.toFinset.equivFin.symm j)).toReal
  set y := hS.toFinset.equivFin.symm (Tuple.sortDesc u i); have hyS := hS.mem_toFinset.mp y.2
  have hpx : (P y).toReal = supportSortedProb P hS i := by
    rw [supportSortedProb_def, TauCeti.decSort_eq_comp_sortDesc]; rfl
  have hqx : (focalOptim γ P y).toReal = supportSortedOptimProb γ P hS i := by
    by_cases hN : P.support.Nontrivial
    · rw [toReal_focalOptim_of_mem_support hγ hN hyS, hpx, supportSortedOptimProb_apply hγ hS hN i]
    · rw [focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN), hpx,
        supportSortedOptimProb_def, focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN),
        ← supportSortedProb_def]
  exact ⟨y, hyS, hpx, hqx, by rw [focalPointwiseDiff_def, supportDiffVec_apply, hpx, hqx]⟩
/-- Lower-tail regime of the Three Bins property: if $p_{(i)} \le p_{\gamma,a}$, $d_i \ge 0$. -/
theorem supportDiffVec_nonneg_of_le_lowerRoot (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) {i : Fin hS.toFinset.card}
    (hle : supportSortedProb P hS i ≤ focalLowerRoot γ P) : 0 ≤ supportDiffVec γ P hS i :=
  let ⟨_, hx, hpx, _, hdx⟩ := exists_mem_support_eq_supportSortedProb hγ.le P hS i
  hdx ▸ (focalPointwiseDiff_nonneg_iff hγ hN hx).mpr (Or.inl (hpx ▸ hle))
/-- Strict lower-tail regime: if $p_{(i)} < p_{\gamma,a}$, then $d_i > 0$. -/
theorem supportDiffVec_pos_of_lt_lowerRoot (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) {i : Fin hS.toFinset.card}
    (hlt : supportSortedProb P hS i < focalLowerRoot γ P) : 0 < supportDiffVec γ P hS i :=
  let ⟨_, hx, hpx, _, hdx⟩ := exists_mem_support_eq_supportSortedProb hγ.le P hS i
  hdx ▸ (focalPointwiseDiff_pos_iff hγ hN hx).mpr (Or.inl (hpx ▸ hlt))
/-- Middle amplification regime: if $p_{(i)} \in (p_{\gamma,a}, p_{\gamma,b})$, then $d_i < 0$. -/
theorem supportDiffVec_neg_of_mem_Ioo (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) {i : Fin hS.toFinset.card}
    (hmem : supportSortedProb P hS i ∈ Ioo (focalLowerRoot γ P) (focalUpperRoot γ P)) :
    supportDiffVec γ P hS i < 0 :=
  let ⟨_, hx, hpx, _, hdx⟩ := exists_mem_support_eq_supportSortedProb hγ.le P hS i
  hdx ▸ (focalPointwiseDiff_neg_iff hγ hN hx).mpr (hpx ▸ hmem)
/-- Upper-tail regime of the Three Bins property: if $p_{\gamma,b} \le p_{(i)}$, $d_i \ge 0$. -/
theorem supportDiffVec_nonneg_of_upperRoot_le (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) {i : Fin hS.toFinset.card}
    (hge : focalUpperRoot γ P ≤ supportSortedProb P hS i) : 0 ≤ supportDiffVec γ P hS i :=
  let ⟨_, hx, hpx, _, hdx⟩ := exists_mem_support_eq_supportSortedProb hγ.le P hS i
  hdx ▸ (focalPointwiseDiff_nonneg_iff hγ hN hx).mpr (Or.inr (hpx ▸ hge))
/-- Strict upper-tail regime: if $p_{\gamma,b} < p_{(i)}$, then $d_i > 0$. -/
theorem supportDiffVec_pos_of_upperRoot_lt (hγ : 0 < γ) (hS : P.support.Finite)
    (hN : P.support.Nontrivial) {i : Fin hS.toFinset.card}
    (hgt : focalUpperRoot γ P < supportSortedProb P hS i) : 0 < supportDiffVec γ P hS i :=
  let ⟨_, hx, hpx, _, hdx⟩ := exists_mem_support_eq_supportSortedProb hγ.le P hS i
  hdx ▸ (focalPointwiseDiff_pos_iff hγ hN hx).mpr (Or.inr (hpx ▸ hgt))
theorem supportDiffVec_eq_zero_iff (hγ : 0 ≤ γ) (P : PMF X) (hS : P.support.Finite) :
    supportDiffVec γ P hS = 0 ↔ focalOptim γ P = P := by
  refine ⟨fun hd0 ↦ PMF.ext fun x ↦ ?_, fun heq ↦ funext fun i ↦ by
    rw [supportDiffVec_apply, Pi.zero_apply, supportSortedOptimProb_def, heq,
      ← supportSortedProb_def, sub_self]⟩
  by_cases hx : x ∈ P.support
  · by_cases hN : P.support.Nontrivial
    · set u : Fin hS.toFinset.card → ℝ := fun k ↦ (P (hS.toFinset.equivFin.symm k)).toReal
      set i := (Tuple.sortDesc u).symm (hS.toFinset.equivFin ⟨x, hS.mem_toFinset.mpr hx⟩)
      have hpx : (P x).toReal = supportSortedProb P hS i := by
        rw [supportSortedProb_def, TauCeti.decSort_eq_comp_sortDesc]; simp [u, i]
      have hqx : (focalOptim γ P x).toReal = supportSortedOptimProb γ P hS i := by
        rw [toReal_focalOptim_of_mem_support hγ hN hx, hpx, supportSortedOptimProb_apply hγ hS hN i]
      exact (ENNReal.toReal_eq_toReal_iff' ((focalOptim γ P).apply_ne_top x)
        (P.apply_ne_top x)).mp (hqx.trans ((sub_eq_zero.mp (congr_fun hd0 i)).symm.trans hpx.symm))
    · rw [focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN)]
  · rw [focalOptim_apply_of_not_mem_support γ P hx, (P.apply_eq_zero_iff x).mpr hx]
private lemma signVariations_ofFn_zero (n : ℕ) : (List.ofFn (0 : Fin n → ℝ)).signVariations = 0 :=
  signVariations_eq_zero_of_forall_nonneg fun _ hx ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; simp
/-- If $\gamma = 0$ or $P_X$ is uniform on its finite support, $d = 0$ with $0$ sign variations. -/
theorem supportDiffVec_eq_zero_of_zero_or_uniform (hγ : 0 ≤ γ) (hS : P.support.Finite)
    (h : γ = 0 ∨ ∀ x₁ ∈ P.support, ∀ x₂ ∈ P.support, P x₁ = P x₂) :
    supportDiffVec γ P hS = 0 ∧ (List.ofFn (supportDiffVec γ P hS)).signVariations = 0 :=
  let hd0 := (supportDiffVec_eq_zero_iff hγ P hS).mpr ((focalOptim_eq_self_iff hγ P).mpr
    (h.imp_right fun hunif x₁ hx₁ x₂ hx₂ ↦ by rw [hunif x₁ hx₁ x₂ hx₂]))
  ⟨hd0, hd0 ▸ signVariations_ofFn_zero _⟩
/-- Whenever $\gamma \ge 0$ and $P_\gamma^\star \ne P_X$, $d$ has at least one sign variation. -/
theorem one_le_signVariations_supportDiffVec (hγ : 0 ≤ γ) (hS : P.support.Finite)
    (hne : focalOptim γ P ≠ P) : 1 ≤ (List.ofFn (supportDiffVec γ P hS)).signVariations := by
  have hd_ne := mt (supportDiffVec_eq_zero_iff hγ P hS).mp hne
  have ⟨i₀, hi₀⟩ : ∃ i₀, supportDiffVec γ P hS i₀ ≠ 0 := by by_contra! h0; exact hd_ne (funext h0)
  have hsum := sum_supportDiffVec hγ P hS; refine one_le_signVariations_of_exists_pos_neg ?_ ?_
  · by_contra! hle; exact hi₀ ((Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦
      hle _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).mp hsum i₀ (Finset.mem_univ i₀))
  · by_contra! hge; exact hi₀ ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      hge _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).mp hsum i₀ (Finset.mem_univ i₀))
private lemma finRange_pairwise_antitone {n : ℕ} {p : Fin n → ℝ} (hp : Antitone p) :
    (List.finRange n).Pairwise (fun i j ↦ p j ≤ p i) :=
  List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦
    hp (Fin.le_of_lt (by simpa [List.getElem_finRange] using hij))
/-- For all $\gamma \ge 0$, the sorted difference vector $d$ has at most two sign variations. -/
theorem signVariations_supportDiffVec_le_two (hγ : 0 ≤ γ) (P : PMF X) (hS : P.support.Finite) :
    (List.ofFn (supportDiffVec γ P hS)).signVariations ≤ 2 := by
  classical
  exact (eq_or_lt_of_le hγ).elim (fun h0 ↦
    (h0 ▸ (supportDiffVec_eq_zero_of_zero_or_uniform le_rfl hS (Or.inl rfl)).2).trans_le
      (by decide)) fun hγ_pos ↦
    if hN : P.support.Nontrivial then List.ofFn_eq_map ▸ signVariations_le_two_of_three_blocks
      (List.finRange hS.toFinset.card) (supportSortedProb P hS) (supportDiffVec γ P hS)
      (focalLowerRoot γ P) (focalUpperRoot γ P)
      (finRange_pairwise_antitone (supportSortedProb_antitone P hS))
      (fun _ _ ↦ supportDiffVec_nonneg_of_upperRoot_le hγ_pos hS hN)
      (fun _ _ hmid ↦ (supportDiffVec_neg_of_mem_Ioo hγ_pos hS hN hmid).le)
      (fun _ _ ↦ supportDiffVec_nonneg_of_le_lowerRoot hγ_pos hS hN)
    else by
      rw [(supportDiffVec_eq_zero_iff hγ_pos.le P hS).mpr
        (focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN)), signVariations_ofFn_zero]
      decide
/-- When $\gamma > 0$ and $P_\gamma^\star \ne P_X$, $d$ has between $1$ and $2$ sign variations. -/
theorem signVariations_supportDiffVec_bounds (hγ : 0 < γ) (hS : P.support.Finite)
    (hne : focalOptim γ P ≠ P) : 1 ≤ (List.ofFn (supportDiffVec γ P hS)).signVariations ∧
      (List.ofFn (supportDiffVec γ P hS)).signVariations ≤ 2 :=
  ⟨one_le_signVariations_supportDiffVec hγ.le hS hne,
    signVariations_supportDiffVec_le_two hγ.le P hS⟩
/-- Non-uniform $P_X$ (`encard` $\le 3$, $\gamma > 0$) gives $1$ or $2$ sign variations. -/
theorem signVariations_supportDiffVec_bounds_of_encard_le_three (hγ : 0 < γ) (hS : P.support.Finite)
    (hcard : P.support.encard ≤ 3) (hnu : ∃ x₁ ∈ P.support, ∃ x₂ ∈ P.support, P x₁ ≠ P x₂) :
    1 ≤ (List.ofFn (supportDiffVec γ P hS)).signVariations ∧
      (List.ofFn (supportDiffVec γ P hS)).signVariations ≤ 2 :=
  signVariations_supportDiffVec_bounds hγ hS fun heq ↦
    let ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnu
    ((focalOptim_eq_self_iff_uniform_of_encard_le_three hγ.le hcard).mp heq).elim hγ.ne'
      fun hunif ↦ hne (hunif x₁ hx₁ x₂ hx₂)
/-- When $\gamma > 0$ and $p_{\gamma,a} < p_{\min}$, $d$ has at most one sign variation. -/
theorem signVariations_supportDiffVec_le_one_of_lowerRoot_lt_min (hγ : 0 < γ)
    (hS : P.support.Finite) (hmin : focalLowerRoot γ P < supportMinProb P hS) :
    (List.ofFn (supportDiffVec γ P hS)).signVariations ≤ 1 := by
  classical
  exact if hN : P.support.Nontrivial then
    let hpos := Finset.card_pos.mpr (hS.toFinset_nonempty.mpr P.support_nonempty)
    List.ofFn_eq_map ▸ signVariations_le_one_of_two_blocks
      (List.finRange hS.toFinset.card) (supportSortedProb P hS) (supportDiffVec γ P hS)
      (focalUpperRoot γ P) (finRange_pairwise_antitone (supportSortedProb_antitone P hS))
      (fun _ _ ↦ supportDiffVec_nonneg_of_upperRoot_le hγ hS hN) fun i _ hlt ↦
      (supportDiffVec_neg_of_mem_Ioo hγ hS hN ⟨hmin.trans_le
        ((supportSortedProb_last_eq_min P hS hpos).symm.trans_le
          (supportSortedProb_antitone P hS (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2)))), hlt⟩).le
  else by
    rw [(supportDiffVec_eq_zero_iff hγ.le P hS).mpr
      (focalOptim_of_subsingleton γ (Set.not_nontrivial_iff.mp hN)), signVariations_ofFn_zero]
    exact zero_le_one
/-- If $\gamma > 0$, $P_\gamma^\star \ne P_X$, $p_{\gamma,a} < p_{\min}$, $d$ has $1$ sign flip. -/
theorem signVariations_supportDiffVec_eq_one_of_lowerRoot_lt_min (hγ : 0 < γ)
    (hS : P.support.Finite) (hne : focalOptim γ P ≠ P)
    (hmin : focalLowerRoot γ P < supportMinProb P hS) :
    (List.ofFn (supportDiffVec γ P hS)).signVariations = 1 :=
  le_antisymm (signVariations_supportDiffVec_le_one_of_lowerRoot_lt_min hγ hS hmin)
    (one_le_signVariations_supportDiffVec hγ.le hS hne)
/-- On any infinite support with $\gamma > 0$, $P_\gamma^\star \ne P_X$ unconditionally. -/
theorem focalOptim_ne_self_of_infinite (hγ : 0 < γ) (hinf : P.support.Infinite) :
    focalOptim γ P ≠ P := by
  intro heq; have hN := hinf.nontrivial
  set δ := if 1 < focalAlphaStar γ P then focalLowerRoot γ P else focalUpperRoot γ P
  have hδ : 0 < δ := if h1 : 1 < focalAlphaStar γ P then
    by dsimp only [δ]; rw [ite_true_of _ _ h1]; exact (focalLowerRoot_pos_iff hγ hN).mpr h1
  else by dsimp only [δ]; rw [ite_false_of _ _ h1]; exact focalUpperRoot_pos hγ hN
  have hlb : ∀ x ∈ P.support, δ ≤ (P x).toReal := fun x hx ↦ by
    have hid := heq ▸ phiFocal_toReal_focalOptim hγ.le hN hx
    have hrt := mul_left_cancel₀ (pmf_toReal_pos hx).ne'
      (show (P x).toReal * phiFocal γ (P x).toReal = (P x).toReal * focalAlphaStar γ P by linarith)
    rcases (phiFocal_eq_focalAlphaStar_iff hγ hN (pmf_mem_Ioo hN hx)).mp hrt with ⟨h1, hpa⟩ | hpb
    · dsimp only [δ]; rw [ite_true_of _ _ h1, hpa]
    · dsimp only [δ]
      split_ifs <;> [exact hpb ▸ focalLowerRoot_le_focalUpperRoot hγ hN; exact hpb.ge]
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (⌊1 / δ⌋₊ + 2)
  have hsum_le := (pmf_tsum_toReal P) ▸
    (pmf_summable_toReal P).sum_le_tsum s fun _ _ ↦ ENNReal.toReal_nonneg
  have hsum_ge := (by simp [hs_card] : ((⌊1 / δ⌋₊ + 2 : ℕ) : ℝ) * δ = ∑ _ ∈ s, δ).trans_le
    (Finset.sum_le_sum fun x hx ↦ hlb x (hs_sub hx))
  have hgt1 := mul_lt_mul_of_pos_right (show 1 / δ < ((⌊1 / δ⌋₊ + 2 : ℕ) : ℝ) by
    push_cast; linarith [Nat.lt_floor_add_one (1 / δ)]) hδ
  rw [one_div_mul_cancel hδ.ne'] at hgt1; linarith
private lemma exists_pos_of_tsum_eq_zero {f : X → ℝ} (hf : Summable f) (h0 : ∑' x, f x = 0)
    {x₀ : X} (hne : f x₀ ≠ 0) : ∃ x, 0 < f x := by
  by_contra! hle; have hlt : (∑' x, f x) < ∑' _ : X, (0 : ℝ) :=
    if hx : f x₀ < 0 then hf.tsum_lt_tsum hle hx summable_zero
    else absurd (le_antisymm (hle x₀) (not_lt.mp hx)) hne
  rw [tsum_zero, h0] at hlt; exact lt_irrefl 0 hlt
/-- Sign-variation bounds ($1 \le \cdot \le 2$) for an antitone enumeration of infinite support. -/
theorem signVariations_focalPointwiseDiff_infinite_bounds (hγ : 0 < γ) (hinf : P.support.Infinite)
    {σ : ℕ → X} (hσ_range : range σ = P.support) (hσ_anti : Antitone (fun n ↦ P (σ n))) :
    1 ≤ (⨆ (l : List ℕ) (_ : l.Pairwise (· < ·)),
          (List.signVariations (l.map (fun n ↦ focalPointwiseDiff γ P (σ n))) : ℕ∞)) ∧
      (⨆ (l : List ℕ) (_ : l.Pairwise (· < ·)),
          (List.signVariations (l.map (fun n ↦ focalPointwiseDiff γ P (σ n))) : ℕ∞)) ≤ 2 := by
  have hN := hinf.nontrivial
  have hσ_mem : ∀ n, σ n ∈ P.support := fun n ↦ hσ_range ▸ mem_range_self n; constructor
  · have ⟨x₀, _, hne₀⟩ : ∃ x₀ ∈ P.support, focalPointwiseDiff γ P x₀ ≠ 0 := by
      by_contra! hall; refine focalOptim_ne_self_of_infinite hγ hinf (PMF.ext fun x ↦ ?_)
      by_cases hx : x ∈ P.support
      · exact (ENNReal.toReal_eq_toReal_iff' ((focalOptim γ P).apply_ne_top x)
          (P.apply_ne_top x)).mp (sub_eq_zero.mp (hall x hx)).symm
      · rw [focalOptim_apply_of_not_mem_support γ P hx, (P.apply_eq_zero_iff x).mpr hx]
    have hout : ∀ x ∉ P.support, focalPointwiseDiff γ P x = 0 := fun x hx ↦ by
      rw [focalPointwiseDiff_def, (P.apply_eq_zero_iff x).mpr hx,
        focalOptim_apply_of_not_mem_support γ P hx, ENNReal.toReal_zero, sub_self]
    have hsumm : Summable (focalPointwiseDiff γ P) :=
      (pmf_summable_toReal P).sub (pmf_summable_toReal (focalOptim γ P))
    have htsum : (∑' x : X, focalPointwiseDiff γ P x) = 0 := by
      rw [show focalPointwiseDiff γ P = fun x ↦ (P x).toReal - (focalOptim γ P x).toReal from rfl,
        (pmf_summable_toReal P).tsum_sub (pmf_summable_toReal (focalOptim γ P)),
        pmf_tsum_toReal P, pmf_tsum_toReal (focalOptim γ P), sub_self]
    obtain ⟨x₁, hpos₁⟩ := exists_pos_of_tsum_eq_zero hsumm htsum hne₀
    obtain ⟨x₂, hneg₂'⟩ := exists_pos_of_tsum_eq_zero hsumm.neg (by simp [tsum_neg, htsum])
      (neg_ne_zero.mpr hne₀)
    obtain ⟨n₁, rfl⟩ := hσ_range.symm ▸ (show x₁ ∈ P.support by
      by_contra h; exact hpos₁.ne' (hout _ h))
    obtain ⟨n₂, rfl⟩ := hσ_range.symm ▸ (show x₂ ∈ P.support by
      by_contra h; exact (neg_pos.mp hneg₂').ne (hout _ h))
    set l₀ : List ℕ := if n₁ < n₂ then [n₁, n₂] else [n₂, n₁]
    have hl₀_pw : l₀.Pairwise (· < ·) := by
      have hne_n : n₁ ≠ n₂ := fun h ↦ by subst h; linarith [neg_pos.mp hneg₂']
      dsimp only [l₀]; split_ifs with hlt <;>
        [simp [hlt]; simp [lt_of_le_of_ne (not_lt.mp hlt) hne_n.symm]]
    have hl₀_sv : 1 ≤ (l₀.map (fun n ↦ focalPointwiseDiff γ P (σ n))).signVariations := by
      refine one_le_signVariations_of_exists_pos_neg ⟨_, List.mem_map.mpr ⟨n₁, ?_, rfl⟩, hpos₁⟩
        ⟨_, List.mem_map.mpr ⟨n₂, ?_, rfl⟩, neg_pos.mp hneg₂'⟩ <;>
        (dsimp only [l₀]; split_ifs <;> simp)
    exact le_iSup₂_of_le l₀ hl₀_pw (by exact_mod_cast hl₀_sv)
  · refine iSup₂_le fun l hl ↦ ?_
    exact_mod_cast signVariations_le_two_of_three_blocks l (fun n ↦ (P (σ n)).toReal)
      (fun n ↦ focalPointwiseDiff γ P (σ n)) (focalLowerRoot γ P) (focalUpperRoot γ P)
      (hl.imp fun hmn ↦ ENNReal.toReal_mono (P.apply_ne_top _) (hσ_anti hmn.le))
      (fun n _ hge ↦ (focalPointwiseDiff_nonneg_iff hγ hN (hσ_mem n)).mpr (Or.inr hge))
      (fun n _ hmid ↦ ((focalPointwiseDiff_neg_iff hγ hN (hσ_mem n)).mpr hmid).le)
      (fun n _ hle ↦ (focalPointwiseDiff_nonneg_iff hγ hN (hσ_mem n)).mpr (Or.inl hle))
end Differences
end Papers.arxiv_2603_02533
end
end
