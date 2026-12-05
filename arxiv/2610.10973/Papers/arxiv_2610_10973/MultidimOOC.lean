module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10973.GroupOOC
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Multidimensional Optical Orthogonal Codes and Optical Orthogonal Signature Pattern Codes

Formalizes multidimensional optical orthogonal codes (`secondCoordOOCMaxCard`,
`multidimOOCMaxCard`), optical orthogonal signature pattern codes (`IsOOSPC`, `oospcMaxCard`),
exact orbit-packing size identities, nested-floor Johnson upper bounds, uniform asymptotic
optimality, and concrete extremal and obstruction witnesses for `arXiv:2610.10973`.

All definitions, binary-support equivalences, exact packing identities, nested-floor Johnson upper
bounds, and concrete finite witnesses hold under standard Lean axioms; the uniform asymptotic
optimality bounds inherit Kahn's chromatic index pillar (`MultiHypergraph.kahn_chromaticIndex`)
through `freeInvariantPackingNum_bounds_of_involutionCount_le_three`.

## Main declarations
- `Papers.arxiv_2610_10973.secondCoordOOCMaxCard`, `Papers.arxiv_2610_10973.multidimOOCMaxCard`,
  `Papers.arxiv_2610_10973.multidimOOCMaxCard_mul_eq_freeInvariantPackingNum`,
  `Papers.arxiv_2610_10973.multidimOOCMaxCard_le_johnsonOOCBound`,
  `Papers.arxiv_2610_10973.multidimOOCMaxCard_bounds_uniform`,
  `Papers.arxiv_2610_10973.tendsto_multidimOOCMaxCard_div`,
  `Papers.arxiv_2610_10973.tendsto_multidimOOCMaxCard_div_johnsonOOCBound`.
- `Papers.arxiv_2610_10973.IsOOSPC`, `Papers.arxiv_2610_10973.oospcMaxCard`,
  `Papers.arxiv_2610_10973.isOOSPC_iff_isGroupOOC`,
  `Papers.arxiv_2610_10973.oospcMaxCard_mul_eq_freeInvariantPackingNum`,
  `Papers.arxiv_2610_10973.oospcMaxCard_le_johnsonOOCBound`,
  `Papers.arxiv_2610_10973.oospcMaxCard_bounds_uniform`,
  `Papers.arxiv_2610_10973.tendsto_oospcMaxCard_div`.
- `Papers.arxiv_2610_10973.multidimOOCMaxCard_two_seven_three_one`,
  `Papers.arxiv_2610_10973.not_isSecondCoordOOC_zmod_two_seven`,
  `Papers.arxiv_2610_10973.oospcMaxCard_three_three_three_one`,
  `Papers.arxiv_2610_10973.not_isOOSPC_collinear_zmod_three_three`,
  `Papers.arxiv_2610_10973.oospcMaxCard_two_four_three_one`.

## Source correspondence
- `G-invariant.tex` (`arXiv:2610.10973`), Section 5.1 (`sec:ooc`),
  lines 856–946: `\eqref{eq:johnson-nd}`, Corollary 16 (`cor:nd`), and Corollary 17 (`cor:oospc`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2610_10973
open Finset MulAction Coding TauCeti
open scoped Finset Nat Pointwise Multiplicative

private lemma div_mul_div_cancel_left {a b c : ℕ} (ha : 0 < a) : ((a * b) / c) / a = b / c := by
  rw [Nat.div_div_eq_div_mul, mul_comm c a, Nat.mul_div_mul_left b c ha]

private lemma ooc_le_johnson_of_mul_eq {G V : Type*} [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] {M Λ T w lam : ℕ} (hT : 0 < T) (hlam : 1 ≤ lam) (hlw : lam < w)
    (hcardV : Fintype.card V = Λ * T)
    (hmul : M * T = freeInvariantPackingNum G V w (lam + 1)) :
    M ≤ johnsonOOCBound Λ (Λ * T) w lam := by
  have hpack := packingNum_le_johnsonPackingBound V (k := w) (t := lam + 1) (by omega) (by omega)
  rw [hcardV, johnsonPackingBound_succ_of_one_le hlam] at hpack
  have hle : M * T ≤ (T * (Λ * johnsonPackingBound (Λ * T - 1) (w - 1) lam)) / w := by
    calc M * T = freeInvariantPackingNum G V w (lam + 1) := hmul
      _ ≤ packingNum V w (lam + 1) := freeInvariantPackingNum_le_packingNum _ _ _ _
      _ ≤ (Λ * T * johnsonPackingBound (Λ * T - 1) (w - 1) lam) / w := hpack
      _ = (T * (Λ * johnsonPackingBound (Λ * T - 1) (w - 1) lam)) / w := by ring_nf
  have hdiv := (Nat.le_div_iff_mul_le hT).mpr hle
  rw [div_mul_div_cancel_left hT] at hdiv; simpa [johnsonOOCBound_of_one_le hlam] using hdiv

private lemma ooc_lower_prod_of_packing_bound {M P Λ T w lam : ℕ} [NeZero Λ] [NeZero T]
    (hlw : lam < w) {ε : ℝ} (hmul : M * T = P)
    (hlow : (1 - ε) * ((Λ * T).choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ) ≤ (P : ℝ)) :
    (1 - ε) * ((Λ : ℝ) * ∏ i ∈ Finset.range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1))) /
        (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) ≤ (M : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hM : (M : ℝ) = (P : ℝ) / (T : ℝ) := by rw [eq_div_iff hTpos.ne']; exact_mod_cast hmul
  rw [hM, le_div_iff₀ hTpos, mul_div_assoc, ← natCast_choose_succ_div_mul_choose_succ Λ T hlw]
  exact (by field_simp [hTpos.ne'] :
    (1 - ε) * (((Λ * T).choose (lam + 1) : ℝ) / ((T : ℝ) * (w.choose (lam + 1) : ℝ))) * (T : ℝ) =
      (1 - ε) * ((Λ * T).choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ)).trans_le hlow

private lemma tendsto_one_of_bounds_loc (num den : ℕ → ℝ)
    (hden : ∀ ε > 0, ∃ N, ∀ n ≥ N, 0 < den n ∧ (1 - ε) * den n ≤ num n ∧ num n ≤ den n) :
    Filter.Tendsto (fun n ↦ num n / den n) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := hden (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hd, hlow, hup⟩ := hN n hn; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hd).mpr hlow], by linarith [(div_le_one hd).mpr hup]⟩

private lemma tendsto_div_middle_of_bounds (f g h : ℕ → ℝ)
    (hb : ∀ ε > 0, ∃ N, ∀ n ≥ N, 0 < h n ∧ (1 - ε) * h n ≤ f n ∧ f n ≤ g n ∧ g n ≤ h n) :
    Filter.Tendsto (fun n ↦ f n / h n) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (nhds 1) := by
  refine ⟨tendsto_one_of_bounds_loc _ _ fun ε hε ↦ ?_,
    tendsto_one_of_bounds_loc _ _ fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hb ε hε
    exact ⟨N, fun n hn ↦ let ⟨hh, hlow, hfg, hgh⟩ := hN n hn; ⟨hh, hlow, hfg.trans hgh⟩⟩
  · obtain ⟨N, hN⟩ := hb (min ε (1 / 2)) (lt_min hε (by norm_num))
    refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨hh, hlow, hfg, hgh⟩ := hN n hn
    have h12 : (0 : ℝ) < 1 - min ε (1 / 2) := by linarith [min_le_right ε (1 / 2 : ℝ)]
    have hg : 0 < g n := by linarith [mul_pos h12 hh]
    have h1e : 1 - ε ≤ 1 - min ε (1 / 2) := by linarith [min_le_left ε (1 / 2 : ℝ)]
    exact ⟨hg, (mul_le_mul_of_nonneg_right h1e hg.le).trans
      ((mul_le_mul_of_nonneg_left hgh h12.le).trans hlow), hfg⟩

private lemma prod_div_prod_pos {v w lam : ℕ} (hwv : w ≤ v) (hlw : lam < w) :
    (0 : ℝ) < (∏ i ∈ Finset.range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
      (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) :=
  div_pos (Finset.prod_pos fun i hi ↦ sub_pos.mpr (by
      rw [Finset.mem_range] at hi; exact_mod_cast (by omega : i + 1 < v)))
    (Finset.prod_pos fun i hi ↦ sub_pos.mpr (by
      rw [Finset.mem_range] at hi; exact_mod_cast (by omega : i < w)))

/-! ### 1. Multidimensional Optical Orthogonal Codes -/
section MultidimOOC

/-- Maximum cardinality of a second-coordinate `(I × ZMod T, w, lam)` OOC (`0` when `T = 0`). -/
noncomputable def secondCoordOOCMaxCard (I : Type*) [Fintype I] (T w lam : ℕ) : ℕ :=
  if hT : T = 0 then 0 else let _ : NeZero T := ⟨hT⟩
    by classical exact (((Finset.univ : Finset (I × ZMod T)).powersetCard w).powerset.filter
      (fun C ↦ IsSecondCoordOOCSupport T w lam C)).sup Finset.card
@[simp] lemma secondCoordOOCMaxCard_zero (I : Type*) [Fintype I] (w lam : ℕ) :
    secondCoordOOCMaxCard I 0 w lam = 0 := by rfl
lemma secondCoordOOCMaxCard_def (I : Type*) [Fintype I] (T w lam : ℕ) [NeZero T] :
    secondCoordOOCMaxCard I T w lam =
      by classical exact (((Finset.univ : Finset (I × ZMod T)).powersetCard w).powerset.filter
        (fun C ↦ IsSecondCoordOOCSupport T w lam C)).sup Finset.card := by
  rw [secondCoordOOCMaxCard, dite_eq_right_of_eq_false (eq_false (NeZero.ne T))]

/-- Equality `secondCoordOOCMaxCard I T w lam =
groupOOCMaxCard (secondCoordShiftGroup I T) (I × ZMod T) w lam` (`[NeZero T]`). -/
theorem secondCoordOOCMaxCard_eq_groupOOCMaxCard (I : Type*) [Fintype I] [DecidableEq I]
    (T w lam : ℕ) [NeZero T] :
    secondCoordOOCMaxCard I T w lam =
      groupOOCMaxCard (secondCoordShiftGroup I T) (I × ZMod T) w lam := by
  classical
  rw [secondCoordOOCMaxCard_def, groupOOCMaxCard_def]; congr 1; ext C
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right fun _ ↦ isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport.symm

/-- Existence of a support family attaining `secondCoordOOCMaxCard I T w lam`. -/
theorem exists_isSecondCoordOOCSupport_card_eq (I : Type*) [Fintype I] (T w lam : ℕ) [NeZero T] :
    ∃ C : Finset (Finset (I × ZMod T)),
      IsSecondCoordOOCSupport T w lam C ∧ #C = secondCoordOOCMaxCard I T w lam := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_isGroupOOC_card_eq (secondCoordShiftGroup I T) (I × ZMod T) w lam
  exact ⟨C, isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport.mp hC,
    hcard.trans (secondCoordOOCMaxCard_eq_groupOOCMaxCard I T w lam).symm⟩

/-- Existence of a binary codeword family attaining `secondCoordOOCMaxCard I T w lam`. -/
theorem exists_isSecondCoordOOC_card_eq (I : Type*) [Fintype I] (T w lam : ℕ) [NeZero T] :
    ∃ C : Finset ((I × ZMod T) → ZMod 2),
      IsSecondCoordOOC T w lam C ∧ #C = secondCoordOOCMaxCard I T w lam := by
  classical
  obtain ⟨C₀, hC₀, hcard⟩ := exists_isSecondCoordOOCSupport_card_eq I T w lam
  have himg : (C₀.image (binarySupportEquiv (I × ZMod T)).symm).image
      (binarySupportEquiv (I × ZMod T)) = C₀ := by ext S; simp
  exact ⟨C₀.image (binarySupportEquiv (I × ZMod T)).symm,
    by rwa [isSecondCoordOOC_iff_isSecondCoordOOCSupport, himg],
    by rwa [Finset.card_image_of_injective _ (binarySupportEquiv (I × ZMod T)).symm.injective]⟩

/-- Upper bound `#C ≤ secondCoordOOCMaxCard I T w lam` for a second-coordinate OOC support `C`. -/
theorem IsSecondCoordOOCSupport.card_le_secondCoordOOCMaxCard {I : Type*} [Fintype I]
    {T w lam : ℕ} [NeZero T] {C : Finset (Finset (I × ZMod T))}
    (hC : IsSecondCoordOOCSupport T w lam C) : #C ≤ secondCoordOOCMaxCard I T w lam := by
  classical
  rw [secondCoordOOCMaxCard_eq_groupOOCMaxCard]
  exact (isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport.mpr
    hC).card_le_groupOOCMaxCard

/-- Upper bound `#C ≤ secondCoordOOCMaxCard I T w lam` for a binary second-coordinate OOC `C`. -/
theorem IsSecondCoordOOC.card_le_secondCoordOOCMaxCard {I : Type*} [Fintype I]
    {T w lam : ℕ} [NeZero T] {C : Finset ((I × ZMod T) → ZMod 2)}
    (hC : IsSecondCoordOOC T w lam C) : #C ≤ secondCoordOOCMaxCard I T w lam := by
  classical
  have hS := (isSecondCoordOOC_iff_isSecondCoordOOCSupport.mp hC).card_le_secondCoordOOCMaxCard
  rwa [Finset.card_image_of_injective _ (binarySupportEquiv (I × ZMod T)).injective] at hS

/-- Exact packing identity for second-coordinate OOCs (`lam < w`). -/
theorem secondCoordOOCMaxCard_mul_eq_freeInvariantPackingNum (I : Type*) [Fintype I]
    [DecidableEq I] [Nonempty I] (T w lam : ℕ) [NeZero T] (hlw : lam < w) :
    secondCoordOOCMaxCard I T w lam * T =
      freeInvariantPackingNum (secondCoordShiftGroup I T) (I × ZMod T) w (lam + 1) := by
  have h := groupOOCMaxCard_mul_eq_freeInvariantPackingNum
    (secondCoordShiftGroup I T) (I × ZMod T) hlw
  rwa [natCard_secondCoordShiftGroup I T, ← secondCoordOOCMaxCard_eq_groupOOCMaxCard] at h

/-- Maximum cardinality of a `d`-dimensional `(Λ₁ × ⋯ × Λ_{d-1} × T, w, lam)` OOC (`0` if `T = 0`
or any `Λ i = 0`). -/
noncomputable def multidimOOCMaxCard {d : ℕ} (Λ : Fin (d - 1) → ℕ) (T w lam : ℕ) : ℕ :=
  if hΛ : ∀ i, Λ i ≠ 0 then let _ : ∀ i, NeZero (Λ i) := fun i ↦ ⟨hΛ i⟩
    secondCoordOOCMaxCard ((i : Fin (d - 1)) → ZMod (Λ i)) T w lam else 0
lemma multidimOOCMaxCard_def {d : ℕ} (Λ : Fin (d - 1) → ℕ) [∀ i, NeZero (Λ i)] (T w lam : ℕ) :
    multidimOOCMaxCard Λ T w lam =
      secondCoordOOCMaxCard ((i : Fin (d - 1)) → ZMod (Λ i)) T w lam := by
  rw [multidimOOCMaxCard]; split_ifs with h
  · rfl
  · exact absurd (fun i ↦ NeZero.ne (Λ i)) h
@[simp] lemma multidimOOCMaxCard_zero_right {d : ℕ} (Λ : Fin (d - 1) → ℕ) (w lam : ℕ) :
    multidimOOCMaxCard Λ 0 w lam = 0 := by
  rw [multidimOOCMaxCard]; split_ifs with h
  · let _ : ∀ i, NeZero (Λ i) := fun i ↦ ⟨h i⟩; exact secondCoordOOCMaxCard_zero _ _ _
  · rfl

/-- Exact packing identity for multidimensional OOCs (`lam < w`). -/
theorem multidimOOCMaxCard_mul_eq_freeInvariantPackingNum {d : ℕ} (Λ : Fin (d - 1) → ℕ)
    [∀ i, NeZero (Λ i)] (T w lam : ℕ) [NeZero T] (hlw : lam < w) :
    multidimOOCMaxCard Λ T w lam * T =
      freeInvariantPackingNum (secondCoordShiftGroup ((i : Fin (d - 1)) → ZMod (Λ i)) T)
        (((i : Fin (d - 1)) → ZMod (Λ i)) × ZMod T) w (lam + 1) := by
  rw [multidimOOCMaxCard_def]
  exact secondCoordOOCMaxCard_mul_eq_freeInvariantPackingNum _ T w lam hlw

/-- Real quotient form of the exact packing identity for multidimensional OOCs (`lam < w`). -/
theorem multidimOOCMaxCard_eq_freeInvariantPackingNum_div {d : ℕ} (Λ : Fin (d - 1) → ℕ)
    [∀ i, NeZero (Λ i)] (T w lam : ℕ) [NeZero T] (hlw : lam < w) :
    (multidimOOCMaxCard Λ T w lam : ℝ) =
      (freeInvariantPackingNum (secondCoordShiftGroup ((i : Fin (d - 1)) → ZMod (Λ i)) T)
        (((i : Fin (d - 1)) → ZMod (Λ i)) × ZMod T) w (lam + 1) : ℝ) / (T : ℝ) := by
  rw [eq_div_iff (Nat.cast_pos.mpr (NeZero.pos T)).ne']
  exact_mod_cast multidimOOCMaxCard_mul_eq_freeInvariantPackingNum Λ T w lam hlw

private lemma card_pi_zmod_prod {d : ℕ} (Λ : Fin (d - 1) → ℕ) [∀ i, NeZero (Λ i)] (T : ℕ)
    [NeZero T] :
    Fintype.card (((i : Fin (d - 1)) → ZMod (Λ i)) × ZMod T) = (∏ i : Fin (d - 1), Λ i) * T := by
  simp [Fintype.card_prod, Fintype.card_pi, ZMod.card]

/-- Nested-floor Johnson upper bound for multidimensional OOCs (`1 ≤ lam < w`). -/
theorem multidimOOCMaxCard_le_johnsonOOCBound {d : ℕ} (Λ : Fin (d - 1) → ℕ) [∀ i, NeZero (Λ i)]
    (T : ℕ) [NeZero T] {w lam : ℕ} (hlam : 1 ≤ lam) (hlw : lam < w) :
    multidimOOCMaxCard Λ T w lam ≤
      johnsonOOCBound (∏ i : Fin (d - 1), Λ i) ((∏ i : Fin (d - 1), Λ i) * T) w lam :=
  ooc_le_johnson_of_mul_eq (NeZero.pos T) hlam hlw (card_pi_zmod_prod Λ T)
    (multidimOOCMaxCard_mul_eq_freeInvariantPackingNum Λ T w lam hlw)

/-- Uniform asymptotic bounds for multidimensional OOCs across all `d ≥ 2`, `Λ`, and `T` as
`(∏ i, Λ i) * T → ∞` (`1 ≤ lam`, `lam + 2 ≤ w`), including tightness of `johnsonOOCBound`. -/
theorem multidimOOCMaxCard_bounds_uniform (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ (Λ : Fin (d - 1) → ℕ) [∀ i, NeZero (Λ i)]
      {T : ℕ} [NeZero T], N₀ ≤ (∏ i : Fin (d - 1), Λ i) * T →
      (1 - ε) * ((∏ i : Fin (d - 1), Λ i : ℕ) : ℝ) *
          (∏ i ∈ Finset.range lam,
            ((((∏ j : Fin (d - 1), Λ j) * T : ℕ) : ℝ) - ((i : ℝ) + 1))) /
          (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) ≤
          (multidimOOCMaxCard Λ T w lam : ℝ) ∧
        (multidimOOCMaxCard Λ T w lam : ℝ) ≤
          (johnsonOOCBound (∏ i : Fin (d - 1), Λ i)
            ((∏ i : Fin (d - 1), Λ i) * T) w lam : ℝ) ∧
        (johnsonOOCBound (∏ i : Fin (d - 1), Λ i)
            ((∏ i : Fin (d - 1), Λ i) * T) w lam : ℝ) ≤
          ((∏ i : Fin (d - 1), Λ i : ℕ) : ℝ) *
            (∏ i ∈ Finset.range lam,
              ((((∏ j : Fin (d - 1), Λ j) * T : ℕ) : ℝ) - ((i : ℝ) + 1))) /
            (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) := by
  obtain ⟨v₁, hv₁⟩ := freeInvariantPackingNum_bounds_of_involutionCount_le_three.{0, 0}
    w (lam + 1) (by omega) (by omega) ε hε
  have hlw : lam < w := by omega
  refine ⟨v₁, fun {d} _ Λ _ {T} _ hNT ↦ ?_⟩
  let I := (i : Fin (d - 1)) → ZMod (Λ i); let G := secondCoordShiftGroup I T
  set Λprod : ℕ := ∏ i : Fin (d - 1), Λ i
  have : NeZero Λprod := ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ NeZero.ne (Λ i)⟩
  have hinv : Group.involutionCount G ≤ 3 := (secondCoordShiftGroupMulEquiv I T).involutionCount_eq
    ▸ (Group.involutionCount_zmod_le_one T).trans (by decide)
  have hcardV : Fintype.card (I × ZMod T) = Λprod * T := card_pi_zmod_prod Λ T
  obtain ⟨hlow, _⟩ := hv₁ (G := G) (V := I × ZMod T) hinv (hcardV ▸ hNT)
  have hlow' := ooc_lower_prod_of_packing_bound (Λ := Λprod) (T := T) hlw
    (multidimOOCMaxCard_mul_eq_freeInvariantPackingNum Λ T w lam hlw) (hcardV ▸ hlow)
  exact ⟨by simpa only [mul_assoc] using hlow',
    (Nat.cast_le (α := ℝ)).mpr (multidimOOCMaxCard_le_johnsonOOCBound Λ T hlam hlw),
    johnsonOOCBound_le_prod Λprod T hlw⟩

private noncomputable def multidimProdDen {d : ℕ} (Λ : Fin (d - 1) → ℕ) (T w lam : ℕ) : ℝ :=
  (((∏ i : Fin (d - 1), Λ i : ℕ) : ℝ) *
      ∏ i ∈ Finset.range lam, ((((∏ j : Fin (d - 1), Λ j) * T : ℕ) : ℝ) - ((i : ℝ) + 1))) /
    (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ)))

private lemma multidim_seq_bounds (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w)
    {d : ℕ → ℕ} (hd : ∀ n, 2 ≤ d n) {Λ : ∀ n, Fin (d n - 1) → ℕ} {T : ℕ → ℕ}
    (hΛT : Filter.Tendsto (fun n ↦ (∏ i : Fin (d n - 1), Λ n i) * T n) Filter.atTop Filter.atTop) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, 0 < multidimProdDen (Λ n) (T n) w lam ∧
      (1 - ε) * multidimProdDen (Λ n) (T n) w lam ≤ (multidimOOCMaxCard (Λ n) (T n) w lam : ℝ) ∧
      (multidimOOCMaxCard (Λ n) (T n) w lam : ℝ) ≤
        (johnsonOOCBound (∏ i : Fin (d n - 1), Λ n i) ((∏ i, Λ n i) * T n) w lam : ℝ) ∧
      (johnsonOOCBound (∏ i : Fin (d n - 1), Λ n i) ((∏ i, Λ n i) * T n) w lam : ℝ) ≤
        multidimProdDen (Λ n) (T n) w lam := fun ε hε ↦ by
  obtain ⟨N₀, hN₀⟩ := multidimOOCMaxCard_bounds_uniform w lam hlam hw ε hε
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hΛT (max N₀ (max w 1))
  refine ⟨N, fun n hn ↦ ?_⟩; have hle := hN n hn
  have hpos : 0 < (∏ i : Fin (d n - 1), Λ n i) * T n :=
    lt_of_lt_of_le (by decide) ((le_max_right w 1).trans ((le_max_right N₀ _).trans hle))
  have hΛpos : 0 < ∏ i : Fin (d n - 1), Λ n i := Nat.pos_of_mul_pos_right hpos
  let _ : ∀ i, NeZero (Λ n i) := fun i ↦
    ⟨fun h0 ↦ hΛpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0)⟩
  let _ : NeZero (T n) := ⟨(Nat.pos_of_mul_pos_left hpos).ne'⟩
  obtain ⟨hlow, hj, hjp⟩ := hN₀ (hd n) (Λ n) ((le_max_left N₀ _).trans hle)
  have hden : 0 < multidimProdDen (Λ n) (T n) w lam := by
    rw [multidimProdDen, mul_div_assoc]; exact mul_pos (Nat.cast_pos.mpr hΛpos)
      (prod_div_prod_pos ((le_max_left w 1).trans ((le_max_right N₀ _).trans hle)) (by omega))
  exact ⟨hden, (by rw [multidimProdDen]; ring : (1 - ε) * multidimProdDen (Λ n) (T n) w lam = _
    ).trans_le hlow, hj, hjp⟩

/-- Asymptotic optimality for multidimensional OOCs along any sequence with `d n ≥ 2` and
`(∏ i, Λ n i) * T n → ∞` (`1 ≤ lam`, `lam + 2 ≤ w`). -/
theorem tendsto_multidimOOCMaxCard_div (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w)
    {d : ℕ → ℕ} (hd : ∀ n, 2 ≤ d n) {Λ : ∀ n, Fin (d n - 1) → ℕ} {T : ℕ → ℕ}
    (hΛT : Filter.Tendsto (fun n ↦ (∏ i : Fin (d n - 1), Λ n i) * T n) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (multidimOOCMaxCard (Λ n) (T n) w lam : ℝ) /
      ((((∏ i : Fin (d n - 1), Λ n i : ℕ) : ℝ) * ∏ i ∈ Finset.range lam,
          ((((∏ j : Fin (d n - 1), Λ n j) * T n : ℕ) : ℝ) - ((i : ℝ) + 1))) /
        (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))))) Filter.atTop (nhds 1) := by
  exact (tendsto_div_middle_of_bounds _ _ _ (multidim_seq_bounds w lam hlam hw hd hΛT)).1

/-- Asymptotic tightness of the multidimensional nested-floor Johnson bound along any sequence
with `d n ≥ 2` and `(∏ i, Λ n i) * T n → ∞` (`1 ≤ lam`, `lam + 2 ≤ w`). -/
theorem tendsto_multidimOOCMaxCard_div_johnsonOOCBound (w lam : ℕ) (hlam : 1 ≤ lam)
    (hw : lam + 2 ≤ w) {d : ℕ → ℕ} (hd : ∀ n, 2 ≤ d n) {Λ : ∀ n, Fin (d n - 1) → ℕ} {T : ℕ → ℕ}
    (hΛT : Filter.Tendsto (fun n ↦ (∏ i : Fin (d n - 1), Λ n i) * T n) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (multidimOOCMaxCard (Λ n) (T n) w lam : ℝ) /
      (johnsonOOCBound (∏ i, Λ n i) ((∏ i, Λ n i) * T n) w lam : ℝ)) Filter.atTop (nhds 1) := by
  exact (tendsto_div_middle_of_bounds _ _ _ (multidim_seq_bounds w lam hlam hw hd hΛT)).2
end MultidimOOC

/-! ### 2. Optical Orthogonal Signature Pattern Codes -/
section OOSPC

/-- A binary code `C ⊆ (ZMod m × ZMod n) → ZMod 2` (`[NeZero m] [NeZero n]`) is an
*`(m, n, w, lam)` optical orthogonal signature pattern code* (OOSPC) if every codeword has Hamming
weight `w` and all 2-D cyclic auto- (`a ≠ 0`) and cross-correlations (`x ≠ y`) are `≤ lam`. -/
def IsOOSPC (m n w lam : ℕ) [NeZero m] [NeZero n]
    (C : Finset ((ZMod m × ZMod n) → ZMod 2)) : Prop :=
  (∀ x ∈ C, hammingNorm x = w) ∧
    (∀ x ∈ C, ∀ a : ZMod m × ZMod n, a ≠ 0 →
      ∑ p : ZMod m × ZMod n, (x p).val * (x (p + a)).val ≤ lam) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod m × ZMod n,
      ∑ p : ZMod m × ZMod n, (x p).val * (y (p + a)).val ≤ lam)
lemma isOOSPC_def (m n w lam : ℕ) [NeZero m] [NeZero n]
    (C : Finset ((ZMod m × ZMod n) → ZMod 2)) :
    IsOOSPC m n w lam C =
      ((∀ x ∈ C, hammingNorm x = w) ∧
        (∀ x ∈ C, ∀ a : ZMod m × ZMod n, a ≠ 0 →
          ∑ p : ZMod m × ZMod n, (x p).val * (x (p + a)).val ≤ lam) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod m × ZMod n,
          ∑ p : ZMod m × ZMod n, (x p).val * (y (p + a)).val ≤ lam)) := by rfl
@[simp, grind =] lemma isOOSPC_iff {m n w lam : ℕ} [NeZero m] [NeZero n]
    {C : Finset ((ZMod m × ZMod n) → ZMod 2)} :
    IsOOSPC m n w lam C ↔
      (∀ x ∈ C, hammingNorm x = w) ∧
        (∀ x ∈ C, ∀ a : ZMod m × ZMod n, a ≠ 0 →
          ∑ p : ZMod m × ZMod n, (x p).val * (x (p + a)).val ≤ lam) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ a : ZMod m × ZMod n,
          ∑ p : ZMod m × ZMod n, (x p).val * (y (p + a)).val ≤ lam) := by rfl
lemma isOOSPC_empty (m n w lam : ℕ) [NeZero m] [NeZero n] :
    IsOOSPC m n w lam (∅ : Finset ((ZMod m × ZMod n) → ZMod 2)) := by
  rw [isOOSPC_iff]; exact ⟨fun _ h ↦ False.elim (notMem_empty _ h),
    fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h)⟩

/-- Equivalence between `IsOOSPC` and `IsGroupOOC (Multiplicative (ZMod m × ZMod n))`. -/
theorem isOOSPC_iff_isGroupOOC {m n w lam : ℕ} [NeZero m] [NeZero n]
    {C : Finset ((ZMod m × ZMod n) → ZMod 2)} :
    IsOOSPC m n w lam C ↔
      IsGroupOOC (Multiplicative (ZMod m × ZMod n)) w lam
        (C.image (binarySupportEquiv (ZMod m × ZMod n))) :=
  isOOSPC_iff.trans isGroupOOC_multiplicative_iff_add.symm

/-- Inverse-support equivalence for optical orthogonal signature pattern codes. -/
theorem isOOSPC_image_binarySupportEquiv_symm_iff {m n w lam : ℕ} [NeZero m] [NeZero n]
    {C : Finset (Finset (ZMod m × ZMod n))} :
    IsOOSPC m n w lam (C.image (binarySupportEquiv (ZMod m × ZMod n)).symm) ↔
      IsGroupOOC (Multiplicative (ZMod m × ZMod n)) w lam C := by
  have himg : (C.image (binarySupportEquiv (ZMod m × ZMod n)).symm).image
      (binarySupportEquiv (ZMod m × ZMod n)) = C := by ext S; simp
  rw [isOOSPC_iff_isGroupOOC, himg]

/-- Maximum cardinality $\Psi(m, n, w, \lambda)$ of an `(m, n, w, lam)` OOSPC (`0` when `m = 0` or
`n = 0`). -/
noncomputable def oospcMaxCard (m n w lam : ℕ) : ℕ :=
  if hm : m = 0 then 0 else if hn : n = 0 then 0 else
    let _ : NeZero m := ⟨hm⟩; let _ : NeZero n := ⟨hn⟩
    by classical exact (Finset.univ.filter fun C : Finset ((ZMod m × ZMod n) → ZMod 2) ↦
      IsOOSPC m n w lam C).sup Finset.card
@[simp] lemma oospcMaxCard_zero_left (n w lam : ℕ) : oospcMaxCard 0 n w lam = 0 := by rfl
@[simp] lemma oospcMaxCard_zero_right (m w lam : ℕ) : oospcMaxCard m 0 w lam = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rfl
  · rw [oospcMaxCard, dite_eq_right_of_eq_false (eq_false hm)]; simp
lemma oospcMaxCard_def (m n w lam : ℕ) [NeZero m] [NeZero n] :
    oospcMaxCard m n w lam =
      by classical exact (Finset.univ.filter fun C : Finset ((ZMod m × ZMod n) → ZMod 2) ↦
        IsOOSPC m n w lam C).sup Finset.card := by
  rw [oospcMaxCard, dite_eq_right_of_eq_false (eq_false (NeZero.ne m)),
    dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]

/-- Existence of an `(m, n, w, lam)` OOSPC attaining `oospcMaxCard m n w lam`. -/
theorem exists_isOOSPC_card_eq (m n w lam : ℕ) [NeZero m] [NeZero n] :
    ∃ C : Finset ((ZMod m × ZMod n) → ZMod 2),
      IsOOSPC m n w lam C ∧ #C = oospcMaxCard m n w lam := by
  classical
  let S := Finset.univ.filter fun C : Finset ((ZMod m × ZMod n) → ZMod 2) ↦ IsOOSPC m n w lam C
  obtain ⟨C, hC, hsup⟩ := exists_mem_eq_sup S
    ⟨∅, mem_filter.mpr ⟨mem_univ _, isOOSPC_empty m n w lam⟩⟩ card
  exact ⟨C, (mem_filter.mp hC).2, hsup.symm.trans (oospcMaxCard_def m n w lam).symm⟩

/-- Upper bound `#C ≤ oospcMaxCard m n w lam` for any `(m, n, w, lam)` OOSPC `C`. -/
theorem IsOOSPC.card_le_oospcMaxCard {m n w lam : ℕ} [NeZero m] [NeZero n]
    {C : Finset ((ZMod m × ZMod n) → ZMod 2)} (hC : IsOOSPC m n w lam C) :
    #C ≤ oospcMaxCard m n w lam := by
  classical
  rw [oospcMaxCard_def]; exact le_sup (mem_filter.mpr ⟨mem_univ _, hC⟩)

/-- Equality `oospcMaxCard m n w lam =
groupOOCMaxCard (Multiplicative (ZMod m × ZMod n)) (ZMod m × ZMod n) w lam`. -/
theorem oospcMaxCard_eq_groupOOCMaxCard (m n w lam : ℕ) [NeZero m] [NeZero n] :
    oospcMaxCard m n w lam =
      groupOOCMaxCard (Multiplicative (ZMod m × ZMod n)) (ZMod m × ZMod n) w lam := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isOOSPC_card_eq m n w lam
    calc oospcMaxCard m n w lam = #C := hcard.symm
      _ = #(C.image (binarySupportEquiv (ZMod m × ZMod n))) :=
          (card_image_of_injective C (binarySupportEquiv _).injective).symm
      _ ≤ _ := (isOOSPC_iff_isGroupOOC.mp hC).card_le_groupOOCMaxCard
  · obtain ⟨C, hC, hcard⟩ := exists_isGroupOOC_card_eq
      (Multiplicative (ZMod m × ZMod n)) (ZMod m × ZMod n) w lam
    calc groupOOCMaxCard (Multiplicative (ZMod m × ZMod n)) (ZMod m × ZMod n) w lam = #C :=
          hcard.symm
      _ = #(C.image (binarySupportEquiv (ZMod m × ZMod n)).symm) :=
          (card_image_of_injective C (binarySupportEquiv _).symm.injective).symm
      _ ≤ oospcMaxCard m n w lam :=
          (isOOSPC_image_binarySupportEquiv_symm_iff.mpr hC).card_le_oospcMaxCard

/-- Exact packing identity for OOSPCs (`lam < w`). -/
theorem oospcMaxCard_mul_eq_freeInvariantPackingNum (m n w lam : ℕ) [NeZero m] [NeZero n]
    (hlw : lam < w) :
    oospcMaxCard m n w lam * (m * n) =
      freeInvariantPackingNum (Multiplicative (ZMod m × ZMod n)) (ZMod m × ZMod n) w (lam + 1) := by
  rw [oospcMaxCard_eq_groupOOCMaxCard]
  have hGcard : Nat.card (Multiplicative (ZMod m × ZMod n)) = m * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod,
      ZMod.card, ZMod.card]
  simpa [hGcard] using groupOOCMaxCard_mul_eq_freeInvariantPackingNum
    (Multiplicative (ZMod m × ZMod n)) (ZMod m × ZMod n) hlw

/-- Real quotient form of the exact packing identity for OOSPCs (`lam < w`). -/
theorem oospcMaxCard_eq_freeInvariantPackingNum_div (m n w lam : ℕ) [NeZero m] [NeZero n]
    (hlw : lam < w) :
    (oospcMaxCard m n w lam : ℝ) =
      (freeInvariantPackingNum (Multiplicative (ZMod m × ZMod n)) (ZMod m × ZMod n)
        w (lam + 1) : ℝ) / ((m * n : ℕ) : ℝ) := by
  rw [eq_div_iff (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos m) (NeZero.pos n))).ne']
  exact_mod_cast oospcMaxCard_mul_eq_freeInvariantPackingNum m n w lam hlw

/-- Nested-floor Johnson upper bound for OOSPCs (`1 ≤ lam < w`). -/
theorem oospcMaxCard_le_johnsonOOCBound {m n w lam : ℕ} [NeZero m] [NeZero n] (hlam : 1 ≤ lam)
    (hlw : lam < w) : oospcMaxCard m n w lam ≤ johnsonOOCBound 1 (m * n) w lam := by
  simpa using ooc_le_johnson_of_mul_eq (Λ := 1) (T := m * n)
    (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)) hlam hlw (by simp [Fintype.card_prod, ZMod.card])
    (oospcMaxCard_mul_eq_freeInvariantPackingNum m n w lam hlw)

/-- Uniform asymptotic bounds for OOSPCs as `m * n → ∞` (`1 ≤ lam`, `lam + 2 ≤ w`). -/
theorem oospcMaxCard_bounds_uniform (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (m n : ℕ) [NeZero m] [NeZero n], N₀ ≤ m * n →
      (1 - ε) * ((∏ i ∈ Finset.range lam, (((m * n : ℕ) : ℝ) - ((i : ℝ) + 1))) /
          (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ)))) ≤ (oospcMaxCard m n w lam : ℝ) ∧
        (oospcMaxCard m n w lam : ℝ) ≤ (johnsonOOCBound 1 (m * n) w lam : ℝ) ∧
        (johnsonOOCBound 1 (m * n) w lam : ℝ) ≤
          (∏ i ∈ Finset.range lam, (((m * n : ℕ) : ℝ) - ((i : ℝ) + 1))) /
            (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ))) := by
  obtain ⟨v₁, hv₁⟩ := freeInvariantPackingNum_bounds_of_involutionCount_le_three.{0, 0}
    w (lam + 1) (by omega) (by omega) ε hε
  have hlw : lam < w := by omega
  refine ⟨v₁, fun m n _ _ hmn ↦ ?_⟩
  have hcard : Fintype.card (ZMod m × ZMod n) = m * n := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  obtain ⟨hlow, _⟩ := hv₁ (G := Multiplicative (ZMod m × ZMod n)) (V := ZMod m × ZMod n)
    (Group.involutionCount_zmod_prod_le_three m n) (hcard ▸ hmn)
  have hlow' := ooc_lower_prod_of_packing_bound (Λ := 1) (T := m * n) hlw
    (oospcMaxCard_mul_eq_freeInvariantPackingNum m n w lam hlw) (by simpa [hcard] using hlow)
  have hjp := johnsonOOCBound_le_prod 1 (m * n) hlw
  simp only [Nat.cast_one, one_mul] at hlow' hjp
  exact ⟨by simpa [mul_div_assoc] using hlow',
    Nat.cast_le.mpr (oospcMaxCard_le_johnsonOOCBound hlam hlw), hjp⟩

/-- Asymptotic optimality for OOSPCs along any sequence with `m k * n k → ∞` (`1 ≤ lam`,
`lam + 2 ≤ w`). -/
theorem tendsto_oospcMaxCard_div (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w)
    {m n : ℕ → ℕ} (hmn : Filter.Tendsto (fun k ↦ m k * n k) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun k ↦ (oospcMaxCard (m k) (n k) w lam : ℝ) /
        ((∏ i ∈ Finset.range lam, (((m k * n k : ℕ) : ℝ) - ((i : ℝ) + 1))) /
          (∏ i ∈ Finset.range (lam + 1), ((w : ℝ) - (i : ℝ)))))
      Filter.atTop (nhds 1) := by
  refine tendsto_one_of_bounds_loc _ _ fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := oospcMaxCard_bounds_uniform w lam hlam hw ε hε
  obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hmn (max N₀ (max w 1))
  refine ⟨K, fun k hk ↦ ?_⟩; have hle := hK k hk
  let _ : NeZero (m k) := ⟨(Nat.pos_of_mul_pos_right (by omega : 0 < m k * n k)).ne'⟩
  let _ : NeZero (n k) := ⟨(Nat.pos_of_mul_pos_left (by omega : 0 < m k * n k)).ne'⟩
  obtain ⟨hlow, hj, hjp⟩ := hN₀ (m k) (n k) ((le_max_left N₀ _).trans hle)
  exact ⟨prod_div_prod_pos ((le_max_left w 1).trans ((le_max_right N₀ _).trans hle))
    (by omega : lam < w), hlow, hj.trans hjp⟩
end OOSPC

/-! ### 3. Concrete Extremal and Obstruction Witnesses -/
section ConcreteWitnesses

private lemma smul_add_finset_eq {A : Type*} [AddCommGroup A] [DecidableEq A] (a : A)
    (S : Finset A) : (Multiplicative.ofAdd a) • S = S.image (a + ·) := by
  ext p; simp only [mem_smul_finset, mem_image]; rfl

private lemma secondCoordShift_zmod2_7 (a : ZMod 7) (S : Finset (ZMod 2 × ZMod 7)) :
    (secondCoordShiftHom (ZMod 2) 7 (Multiplicative.ofAdd a)) • S =
      S.image (fun p ↦ (p.1, a + p.2)) := by
  ext p; simp only [mem_smul_finset, mem_image]
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  change secondCoordShiftHom (ZMod 2) 7 (Multiplicative.ofAdd a) q = p ↔ _
  rw [secondCoordShiftHom_apply]

private theorem isSecondCoordOOCSupport_md27 :
    let C₀ : Finset (Finset (ZMod 2 × ZMod 7)) :=
      {{(0, 0), (0, 1), (0, 3)}, {(0, 0), (1, 1), (1, 2)},
       {(0, 0), (1, 3), (1, 5)}, {(0, 0), (1, 4), (1, 0)}}
    IsSecondCoordOOCSupport 7 3 1 C₀ ∧ #C₀ = 4 := by
  intro C₀
  have hmem : ∀ c ∈ C₀, c = {(0, 0), (0, 1), (0, 3)} ∨ c = {(0, 0), (1, 1), (1, 2)} ∨
      c = {(0, 0), (1, 3), (1, 5)} ∨ c = {(0, 0), (1, 4), (1, 0)} := fun c hc ↦ by
    simpa [C₀] using hc
  refine ⟨isSecondCoordOOCSupport_iff.mpr ⟨fun c hc ↦ ?_, fun c hc a ha ↦ ?_,
    fun c₁ hc₁ c₂ hc₂ hne a ↦ ?_⟩, by decide⟩
  · rcases hmem c hc with rfl | rfl | rfl | rfl <;> decide
  · rcases hmem c hc with rfl | rfl | rfl | rfl
    all_goals rw [secondCoordShift_zmod2_7]; revert a ha; decide
  · rcases hmem c₁ hc₁ with rfl | rfl | rfl | rfl <;>
      rcases hmem c₂ hc₂ with rfl | rfl | rfl | rfl <;> (try exact absurd rfl hne)
    all_goals rw [secondCoordShift_zmod2_7]; revert a; decide

/-- Optimal `(2 × 7, 3, 1)` multidimensional OOC of size `4`, attaining the nested-floor Johnson
bound `johnsonOOCBound 2 14 3 1 = 4`. -/
theorem multidimOOCMaxCard_two_seven_three_one :
    let Λ : Fin 1 → ℕ := fun _ ↦ 2
    multidimOOCMaxCard (d := 2) Λ 7 3 1 = 4 ∧ johnsonOOCBound 2 14 3 1 = 4 := by
  intro Λ
  let eV : ZMod 2 × ZMod 7 ≃ ((i : Fin 1) → ZMod (Λ i)) × ZMod 7 :=
    Equiv.prodCongr (Equiv.funUnique (Fin 1) (ZMod 2)).symm (Equiv.refl (ZMod 7))
  let eG : secondCoordShiftGroup (ZMod 2) 7 ≃*
      secondCoordShiftGroup ((i : Fin 1) → ZMod (Λ i)) 7 :=
    (secondCoordShiftGroupMulEquiv (ZMod 2) 7).symm.trans
      (secondCoordShiftGroupMulEquiv ((i : Fin 1) → ZMod (Λ i)) 7)
  have he : ∀ (g : secondCoordShiftGroup (ZMod 2) 7) (p : ZMod 2 × ZMod 7),
      eV (g • p) = eG g • eV p := fun g p ↦ by
    obtain ⟨a, rfl⟩ := (secondCoordShiftGroupMulEquiv (ZMod 2) 7).surjective g
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    simp only [eG, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      secondCoordShiftGroupMulEquiv_smul]; rfl
  let C₀ : Finset (Finset (ZMod 2 × ZMod 7)) :=
    {{(0, 0), (0, 1), (0, 3)}, {(0, 0), (1, 1), (1, 2)},
     {(0, 0), (1, 3), (1, 5)}, {(0, 0), (1, 4), (1, 0)}}
  have hC₀ := isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport.mpr
    isSecondCoordOOCSupport_md27.1
  let C₁ := C₀.map (Finset.mapEmbedding eV.toEmbedding).toEmbedding
  have hC₁ : IsSecondCoordOOCSupport 7 3 1 C₁ :=
    isGroupOOC_secondCoordShiftGroup_iff_isSecondCoordOOCSupport.mp
      ((isGroupOOC_map_iff eG eV he).mpr hC₀)
  have hC₁_card : #C₁ = 4 := (card_map _).trans isSecondCoordOOCSupport_md27.2
  have hj : johnsonOOCBound 2 14 3 1 = 4 := by
    rw [johnsonOOCBound_of_one_le (le_refl 1), johnsonPackingBound_one]
  refine ⟨le_antisymm ?_ ?_, hj⟩
  · simpa [Λ, hj] using multidimOOCMaxCard_le_johnsonOOCBound (d := 2) Λ 7 (w := 3) (lam := 1)
      (le_refl 1) (by decide)
  · rw [multidimOOCMaxCard_def, ← hC₁_card]; exact hC₁.card_le_secondCoordOOCMaxCard

/-- Negative multidimensional OOC witness on `ZMod 2 × ZMod 7`: `{(0, 0), (0, 1), (0, 2)}` fails
second-coordinate autocorrelation `≤ 1` at shift `a = 1`. -/
theorem not_isSecondCoordOOC_zmod_two_seven :
    ¬ IsSecondCoordOOC 7 3 1
        ({(binarySupportEquiv (ZMod 2 × ZMod 7)).symm {(0, 0), (0, 1), (0, 2)}} :
          Finset ((ZMod 2 × ZMod 7) → ZMod 2)) := by
  rw [isSecondCoordOOC_iff_isSecondCoordOOCSupport, image_singleton,
    (binarySupportEquiv (ZMod 2 × ZMod 7)).apply_symm_apply, isSecondCoordOOCSupport_iff]
  rintro ⟨-, hauto, -⟩
  have hle := hauto {(0, 0), (0, 1), (0, 2)} (mem_singleton_self _) 1 (by decide)
  rw [secondCoordShift_zmod2_7] at hle; revert hle; decide

/-- Optimal `(3, 3, 3, 1)` OOSPC witness on `ZMod 3 × ZMod 3` attaining
`oospcMaxCard 3 3 3 1 = 1 = johnsonOOCBound 1 9 3 1`. -/
theorem oospcMaxCard_three_three_three_one :
    let C : Finset ((ZMod 3 × ZMod 3) → ZMod 2) :=
      {(binarySupportEquiv (ZMod 3 × ZMod 3)).symm {(0, 0), (1, 0), (0, 1)}}
    IsOOSPC 3 3 3 1 C ∧ #C = 1 ∧
      oospcMaxCard 3 3 3 1 = 1 ∧ johnsonOOCBound 1 9 3 1 = 1 := by
  intro C
  have hc : IsOOSPC 3 3 3 1 C := by
    rw [isOOSPC_iff_isGroupOOC, image_singleton,
      (binarySupportEquiv (ZMod 3 × ZMod 3)).apply_symm_apply, isGroupOOC_iff]
    refine ⟨fun c hc ↦ ?_, fun c hc g hg ↦ ?_, fun c hc c' hc' hne _ ↦ ?_⟩
    · rw [mem_singleton.mp hc]; decide
    · rw [mem_singleton.mp hc]; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
      have ha : a ≠ 0 := fun h0 ↦ hg (by rw [h0, ofAdd_zero])
      rw [smul_add_finset_eq]; revert a ha; decide
    · rw [mem_singleton.mp hc, mem_singleton.mp hc'] at hne; exact absurd rfl hne
  have hj : johnsonOOCBound 1 9 3 1 = 1 := by
    rw [johnsonOOCBound_of_one_le (le_refl 1), johnsonPackingBound_one]
  exact ⟨hc, card_singleton _, le_antisymm
    ((oospcMaxCard_le_johnsonOOCBound (m := 3) (n := 3) (le_refl 1) (by decide)).trans_eq hj)
    ((card_singleton _).symm ▸ hc.card_le_oospcMaxCard), hj⟩

/-- Negative OOSPC witness on `ZMod 3 × ZMod 3`: `{(0, 0), (0, 1), (0, 2)}` fails
autocorrelation `≤ 1` at shift `(0, 1)`. -/
theorem not_isOOSPC_collinear_zmod_three_three :
    ¬ IsOOSPC 3 3 3 1
        ({(binarySupportEquiv (ZMod 3 × ZMod 3)).symm {(0, 0), (0, 1), (0, 2)}} :
          Finset ((ZMod 3 × ZMod 3) → ZMod 2)) := by
  rw [isOOSPC_iff_isGroupOOC, image_singleton,
    (binarySupportEquiv (ZMod 3 × ZMod 3)).apply_symm_apply, isGroupOOC_iff]
  rintro ⟨-, hauto, -⟩
  have hle := hauto {(0, 0), (0, 1), (0, 2)} (mem_singleton_self _)
    (Multiplicative.ofAdd ((0, 1) : ZMod 3 × ZMod 3)) (by decide)
  rw [smul_add_finset_eq] at hle; revert hle; decide

/-- Involution-obstruction witness on `ZMod 2 × ZMod 4`: `oospcMaxCard 2 4 3 1 = 0`, strictly
below `johnsonOOCBound 1 8 3 1 = 1`. -/
theorem oospcMaxCard_two_four_three_one :
    oospcMaxCard 2 4 3 1 = 0 ∧ johnsonOOCBound 1 8 3 1 = 1 := by
  let G := Multiplicative (ZMod 2 × ZMod 4); let V := ZMod 2 × ZMod 4
  have hinv : Group.involutionCount G = 3 := by rw [Group.involutionCount_eq_card_filter]; decide
  have hnu : MulAction.nonFreeSubsetCount G V 2 = 12 := by
    rw [MulAction.nonFreeSubsetCount_two_eq, hinv, Fintype.card_prod, ZMod.card, ZMod.card]
  have hpack := Finset.freeInvariantPackingNum_mul_choose_le_sub_nonFree G V 3 2
  have hchV : (Fintype.card V).choose 2 = 28 := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; decide
  rw [hnu, hchV, show Nat.choose 3 2 = 3 by decide] at hpack
  have hmul : oospcMaxCard 2 4 3 1 * (2 * 4) = Finset.freeInvariantPackingNum G V 3 2 :=
    oospcMaxCard_mul_eq_freeInvariantPackingNum 2 4 3 1 (by decide)
  exact ⟨by nlinarith, by rw [johnsonOOCBound_of_one_le (le_refl 1), johnsonPackingBound_one]⟩
end ConcreteWitnesses
end Papers.arxiv_2610_10973
