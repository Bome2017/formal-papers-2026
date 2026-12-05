module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Prescribed realisation of
   longest runs in continued fractions", arXiv:2606.00505, https://arxiv.org/abs/2606.00505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00505.StageCylinders

import Mathlib.Data.Fintype.BigOperators

/-!
# Local Hölder Estimate for the Projection Map (Proposition 3)

Formalizes the sharp separation bound `deltaB`, Proposition 3,
and the `[1/\tau_B, 1/\varphi]` interval counterexample of Ying Wai Lee,
*Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`, Section 5).

## Main declarations

- `Papers.arxiv_2606_00505.deltaB`, `Papers.arxiv_2606_00505.deltaB_pos`
- `Papers.arxiv_2606_00505.local_holder_final` (Proposition 3)
- `Papers.arxiv_2606_00505.erratum_local_holder_interval_counterexample` (Source Erratum 2)

## Source correspondence

`main.tex` (`arXiv:2606.00505`), Section 5 (lines 600–731):
Proposition 3.

## Formalization Notes

In `main.tex` (lines 633–646, 657), the proof of Proposition 3
claims $\mathcal{F}_B \subset [1 / \tau_B, 1 / \varphi]$ and that $a_1(\xi) = u$ implies
$T(\xi) \in [1 / \tau_B, 1 / \varphi]$ and
$\xi \in [1 / (u + 1 / \varphi), 1 / (u + 1 / \tau_B)]$. For every $B \ge 2$, the alternating
bounded-quotient point $\xi = [B, 1, B, 1, \ldots] \in \mathcal{F}_B$ satisfies
$\xi < 1 / \tau_B$, $\xi < 1 / (B + 1 / \varphi)$, and $T(\xi) > 1 / \varphi$
(`erratum_local_holder_interval_counterexample`). The proof of Proposition 3 repairs the
separation bound directly via `deltaB B = 1 / (B * (B + 1)^2)`.
-/

public section

open Filter GenContFract Topology
open scoped ENNReal

namespace Papers.arxiv_2606_00505

/-! ### Separation Estimate and Local Hölder Estimate (Proposition 3) -/

section LocalHolder

/-- Quantitative separation lower bound between elements of $\mathcal{F}_B$ with distinct
first partial quotients: $\Delta_B = \frac{1}{B(B+1)^2}$. -/
noncomputable def deltaB (B : ℕ) : ℝ :=
  1 / ((B : ℝ) * ((B : ℝ) + 1) ^ 2)

/-- Definitional equation for `deltaB`. -/
theorem deltaB_def (B : ℕ) : deltaB B = 1 / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by rfl

/-- Positivity of `deltaB B` for `1 ≤ B`. -/
theorem deltaB_pos {B : ℕ} (hB : 1 ≤ B) : 0 < deltaB B := by
  rw [deltaB_def]
  have hB0 : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  positivity

private lemma sep_of_mem_boundedSet_ne_first {B : ℕ} (hB : 1 ≤ B) {ξ₁ ξ₂ : ℝ}
    (hξ₁ : ξ₁ ∈ boundedSet B) (hξ₂ : ξ₂ ∈ boundedSet B)
    (hdig : cfDigit ξ₁ 1 ≠ cfDigit ξ₂ 1) :
    deltaB B ≤ |ξ₁ - ξ₂| := by
  have hcore : ∀ {a b : ℝ}, a ∈ boundedSet B → b ∈ boundedSet B →
      cfDigit a 1 < cfDigit b 1 → deltaB B ≤ a - b := by
    intro a b ha hb hlt
    rw [mem_boundedSet_iff] at ha hb
    have ha_pos : 0 < a := (one_le_cfDigit_succ_iff ha.1 0).mp (ha.2.2 1 le_rfl).1
    have ha_ioc := cfDigit_one_mem_Ioc ⟨ha_pos, ha.1.2.le⟩
    have hb_dig : ∀ n, 1 ≤ n → 1 ≤ cfDigit b n := fun n hn ↦ (hb.2.2 n hn).1
    have hb_eval : b = infEvalInt 0 (cfDigit b) := eq_infEvalInt_of_one_le_cfDigit hb.1 hb_dig
    have hgm_mem : gaussMap b ∈ Set.Ico (0 : ℝ) 1 := gaussMap_mem_Ico b
    have hgm_pos : 0 < gaussMap b := by
      have h1 : 1 ≤ cfDigit (gaussMap b) 1 := by
        rw [cfDigit_gaussMap]; exact (hb.2.2 2 (by omega)).1
      exact (one_le_cfDigit_succ_iff hgm_mem 0).mp h1
    have hgm_ioc := cfDigit_one_mem_Ioc ⟨hgm_pos, hgm_mem.2.le⟩
    have hgm_lo : ((B : ℝ) + 1)⁻¹ < gaussMap b := by
      have hle : cfDigit (gaussMap b) 1 ≤ B := by
        rw [cfDigit_gaussMap]; exact (hb.2.2 2 (by omega)).2
      have hle_r : ((cfDigit (gaussMap b) 1 : ℝ) + 1) ≤ (B : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hle 1
      have hpos_r : (0 : ℝ) < (cfDigit (gaussMap b) 1 : ℝ) + 1 := by positivity
      exact lt_of_le_of_lt ((inv_le_inv₀ (by positivity) hpos_r).mpr hle_r) hgm_ioc.2.1
    have hb_eq : b = ((cfDigit b 1 : ℝ) + gaussMap b)⁻¹ := by
      have hgm_inf : gaussMap b = infEvalInt 0 (fun i ↦ cfDigit b (i + 1)) := by
        conv_lhs => rw [hb_eval]
        exact gaussMap_infEvalInt_zero hb_dig
      conv_lhs => rw [hb_eval, infEvalInt_zero_eq_gaussBranch hb_dig, gaussBranch_eq_inv]
      rw [hgm_inf]
    have hb_lt : b < ((cfDigit b 1 : ℝ) + ((B : ℝ) + 1)⁻¹)⁻¹ := by
      conv_lhs => rw [hb_eq]
      have hpos_b : 0 < (cfDigit b 1 : ℝ) + ((B : ℝ) + 1)⁻¹ := by positivity
      have hpos_den : 0 < (cfDigit b 1 : ℝ) + gaussMap b :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hgm_pos
      exact (inv_lt_inv₀ hpos_den hpos_b).mpr (by linarith)
    have hu_pos : (0 : ℝ) < (cfDigit b 1 : ℝ) := by exact_mod_cast (hb.2.2 1 le_rfl).1
    have ha_lo : ((cfDigit b 1 : ℝ))⁻¹ ≤ a := by
      have hle_u : (cfDigit a 1 : ℝ) + 1 ≤ (cfDigit b 1 : ℝ) := by exact_mod_cast hlt
      have hpos_a1 : (0 : ℝ) < (cfDigit a 1 : ℝ) + 1 := by positivity
      exact ((inv_le_inv₀ hu_pos hpos_a1).mpr hle_u).trans ha_ioc.2.1.le
    have hu_le_B : (cfDigit b 1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hb.2.2 1 le_rfl).2
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hgap : deltaB B ≤ ((cfDigit b 1 : ℝ))⁻¹ - ((cfDigit b 1 : ℝ) + ((B : ℝ) + 1)⁻¹)⁻¹ := by
      rw [deltaB_def]
      have hdiff : ((cfDigit b 1 : ℝ))⁻¹ - ((cfDigit b 1 : ℝ) + ((B : ℝ) + 1)⁻¹)⁻¹ =
          1 / ((cfDigit b 1 : ℝ) * ((cfDigit b 1 : ℝ) * ((B : ℝ) + 1) + 1)) := by
        have h1 : (cfDigit b 1 : ℝ) ≠ 0 := hu_pos.ne'
        have h2 : (B : ℝ) + 1 ≠ 0 := by positivity
        have h3 : (cfDigit b 1 : ℝ) + ((B : ℝ) + 1)⁻¹ ≠ 0 := by positivity
        field_simp
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (cfDigit b 1 : ℝ) * ((cfDigit b 1 : ℝ) * ((B : ℝ) + 1) + 1)
          ≤ (B : ℝ) * ((B : ℝ) * ((B : ℝ) + 1) + 1) := by gcongr
        _ ≤ (B : ℝ) * ((B : ℝ) + 1) ^ 2 := by nlinarith
    exact hgap.trans (sub_le_sub ha_lo hb_lt.le)
  rcases lt_or_gt_of_ne hdig with hlt | hgt
  · have h := hcore hξ₁ hξ₂ hlt
    have hdelta : 0 < deltaB B := deltaB_pos hB
    rw [abs_of_pos (by linarith)]
    exact h
  · have h := hcore hξ₂ hξ₁ hgt
    have hdelta : 0 < deltaB B := deltaB_pos hB
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    exact h

private lemma mem_expandBlock_one_le {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} {M k : ℕ}
    {U : List ℕ} (hU : ∀ d ∈ U, 1 ≤ d) :
    ∀ d ∈ expandBlock lam f M k U, 1 ≤ d := by
  intro d hd
  rw [expandBlock_def] at hd
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, List.mem_replicate, ne_eq, or_false] at hd
  rcases hd with (((⟨_, _, hi⟩ | hrem) | rfl) | ⟨_, rfl⟩) | rfl
  · rcases hi with hdrop | rfl | rfl
    · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take hdrop))
    · omega
    · omega
  · exact hU d (List.mem_of_mem_drop (List.mem_of_mem_take hrem))
  · omega
  · exact hlam
  · omega

private lemma mem_stagePrefix_one_le {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} {M : ℕ}
    {U : ℕ → List ℕ} (hU : ∀ i, 1 ≤ i → ∀ d ∈ U i, 1 ≤ d) (k : ℕ) :
    ∀ d ∈ stagePrefix lam f M U k, 1 ≤ d := by
  induction k with
  | zero => simp
  | succ j ih =>
    intro d hd
    rw [stagePrefix_succ, List.mem_append] at hd
    exact hd.elim (ih d) (mem_expandBlock_one_le hlam (hU (j + 1) (by omega)) d)

private lemma mem_freePrefix_one_le {lam : ℕ} {f : ℕ → ℕ} {M : ℕ} {U : ℕ → List ℕ}
    (hU : ∀ i, 1 ≤ i → ∀ d ∈ U i, 1 ≤ d) (k : ℕ) :
    ∀ d ∈ freePrefix lam f M U k, 1 ≤ d := by
  induction k with
  | zero => simp
  | succ j ih =>
    intro d hd
    rw [freePrefix_succ, List.mem_append] at hd
    exact hd.elim (ih d) (hU (j + 1) (by omega) d)

private lemma continuant_stagePrefix_mid_upper (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ)
    (k₀ r : ℕ) (hlam : 1 ≤ lam) (hU : ∀ i, 1 ≤ i → ∀ d ∈ U i, 1 ≤ d) :
    continuant (stagePrefix lam f M U (k₀ + r)) ≤
      2 ^ r * continuant (stagePrefix lam f M U k₀) *
        ∏ i ∈ Finset.range r, continuant (expandBlock lam f M (k₀ + i + 1) (U (k₀ + i + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ∀ d ∈ stagePrefix lam f M U (k₀ + r), 1 ≤ d :=
      mem_stagePrefix_one_le hlam hU (k₀ + r)
    have h2 : ∀ d ∈ expandBlock lam f M (k₀ + r + 1) (U (k₀ + r + 1)), 1 ≤ d :=
      mem_expandBlock_one_le hlam (hU (k₀ + r + 1) (by omega))
    rw [show k₀ + (r + 1) = (k₀ + r) + 1 by omega, stagePrefix_succ]
    have hstep := (continuant_append_bounds h1 h2).2
    calc continuant (stagePrefix lam f M U (k₀ + r) ++
          expandBlock lam f M (k₀ + r + 1) (U (k₀ + r + 1)))
        ≤ 2 * (continuant (stagePrefix lam f M U (k₀ + r)) *
            continuant (expandBlock lam f M (k₀ + r + 1) (U (k₀ + r + 1)))) := hstep
      _ ≤ 2 * ((2 ^ r * continuant (stagePrefix lam f M U k₀) *
            ∏ i ∈ Finset.range r,
              continuant (expandBlock lam f M (k₀ + i + 1) (U (k₀ + i + 1)))) *
            continuant (expandBlock lam f M (k₀ + r + 1) (U (k₀ + r + 1)))) := by
          gcongr
      _ = 2 ^ (r + 1) * continuant (stagePrefix lam f M U k₀) *
            ∏ i ∈ Finset.range (r + 1),
              continuant (expandBlock lam f M (k₀ + i + 1) (U (k₀ + i + 1))) := by
          rw [Finset.prod_range_succ, pow_succ']
          ring

private lemma continuant_stagePrefix_mid_append_upper (lam : ℕ) (f : ℕ → ℕ) (M : ℕ)
    (U : ℕ → List ℕ) (k₀ r : ℕ) (W : List ℕ) (hlam : 1 ≤ lam)
    (hU : ∀ i, 1 ≤ i → ∀ d ∈ U i, 1 ≤ d) (hW : ∀ d ∈ W, 1 ≤ d) :
    continuant (stagePrefix lam f M U (k₀ + r) ++ W) ≤
      2 ^ (r + 1) * continuant (stagePrefix lam f M U k₀) *
        (∏ i ∈ Finset.range r, continuant (expandBlock lam f M (k₀ + i + 1) (U (k₀ + i + 1)))) *
        continuant W := by
  have h1 : ∀ d ∈ stagePrefix lam f M U (k₀ + r), 1 ≤ d :=
    mem_stagePrefix_one_le hlam hU (k₀ + r)
  have hstep := (continuant_append_bounds h1 hW).2
  have hmid := continuant_stagePrefix_mid_upper lam f M U k₀ r hlam hU
  calc continuant (stagePrefix lam f M U (k₀ + r) ++ W)
      ≤ 2 * (continuant (stagePrefix lam f M U (k₀ + r)) * continuant W) := hstep
    _ ≤ 2 * ((2 ^ r * continuant (stagePrefix lam f M U k₀) *
          ∏ i ∈ Finset.range r,
            continuant (expandBlock lam f M (k₀ + i + 1) (U (k₀ + i + 1)))) *
          continuant W) := by gcongr
    _ = 2 ^ (r + 1) * continuant (stagePrefix lam f M U k₀) *
          (∏ i ∈ Finset.range r,
            continuant (expandBlock lam f M (k₀ + i + 1) (U (k₀ + i + 1)))) *
          continuant W := by
        rw [pow_succ']
        ring

private lemma continuant_freePrefix_mid_lower (lam : ℕ) (f : ℕ → ℕ) (M : ℕ) (U : ℕ → List ℕ)
    (k₀ r : ℕ) (hU : ∀ i, 1 ≤ i → ∀ d ∈ U i, 1 ≤ d) :
    continuant (freePrefix lam f M U k₀) *
        (∏ i ∈ Finset.range r, continuant (U (k₀ + i + 1))) ≤
      continuant (freePrefix lam f M U (k₀ + r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ∀ d ∈ freePrefix lam f M U (k₀ + r), 1 ≤ d :=
      mem_freePrefix_one_le hU (k₀ + r)
    have h2 : ∀ d ∈ U (k₀ + r + 1), 1 ≤ d := hU (k₀ + r + 1) (by omega)
    rw [show k₀ + (r + 1) = (k₀ + r) + 1 by omega, freePrefix_succ]
    have hstep := (continuant_append_bounds h1 h2).1
    calc continuant (freePrefix lam f M U k₀) *
          ∏ i ∈ Finset.range (r + 1), continuant (U (k₀ + i + 1))
        = (continuant (freePrefix lam f M U k₀) *
            ∏ i ∈ Finset.range r, continuant (U (k₀ + i + 1))) *
            continuant (U (k₀ + r + 1)) := by
          rw [Finset.prod_range_succ, mul_assoc]
      _ ≤ continuant (freePrefix lam f M U (k₀ + r)) * continuant (U (k₀ + r + 1)) := by
          gcongr
      _ ≤ continuant (freePrefix lam f M U (k₀ + r) ++ U (k₀ + r + 1)) := hstep

private lemma dist_le_one_div_continuant_sq_of_mem_wordCyl {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {x y : ℝ} (hx : x ∈ wordCyl w) (hy : y ∈ wordCyl w) :
    |x - y| ≤ 1 / ((continuant w : ℕ) : ℝ) ^ 2 := by
  rw [wordCyl_def, closedCylinder_def] at hx hy
  have hsub : |x - y| ≤ cylinderRight (wordToSeq w) w.length -
      cylinderLeft (wordToSeq w) w.length := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have ha : ∀ j, 1 ≤ j → j ≤ w.length → 1 ≤ wordToSeq w j :=
    fun _ hj _ ↦ wordToSeq_one_le hw hj
  have hdiff := cylinderRight_sub_cylinderLeft (a := wordToSeq w) (n := w.length) ha
  have hq_eq : (cfDenSeq (wordToSeq w) w.length : ℝ) = ((continuant w : ℕ) : ℝ) := by
    rw [continuant_eq_cfDenSeq_wordToSeq]
  have hq_pos : (0 : ℝ) < ((continuant w : ℕ) : ℝ) := Nat.cast_pos.mpr (continuant_word_pos hw)
  have hqp_nonneg : (0 : ℝ) ≤ (cfDenPrev (wordToSeq w) w.length : ℝ) := Nat.cast_nonneg _
  rw [hdiff, hq_eq] at hsub
  refine hsub.trans ?_
  exact one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) (by nlinarith)

private lemma list_getElem_of_eq_local {l₁ l₂ : List ℕ} (heq : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) :
    l₁[i]'h1 = l₂[i]'h2 := by
  subst heq; rfl

/-- **Proposition 3**: for `1 ≤ lam`, admissible `f`,
`1 ≤ M`, `lam + 2 ≤ B`, and `0 < α < M / (M + 1)`, there exist `k₀ ≥ 1` and `C > 0` such that
every stage-`k₀` cylinder `J ∈ stageCylinders lam f M B k₀` is uniquely determined by
`U 1, …, U k₀`, maps surjectively onto `wordCyl (freePrefix lam f M U k₀) ∩ boundedSet B` via
`piMap`, and satisfies `|piMap x - piMap y| ≤ C * |x - y| ^ α` for all `x, y ∈ J`. -/
theorem local_holder_final {lam : ℕ} (hlam : 1 ≤ lam) {f : ℕ → ℕ} (hf : IsAdmissible f)
    {M B : ℕ} (hM : 1 ≤ M) (hB : lam + 2 ≤ B) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < (M : ℝ) / ((M : ℝ) + 1)) :
    ∃ k₀ ≥ 1, ∃ C > 0, ∀ J ∈ stageCylinders lam f M B k₀,
      (∀ U₁ U₂ : ℕ → List ℕ,
        (∀ i, 1 ≤ i → i ≤ k₀ → (U₁ i).length = stageG lam f M i ∧ ∀ d ∈ U₁ i, 1 ≤ d ∧ d ≤ B) →
        (∀ i, 1 ≤ i → i ≤ k₀ → (U₂ i).length = stageG lam f M i ∧ ∀ d ∈ U₂ i, 1 ≤ d ∧ d ≤ B) →
        J = wordCyl (stagePrefix lam f M U₁ k₀) ∩ cantorSet lam f M B →
        J = wordCyl (stagePrefix lam f M U₂ k₀) ∩ cantorSet lam f M B →
        ∀ i, 1 ≤ i → i ≤ k₀ → U₁ i = U₂ i) ∧
      ∀ U : ℕ → List ℕ,
        (∀ i, 1 ≤ i → i ≤ k₀ → (U i).length = stageG lam f M i ∧ ∀ d ∈ U i, 1 ≤ d ∧ d ≤ B) →
        J = wordCyl (stagePrefix lam f M U k₀) ∩ cantorSet lam f M B →
        piMap lam f M '' J = wordCyl (freePrefix lam f M U k₀) ∩ boundedSet B ∧
          ∀ x ∈ J, ∀ y ∈ J, |piMap lam f M x - piMap lam f M y| ≤ C * |x - y| ^ α := by
  classical
  obtain ⟨k₁, hk₁, hfull⟩ := full_stage_comparison (lam := lam) hlam hf hM B hα0 hα1
  obtain ⟨C₂, hC₂_pos, k₂, hk₂, hpref⟩ := stage_prefix_comparison hlam hf hM B hα0 hα1
  let k₀ : ℕ := max k₁ k₂
  have hk₀1 : 1 ≤ k₀ := le_max_of_le_left hk₁
  have hB1 : 1 ≤ B := by omega
  have hfin : (stageCylinders lam f M B k₀).Finite := stageCylinders_finite lam f M B k₀
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨J, hJ⟩ := stageCylinders_nonempty lam f M hB1 k₀
    exact ⟨J, hfin.mem_toFinset.mpr hJ⟩
  let ratio : Set ℝ → ℝ := fun J ↦
    if hJ : J ∈ stageCylinders lam f M B k₀ then
      let U := Classical.choose (mem_stageCylinders_iff.mp hJ)
      (2 : ℝ) ^ (2 * α) * C₂ *
        ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α /
        ((continuant (freePrefix lam f M U k₀) : ℕ) : ℝ)
    else 1
  let C₀ : ℝ := max 1 (hfin.toFinset.sup' hne ratio)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Δ : ℝ := deltaB B
  have hΔ_pos : 0 < Δ := deltaB_pos hB1
  let C : ℝ := C₀ ^ 2 * (4 / Δ) ^ α
  have hC_pos : 0 < C := mul_pos (sq_pos_of_pos hC₀_pos) (Real.rpow_pos_of_pos (by positivity) α)
  refine ⟨k₀, hk₀1, C, hC_pos, fun J hJ ↦ ⟨fun U₁ U₂ hU₁ hU₂ hJ1 hJ2 ↦
    stageCylinders_unique hlam f M hB hU₁ hU₂ (hJ1.symm.trans hJ2),
    fun U hU hJ_eq ↦ ⟨by rw [hJ_eq]; exact piMap_image_stageCylinder hlam hf hM hB hU, ?_⟩⟩⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero, Real.zero_rpow hα0.ne', mul_zero, le_refl]
  · have hratio_J :
        (2 : ℝ) ^ (2 * α) * C₂ * ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α /
          ((continuant (freePrefix lam f M U k₀) : ℕ) : ℝ) ≤ C₀ := by
      have hsup : ratio J ≤ C₀ := (Finset.le_sup' ratio (hfin.mem_toFinset.mpr hJ)).trans
        (le_max_right _ _)
      dsimp only [ratio] at hsup
      rw [dite_eq_left hJ] at hsup
      have hU_c := Classical.choose_spec (mem_stageCylinders_iff.mp hJ)
      let Uc := Classical.choose (mem_stageCylinders_iff.mp hJ)
      have huniq := stageCylinders_unique hlam f M hB hU hU_c.1
        (hJ_eq.symm.trans hU_c.2)
      have hsp_eq : stagePrefix lam f M Uc k₀ = stagePrefix lam f M U k₀ :=
        stagePrefix_congr fun i hi1 hik ↦ (huniq i hi1 hik).symm
      have hfp_eq : freePrefix lam f M Uc k₀ = freePrefix lam f M U k₀ :=
        freePrefix_congr fun i hi1 hik ↦ (huniq i hi1 hik).symm
      rw [hsp_eq, hfp_eq] at hsup
      exact hsup
    rw [hJ_eq] at hx hy
    rcases hx with ⟨hx_cyl, hxK⟩
    rcases hy with ⟨hy_cyl, hyK⟩
    rw [mem_cantorSet_iff] at hxK hyK
    rcases hxK with ⟨Ux, hUx, rfl⟩
    rcases hyK with ⟨Uy, hUy, rfl⟩
    have hx_match : ∀ i, 1 ≤ i → i ≤ k₀ → Ux i = U i :=
      (mem_wordCyl_stagePrefix_iff hlam hB hUx hU).mp hx_cyl
    have hy_match : ∀ i, 1 ≤ i → i ≤ k₀ → Uy i = U i :=
      (mem_wordCyl_stagePrefix_iff hlam hB hUy hU).mp hy_cyl
    have hx_pos : ∀ n, 1 ≤ n → 1 ≤ expandSeq lam f M Ux n :=
      fun n hn ↦ (expandSeq_bounds hlam hB hUx hn).1
    have hy_pos : ∀ n, 1 ≤ n → 1 ≤ expandSeq lam f M Uy n :=
      fun n hn ↦ (expandSeq_bounds hlam hB hUy hn).1
    have hex_diff : ∃ n, expandSeq lam f M Ux n ≠ expandSeq lam f M Uy n := by
      by_contra hsame
      push Not at hsame
      have hfun : expandSeq lam f M Ux = expandSeq lam f M Uy := funext hsame
      exact hxy (by rw [hfun])
    let n_min := Nat.find hex_diff
    have hn_ne : expandSeq lam f M Ux n_min ≠ expandSeq lam f M Uy n_min :=
      Nat.find_spec hex_diff
    have hn_min : ∀ i < n_min, expandSeq lam f M Ux i = expandSeq lam f M Uy i :=
      fun i hi ↦ by_contra fun hne ↦ Nat.find_min hex_diff hi hne
    have hn_ge1 : 1 ≤ n_min := by
      by_contra h0
      have hz : n_min = 0 := by omega
      rw [hz, expandSeq_zero, expandSeq_zero] at hn_ne
      exact hn_ne rfl
    have hn_ge_T : stageT lam f M k₀ ≤ n_min := by
      by_contra hlt
      have hi_T : n_min - 1 < stageT lam f M k₀ - 1 := by
        have := one_le_stageT lam f M k₀
        omega
      have heq_sp : stagePrefix lam f M Ux k₀ = stagePrefix lam f M Uy k₀ :=
        stagePrefix_congr fun i hi1 hik ↦ (hx_match i hi1 hik).trans (hy_match i hi1 hik).symm
      have hx_get := stagePrefix_getElem (fun j hj ↦ (hUx j hj).1) k₀ hi_T
      have hy_get := stagePrefix_getElem (fun j hj ↦ (hUy j hj).1) k₀ hi_T
      have hn_eq : (n_min - 1) + 1 = n_min := by omega
      rw [hn_eq] at hx_get hy_get
      have hget := list_getElem_of_eq_local heq_sp
        (by rw [stagePrefix_length (fun j hj ↦ (hUx j hj).1) k₀]; exact hi_T)
        (by rw [stagePrefix_length (fun j hj ↦ (hUy j hj).1) k₀]; exact hi_T)
      exact hn_ne (hx_get.symm.trans (hget.trans hy_get))
    let m : ℕ := stageIndex lam f M n_min
    have hm_lo : stageT lam f M (m - 1) ≤ n_min := stageT_pred_stageIndex_le lam f M hn_ge1
    have hm_hi : n_min < stageT lam f M m := lt_stageT_stageIndex lam f M n_min
    have hm_gt_k₀ : k₀ < m := by
      have hlt_T : stageT lam f M k₀ < stageT lam f M m := lt_of_le_of_lt hn_ge_T hm_hi
      exact (stageT_strictMono lam f M).lt_iff_lt.mp hlt_T
    let r : ℕ := m - 1 - k₀
    have hm1_eq : m - 1 = k₀ + r := by omega
    let t : ℕ := n_min - stageT lam f M (m - 1)
    have ht_lt : t < stageL lam f M m := by
      have hT := stageT_eq_prev_add_stageL lam f M (by omega : 1 ≤ m)
      omega
    let W : List ℕ := (expandBlock lam f M m (Ux m)).take t
    let W_ret : List ℕ := retainedWord lam f M m (Ux m) t
    let fullPref : List ℕ := stagePrefix lam f M Ux (m - 1) ++ W
    let fullRet : List ℕ := freePrefix lam f M Ux (m - 1) ++ W_ret
    have hfullPref_pos : ∀ d ∈ fullPref, 1 ≤ d := fun d hd ↦ by
      rcases List.mem_append.mp hd with h1 | h2
      · exact mem_stagePrefix_one_le hlam (fun i hi d' hd' ↦ (hUx i hi).2 d' hd' |>.1) (m - 1) d h1
      · exact mem_expandBlock_one_le hlam (fun d' hd' ↦ (hUx m (by omega)).2 d' hd' |>.1) d
          (List.mem_of_mem_take h2)
    have hfullRet_pos : ∀ d ∈ fullRet, 1 ≤ d := fun d hd ↦ by
      rcases List.mem_append.mp hd with h1 | h2
      · exact mem_freePrefix_one_le (fun i hi d' hd' ↦ (hUx i hi).2 d' hd' |>.1) (m - 1) d h1
      · dsimp only [W_ret] at h2
        rw [retainedWord_def] at h2
        exact ((hUx m (by omega)).2 d (List.mem_of_mem_take h2)).1
    have hfullPref_len : fullPref.length = n_min - 1 := by
      have hW_len : W.length = t := by
        rw [List.length_take, expandBlock_length (hUx m (by omega)).1]
        exact Nat.min_eq_left ht_lt.le
      rw [List.length_append, stagePrefix_length (fun j hj ↦ (hUx j hj).1) (m - 1), hW_len]
      have := one_le_stageT lam f M (m - 1)
      omega
    have hfullPref_digits : ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ n → 1 ≤ a n) →
        (∀ i < n_min, a i = expandSeq lam f M Ux i) →
        infEvalInt 0 a = prefixMap fullPref (gaussMap^[fullPref.length] (infEvalInt 0 a)) := by
      intro a ha_pos ha_agree
      have hx01 : infEvalInt 0 a ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(infEvalInt_zero_pos ha_pos).le, infEvalInt_zero_lt_one ha_pos⟩
      have hgm : 0 ≤ gaussMap^[fullPref.length] (infEvalInt 0 a) :=
        (iterate_gaussMap_mem_Ico hx01 _).1
      have hpre_ha : ∀ j, 1 ≤ j → j ≤ fullPref.length → 1 ≤ wordToSeq fullPref j :=
        fun _ hj _ ↦ wordToSeq_one_le hfullPref_pos hj
      have hmap :
          ((List.range fullPref.length).map fun i ↦ (wordToSeq fullPref (i + 1) : ℝ)) =
            ((List.range fullPref.length).map fun i ↦ (cfDigit (infEvalInt 0 a) (i + 1) : ℝ)) := by
        refine List.map_congr_left fun i hi ↦ ?_
        have hil : i < fullPref.length := List.mem_range.mp hi
        rw [wordToSeq_getElem fullPref hil, cfDigit_infEvalInt_zero ha_pos (by omega),
          ha_agree (i + 1) (by omega)]
        have hsp_len : (stagePrefix lam f M Ux (m - 1)).length = stageT lam f M (m - 1) - 1 :=
          stagePrefix_length (fun j hj ↦ (hUx j hj).1) (m - 1)
        by_cases his : i < stageT lam f M (m - 1) - 1
        · rw [List.getElem_append_left (by rw [hsp_len]; exact his),
            stagePrefix_getElem (fun j hj ↦ (hUx j hj).1) (m - 1) his]
        · rw [List.getElem_append_right (by rw [hsp_len]; omega), List.getElem_take]
          have hti : 1 ≤ stageT lam f M (m - 1) := one_le_stageT lam f M (m - 1)
          have hr_lt : i - (stageT lam f M (m - 1) - 1) < stageL lam f M m := by omega
          have heq := expandSeq_stage_apply (U := Ux) (k := m)
            (r := i - (stageT lam f M (m - 1) - 1)) (by omega)
            (hUx m (by omega)).1 hr_lt
          rw [show stageT lam f M (m - 1) + (i - (stageT lam f M (m - 1) - 1)) =
              i + 1 by omega] at heq
          have hidx_eq : i - (stagePrefix lam f M Ux (m - 1)).length =
              i - (stageT lam f M (m - 1) - 1) := by rw [hsp_len]
          rw [heq]
          exact congrArg Nat.cast (by congr 1)
      rw [prefixMap_def, cylinderParamEval_eq_foldr hpre_ha hgm, hmap]
      exact eq_foldr_gaussBranch_cfDigit hx01 fullPref.length
    have hx_pref := hfullPref_digits (expandSeq lam f M Ux) hx_pos fun _ _ ↦ rfl
    have hy_pref := hfullPref_digits (expandSeq lam f M Uy) hy_pos fun i hi ↦ (hn_min i hi).symm
    let ξx := gaussMap^[fullPref.length] (infEvalInt 0 (expandSeq lam f M Ux))
    let ξy := gaussMap^[fullPref.length] (infEvalInt 0 (expandSeq lam f M Uy))
    have hξx_eq : ξx = infEvalInt 0 (fun i ↦ expandSeq lam f M Ux (fullPref.length + i)) :=
      iterate_gaussMap_infEvalInt_zero hx_pos fullPref.length
    have hξy_eq : ξy = infEvalInt 0 (fun i ↦ expandSeq lam f M Uy (fullPref.length + i)) :=
      iterate_gaussMap_infEvalInt_zero hy_pos fullPref.length
    have hξx_mem : ξx ∈ boundedSet B := by
      have ha_pos : ∀ i, 1 ≤ i → 1 ≤ expandSeq lam f M Ux (fullPref.length + i) :=
        fun i hi ↦ hx_pos _ (by omega)
      rw [hξx_eq, mem_boundedSet_iff]
      refine ⟨⟨(infEvalInt_zero_pos ha_pos).le, infEvalInt_zero_lt_one ha_pos⟩,
        irrational_infEvalInt 0 ha_pos, fun n hn ↦ ?_⟩
      rw [cfDigit_infEvalInt_zero ha_pos hn]
      exact expandSeq_bounds hlam hB hUx (by omega)
    have hξy_mem : ξy ∈ boundedSet B := by
      have ha_pos : ∀ i, 1 ≤ i → 1 ≤ expandSeq lam f M Uy (fullPref.length + i) :=
        fun i hi ↦ hy_pos _ (by omega)
      rw [hξy_eq, mem_boundedSet_iff]
      refine ⟨⟨(infEvalInt_zero_pos ha_pos).le, infEvalInt_zero_lt_one ha_pos⟩,
        irrational_infEvalInt 0 ha_pos, fun n hn ↦ ?_⟩
      rw [cfDigit_infEvalInt_zero ha_pos hn]
      exact expandSeq_bounds hlam hB hUy (by omega)
    have hξ_dig_ne : cfDigit ξx 1 ≠ cfDigit ξy 1 := by
      rw [hξx_eq, hξy_eq,
        cfDigit_infEvalInt_zero (fun i hi ↦ hx_pos _ (by omega)) le_rfl,
        cfDigit_infEvalInt_zero (fun i hi ↦ hy_pos _ (by omega)) le_rfl,
        show fullPref.length + 1 = n_min by omega]
      exact hn_ne
    have hsep_ξ : Δ ≤ |ξx - ξy| := sep_of_mem_boundedSet_ne_first hB1 hξx_mem hξy_mem hξ_dig_ne
    have hx_low : Δ / (4 * ((continuant fullPref : ℕ) : ℝ) ^ 2) ≤
        |infEvalInt 0 (expandSeq lam f M Ux) - infEvalInt 0 (expandSeq lam f M Uy)| := by
      have hbi := (bilipschitz_prefixMap hfullPref_pos
        (Set.Ico_subset_Icc_self (mem_boundedSet_iff.mp hξx_mem).1)
        (Set.Ico_subset_Icc_self (mem_boundedSet_iff.mp hξy_mem).1)).1
      rw [← hx_pref, ← hy_pref] at hbi
      refine le_trans ?_ hbi
      exact div_le_div_of_nonneg_right hsep_ξ (by positivity)
    have hU_agree_prev : ∀ i, 1 ≤ i → i ≤ m - 1 → Ux i = Uy i := by
      intro i hi1 him
      apply List.ext_getElem
      · rw [(hUx i hi1).1, (hUy i hi1).1]
      · intro idx h1 h2
        have hidx : idx < stageG lam f M i := by rw [(hUx i hi1).1] at h1; exact h1
        let r' := extractOffset lam f M i idx
        have hr' : r' < stageL lam f M i := extractOffset_lt_stageL hidx
        have hT_i : stageT lam f M i ≤ stageT lam f M (m - 1) :=
          (stageT_strictMono lam f M).monotone him
        have hT_eq : stageT lam f M i = stageT lam f M (i - 1) + stageL lam f M i :=
          stageT_eq_prev_add_stageL lam f M hi1
        have hpos_lt : stageT lam f M (i - 1) + r' < n_min := by omega
        calc (Ux i)[idx]'h1
            = (expandBlock lam f M i (Ux i))[r']'(by
                rw [expandBlock_length (hUx i hi1).1]; exact hr') :=
              (expandBlock_getElem_extractOffset (hUx i hi1).1 hidx).symm
          _ = expandSeq lam f M Ux (stageT lam f M (i - 1) + r') :=
              (expandSeq_stage_apply hi1 (hUx i hi1).1 hr').symm
          _ = expandSeq lam f M Uy (stageT lam f M (i - 1) + r') := hn_min _ hpos_lt
          _ = (expandBlock lam f M i (Uy i))[r']'(by
                rw [expandBlock_length (hUy i hi1).1]; exact hr') :=
              expandSeq_stage_apply hi1 (hUy i hi1).1 hr'
          _ = (Uy i)[idx]'h2 :=
              expandBlock_getElem_extractOffset (hUy i hi1).1 hidx
    have hret_agree : retainedWord lam f M m (Ux m) t = retainedWord lam f M m (Uy m) t := by
      apply List.ext_getElem
      · rw [retainedWord_length (hUx m (by omega)).1, retainedWord_length (hUy m (by omega)).1]
      · intro idx h1 h2
        have hidx_ret : idx < retainedLen lam f M m t := by
          rwa [retainedWord_length (hUx m (by omega)).1] at h1
        have hidx_g : idx < stageG lam f M m :=
          lt_of_lt_of_le hidx_ret (retainedLen_le_stageG lam f M m t)
        let r' := extractOffset lam f M m idx
        have hr'_t : r' < t := extractOffset_lt_of_lt_retainedLen hidx_ret
        have hr'_L : r' < stageL lam f M m := extractOffset_lt_stageL hidx_g
        have hpos_lt : stageT lam f M (m - 1) + r' < n_min := by omega
        have h1' : idx < (Ux m).length := by rw [(hUx m (by omega)).1]; exact hidx_g
        have h2' : idx < (Uy m).length := by rw [(hUy m (by omega)).1]; exact hidx_g
        calc (retainedWord lam f M m (Ux m) t)[idx]'h1
            = (Ux m)[idx]'h1' := by simp only [retainedWord_def, List.getElem_take]
          _ = (expandBlock lam f M m (Ux m))[r']'(by
                rw [expandBlock_length (hUx m (by omega)).1]; exact hr'_L) :=
              (expandBlock_getElem_extractOffset (hUx m (by omega)).1 hidx_g).symm
          _ = expandSeq lam f M Ux (stageT lam f M (m - 1) + r') :=
              (expandSeq_stage_apply (by omega) (hUx m (by omega)).1 hr'_L).symm
          _ = expandSeq lam f M Uy (stageT lam f M (m - 1) + r') := hn_min _ hpos_lt
          _ = (expandBlock lam f M m (Uy m))[r']'(by
                rw [expandBlock_length (hUy m (by omega)).1]; exact hr'_L) :=
              expandSeq_stage_apply (by omega) (hUy m (by omega)).1 hr'_L
          _ = (Uy m)[idx]'h2' :=
              expandBlock_getElem_extractOffset (hUy m (by omega)).1 hidx_g
          _ = (retainedWord lam f M m (Uy m) t)[idx]'h2 := by
              have hret_uy :
                  (retainedWord lam f M m (Uy m) t)[idx]'h2 = (Uy m)[idx]'h2' := by
                simp only [retainedWord_def, List.getElem_take]
              exact hret_uy.symm
    have hmem_pi : ∀ (Uz : ℕ → List ℕ),
        (∀ k, 1 ≤ k → (Uz k).length = stageG lam f M k ∧ ∀ d ∈ Uz k, 1 ≤ d ∧ d ≤ B) →
        (∀ i, 1 ≤ i → i ≤ m - 1 → Uz i = Ux i) →
        retainedWord lam f M m (Uz m) t = W_ret →
        piMap lam f M (infEvalInt 0 (expandSeq lam f M Uz)) ∈ wordCyl fullRet := by
      intro Uz hUz hUz_prev hUz_ret
      have hdig_pos : ∀ n, 1 ≤ n →
          1 ≤ extractDigit lam f M (infEvalInt 0 (expandSeq lam f M Uz)) n :=
        fun n hn ↦ one_le_extractDigit lam f M _ hn
      have h01 : piMap lam f M (infEvalInt 0 (expandSeq lam f M Uz)) ∈ Set.Ico (0 : ℝ) 1 := by
        rw [piMap_def]
        exact ⟨(infEvalInt_zero_pos hdig_pos).le, infEvalInt_zero_lt_one hdig_pos⟩
      have hirr : Irrational (piMap lam f M (infEvalInt 0 (expandSeq lam f M Uz))) := by
        rw [piMap_def]
        exact irrational_infEvalInt 0 hdig_pos
      rw [mem_wordCyl_iff_of_irrational hfullRet_pos h01 hirr]
      intro i hi
      have hfp_Uz : freePrefix lam f M Uz (m - 1) = freePrefix lam f M Ux (m - 1) :=
        freePrefix_congr hUz_prev
      have hret_len : fullRet.length = freeStart lam f M m + retainedLen lam f M m t := by
        rw [List.length_append,
          freePrefix_length (fun j hj1 _ ↦ (hUx j hj1).1),
          show m - 1 + 1 = m by omega,
          retainedWord_length (hUx m (by omega)).1]
      have hfp_len : (freePrefix lam f M Ux (m - 1)).length = freeStart lam f M m := by
        rw [freePrefix_length (fun j hj1 _ ↦ (hUx j hj1).1), show m - 1 + 1 = m by omega]
      rw [piMap_def, cfDigit_infEvalInt_zero hdig_pos (by omega)]
      obtain ⟨hidx, heq⟩ := extractDigit_infEvalInt_expandSeq hlam hf hM hB hUz (m := i)
      rw [heq]
      set k := freeStageIndex lam f M (i + 1)
      set idx := i - freeStart lam f M k
      obtain ⟨hk1, hlo, hhi⟩ := freeStageIndex_spec (lam := lam) hf hM (n := i + 1) (by omega)
      by_cases hi_m : i < freeStart lam f M m
      · rw [List.getElem_append_left (by rw [hfp_len]; exact hi_m)]
        have hk_le : k ≤ m - 1 := by
          by_contra hgt
          have hm_le : m ≤ k := by omega
          have hle : freeStart lam f M m ≤ freeStart lam f M k := by
            rcases eq_or_lt_of_le hm_le with heq_k | hlt_k
            · rw [heq_k]
            · exact (freeStart_strictMonoOn hf hM (by omega) hlt_k).le
          have hlo' : freeStart lam f M k < i + 1 := hlo
          omega
        have hget : ∀ (s : ℕ) (hs : s ≤ m - 1) (hi_s : i < freeStart lam f M (s + 1)),
            (freePrefix lam f M Uz s)[i]'(by
              rw [freePrefix_length (fun j hj1 _ ↦ (hUz j hj1).1)]; exact hi_s) =
              (Uz k)[idx]'hidx := by
          intro s hs hi_s
          induction s with
          | zero => simp at hi_s
          | succ q ihq =>
            have hlen_q : (freePrefix lam f M Uz q).length = freeStart lam f M (q + 1) :=
              freePrefix_length (fun j hj1 _ ↦ (hUz j hj1).1)
            simp only [freePrefix_succ]
            by_cases hi_q : i < freeStart lam f M (q + 1)
            · rw [List.getElem_append_left (by rw [hlen_q]; exact hi_q)]
              exact ihq (by omega) hi_q
            · rw [List.getElem_append_right (by rw [hlen_q]; omega)]
              have hk_eq : k = q + 1 :=
                freeStageIndex_eq_of_mem hf hM (by omega) (by omega) (by omega)
              have hsub_eq : i - (freePrefix lam f M Uz q).length = idx := by
                rw [hlen_q]; simp only [idx, hk_eq]
              have h1 : idx < (Uz (q + 1)).length := by
                rw [(hUz (q + 1) (by omega)).1, ← hk_eq, ← (hUz k hk1).1]; exact hidx
              have h_step := list_getElem_of_eq_local (congrArg Uz hk_eq.symm) h1 hidx
              rw [← h_step]
              congr 1
        have h_eq := list_getElem_of_eq_local hfp_Uz (by rw [hfp_Uz, hfp_len]; exact hi_m)
          (by rw [hfp_len]; exact hi_m)
        rw [← h_eq, hget (m - 1) le_rfl (by rwa [show m - 1 + 1 = m by omega])]
      · have hi_lt : i < freeStart lam f M m + stageG lam f M m := by
          have := retainedLen_le_stageG lam f M m t
          omega
        have hk_eq : k = m := by
          refine freeStageIndex_eq_of_mem hf hM (by omega) (by omega) ?_
          rw [freeStart_succ lam f M (by omega)]
          exact hi_lt
        rw [List.getElem_append_right (by rw [hfp_len]; omega)]
        have hsub_idx : i - (freePrefix lam f M Ux (m - 1)).length = idx := by
          rw [hfp_len]; simp only [idx, hk_eq]
        have hidx_ret : idx < (retainedWord lam f M m (Uz m) t).length := by
          rw [retainedWord_length (hUz m (by omega)).1]
          simp only [idx, hk_eq]
          omega
        have hret_get : (retainedWord lam f M m (Ux m) t)[
              i - (freePrefix lam f M Ux (m - 1)).length]'(by
                rw [hfp_len, retainedWord_length (hUx m (by omega)).1]; omega) =
            (retainedWord lam f M m (Uz m) t)[idx]'hidx_ret := by
          have h_a : (retainedWord lam f M m (Ux m) t)[
                i - (freePrefix lam f M Ux (m - 1)).length]'(by
                  rw [hfp_len, retainedWord_length (hUx m (by omega)).1]; omega) =
              W_ret[idx]'(by
                dsimp only [W_ret]
                rw [retainedWord_length (hUx m (by omega)).1]
                simp only [idx, hk_eq]; omega) := by
            congr 1
          exact h_a.trans (list_getElem_of_eq_local hUz_ret.symm _ _)
        rw [hret_get]
        have hidx_uzm : idx < (Uz m).length := by
          rw [(hUz m (by omega)).1]; simp only [idx, hk_eq]; omega
        have h1_uz : (retainedWord lam f M m (Uz m) t)[idx]'hidx_ret = (Uz m)[idx]'hidx_uzm := by
          simp only [retainedWord_def, List.getElem_take]
        have h2_uz : (Uz k)[idx]'hidx = (Uz m)[idx]'hidx_uzm :=
          list_getElem_of_eq_local (congrArg Uz hk_eq) hidx hidx_uzm
        exact h2_uz.trans h1_uz.symm
    have hpi_x_mem := hmem_pi Ux hUx (fun _ _ _ ↦ rfl) rfl
    have hpi_y_mem := hmem_pi Uy hUy (fun i hi1 him ↦ (hU_agree_prev i hi1 him).symm)
      hret_agree.symm
    have hpi_dist : |piMap lam f M (infEvalInt 0 (expandSeq lam f M Ux)) -
        piMap lam f M (infEvalInt 0 (expandSeq lam f M Uy))| ≤
        1 / ((continuant fullRet : ℕ) : ℝ) ^ 2 :=
      dist_le_one_div_continuant_sq_of_mem_wordCyl hfullRet_pos hpi_x_mem hpi_y_mem
    have hK_pref_up := continuant_stagePrefix_mid_append_upper lam f M Ux k₀ r W hlam
      (fun i hi d hd ↦ (hUx i hi).2 d hd |>.1)
      (fun d hd ↦ mem_expandBlock_one_le hlam (fun d' hd' ↦ (hUx m (by omega)).2 d' hd' |>.1) d
        (List.mem_of_mem_take hd))
    rw [← hm1_eq] at hK_pref_up
    have hK_ret_lo := continuant_freePrefix_mid_lower lam f M Ux k₀ r
      (fun i hi d hd ↦ (hUx i hi).2 d hd |>.1)
    rw [← hm1_eq] at hK_ret_lo
    have hK_ret_full :
        continuant (freePrefix lam f M Ux k₀) *
          (∏ i ∈ Finset.range r, continuant (Ux (k₀ + i + 1))) *
          continuant W_ret ≤ continuant fullRet := by
      have hW_ret_pos : ∀ d ∈ W_ret, 1 ≤ d := fun d hd ↦ by
        dsimp only [W_ret] at hd
        rw [retainedWord_def] at hd
        exact ((hUx m (by omega)).2 d (List.mem_of_mem_take hd)).1
      have h1 : continuant (freePrefix lam f M Ux (m - 1)) * continuant W_ret ≤
          continuant fullRet :=
        (continuant_append_bounds
          (mem_freePrefix_one_le (fun i hi d hd ↦ (hUx i hi).2 d hd |>.1) (m - 1))
          hW_ret_pos).1
      exact (Nat.mul_le_mul_right _ hK_ret_lo).trans h1
    have hK_pref_pos : (0 : ℝ) < ((continuant fullPref : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (continuant_word_pos hfullPref_pos)
    have hK_pref_real : ((continuant fullPref : ℕ) : ℝ) ^ α ≤
        (2 : ℝ) ^ ((r + 1 : ℕ) * α) *
          ((continuant (stagePrefix lam f M Ux k₀) : ℕ) : ℝ) ^ α *
          (∏ i ∈ Finset.range r,
            ((continuant (expandBlock lam f M (k₀ + i + 1) (Ux (k₀ + i + 1))) : ℕ) : ℝ) ^ α) *
          ((continuant W : ℕ) : ℝ) ^ α := by
      have hcast : ((continuant fullPref : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (r + 1) * ((continuant (stagePrefix lam f M Ux k₀) : ℕ) : ℝ) *
            (∏ i ∈ Finset.range r,
              ((continuant (expandBlock lam f M (k₀ + i + 1) (Ux (k₀ + i + 1))) : ℕ) : ℝ)) *
            ((continuant W : ℕ) : ℝ) := by
        exact_mod_cast hK_pref_up
      have hrpow := Real.rpow_le_rpow hK_pref_pos.le hcast hα0.le
      have h2r : ((2 : ℝ) ^ (r + 1)) ^ α = (2 : ℝ) ^ ((r + 1 : ℕ) * α) := by
        rw [← Real.rpow_natCast (2 : ℝ) (r + 1), ← Real.rpow_mul (by norm_num)]
      have hprod_nonneg : ∀ i ∈ Finset.range r,
          0 ≤ ((continuant (expandBlock lam f M (k₀ + i + 1)
            (Ux (k₀ + i + 1))) : ℕ) : ℝ) := fun _ _ ↦ Nat.cast_nonneg _
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Finset.prod_nonneg hprod_nonneg),
        Real.mul_rpow (by positivity) (by positivity),
        h2r, ← Real.finsetProd_rpow (Finset.range r) _ hprod_nonneg] at hrpow
      exact hrpow
    have hprod_stage : ∏ i ∈ Finset.range r,
          ((continuant (expandBlock lam f M (k₀ + i + 1) (Ux (k₀ + i + 1))) : ℕ) : ℝ) ^ α ≤
        ∏ i ∈ Finset.range r,
          ((2 : ℝ) ^ (-2 * α) * ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have hk_ge' : k₁ ≤ k₀ + i + 1 := le_trans (le_max_left k₁ k₂) (by omega)
      exact hfull (k₀ + i + 1) hk_ge' (Ux (k₀ + i + 1)) (hUx _ (by omega)).1 (hUx _ (by omega)).2
    have hprod_split :
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ (-2 * α) * ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) =
          ((2 : ℝ) ^ (-2 * α)) ^ r *
            ∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hW_bound : ((continuant W : ℕ) : ℝ) ^ α ≤ C₂ * ((continuant W_ret : ℕ) : ℝ) :=
      hpref m (show k₂ ≤ m by omega) (Ux m) (hUx m (by omega)).1
        (hUx m (by omega)).2 t ht_lt.le
    have hpow2_le : (2 : ℝ) ^ ((r + 1 : ℕ) * α) * ((2 : ℝ) ^ (-2 * α)) ^ r ≤ (2 : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-2 * α)) r, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have h_eq : ((r + 1 : ℕ) : ℝ) * α + -2 * α * (r : ℝ) = (1 - (r : ℝ)) * α := by
        push_cast; ring
      rw [h_eq]
      nlinarith
    have hsp_eq_U : stagePrefix lam f M Ux k₀ = stagePrefix lam f M U k₀ :=
      stagePrefix_congr hx_match
    have hfp_eq_U : freePrefix lam f M Ux k₀ = freePrefix lam f M U k₀ :=
      freePrefix_congr hx_match
    have hK_U_pos : (0 : ℝ) < ((continuant (freePrefix lam f M U k₀) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (continuant_word_pos
        (fun d hd ↦ (mem_freePrefix_bounds (fun i hi1 hik ↦ (hU i hi1 hik).2) d hd).1))
    have hK_pref_C₀ : ((continuant fullPref : ℕ) : ℝ) ^ α ≤
        C₀ * ((continuant fullRet : ℕ) : ℝ) := by
      have hK_ret_cast :
          ((continuant (freePrefix lam f M Ux k₀) : ℕ) : ℝ) *
            (∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
            ((continuant W_ret : ℕ) : ℝ) ≤ ((continuant fullRet : ℕ) : ℝ) := by
        exact_mod_cast hK_ret_full
      have h1 : ((continuant fullPref : ℕ) : ℝ) ^ α ≤
          ((2 : ℝ) ^ (2 * α) * C₂ * ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α /
            ((continuant (freePrefix lam f M U k₀) : ℕ) : ℝ)) *
          (((continuant (freePrefix lam f M Ux k₀) : ℕ) : ℝ) *
            (∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
            ((continuant W_ret : ℕ) : ℝ)) := by
        have hstep1 : ((continuant fullPref : ℕ) : ℝ) ^ α ≤
            (2 : ℝ) ^ ((r + 1 : ℕ) * α) *
              ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α *
              (((2 : ℝ) ^ (-2 * α)) ^ r *
                ∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
              (C₂ * ((continuant W_ret : ℕ) : ℝ)) := by
          rw [← hsp_eq_U]
          calc ((continuant fullPref : ℕ) : ℝ) ^ α
              ≤ (2 : ℝ) ^ ((r + 1 : ℕ) * α) *
                  ((continuant (stagePrefix lam f M Ux k₀) : ℕ) : ℝ) ^ α *
                  (∏ i ∈ Finset.range r,
                    ((continuant (expandBlock lam f M (k₀ + i + 1)
                      (Ux (k₀ + i + 1))) : ℕ) : ℝ) ^ α) *
                  ((continuant W : ℕ) : ℝ) ^ α := hK_pref_real
            _ ≤ (2 : ℝ) ^ ((r + 1 : ℕ) * α) *
                  ((continuant (stagePrefix lam f M Ux k₀) : ℕ) : ℝ) ^ α *
                  (((2 : ℝ) ^ (-2 * α)) ^ r *
                    ∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
                  (C₂ * ((continuant W_ret : ℕ) : ℝ)) := by
                rw [← hprod_split]
                gcongr
        refine hstep1.trans ?_
        have h2 : (2 : ℝ) ^ ((r + 1 : ℕ) * α) *
              ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α *
              (((2 : ℝ) ^ (-2 * α)) ^ r *
                ∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
              (C₂ * ((continuant W_ret : ℕ) : ℝ)) =
            ((2 : ℝ) ^ ((r + 1 : ℕ) * α) * ((2 : ℝ) ^ (-2 * α)) ^ r) * C₂ *
              ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α *
              ((∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
                ((continuant W_ret : ℕ) : ℝ)) := by ring
        rw [h2]
        have h3 : ((2 : ℝ) ^ (2 * α) * C₂ * ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α /
              ((continuant (freePrefix lam f M U k₀) : ℕ) : ℝ)) *
            (((continuant (freePrefix lam f M Ux k₀) : ℕ) : ℝ) *
              (∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
              ((continuant W_ret : ℕ) : ℝ)) =
          (2 : ℝ) ^ (2 * α) * C₂ * ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α *
            ((∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
              ((continuant W_ret : ℕ) : ℝ)) := by
          rw [hfp_eq_U]
          have hne : ((continuant (freePrefix lam f M U k₀) : ℕ) : ℝ) ≠ 0 := hK_U_pos.ne'
          field_simp [hne]
        rw [h3]
        gcongr
      calc ((continuant fullPref : ℕ) : ℝ) ^ α
          ≤ ((2 : ℝ) ^ (2 * α) * C₂ * ((continuant (stagePrefix lam f M U k₀) : ℕ) : ℝ) ^ α /
              ((continuant (freePrefix lam f M U k₀) : ℕ) : ℝ)) *
            (((continuant (freePrefix lam f M Ux k₀) : ℕ) : ℝ) *
              (∏ i ∈ Finset.range r, ((continuant (Ux (k₀ + i + 1)) : ℕ) : ℝ)) *
              ((continuant W_ret : ℕ) : ℝ)) := h1
        _ ≤ C₀ * ((continuant fullRet : ℕ) : ℝ) := by gcongr
    have hsq_bound : ((continuant fullPref : ℕ) : ℝ) ^ (2 * α) ≤
        C₀ ^ 2 * ((continuant fullRet : ℕ) : ℝ) ^ 2 := by
      have hneg : -(C₀ * ((continuant fullRet : ℕ) : ℝ)) ≤
          ((continuant fullPref : ℕ) : ℝ) ^ α := by
        have hpos1 : 0 ≤ C₀ * ((continuant fullRet : ℕ) : ℝ) := by positivity
        have hpos2 : 0 ≤ ((continuant fullPref : ℕ) : ℝ) ^ α := Real.rpow_nonneg hK_pref_pos.le α
        linarith
      have hsq := sq_le_sq' hneg hK_pref_C₀
      rw [mul_pow, ← Real.rpow_natCast (((continuant fullPref : ℕ) : ℝ) ^ α) 2,
        ← Real.rpow_mul hK_pref_pos.le, show α * (2 : ℕ) = 2 * α by push_cast; ring] at hsq
      exact hsq
    have hfinal_num : 1 / ((continuant fullRet : ℕ) : ℝ) ^ 2 ≤
        C₀ ^ 2 / ((continuant fullPref : ℕ) : ℝ) ^ (2 * α) := by
      have hK_ret_pos : (0 : ℝ) < ((continuant fullRet : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (continuant_word_pos hfullRet_pos)
      rw [div_le_div_iff₀ (sq_pos_of_pos hK_ret_pos) (Real.rpow_pos_of_pos hK_pref_pos _), one_mul]
      exact hsq_bound
    have hrpow_low : (Δ / (4 * ((continuant fullPref : ℕ) : ℝ) ^ 2)) ^ α ≤
        |infEvalInt 0 (expandSeq lam f M Ux) - infEvalInt 0 (expandSeq lam f M Uy)| ^ α :=
      Real.rpow_le_rpow (by positivity) hx_low hα0.le
    have hpow_rewrite : (Δ / (4 * ((continuant fullPref : ℕ) : ℝ) ^ 2)) ^ α =
        1 / ((4 / Δ) ^ α * ((continuant fullPref : ℕ) : ℝ) ^ (2 * α)) := by
      have h1 : Δ / (4 * ((continuant fullPref : ℕ) : ℝ) ^ 2) =
          1 / ((4 / Δ) * ((continuant fullPref : ℕ) : ℝ) ^ 2) := by
        field_simp [hΔ_pos.ne']
      rw [h1, one_div, Real.inv_rpow (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((continuant fullPref : ℕ) : ℝ) 2,
        ← Real.rpow_mul hK_pref_pos.le,
        show (2 : ℕ) * α = 2 * α by push_cast; ring, ← one_div]
    calc |piMap lam f M (infEvalInt 0 (expandSeq lam f M Ux)) -
            piMap lam f M (infEvalInt 0 (expandSeq lam f M Uy))|
        ≤ 1 / ((continuant fullRet : ℕ) : ℝ) ^ 2 := hpi_dist
      _ ≤ C₀ ^ 2 / ((continuant fullPref : ℕ) : ℝ) ^ (2 * α) := hfinal_num
      _ = C * (1 / ((4 / Δ) ^ α * ((continuant fullPref : ℕ) : ℝ) ^ (2 * α))) := by
          dsimp only [C]
          have h4d_pos : (0 : ℝ) < (4 / Δ) ^ α := Real.rpow_pos_of_pos (by positivity) α
          field_simp [h4d_pos.ne']
      _ = C * (Δ / (4 * ((continuant fullPref : ℕ) : ℝ) ^ 2)) ^ α := by rw [← hpow_rewrite]
      _ ≤ C * |infEvalInt 0 (expandSeq lam f M Ux) -
            infEvalInt 0 (expandSeq lam f M Uy)| ^ α := by gcongr

/-- **Source Erratum 2** (`main.tex`, lines 633–646, 657): for every `B ≥ 2`, the alternating
point `ξ = [B, 1, B, 1, …]` lies in `boundedSet B` with `cfDigit ξ 1 = B`, yet
`ξ < (metallicMean B)⁻¹`, `ξ < ((B : ℝ) + Real.goldenRatio⁻¹)⁻¹`, and
`Real.goldenRatio⁻¹ < gaussMap ξ`, refuting `boundedSet B ⊆ [(metallicMean B)⁻¹, φ⁻¹]` and
`gaussMap ξ ∈ [(metallicMean B)⁻¹, φ⁻¹]`. -/
theorem erratum_local_holder_interval_counterexample {B : ℕ} (hB : 2 ≤ B) :
    let a : ℕ → ℕ := fun n ↦ if Even n then 1 else B
    let ξ : ℝ := infEvalInt 0 a
    ξ ∈ boundedSet B ∧ cfDigit ξ 1 = B ∧
      ξ ∉ Set.Icc (metallicMean B)⁻¹ Real.goldenRatio⁻¹ ∧
      ξ ∉ Set.Icc ((B : ℝ) + Real.goldenRatio⁻¹)⁻¹ ((B : ℝ) + (metallicMean B)⁻¹)⁻¹ ∧
      gaussMap ξ ∈ boundedSet B ∧
      gaussMap ξ ∉ Set.Icc (metallicMean B)⁻¹ Real.goldenRatio⁻¹ := by
  intro a ξ
  have ha_pos : ∀ n, 1 ≤ n → 1 ≤ a n := fun n _ ↦ by
    dsimp only [a]; split_ifs <;> omega
  have ha_le : ∀ n, 1 ≤ n → a n ≤ B := fun n _ ↦ by
    dsimp only [a]; split_ifs <;> omega
  have ha1 : a 1 = B := by simp [a]
  have ha2 : a 2 = 1 := by simp [a]
  have hξ_mem : ξ ∈ boundedSet B := by
    rw [mem_boundedSet_iff]
    refine ⟨⟨(infEvalInt_zero_pos ha_pos).le, infEvalInt_zero_lt_one ha_pos⟩,
      irrational_infEvalInt 0 ha_pos, fun n hn ↦ ?_⟩
    rw [cfDigit_infEvalInt_zero ha_pos hn]
    exact ⟨ha_pos n hn, ha_le n hn⟩
  have hd1 : cfDigit ξ 1 = B := by
    rw [cfDigit_infEvalInt_zero ha_pos le_rfl, ha1]
  have hgm_eq : gaussMap ξ = infEvalInt 0 (fun i ↦ a (i + 1)) :=
    gaussMap_infEvalInt_zero ha_pos
  have ha'_pos : ∀ i, 1 ≤ i → 1 ≤ a (i + 1) := fun i _ ↦ ha_pos (i + 1) (by omega)
  have ha'_le : ∀ i, 1 ≤ i → a (i + 1) ≤ B := fun i _ ↦ ha_le (i + 1) (by omega)
  have hgm_mem : gaussMap ξ ∈ boundedSet B := by
    rw [hgm_eq, mem_boundedSet_iff]
    refine ⟨⟨(infEvalInt_zero_pos ha'_pos).le, infEvalInt_zero_lt_one ha'_pos⟩,
      irrational_infEvalInt 0 ha'_pos, fun n hn ↦ ?_⟩
    rw [cfDigit_infEvalInt_zero ha'_pos hn]
    exact ⟨ha'_pos n hn, ha'_le n hn⟩
  have hgm_branch : gaussMap ξ = (1 + ξ)⁻¹ := by
    rw [hgm_eq, infEvalInt_zero_eq_gaussBranch ha'_pos, ha2, gaussBranch_eq_inv]
    have hshift : (fun i ↦ a (i + 1 + 1)) = a := by
      ext i
      dsimp only [a]
      have hev : Even (i + 2) ↔ Even i := by simp [Nat.even_add]
      simp [hev]
    rw [hshift]
    norm_num
    rfl
  have hξ_lt_inv : ξ < (B : ℝ)⁻¹ := by
    have h := infEvalInt_zero_lt_inv (a := a) ha_pos
    rwa [ha1] at h
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hgm_gt_phi : Real.goldenRatio⁻¹ < gaussMap ξ := by
    rw [hgm_branch]
    have hlt_1ξ : 1 + ξ < 1 + (B : ℝ)⁻¹ := by linarith
    have hphi_lt : Real.goldenRatio⁻¹ < (1 + (B : ℝ)⁻¹)⁻¹ := by
      have hphi_val : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      have hinv_phi : Real.goldenRatio⁻¹ = 2 / (1 + Real.sqrt 5) := by rw [hphi_val, inv_div]
      have hinv_B : (1 + (B : ℝ)⁻¹)⁻¹ = (B : ℝ) / ((B : ℝ) + 1) := by
        have hBne : (B : ℝ) ≠ 0 := hB_pos.ne'
        field_simp [hBne]
      rw [hinv_phi, hinv_B, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsq5 : 2 < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      nlinarith
    have hpos_1ξ : 0 < 1 + ξ := by linarith [(mem_boundedSet_iff.mp hξ_mem).1.1]
    exact hphi_lt.trans ((inv_lt_inv₀ (by positivity) hpos_1ξ).mpr hlt_1ξ)
  have htau_lt_gm : (metallicMean B)⁻¹ < gaussMap ξ := by
    have htau_lt_inv : (metallicMean B)⁻¹ < (B : ℝ)⁻¹ :=
      (inv_lt_inv₀ (metallicMean_pos B) hB_pos).mpr (lt_metallicMean (B : ℝ))
    have hB_le_gm : (B : ℝ)⁻¹ < (1 + (B : ℝ)⁻¹)⁻¹ := by
      have hinv_B : (1 + (B : ℝ)⁻¹)⁻¹ = (B : ℝ) / ((B : ℝ) + 1) := by
        have hBne : (B : ℝ) ≠ 0 := hB_pos.ne'
        field_simp [hBne]
      rw [hinv_B, inv_eq_one_div, div_lt_div_iff₀ hB_pos (by positivity)]
      nlinarith [hB_ge2]
    have hpos_1ξ : 0 < 1 + ξ := by linarith [(mem_boundedSet_iff.mp hξ_mem).1.1]
    have hgm_lo : (1 + (B : ℝ)⁻¹)⁻¹ < gaussMap ξ := by
      rw [hgm_branch]
      exact (inv_lt_inv₀ (by positivity) hpos_1ξ).mpr (by linarith)
    linarith
  have hξ_eq : ξ = ((B : ℝ) + gaussMap ξ)⁻¹ := by
    conv_lhs => rw [show ξ = infEvalInt 0 a from rfl]
    rw [infEvalInt_zero_eq_gaussBranch ha_pos, ha1, gaussBranch_eq_inv, hgm_eq]
  have hξ_lt_tau : ξ < (metallicMean B)⁻¹ := by
    rw [hξ_eq, ← metallicMean_inv_add_eq (B : ℝ)]
    have htau_pos : 0 < (B : ℝ) + (metallicMean B)⁻¹ :=
      add_pos hB_pos (metallicMean_inv_pos B)
    exact (inv_lt_inv₀ (by linarith) htau_pos).mpr (by linarith)
  have hξ_lt_phi : ξ < ((B : ℝ) + Real.goldenRatio⁻¹)⁻¹ := by
    rw [hξ_eq]
    have hphi_pos : 0 < (B : ℝ) + Real.goldenRatio⁻¹ := by
      have := Real.goldenRatio_pos
      positivity
    exact (inv_lt_inv₀ (by linarith) hphi_pos).mpr (by linarith)
  refine ⟨hξ_mem, hd1, ?_, ?_, hgm_mem, ?_⟩
  · rintro ⟨hlo, _⟩; exact not_lt_of_ge hlo hξ_lt_tau
  · rintro ⟨hlo, _⟩; exact not_lt_of_ge hlo hξ_lt_phi
  · rintro ⟨_, hhi⟩; exact not_lt_of_ge hhi hgm_gt_phi

end LocalHolder

end Papers.arxiv_2606_00505
