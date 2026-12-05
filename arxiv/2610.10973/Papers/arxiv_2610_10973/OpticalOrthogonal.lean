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
# One-Dimensional and Arbitrary-Group Optical Orthogonal Codes

Formalizes the exact packing identities, Johnson upper bounds, asymptotic optimality, general
finite-group translation asymptotics and involution obstructions, and concrete `ZMod 7` witnesses
for optical orthogonal codes in `arXiv:2610.10973`:

1. **One-Dimensional Binary OOCs**:
   `oocMaxCard_mul_eq_freeInvariantPackingNum`, `oocMaxCard_eq_freeInvariantPackingNum_div`,
   `oocMaxCard_le_johnsonOOCBound`, `oocMaxCard_le_choose_div`, `oocMaxCard_le_prod`,
   `oocMaxCard_bounds`, `tendsto_oocMaxCard_div`, and `tendsto_oocMaxCard_div_johnsonOOCBound`.
2. **Optical Orthogonal Codes over Arbitrary Finite Groups**:
   `tendsto_groupOOCMaxCard_leftMul_div_of_two_le`,
   `tendsto_groupOOCMaxCard_leftMul_one_div_iff`,
   `groupOOCMaxCard_elementary_two_eq_zero`, and `eq_empty_of_isGroupOOC_elementary_two`.
3. **Concrete `ZMod 7` Witnesses**:
   the Fano `(7, 3, 1)` optical orthogonal code `fanoOOC` attaining
   `oocMaxCard 7 3 1 = 1 = johnsonOOCBound 1 7 3 1`, together with the negative autocorrelation
   witness `not_isOOC_consecutive_zmod_seven` and existential realizations `exists_zmod_isOOC` and
   `exists_zmod_not_isOOC`.

All exact packing identities, nested-floor and real Johnson upper bounds, elementary abelian
`2`-group obstructions, and concrete `ZMod 7` witnesses hold under standard Lean axioms; the
asymptotic lower-bound and limit theorems (`oocMaxCard_bounds`, `tendsto_oocMaxCard_div`,
`tendsto_oocMaxCard_div_johnsonOOCBound`, `tendsto_groupOOCMaxCard_leftMul_div_of_two_le`,
`tendsto_groupOOCMaxCard_leftMul_one_div_iff`) inherit Kahn's chromatic index pillar
(`MultiHypergraph.kahn_chromaticIndex`) via `MainTheorems`.

## Main declarations

- `Papers.arxiv_2610_10973.oocMaxCard_mul_eq_freeInvariantPackingNum`,
  `Papers.arxiv_2610_10973.oocMaxCard_eq_freeInvariantPackingNum_div`,
  `Papers.arxiv_2610_10973.oocMaxCard_le_johnsonOOCBound`,
  `Papers.arxiv_2610_10973.oocMaxCard_le_choose_div`,
  `Papers.arxiv_2610_10973.oocMaxCard_le_prod`,
  `Papers.arxiv_2610_10973.oocMaxCard_bounds`,
  `Papers.arxiv_2610_10973.tendsto_oocMaxCard_div`,
  `Papers.arxiv_2610_10973.tendsto_oocMaxCard_div_johnsonOOCBound`.
- `Papers.arxiv_2610_10973.tendsto_groupOOCMaxCard_leftMul_div_of_two_le`,
  `Papers.arxiv_2610_10973.tendsto_groupOOCMaxCard_leftMul_one_div_iff`,
  `Papers.arxiv_2610_10973.groupOOCMaxCard_elementary_two_eq_zero`,
  `Papers.arxiv_2610_10973.eq_empty_of_isGroupOOC_elementary_two`.
- `Papers.arxiv_2610_10973.fanoOOC`, `Papers.arxiv_2610_10973.fanoOOC_def`,
  `Papers.arxiv_2610_10973.card_fanoOOC`, `Papers.arxiv_2610_10973.isOOC_fanoOOC`,
  `Papers.arxiv_2610_10973.oocMaxCard_seven_three_one`,
  `Papers.arxiv_2610_10973.not_isOOC_consecutive_zmod_seven`,
  `Papers.arxiv_2610_10973.exists_zmod_isOOC`,
  `Papers.arxiv_2610_10973.exists_zmod_not_isOOC`.

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Section 1
  (`\eqref{eq:johnson}`, `\eqref{eq:ooc-upper}`) and Section 5.1 (`cor:ooc` and lines 948--961 on
  optical orthogonal codes over arbitrary finite groups).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction Coding TauCeti
open scoped Finset Nat Pointwise Multiplicative

/-! ### 1. One-Dimensional OOC Johnson Bounds and Asymptotic Optimality -/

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
  rw [div_mul_div_cancel_left hT] at hdiv
  simpa [johnsonOOCBound_of_one_le hlam] using hdiv

private lemma ooc_lower_prod_of_packing_bound {M P Λ T w lam : ℕ} [NeZero Λ] [NeZero T]
    (hlw : lam < w) {ε : ℝ} (hmul : M * T = P)
    (hlow : (1 - ε) * ((Λ * T).choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ) ≤ (P : ℝ)) :
    (1 - ε) * ((Λ : ℝ) * ∏ i ∈ range lam, (((Λ * T : ℕ) : ℝ) - ((i : ℝ) + 1))) /
        (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ))) ≤ (M : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hid := natCast_choose_succ_div_mul_choose_succ Λ T hlw
  have hM : (M : ℝ) = (P : ℝ) / (T : ℝ) := by rw [eq_div_iff hTpos.ne']; exact_mod_cast hmul
  rw [hM, le_div_iff₀ hTpos, mul_div_assoc, ← hid]
  calc (1 - ε) * (((Λ * T).choose (lam + 1) : ℝ) / ((T : ℝ) * (w.choose (lam + 1) : ℝ))) *
          (T : ℝ)
      = (1 - ε) * ((Λ * T).choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ) := by
        field_simp [hTpos.ne']
    _ ≤ (P : ℝ) := hlow

private lemma tendsto_one_of_bounds_ooc (num den : ℕ → ℝ)
    (hden : ∀ ε > 0, ∃ N, ∀ n ≥ N, 0 < den n ∧ (1 - ε) * den n ≤ num n ∧ num n ≤ den n) :
    Filter.Tendsto (fun n ↦ num n / den n) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hden (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hd, hlow, hup⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hd).mpr hlow], by linarith [(div_le_one hd).mpr hup]⟩

private lemma prod_div_prod_pos {v w lam : ℕ} (hwv : w ≤ v) (hlw : lam < w) :
    (0 : ℝ) < (∏ i ∈ range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
      (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ))) :=
  div_pos (prod_pos fun i hi ↦ sub_pos.mpr (by
      rw [mem_range] at hi; exact_mod_cast (by omega : i + 1 < v)))
    (prod_pos fun i hi ↦ sub_pos.mpr (by
      rw [mem_range] at hi; exact_mod_cast (by omega : i < w)))

section OneDimOOCBounds

/-- Exact packing identity:
`oocMaxCard v w lam * v = freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) w (lam + 1)`.
-/
theorem oocMaxCard_mul_eq_freeInvariantPackingNum (v w lam : ℕ) [NeZero v] (hlw : lam < w) :
    oocMaxCard v w lam * v =
      freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) w (lam + 1) := by
  rw [oocMaxCard_eq_groupOOCMaxCard]
  have hGcard : Nat.card (Multiplicative (ZMod v)) = v := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  simpa [hGcard] using
    groupOOCMaxCard_mul_eq_freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) hlw

/-- Real quotient form of the exact one-dimensional OOC packing identity. -/
theorem oocMaxCard_eq_freeInvariantPackingNum_div (v w lam : ℕ) [NeZero v] (hlw : lam < w) :
    (oocMaxCard v w lam : ℝ) =
      (freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) w (lam + 1) : ℝ) /
        (v : ℝ) := by
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (NeZero.pos v)
  rw [eq_div_iff hvpos.ne']
  exact_mod_cast oocMaxCard_mul_eq_freeInvariantPackingNum v w lam hlw

/-- Nested-floor Johnson bound for one-dimensional OOCs:
`oocMaxCard v w lam ≤ johnsonOOCBound 1 v w lam` for `[NeZero v]` and `1 ≤ lam < w`. -/
theorem oocMaxCard_le_johnsonOOCBound {v w lam : ℕ} [NeZero v] (hlam : 1 ≤ lam) (hlw : lam < w) :
    oocMaxCard v w lam ≤ johnsonOOCBound 1 v w lam := by
  simpa using ooc_le_johnson_of_mul_eq (Λ := 1) (T := v) (NeZero.pos v) hlam hlw
    (by simp [ZMod.card]) (oocMaxCard_mul_eq_freeInvariantPackingNum v w lam hlw)

/-- Real Johnson upper bound in binomial form for `[NeZero v]` and `lam < w`. -/
theorem oocMaxCard_le_choose_div (v w lam : ℕ) [NeZero v] (hlw : lam < w) :
    (oocMaxCard v w lam : ℝ) ≤
      (v.choose (lam + 1) : ℝ) / ((v : ℝ) * (w.choose (lam + 1) : ℝ)) := by
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (NeZero.pos v)
  have hpack := packingNum_le_choose_div (ZMod v) (k := w) (t := lam + 1) (by omega)
  rw [ZMod.card] at hpack
  have hle : (oocMaxCard v w lam : ℝ) * (v : ℝ) ≤
      (v.choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ) := by
    calc (oocMaxCard v w lam : ℝ) * (v : ℝ)
        = (freeInvariantPackingNum (Multiplicative (ZMod v)) (ZMod v) w (lam + 1) : ℝ) := by
          exact_mod_cast oocMaxCard_mul_eq_freeInvariantPackingNum v w lam hlw
      _ ≤ (packingNum (ZMod v) w (lam + 1) : ℝ) :=
          Nat.cast_le.mpr (freeInvariantPackingNum_le_packingNum _ _ _ _)
      _ ≤ (v.choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ) := hpack
  calc (oocMaxCard v w lam : ℝ)
      ≤ ((v.choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ)) / (v : ℝ) :=
        (le_div_iff₀ hvpos).mpr hle
    _ = (v.choose (lam + 1) : ℝ) / ((v : ℝ) * (w.choose (lam + 1) : ℝ)) := by
        rw [div_div, mul_comm (w.choose (lam + 1) : ℝ) (v : ℝ)]

/-- Real Johnson upper bound in product form for `[NeZero v]` and `lam < w`. -/
theorem oocMaxCard_le_prod (v w lam : ℕ) [NeZero v] (hlw : lam < w) :
    (oocMaxCard v w lam : ℝ) ≤
      (∏ i ∈ range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
        (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ))) := by
  have hid : ((v.choose (lam + 1) : ℝ) / ((v : ℝ) * (w.choose (lam + 1) : ℝ))) =
      (∏ i ∈ range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
        (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ))) := by
    simpa using natCast_choose_succ_div_mul_choose_succ 1 v hlw
  exact (oocMaxCard_le_choose_div v w lam hlw).trans_eq hid

/-- Threshold bounds for one-dimensional OOCs (`1 ≤ lam`, `lam + 2 ≤ w`, `ε > 0`): for all
sufficiently large `v`, `oocMaxCard v w lam` lies within `(1 - ε)` of the Johnson upper bound,
and the nested-floor Johnson bound is asymptotically tight. -/
theorem oocMaxCard_bounds (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w) (ε : ℝ) (hε : 0 < ε) :
    ∃ v₁ : ℕ, ∀ (v : ℕ) [NeZero v], v₁ ≤ v →
      (1 - ε) * ((∏ i ∈ range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
          (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ)))) ≤ (oocMaxCard v w lam : ℝ) ∧
        (oocMaxCard v w lam : ℝ) ≤ (johnsonOOCBound 1 v w lam : ℝ) ∧
        (johnsonOOCBound 1 v w lam : ℝ) ≤
          (∏ i ∈ range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
            (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ))) := by
  obtain ⟨v₀, hv₀⟩ := freeInvariantPackingNum_bounds_of_involutionCount_le_three.{0, 0}
    w (lam + 1) (by omega) (by omega) ε hε
  have hlw : lam < w := by omega
  refine ⟨v₀, fun v _ hv ↦ ?_⟩
  have hinv : Group.involutionCount (Multiplicative (ZMod v)) ≤ 3 :=
    (Group.involutionCount_zmod_le_one v).trans (by decide)
  obtain ⟨hlow, _⟩ := hv₀ (G := Multiplicative (ZMod v)) (V := ZMod v) hinv (by rwa [ZMod.card])
  rw [ZMod.card] at hlow
  have hlow' := ooc_lower_prod_of_packing_bound (Λ := 1) (T := v) hlw
    (oocMaxCard_mul_eq_freeInvariantPackingNum v w lam hlw) (by simpa using hlow)
  simp only [Nat.cast_one, one_mul] at hlow'
  have hjp := johnsonOOCBound_le_prod 1 v hlw
  simp only [Nat.cast_one, one_mul] at hjp
  refine ⟨?_, Nat.cast_le.mpr (oocMaxCard_le_johnsonOOCBound hlam hlw), hjp⟩
  simpa [mul_div_assoc] using hlow'

/-- Asymptotic optimality of `oocMaxCard v w lam` relative to the Johnson product bound as
`v → ∞` (`1 ≤ lam`, `lam + 2 ≤ w`). -/
theorem tendsto_oocMaxCard_div (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w) :
    Filter.Tendsto
      (fun v : ℕ ↦ (oocMaxCard v w lam : ℝ) /
        ((∏ i ∈ range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
          (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ)))))
      Filter.atTop (nhds 1) := by
  refine tendsto_one_of_bounds_ooc _ _ fun ε hε ↦ ?_
  obtain ⟨v₁, hv₁⟩ := oocMaxCard_bounds w lam hlam hw ε hε
  refine ⟨max v₁ (max w 1), fun v hv ↦ ?_⟩
  let _ : NeZero v :=
    ⟨(lt_of_lt_of_le (by decide) ((le_max_right w 1).trans ((le_max_right v₁ _).trans hv))).ne'⟩
  obtain ⟨hlow, hj, hjp⟩ := hv₁ v ((le_max_left v₁ _).trans hv)
  exact ⟨prod_div_prod_pos ((le_max_left w 1).trans ((le_max_right v₁ _).trans hv)) (by omega),
    hlow, hj.trans hjp⟩

/-- Asymptotic tightness of the nested-floor Johnson bound:
`oocMaxCard v w lam / johnsonOOCBound 1 v w lam → 1` as `v → ∞` (`1 ≤ lam`, `lam + 2 ≤ w`).
-/
theorem tendsto_oocMaxCard_div_johnsonOOCBound (w lam : ℕ) (hlam : 1 ≤ lam) (hw : lam + 2 ≤ w) :
    Filter.Tendsto
      (fun v : ℕ ↦ (oocMaxCard v w lam : ℝ) / (johnsonOOCBound 1 v w lam : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_one_of_bounds_ooc _ _ fun ε hε ↦ ?_
  obtain ⟨v₁, hv₁⟩ := oocMaxCard_bounds w lam hlam hw (min ε (1 / 2)) (lt_min hε (by norm_num))
  refine ⟨max v₁ (max w 1), fun v hv ↦ ?_⟩
  let _ : NeZero v :=
    ⟨(lt_of_lt_of_le (by decide) ((le_max_right w 1).trans ((le_max_right v₁ _).trans hv))).ne'⟩
  obtain ⟨hlow, hj, _⟩ := hv₁ v ((le_max_left v₁ _).trans hv)
  have hU := prod_div_prod_pos ((le_max_left w 1).trans ((le_max_right v₁ _).trans hv))
    (by omega : lam < w)
  have hj_pos : (0 : ℝ) < johnsonOOCBound 1 v w lam := by
    have h12 : (0 : ℝ) < 1 - min ε (1 / 2) := by linarith [min_le_right ε (1 / 2 : ℝ)]
    linarith [mul_pos h12 hU]
  have h1e : 1 - ε ≤ 1 - min ε (1 / 2) := by linarith [min_le_left ε (1 / 2 : ℝ)]
  refine ⟨hj_pos, ?_, hj⟩
  calc (1 - ε) * (johnsonOOCBound 1 v w lam : ℝ)
      ≤ (1 - min ε (1 / 2)) * (johnsonOOCBound 1 v w lam : ℝ) :=
        mul_le_mul_of_nonneg_right h1e hj_pos.le
    _ ≤ (1 - min ε (1 / 2)) * ((∏ i ∈ range lam, ((v : ℝ) - ((i : ℝ) + 1))) /
          (∏ i ∈ range (lam + 1), ((w : ℝ) - (i : ℝ)))) := by
        gcongr; linarith [min_le_right ε (1 / 2 : ℝ)]
    _ ≤ (oocMaxCard v w lam : ℝ) := hlow

end OneDimOOCBounds

/-! ### 2. Optical Orthogonal Codes over Arbitrary Finite Groups -/

section ArbitraryGroupOOC

private lemma groupOOCMaxCard_leftMul_ratio_eq {A : Type*} [Group A] [Fintype A] [DecidableEq A]
    {w lam : ℕ} (hlw : lam < w) (hwA : w ≤ Fintype.card A) :
    (groupOOCMaxCard A A w lam : ℝ) /
        (((Fintype.card A).choose (lam + 1) : ℝ) /
          ((Fintype.card A : ℝ) * (w.choose (lam + 1) : ℝ))) =
      (freeInvariantPackingNum A A w (lam + 1) : ℝ) /
        (((Fintype.card A).choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ)) := by
  have hApos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (groupOOCMaxCard A A w lam : ℝ) * (Fintype.card A : ℝ) =
      (freeInvariantPackingNum A A w (lam + 1) : ℝ) := by
    exact_mod_cast groupOOCMaxCard_mul_card_eq_freeInvariantPackingNum A A hlw
  have hca_ne : ((Fintype.card A).choose (lam + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hcw_ne : (w.choose (lam + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hlw)).ne'
  rw [← hmul]; field_simp [hApos.ne', hca_ne, hcw_ne]

/-- General group OOC asymptotic optimality (`2 ≤ lam`, `lam + 2 ≤ w`): for any sequence of
finite groups `A n` acting on themselves by left translation with `card (A n) → ∞`,
`groupOOCMaxCard (A n) (A n) w lam` asymptotically attains
`(v.choose (lam + 1)) / (v * w.choose (lam + 1))`. -/
theorem tendsto_groupOOCMaxCard_leftMul_div_of_two_le.{u} (w lam : ℕ) (hlam : 2 ≤ lam)
    (hw : lam + 2 ≤ w) {A : ℕ → Type u} [∀ n, Group (A n)] [∀ n, Fintype (A n)]
    [∀ n, DecidableEq (A n)]
    (hA : Filter.Tendsto (fun n ↦ Fintype.card (A n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (groupOOCMaxCard (A n) (A n) w lam : ℝ) /
        (((Fintype.card (A n)).choose (lam + 1) : ℝ) /
          ((Fintype.card (A n) : ℝ) * (w.choose (lam + 1) : ℝ))))
      Filter.atTop (nhds 1) := by
  have htend := tendsto_freeInvariantPackingNum_div_choose_of_three_le.{u, u} w (lam + 1)
    (by omega) (by omega) (G := A) (V := A) hA
  have hev : ∀ᶠ n in Filter.atTop,
      (groupOOCMaxCard (A n) (A n) w lam : ℝ) /
          (((Fintype.card (A n)).choose (lam + 1) : ℝ) /
            ((Fintype.card (A n) : ℝ) * (w.choose (lam + 1) : ℝ))) =
        (freeInvariantPackingNum (A n) (A n) w (lam + 1) : ℝ) /
          (((Fintype.card (A n)).choose (lam + 1) : ℝ) / (w.choose (lam + 1) : ℝ)) := by
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hA w
    exact ⟨N, fun n hn ↦ groupOOCMaxCard_leftMul_ratio_eq (by omega) (hN n hn)⟩
  rw [Filter.tendsto_congr' hev]
  exact htend

/-- General group OOC characterization (`lam = 1`, `3 ≤ w`): for finite groups `A n` acting on
themselves by left translation with `card (A n) → ∞`, `groupOOCMaxCard (A n) (A n) w 1`
asymptotically attains `(v.choose 2) / (v * w.choose 2)` iff
`Group.involutionCount (A n) / Fintype.card (A n) → 0`. -/
theorem tendsto_groupOOCMaxCard_leftMul_one_div_iff.{u} (w : ℕ) (hw : 3 ≤ w)
    {A : ℕ → Type u} [∀ n, Group (A n)] [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    (hA : Filter.Tendsto (fun n ↦ Fintype.card (A n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
        (fun n ↦ (groupOOCMaxCard (A n) (A n) w 1 : ℝ) /
          (((Fintype.card (A n)).choose 2 : ℝ) /
            ((Fintype.card (A n) : ℝ) * (w.choose 2 : ℝ))))
        Filter.atTop (nhds 1) ↔
      Filter.Tendsto
        (fun n ↦ (Group.involutionCount (A n) : ℝ) / (Fintype.card (A n) : ℝ))
        Filter.atTop (nhds 0) := by
  have htend := tendsto_freeInvariantPackingNum_two_div_choose_iff.{u, u} w (by omega)
    (G := A) (V := A) hA
  have hev : ∀ᶠ n in Filter.atTop,
      (groupOOCMaxCard (A n) (A n) w 1 : ℝ) /
          (((Fintype.card (A n)).choose 2 : ℝ) /
            ((Fintype.card (A n) : ℝ) * (w.choose 2 : ℝ))) =
        (freeInvariantPackingNum (A n) (A n) w 2 : ℝ) /
          (((Fintype.card (A n)).choose 2 : ℝ) / (w.choose 2 : ℝ)) := by
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hA w
    exact ⟨N, fun n hn ↦ groupOOCMaxCard_leftMul_ratio_eq (by omega) (hN n hn)⟩
  rw [Filter.tendsto_congr' hev]
  exact htend

/-- For `lam = 1` and `2 ≤ w`, `groupOOCMaxCard` of `Multiplicative (Fin a → ZMod 2)` over
itself is `0`. -/
theorem groupOOCMaxCard_elementary_two_eq_zero (a w : ℕ) (hw : 2 ≤ w) :
    groupOOCMaxCard (Multiplicative (Fin a → ZMod 2))
      (Multiplicative (Fin a → ZMod 2)) w 1 = 0 := by
  let V := Fin a → ZMod 2
  let A := Multiplicative V
  let e : V ≃ A := Multiplicative.ofAdd
  have he : ∀ (g : A) (x : V), e (g • x) = g • e x := fun _ _ ↦ rfl
  have hcongr : freeInvariantPackingNum A A w 2 = freeInvariantPackingNum A V w 2 :=
    freeInvariantPackingNum_congr (MulEquiv.refl A) e he w 2
  have hzero : freeInvariantPackingNum A A w 2 = 0 :=
    hcongr.trans (freeInvariantPackingNum_fin_zmod_two_eq_zero hw)
  have hmul := groupOOCMaxCard_mul_card_eq_freeInvariantPackingNum A A (w := w) (lam := 1)
    (by omega)
  rw [hzero, mul_eq_zero] at hmul
  exact hmul.resolve_right Fintype.card_ne_zero

/-- For `lam = 1` and `2 ≤ w`, no nonempty family of `w`-subsets of an elementary abelian
`2`-group is a `(w, 1)`-OOC under left translation. -/
theorem eq_empty_of_isGroupOOC_elementary_two {a w : ℕ} (hw : 2 ≤ w)
    {C : Finset (Finset (Multiplicative (Fin a → ZMod 2)))}
    (hC : IsGroupOOC (Multiplicative (Fin a → ZMod 2)) w 1 C) : C = ∅ := by
  have hle := hC.card_le_groupOOCMaxCard
  rw [groupOOCMaxCard_elementary_two_eq_zero a w hw, Nat.le_zero, card_eq_zero] at hle
  exact hle

end ArbitraryGroupOOC

/-! ### 3. Concrete `ZMod 7` Witnesses -/

section ConcreteWitnesses

private lemma smul_add_finset_eq {A : Type*} [AddCommGroup A] [DecidableEq A] (a : A)
    (S : Finset A) : (Multiplicative.ofAdd a) • S = S.image (a + ·) := by
  ext p; simp only [mem_smul_finset, mem_image]; rfl

/-- Fano `(7, 3, 1)` binary OOC generated by `{0, 1, 3} ⊆ ZMod 7`. -/
def fanoOOC : Finset (ZMod 7 → ZMod 2) :=
  {(binarySupportEquiv (ZMod 7)).symm {0, 1, 3}}

lemma fanoOOC_def : fanoOOC = {(binarySupportEquiv (ZMod 7)).symm {0, 1, 3}} := by rfl

@[simp] theorem card_fanoOOC : #fanoOOC = 1 := by
  rw [fanoOOC_def, card_singleton]

/-- Positive one-dimensional OOC witness: `fanoOOC` is a `(7, 3, 1)` binary OOC. -/
theorem isOOC_fanoOOC : IsOOC 7 3 1 fanoOOC := by
  rw [fanoOOC_def, isOOC_iff_isGroupOOC, image_singleton,
    (binarySupportEquiv (ZMod 7)).apply_symm_apply, isGroupOOC_iff]
  refine ⟨fun c hc ↦ ?_, fun c hc g hg ↦ ?_, fun c hc c' hc' hne _ ↦ ?_⟩
  · rw [mem_singleton.mp hc]; decide
  · rw [mem_singleton.mp hc]
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    have ha : a ≠ 0 := fun h0 ↦ hg (by rw [h0, ofAdd_zero])
    rw [smul_add_finset_eq]; revert a ha; decide
  · rw [mem_singleton.mp hc, mem_singleton.mp hc'] at hne; exact absurd rfl hne

/-- Exact extremal size `oocMaxCard 7 3 1 = 1`, attaining `johnsonOOCBound 1 7 3 1 = 1`. -/
theorem oocMaxCard_seven_three_one :
    oocMaxCard 7 3 1 = 1 ∧ johnsonOOCBound 1 7 3 1 = 1 := by
  have hj : johnsonOOCBound 1 7 3 1 = 1 := by
    rw [johnsonOOCBound_of_one_le (le_refl 1), johnsonPackingBound_one]
  exact ⟨le_antisymm ((oocMaxCard_le_johnsonOOCBound (le_refl 1) (by decide)).trans_eq hj)
    (card_fanoOOC ▸ isOOC_fanoOOC.card_le_oocMaxCard), hj⟩

/-- Negative one-dimensional OOC witness: `{0, 1, 2} ⊆ ZMod 7` fails `(7, 3, 1)` autocorrelation
at shift `a = 1`. -/
theorem not_isOOC_consecutive_zmod_seven :
    ¬ IsOOC 7 3 1 ({(binarySupportEquiv (ZMod 7)).symm {0, 1, 2}} : Finset (ZMod 7 → ZMod 2)) := by
  rw [isOOC_iff_isGroupOOC, image_singleton, (binarySupportEquiv (ZMod 7)).apply_symm_apply,
    isGroupOOC_iff]
  rintro ⟨-, hauto, -⟩
  have hle := hauto {0, 1, 2} (mem_singleton_self _) (Multiplicative.ofAdd 1) (by decide)
  rw [smul_add_finset_eq] at hle; revert hle; decide

/-- Concrete nontrivial positive witness for one-dimensional binary OOCs on `ZMod v`. -/
theorem exists_zmod_isOOC :
    ∃ (v : ℕ) (_ : NeZero v), Nontrivial (ZMod v) ∧
      ∃ C : Finset (ZMod v → ZMod 2), IsOOC v 3 1 C ∧ #C = 1 ∧ oocMaxCard v 3 1 = 1 := by
  exact ⟨7, inferInstance, ⟨⟨0, 1, by decide⟩⟩, fanoOOC, isOOC_fanoOOC, card_fanoOOC,
    oocMaxCard_seven_three_one.1⟩

/-- Concrete nontrivial negative witness for one-dimensional binary OOCs on `ZMod v`: a nonempty
constant-weight `3` code failing the autocorrelation bound `≤ 1`. -/
theorem exists_zmod_not_isOOC :
    ∃ (v : ℕ) (_ : NeZero v), Nontrivial (ZMod v) ∧
      ∃ C : Finset (ZMod v → ZMod 2), #C = 1 ∧ (∀ x ∈ C, hammingNorm x = 3) ∧
        ¬ IsOOC v 3 1 C := by
  refine ⟨7, inferInstance, ⟨⟨0, 1, by decide⟩⟩,
    {(binarySupportEquiv (ZMod 7)).symm {0, 1, 2}}, card_singleton _, ?_,
    not_isOOC_consecutive_zmod_seven⟩
  intro x hx
  rw [mem_singleton.mp hx, ← card_binarySupportEquiv,
    (binarySupportEquiv (ZMod 7)).apply_symm_apply]
  decide

end ConcreteWitnesses

end Papers.arxiv_2610_10973
