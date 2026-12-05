module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v1), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15151.DualRecursion
public import Papers.arxiv_2602_15151.MonotoneStaircase
public import PaperLib.Combinatorics.Enumerative.MonotoneMaps

/-!
# Exponential-Sized Benders Formulations for Monotone DOMP

This module formalizes the two exponential-sized Benders decomposition reformulations
`(mDOMP_{sB1})` and `(mDOMP_{sB2})` for the Discrete Ordered Median Problem (DOMP) with
non-increasing weights `λ_1 ≥ λ_2 ≥ ⋯ ≥ λ_n`, together with their closed-form dual potentials,
cut aggregation identities, valid cut bounds, tight attainment on northwest-corner staircase
indices, and optimal attainment from Section 3 of Stefan Nickel, Justo Puerto, Simon Ramoser, and
Alberto Torrejon, *Revisiting transportation problems under Monge costs with applications to the
Discrete Ordered Median Problem* (`arXiv:2602.15151` (`v1`)).

## Main declarations

- `Papers.arxiv_2602_15151.uB1`, `Papers.arxiv_2602_15151.vB1`,
  `Papers.arxiv_2602_15151.uB1_eq_uFormula`, `Papers.arxiv_2602_15151.vB1_eq_vFormula`,
  `Papers.arxiv_2602_15151.isTransportDualFeasible_uB1_vB1`: row-indexed closed-form dual
  potentials `(u^f, v^f)` for `staircaseCostMatrix c lam`.
- `Papers.arxiv_2602_15151.bendersCutB1`, `Papers.arxiv_2602_15151.sum_uB1_eq`,
  `Papers.arxiv_2602_15151.sum_vB1_mul_costLevelDemand_eq`,
  `Papers.arxiv_2602_15151.staircaseBendersCut_uB1_vB1`: closed-form Benders cut RHS, potential
  sum identities, and cut equivalence for the first formulation.
- `Papers.arxiv_2602_15151.MDompSB1Feasible`, `Papers.arxiv_2602_15151.mDompSB1IndexEquiv`,
  `Papers.arxiv_2602_15151.sInf_mDompSB1_eq_dompOptVal`,
  `Papers.arxiv_2602_15151.exists_mDompSB1_optimal`,
  `Papers.arxiv_2602_15151.transport_domp_formulation`: feasibility, `OrderHom` index bridge,
  and validity/attainment for `(mDOMP_{sB1})`.
- `Papers.arxiv_2602_15151.uB2`, `Papers.arxiv_2602_15151.vB2`,
  `Papers.arxiv_2602_15151.uB2_eq_uAltFormula`, `Papers.arxiv_2602_15151.vB2_eq_vAltFormula`,
  `Papers.arxiv_2602_15151.isTransportDualFeasible_uB2_vB2`: column-indexed closed-form dual
  potentials `(u^f, v^f)` for `staircaseCostMatrix c lam`.
- `Papers.arxiv_2602_15151.bendersCutB2`, `Papers.arxiv_2602_15151.sum_uB2_eq`,
  `Papers.arxiv_2602_15151.sum_vB2_mul_costLevelDemand_eq`,
  `Papers.arxiv_2602_15151.staircaseBendersCut_uB2_vB2`: closed-form Benders cut RHS, potential
  sum identities, and cut equivalence for the alternative formulation.
- `Papers.arxiv_2602_15151.MDompSB2Feasible`, `Papers.arxiv_2602_15151.mDompSB2IndexEquiv`,
  `Papers.arxiv_2602_15151.sInf_mDompSB2_eq_dompOptVal`,
  `Papers.arxiv_2602_15151.exists_mDompSB2_optimal`,
  `Papers.arxiv_2602_15151.transport_domp_formulation_alternative`: feasibility,
  `OrderHom` index bridge, and validity/attainment for `(mDOMP_{sB2})`.
- `Papers.arxiv_2602_15151.exists_mDompSB1_mDompSB2_witness`: concrete non-degenerate `n = 3`,
  `p = 2` witness with mixed-sign strictly antitone weights jointly inhabiting both models.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`lines 467–563`):
Theorem 3.3 (`\label{transport_domp_formulation}`, `\eqref{mDOMP_sB1}`), dual potentials
`\eqref{u_f_v_f_formulas}`, sum identities `\eqref{u_sum}`, `\eqref{v_sum}`, and
`\eqref{u_v_sum}`, Theorem 3.4 (`\label{transport_domp_formulation_alternative}`,
`\eqref{mDOMP_sB2}`), alternative dual potentials `\eqref{u_f_v_f_formulas_alternative}`, and
alternative sum identities `\eqref{u_sum_alternative}`, `\eqref{v_sum_alternative}`, and
`\eqref{u_v_sum_alternative}`.
All proofs rely solely on standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_15151

open scoped Finset

/-! ### 1. Shared finite-index, cost-level, and Benders validity helpers -/

/-- Any integer feasible solution `(x, y) ∈ pMedianIntSet p c` with `1 ≤ p` forces `0 < n`. -/
theorem pos_of_mem_pMedianIntSet {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p) : 0 < n := by
  obtain ⟨j, _⟩ := openedFacilities_nonempty hxy hp
  exact j.pos

private lemma card_filter_le_fin {n : ℕ} (k : Fin n) :
    #{l : Fin n | k ≤ l} = n - k.val := by
  rw [← Fintype.card_fin (n - k.val)]
  refine (Finset.card_nbij (fun i : Fin (n - k.val) ↦ (⟨k.val + i.val, by omega⟩ : Fin n))
    (fun i _ ↦ ?_) (fun a _ b _ h ↦ ?_) (fun l hl ↦ ?_)).symm
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · exact Fin.ext (by simp [Fin.ext_iff] at h; omega)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hl
    refine ⟨⟨l.val - k.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext ?_⟩
    dsimp; omega

private lemma sum_filter_gt_mul_costLevelDemand {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (x : Matrix (Fin n) (Fin n) ℝ)
    (h₀ : Fin (numPosCosts c + 1)) (w : ℝ → ℝ) :
    ∑ h : Fin (numPosCosts c + 1) with h₀ < h, w (costLevel c h) * costLevelDemand c x h =
      ∑ ij : Fin n × Fin n with costLevel c h₀ < c ij.1 ij.2, w (c ij.1 ij.2) * x ij.1 ij.2 := by
  rw [Finset.sum_filter]
  have hrew : ∀ h : Fin (numPosCosts c + 1),
      (if h₀ < h then w (costLevel c h) * costLevelDemand c x h else 0) =
        ∑ ij : Fin n × Fin n,
          if h₀ < h ∧ c ij.1 ij.2 = costLevel c h then w (costLevel c h) * x ij.1 ij.2
          else 0 := fun h ↦ by
    rw [costLevelDemand_apply, Finset.sum_filter, Finset.mul_sum]
    by_cases hh : h₀ < h
    · simp only [hh, ↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      by_cases hceq : c ij.1 ij.2 = costLevel c h <;> simp [hceq]
    · simp [hh]
  rw [Finset.sum_congr rfl fun h _ ↦ hrew h, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  obtain ⟨h₁, hh₁, huniq⟩ := existsUnique_costLevel_eq hc ij.1 ij.2
  have hcongr : ∀ h : Fin (numPosCosts c + 1),
      (if h₀ < h ∧ c ij.1 ij.2 = costLevel c h then w (costLevel c h) * x ij.1 ij.2 else 0) =
      if h = h₁ then
        (if costLevel c h₀ < c ij.1 ij.2 then w (c ij.1 ij.2) * x ij.1 ij.2 else 0)
      else 0 := fun h ↦ by
    by_cases hh : h = h₁
    · subst hh
      have hlt : h₀ < h ↔ costLevel c h₀ < c ij.1 ij.2 := by
        rw [← hh₁, (costLevel c).lt_iff_lt]
      simp [hh₁, hlt]
    · have hne : c ij.1 ij.2 ≠ costLevel c h := fun heq ↦ hh (huniq h heq.symm)
      simp [hh, hne]
  rw [Finset.sum_congr rfl fun h _ ↦ hcongr h]
  simp

private lemma sInf_benders_eq_dompOptVal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hp : 1 ≤ p)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → Prop)
    (hmem : ∀ theta x y, P theta x y → (x, y) ∈ pMedianIntSet p c)
    (hlb : ∀ {theta x y} (hP : P theta x y),
      dompCombObj c lam (openedFacilities y)
        (openedFacilities_nonempty (hmem theta x y hP) hp) ≤ theta)
    (hex : ∀ {x y} (hxy : (x, y) ∈ pMedianIntSet p c),
      P (dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp)) x y) :
    sInf {theta : ℝ | ∃ x y, P theta x y} = dompOptVal c lam p := by
  by_cases hpn : p ≤ n
  · obtain ⟨Y₀, hY₀, hcard₀, hopt₀, _⟩ := exists_dompComb_optimal c lam hp hpn
    let x₀ := canonicalAssign c Y₀ hY₀
    let y₀ := indicatorVec Y₀
    have hxy₀ := canonicalAssign_mem_pMedianIntSet c hY₀ hcard₀
    have hop₀ : openedFacilities y₀ = Y₀ := openedFacilities_indicatorVec Y₀
    have hcomb₀ : dompCombObj c lam (openedFacilities y₀) (openedFacilities_nonempty hxy₀ hp) =
        dompOptVal c lam p := by
      rw [← hopt₀]; simp only [dompCombObj_apply, allocCost_def, hop₀]
    have hmem₀ : dompOptVal c lam p ∈ {theta : ℝ | ∃ x y, P theta x y} := by
      refine ⟨x₀, y₀, ?_⟩
      rw [← hcomb₀]
      exact hex hxy₀
    have hlow : ∀ theta ∈ {theta : ℝ | ∃ x y, P theta x y}, dompOptVal c lam p ≤ theta := by
      rintro theta ⟨x, y, hP⟩
      exact (dompOptVal_le c lam (openedFacilities y)
        (openedFacilities_nonempty (hmem theta x y hP) hp)
        (card_openedFacilities_eq (hmem theta x y hP))).trans (hlb hP)
    exact le_antisymm (csInf_le ⟨dompOptVal c lam p, hlow⟩ hmem₀)
      (le_csInf ⟨dompOptVal c lam p, hmem₀⟩ hlow)
  · have hEmpty₁ : {theta : ℝ | ∃ x y, P theta x y} = ∅ := by
      ext theta; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, y, hP⟩
      have hcard := card_openedFacilities_eq (hmem theta x y hP)
      have hub : (openedFacilities y).card ≤ n := by
        simpa using Finset.card_le_univ (openedFacilities y)
      omega
    have hEmpty₂ :
        {z : ℝ | ∃ (Y : Finset (Fin n)) (hY : Y.Nonempty),
          Y.card = p ∧ z = dompCombObj c lam Y hY} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨Y, _, hcard, _⟩
      have hub : Y.card ≤ n := by simpa using Finset.card_le_univ Y
      omega
    rw [hEmpty₁, dompOptVal_def, hEmpty₂]

private lemma exists_benders_optimal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → Prop)
    (hmem : ∀ theta x y, P theta x y → (x, y) ∈ pMedianIntSet p c)
    (hlb : ∀ {theta x y} (hP : P theta x y),
      dompCombObj c lam (openedFacilities y)
        (openedFacilities_nonempty (hmem theta x y hP) hp1) ≤ theta)
    (hex : ∀ {x y} (hxy : (x, y) ∈ pMedianIntSet p c),
      P (dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp1)) x y) :
    ∃ (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
      (hY : (openedFacilities y).Nonempty),
      P theta x y ∧ (openedFacilities y).card = p ∧ theta = dompOptVal c lam p ∧
      dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam p ∧
      ∀ theta' x' y', P theta' x' y' → theta ≤ theta' := by
  obtain ⟨Y, hY, hcard, hopt, _⟩ := exists_dompComb_optimal c lam hp1 hpn
  let x := canonicalAssign c Y hY
  let y := indicatorVec Y
  have hxy := canonicalAssign_mem_pMedianIntSet c hY hcard
  have hop : openedFacilities y = Y := openedFacilities_indicatorVec Y
  let hY' := openedFacilities_nonempty hxy hp1
  have hcomb : dompCombObj c lam (openedFacilities y) hY' = dompOptVal c lam p := by
    rw [← hopt]; simp only [dompCombObj_apply, allocCost_def, hop]
  have hP0 : P (dompOptVal c lam p) x y := by rw [← hcomb]; exact hex hxy
  refine ⟨dompOptVal c lam p, x, y, hY', hP0, card_openedFacilities_eq hxy, rfl, hcomb, ?_⟩
  intro theta' x' y' hP'
  exact (dompOptVal_le c lam (openedFacilities y')
    (openedFacilities_nonempty (hmem theta' x' y' hP') hp1)
    (card_openedFacilities_eq (hmem theta' x' y' hP'))).trans (hlb hP')

/-! ### 2. Dual potentials and Benders cut formula for the row-indexed model -/

/-- Row dual potential `u^f_l = ∑_{1 ≤ k ≤ l} (λ_k - λ_{k-1}) c_{(f(k))}` in zero-based indexing
(`0 < k.val ∧ k ≤ l`). -/
noncomputable def uB1 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (l : Fin n) : ℝ :=
  ∑ k : Fin n with 0 < k.val ∧ k ≤ l,
    (lam k - lam ⟨k.val - 1, by omega⟩) * costLevel c (f k)

/-- Unapplied definitional equation for `uB1`. -/
lemma uB1_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) :
    uB1 c lam f = fun l ↦ ∑ k : Fin n with 0 < k.val ∧ k ≤ l,
      (lam k - lam ⟨k.val - 1, by omega⟩) * costLevel c (f k) := by rfl

/-- Pointwise evaluation of `uB1`. -/
@[simp, grind =]
lemma uB1_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (l : Fin n) :
    uB1 c lam f l = ∑ k : Fin n with 0 < k.val ∧ k ≤ l,
      (lam k - lam ⟨k.val - 1, by omega⟩) * costLevel c (f k) := by rfl

/-- At row `0`, `uB1 c lam f ⟨0, hn⟩ = 0`. -/
theorem uB1_zero {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (hn : 0 < n) :
    uB1 c lam f ⟨0, hn⟩ = 0 := by
  rw [uB1_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨hk0, hle⟩ := (Finset.mem_filter.mp hk).2
  rw [Fin.le_def] at hle; dsimp only at hle; omega

/-- Column dual potential `v^f_h = ∑_{f(k) < h} Δ_k^λ (c_{(h)} - c_{(f(k))})` for the row-indexed
Benders cut. -/
noncomputable def vB1 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (h : Fin (numPosCosts c + 1)) : ℝ :=
  ∑ k : Fin n with f k < h, vecDiff lam k * (costLevel c h - costLevel c (f k))

/-- Unapplied definitional equation for `vB1`. -/
lemma vB1_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) :
    vB1 c lam f = fun h ↦ ∑ k : Fin n with f k < h,
      vecDiff lam k * (costLevel c h - costLevel c (f k)) := by rfl

/-- Pointwise evaluation of `vB1`. -/
@[simp, grind =]
lemma vB1_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (h : Fin (numPosCosts c + 1)) :
    vB1 c lam f h = ∑ k : Fin n with f k < h,
      vecDiff lam k * (costLevel c h - costLevel c (f k)) := by rfl

/-- At cost level `0`, `vB1 c lam f 0 = 0`. -/
theorem vB1_zero {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) : vB1 c lam f 0 = 0 := by
  rw [vB1_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  exact absurd (Finset.mem_filter.mp hk).2 (not_lt_of_ge (Fin.zero_le _))

/-- Row potential `uB1 c lam f` coincides with `uFormula (staircaseCostMatrix c lam) f`. -/
theorem uB1_eq_uFormula {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (l : Fin n) :
    uB1 c lam f l = uFormula (staircaseCostMatrix c lam) f l := by
  rw [uB1_apply, uFormula_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [staircaseCostMatrix_apply]
  ring

/-- Column potential `vB1 c lam f` coincides with `vFormula (staircaseCostMatrix c lam) f hn`
whenever `f ⟨0, hn⟩ = 0`. -/
theorem vB1_eq_vFormula {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    {f : Fin n → Fin (numPosCosts c + 1)} {hn : 0 < n} (hf0 : f ⟨0, hn⟩ = 0)
    (h : Fin (numPosCosts c + 1)) :
    vB1 c lam f h = vFormula (staircaseCostMatrix c lam) f hn h := by
  rw [vB1_apply, vFormula_apply, staircaseCostMatrix_apply]
  simp only [Finset.sum_filter]
  have h0term : lam ⟨0, hn⟩ * costLevel c h =
      if f ⟨0, hn⟩ < h then
        vecDiff lam ⟨0, hn⟩ * (costLevel c h - costLevel c (f ⟨0, hn⟩))
      else 0 := by
    rw [hf0, costLevel_zero, vecDiff_zero, sub_zero]
    rcases Nat.eq_zero_or_pos h.val with hh0 | hhpos
    · have : h = 0 := Fin.ext hh0
      subst this; simp [costLevel_zero]
    · have hpos : (0 : Fin (numPosCosts c + 1)) < h := Fin.lt_def.mpr hhpos
      simp [hpos]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)), ← h0term]
  have h0rhs : ¬(0 < (⟨0, hn⟩ : Fin n).val ∧ f ⟨0, hn⟩ ≤ h) := by simp
  rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0rhs, zero_add]
  refine congrArg (lam ⟨0, hn⟩ * costLevel c h + ·)
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk0 : k.val ≠ 0 := fun hzero ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hzero)
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
  have hdiff : vecDiff lam k = lam k - lam ⟨k.val - 1, by omega⟩ := by
    rw [vecDiff_apply, dite_eq_right_iff.mpr fun h' ↦ absurd h' hk0]
  simp only [hkpos, true_and, staircaseCostMatrix_apply]
  rcases lt_trichotomy (f k) h with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt h',
      ite_eq_left_iff.mpr fun h' ↦ absurd hlt.le h', hdiff]; ring
  · have hnlt : ¬ f k < h := by rw [heq]; exact lt_irrefl _
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnlt,
      ite_eq_left_iff.mpr fun h' ↦ absurd heq.le h', heq]; ring
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hgt.not_gt,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hgt.not_ge]

/-- When `Antitone lam` and `f` maps `0` to `0`, `(uB1 c lam f, vB1 c lam f)` is dual feasible
for `staircaseCostMatrix c lam`. -/
theorem isTransportDualFeasible_uB1_vB1 {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : Antitone lam) {f : Fin n → Fin (numPosCosts c + 1)}
    (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = 0) :
    (staircaseCostMatrix c lam).IsTransportDualFeasible (uB1 c lam f) (vB1 c lam f) := by
  rw [Matrix.isTransportDualFeasible_iff]
  intro l h
  have hn : 0 < n := l.pos
  rw [uB1_eq_uFormula, vB1_eq_vFormula c lam (hf0 hn) h]
  exact Matrix.isTransportDualFeasible_iff.mp
    (isTransportDualFeasible_uFormula_vFormula (isMonge_staircaseCostMatrix c hlam) f hn) l h

/-- Closed-form right-hand side of the row-indexed Benders cut associated with `f`. -/
noncomputable def bendersCutB1 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin n, vecDiff lam k *
    (((n - k.val : ℕ) : ℝ) * costLevel c (f k) +
      ∑ ij : Fin n × Fin n with costLevel c (f k) < c ij.1 ij.2,
        (c ij.1 ij.2 - costLevel c (f k)) * x ij.1 ij.2)

/-- Unapplied definitional equation for `bendersCutB1`. -/
lemma bendersCutB1_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) :
    bendersCutB1 c lam f = fun x ↦ ∑ k : Fin n, vecDiff lam k *
      (((n - k.val : ℕ) : ℝ) * costLevel c (f k) +
        ∑ ij : Fin n × Fin n with costLevel c (f k) < c ij.1 ij.2,
          (c ij.1 ij.2 - costLevel c (f k)) * x ij.1 ij.2) := by rfl

/-- Pointwise evaluation of `bendersCutB1`. -/
@[simp, grind =]
lemma bendersCutB1_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin n → Fin (numPosCosts c + 1)) (x : Matrix (Fin n) (Fin n) ℝ) :
    bendersCutB1 c lam f x = ∑ k : Fin n, vecDiff lam k *
      (((n - k.val : ℕ) : ℝ) * costLevel c (f k) +
        ∑ ij : Fin n × Fin n with costLevel c (f k) < c ij.1 ij.2,
          (c ij.1 ij.2 - costLevel c (f k)) * x ij.1 ij.2) := by rfl

/-- Sum rearrangement identity for the row potentials `uB1`: whenever `f` maps `0` to `0`,
`∑ l, uB1 c lam f l = ∑ k, vecDiff lam k * ((n - k.val : ℕ) * costLevel c (f k))`. -/
theorem sum_uB1_eq {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    {f : Fin n → Fin (numPosCosts c + 1)} (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = 0) :
    ∑ l : Fin n, uB1 c lam f l =
      ∑ k : Fin n, vecDiff lam k * (((n - k.val : ℕ) : ℝ) * costLevel c (f k)) := by
  simp only [uB1_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k.val = 0
  · have hf0k : f k = 0 := (Fin.ext hk0 : k = ⟨0, k.pos⟩) ▸ hf0 k.pos
    simp [hk0, hf0k, costLevel_zero]
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hdiff : lam k - lam ⟨k.val - 1, by omega⟩ = vecDiff lam k := by
      rw [vecDiff_apply, dite_eq_right_iff.mpr fun h' ↦ absurd h' hk0]
    have hcongr : ∀ l : Fin n,
        (if 0 < k.val ∧ k ≤ l then
          (lam k - lam ⟨k.val - 1, by omega⟩) * costLevel c (f k)
         else 0) =
        if k ≤ l then vecDiff lam k * costLevel c (f k) else 0 := fun l ↦ by
      simp [hkpos, hdiff]
    rw [Finset.sum_congr rfl fun l _ ↦ hcongr l, ← Finset.sum_filter, Finset.sum_const,
      card_filter_le_fin k, nsmul_eq_mul]
    ring

/-- Sum rearrangement identity for the column potentials `vB1` weighted by `costLevelDemand`. -/
theorem sum_vB1_mul_costLevelDemand_eq {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) (f : Fin n → Fin (numPosCosts c + 1))
    (x : Matrix (Fin n) (Fin n) ℝ) :
    ∑ h : Fin (numPosCosts c + 1), vB1 c lam f h * costLevelDemand c x h =
      ∑ k : Fin n, vecDiff lam k *
        ∑ ij : Fin n × Fin n with costLevel c (f k) < c ij.1 ij.2,
          (c ij.1 ij.2 - costLevel c (f k)) * x ij.1 ij.2 := by
  simp only [vB1_apply, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∀ h : Fin (numPosCosts c + 1),
      (if f k < h then vecDiff lam k * (costLevel c h - costLevel c (f k)) else 0) *
          costLevelDemand c x h =
        vecDiff lam k *
          (if f k < h then
            (costLevel c h - costLevel c (f k)) * costLevelDemand c x h
           else 0) := fun h ↦ by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun h _ ↦ hcongr h, ← Finset.mul_sum, ← Finset.sum_filter,
    sum_filter_gt_mul_costLevelDemand hc x (f k) (fun t ↦ t - costLevel c (f k)),
    Finset.sum_filter]

/-- Benders cut evaluation equivalence: `staircaseBendersCut` at `(uB1 c lam f, vB1 c lam f)`
coincides with `bendersCutB1 c lam f x`. -/
theorem staircaseBendersCut_uB1_vB1 {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) {f : Fin n → Fin (numPosCosts c + 1)}
    (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = 0) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    staircaseBendersCut c (uB1 c lam f) (vB1 c lam f) (x, y) = bendersCutB1 c lam f x := by
  rw [staircaseBendersCut_apply, sum_uB1_eq c lam hf0, sum_vB1_mul_costLevelDemand_eq hc lam f x,
    ← Finset.sum_add_distrib, bendersCutB1_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Every `f` mapping `0` to `0` defines a valid Benders optimality cut for
`staircaseSubproblemVal c lam ∘ Prod.fst` on `pMedianIntSet p c` whenever `c ≥ 0` and
`Antitone lam`. -/
theorem isBendersCut_bendersCutB1 {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) {f : Fin n → Fin (numPosCosts c + 1)}
    (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = 0) :
    Optimization.IsBendersCut (pMedianIntSet p c)
      (staircaseSubproblemVal c lam ∘ Prod.fst) (fun xy ↦ bendersCutB1 c lam f xy.1) := by
  have hcut := isBendersCut_staircaseBendersCut (p := p) hc
    (isTransportDualFeasible_uB1_vB1 hlam hf0)
  rw [Optimization.isBendersCut_iff] at hcut ⊢
  intro xy hxy
  rw [← staircaseBendersCut_uB1_vB1 hc lam hf0 xy.1 xy.2]
  exact hcut xy hxy

/-- Valid cut lower bound: for any `(x, y) ∈ pMedianIntSet p c` (`1 ≤ p`, `c ≥ 0`,
`Antitone lam`) and any `f` mapping `0` to `0`, `bendersCutB1 c lam f x` bounds `dompCombObj`
from below. -/
theorem bendersCutB1_le_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) {f : Fin n → Fin (numPosCosts c + 1)}
    (hf0 : ∀ hn : 0 < n, f ⟨0, hn⟩ = 0) :
    bendersCutB1 c lam f x ≤
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  rw [← staircaseBendersCut_uB1_vB1 hc lam hf0 x y]
  exact staircaseBendersCut_le_dompCombObj hxy hp hc (isTransportDualFeasible_uB1_vB1 hlam hf0)

/-- At the northwest-corner row-start map `f* = nwRowStart (fun _ ↦ 1) (costLevelDemand c x)`,
`(uB1 c lam f*, vB1 c lam f*)` is dual-optimal for the staircase transportation subproblem. -/
theorem isTransportDualOptimal_uB1_vB1_nwRowStart {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    (staircaseCostMatrix c lam).IsTransportDualOptimal
      (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
      (uB1 c lam (nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (Nat.succ_pos (numPosCosts c))))
      (vB1 c lam (nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (Nat.succ_pos (numPosCosts c)))) := by
  have hn : 0 < n := pos_of_mem_pMedianIntSet hxy hp
  have hq : 0 < numPosCosts c + 1 := Nat.succ_pos (numPosCosts c)
  have hs : ∀ l : Fin n, 0 ≤ (1 : ℝ) := fun _ ↦ zero_le_one
  have hd := costLevelDemand_nonneg hxy
  have hmass := sum_ones_eq_sum_costLevelDemand hc hxy
  let fStar := nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) hq
  have hf0 : fStar ⟨0, hn⟩ = 0 := nwRowStart_zero _ _ hn hq
  have hu : uB1 c lam fStar =
      (dualForward (staircaseCostMatrix c lam) (fun _ ↦ 1) (costLevelDemand c x) hn hq).1 := by
    ext l
    rw [uB1_eq_uFormula, ← dualForward_fst_eq (staircaseCostMatrix c lam) hn hq hs hd hmass l]
  have hv : vB1 c lam fStar =
      (dualForward (staircaseCostMatrix c lam) (fun _ ↦ 1) (costLevelDemand c x) hn hq).2 := by
    ext h
    rw [vB1_eq_vFormula c lam hf0 h,
      ← dualForward_snd_eq (staircaseCostMatrix c lam) hn hq hs hd hmass h]
  rw [hu, hv]
  exact isTransportDualOptimal_dualForward hn hq hs hd hmass (isMonge_staircaseCostMatrix c hlam)

/-- Tight cut attainment: at `f* = nwRowStart (fun _ ↦ 1) (costLevelDemand c x)`,
`bendersCutB1 c lam f* x` attains `dompCombObj c lam (openedFacilities y)`. -/
theorem bendersCutB1_nwRowStart_eq_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    bendersCutB1 c lam
        (nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
          (Nat.succ_pos (numPosCosts c))) x =
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  have hq : 0 < numPosCosts c + 1 := Nat.succ_pos (numPosCosts c)
  have hf0 : ∀ hn : 0 < n,
      nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) hq ⟨0, hn⟩ = 0 :=
    fun hn ↦ nwRowStart_zero _ _ hn hq
  rw [← staircaseBendersCut_uB1_vB1 hc lam hf0 x y]
  exact staircaseBendersCut_eq_of_isTransportDualOptimal hxy hp hc hlam
    (isTransportDualOptimal_uB1_vB1_nwRowStart hxy hp hc hlam)

/-! ### 3. Exponential-sized formulation `(mDOMP_{sB1})` and validity -/

/-- Feasibility predicate for the row-indexed exponential-sized Benders formulation:
`(x, y) ∈ pMedianIntSet p c` and `theta` bounds `bendersCutB1 c lam f x` for all monotone
functions `f : Fin n → Fin (numPosCosts c + 1)` sending `0` to `0`. -/
def MDompSB1Feasible {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Prop :=
  (x, y) ∈ pMedianIntSet p c ∧
    ∀ f : {f : Fin n → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn : 0 < n, f ⟨0, hn⟩ = 0},
      bendersCutB1 c lam f.1 x ≤ theta

/-- Definitional equation for `MDompSB1Feasible`. -/
lemma mDompSB1Feasible_def {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    MDompSB1Feasible p c lam theta x y =
      ((x, y) ∈ pMedianIntSet p c ∧
        ∀ f : {f : Fin n → Fin (numPosCosts c + 1) //
            Monotone f ∧ ∀ hn : 0 < n, f ⟨0, hn⟩ = 0},
          bendersCutB1 c lam f.1 x ≤ theta) := by rfl

/-- Logical characterization of `MDompSB1Feasible`. -/
@[simp, grind =]
lemma mDompSB1Feasible_iff {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {theta : ℝ} {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    MDompSB1Feasible p c lam theta x y ↔
      (x, y) ∈ pMedianIntSet p c ∧
        ∀ f : {f : Fin n → Fin (numPosCosts c + 1) //
            Monotone f ∧ ∀ hn : 0 < n, f ⟨0, hn⟩ = 0},
          bendersCutB1 c lam f.1 x ≤ theta := by rfl

/-- Projection extracting `(x, y) ∈ pMedianIntSet p c` from `MDompSB1Feasible`. -/
theorem MDompSB1Feasible.mem_pMedianIntSet {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {theta : ℝ} {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hfeas : MDompSB1Feasible p c lam theta x y) :
    (x, y) ∈ pMedianIntSet p c := hfeas.1

/-- Canonical equivalence identifying bundled pointed-zero order homomorphisms
`{f : Fin n →o Fin (numPosCosts c + 1) // f ⟨0, hn⟩ = 0}` with the constraint index set of
`MDompSB1Feasible` when `0 < n`. -/
def mDompSB1IndexEquiv {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    {f : Fin n →o Fin (numPosCosts c + 1) // f ⟨0, hn⟩ = 0} ≃
      {f : Fin n → Fin (numPosCosts c + 1) // Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0} where
  toFun f := ⟨f.1, f.1.monotone, fun _ ↦ f.2⟩
  invFun f := ⟨⟨f.1, f.2.1⟩, f.2.2 hn⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unapplied definitional equation for `mDompSB1IndexEquiv`. -/
lemma mDompSB1IndexEquiv_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n →o Fin (numPosCosts c + 1) // f ⟨0, hn⟩ = 0}) :
    mDompSB1IndexEquiv c hn f = ⟨f.1, f.1.monotone, fun _ ↦ f.2⟩ := by rfl

/-- Underlying map of `mDompSB1IndexEquiv c hn f`. -/
@[simp, grind =]
lemma coe_mDompSB1IndexEquiv_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n →o Fin (numPosCosts c + 1) // f ⟨0, hn⟩ = 0}) :
    (mDompSB1IndexEquiv c hn f).1 = f.1 := by rfl

/-- Inverse evaluation of `mDompSB1IndexEquiv c hn`. -/
@[simp, grind =]
lemma mDompSB1IndexEquiv_symm_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (f : {f : Fin n → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn' : 0 < n, f ⟨0, hn'⟩ = 0}) :
    ((mDompSB1IndexEquiv c hn).symm f).1 = ⟨f.1, f.2.1⟩ := by rfl

/-- Every feasible solution `(theta, x, y)` of the row-indexed Benders model satisfies
`dompCombObj c lam (openedFacilities y) ≤ theta`. -/
theorem dompCombObj_le_of_mDompSB1Feasible {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta : ℝ} (hfeas : MDompSB1Feasible p c lam theta x y)
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    dompCombObj c lam (openedFacilities y)
        (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp) ≤ theta := by
  have hxy := hfeas.mem_pMedianIntSet
  have hq : 0 < numPosCosts c + 1 := Nat.succ_pos (numPosCosts c)
  let fStar : {f : Fin n → Fin (numPosCosts c + 1) //
      Monotone f ∧ ∀ hn : 0 < n, f ⟨0, hn⟩ = 0} :=
    ⟨nwRowStart (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) hq,
      nwRowStart_monotone hq (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy)
        (sum_ones_eq_sum_costLevelDemand hc hxy),
      fun hn ↦ nwRowStart_zero _ _ hn hq⟩
  rw [← bendersCutB1_nwRowStart_eq_dompCombObj hxy hp hc hlam]
  exact hfeas.2 fStar

/-- Every `(x, y) ∈ pMedianIntSet p c` extends with
`theta := dompCombObj c lam (openedFacilities y)` to a feasible solution of the row-indexed
Benders model. -/
theorem mDompSB1Feasible_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    MDompSB1Feasible p c lam
      (dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp)) x y :=
  ⟨hxy, fun f ↦ bendersCutB1_le_dompCombObj hxy hp hc hlam f.2.2⟩

/-- For `1 ≤ p`, `c ≥ 0`, and `Antitone lam`, the infimal objective value of the row-indexed
exponential Benders model equals `dompOptVal c lam p`. -/
theorem sInf_mDompSB1_eq_dompOptVal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    sInf {theta : ℝ | ∃ x y, MDompSB1Feasible p c lam theta x y} = dompOptVal c lam p :=
  sInf_benders_eq_dompOptVal hp (MDompSB1Feasible p c lam) (fun _ _ _ h ↦ h.mem_pMedianIntSet)
    (fun h ↦ dompCombObj_le_of_mDompSB1Feasible h hp hc hlam)
    (fun hxy ↦ mDompSB1Feasible_dompCombObj hxy hp hc hlam)

/-- For `1 ≤ p ≤ n`, `c ≥ 0`, and `Antitone lam`, the row-indexed exponential Benders model
attains its optimal value `dompOptVal c lam p`. -/
theorem exists_mDompSB1_optimal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    ∃ (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
      (hY : (openedFacilities y).Nonempty),
      MDompSB1Feasible p c lam theta x y ∧
      (openedFacilities y).card = p ∧
      theta = dompOptVal c lam p ∧
      dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam p ∧
      ∀ theta' x' y', MDompSB1Feasible p c lam theta' x' y' → theta ≤ theta' :=
  exists_benders_optimal hp1 hpn (MDompSB1Feasible p c lam) (fun _ _ _ h ↦ h.mem_pMedianIntSet)
    (fun h ↦ dompCombObj_le_of_mDompSB1Feasible h hp1 hc hlam)
    (fun hxy ↦ mDompSB1Feasible_dompCombObj hxy hp1 hc hlam)

/-- Validity of the row-indexed exponential-sized Benders formulation for DOMP with non-increasing
weights: exact infimal equality with `dompOptVal c lam p` and optimal attainment. -/
theorem transport_domp_formulation {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    sInf {theta : ℝ | ∃ x y, MDompSB1Feasible p c lam theta x y} = dompOptVal c lam p ∧
      (∃ (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
        (hY : (openedFacilities y).Nonempty),
        MDompSB1Feasible p c lam theta x y ∧
        (openedFacilities y).card = p ∧
        theta = dompOptVal c lam p ∧
        dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam p ∧
        ∀ theta' x' y', MDompSB1Feasible p c lam theta' x' y' → theta ≤ theta') :=
  ⟨sInf_mDompSB1_eq_dompOptVal hp1 hc hlam, exists_mDompSB1_optimal hp1 hpn hc hlam⟩

/-! ### 4. Dual potentials and Benders cut formula for the alternative column-indexed model -/

/-- Alternative row dual potential
`u^f_l = ∑_{k : f(k) < l} (λ_l - λ_{f(k)}) (c_{(k+1)} - c_{(k)})`. -/
noncomputable def uB2 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (l : Fin n) : ℝ :=
  ∑ k : Fin (numPosCosts c) with f k < l,
    (lam l - lam (f k)) * (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩)

/-- Unapplied definitional equation for `uB2`. -/
lemma uB2_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) :
    uB2 c lam f = fun l ↦ ∑ k : Fin (numPosCosts c) with f k < l,
      (lam l - lam (f k)) *
        (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) := by rfl

/-- Pointwise evaluation of `uB2`. -/
@[simp, grind =]
lemma uB2_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (l : Fin n) :
    uB2 c lam f l = ∑ k : Fin (numPosCosts c) with f k < l,
      (lam l - lam (f k)) *
        (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) := by rfl

/-- Alternative column dual potential
`v^f_h = ∑_{k < h} λ_{f(k)} (c_{(k+1)} - c_{(k)})`. -/
noncomputable def vB2 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (h : Fin (numPosCosts c + 1)) : ℝ :=
  ∑ k : Fin (numPosCosts c) with k.val < h.val,
    lam (f k) * (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩)

/-- Unapplied definitional equation for `vB2`. -/
lemma vB2_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) :
    vB2 c lam f = fun h ↦ ∑ k : Fin (numPosCosts c) with k.val < h.val,
      lam (f k) * (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) := by rfl

/-- Pointwise evaluation of `vB2`. -/
@[simp, grind =]
lemma vB2_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (h : Fin (numPosCosts c + 1)) :
    vB2 c lam f h = ∑ k : Fin (numPosCosts c) with k.val < h.val,
      lam (f k) * (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) := by rfl

/-- At cost level `0`, `vB2 c lam f 0 = 0`. -/
theorem vB2_zero {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) : vB2 c lam f 0 = 0 := by
  rw [vB2_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hlt : k.val < (0 : Fin (numPosCosts c + 1)).val := (Finset.mem_filter.mp hk).2
  simp at hlt

/-- Alternative row potential `uB2 c lam f` coincides with
`uAltFormula (staircaseCostMatrix c lam) f (Nat.succ_pos (numPosCosts c))`. -/
theorem uB2_eq_uAltFormula {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (l : Fin n) :
    uB2 c lam f l =
      uAltFormula (staircaseCostMatrix c lam) f (Nat.succ_pos (numPosCosts c)) l := by
  rw [uB2_apply, uAltFormula_apply, staircaseCostMatrix_apply]
  have h0 : lam l * costLevel c ⟨0, Nat.succ_pos (numPosCosts c)⟩ = 0 := by
    change lam l * costLevel c 0 = 0
    rw [costLevel_zero, mul_zero]
  rw [h0, zero_add]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [staircaseCostMatrix_apply]
  rcases lt_trichotomy (f k) l with hlt | heq | hgt
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt h',
      ite_eq_left_iff.mpr fun h' ↦ absurd hlt.le h']; ring
  · have hnlt : ¬ f k < l := by rw [heq]; exact lt_irrefl _
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnlt,
      ite_eq_left_iff.mpr fun h' ↦ absurd heq.le h', heq]; ring
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hgt.not_gt,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hgt.not_ge]

/-- Alternative column potential `vB2 c lam f` coincides with
`vAltFormula (staircaseCostMatrix c lam) f`. -/
theorem vB2_eq_vAltFormula {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (h : Fin (numPosCosts c + 1)) :
    vB2 c lam f h = vAltFormula (staircaseCostMatrix c lam) f h := by
  rw [vB2_apply, vAltFormula_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [staircaseCostMatrix_apply]
  ring

/-- When `Antitone lam`, `(uB2 c lam f, vB2 c lam f)` is dual feasible for
`staircaseCostMatrix c lam` for every `f : Fin (numPosCosts c) → Fin n`. -/
theorem isTransportDualFeasible_uB2_vB2 {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : Antitone lam) (f : Fin (numPosCosts c) → Fin n) :
    (staircaseCostMatrix c lam).IsTransportDualFeasible (uB2 c lam f) (vB2 c lam f) := by
  rw [Matrix.isTransportDualFeasible_iff]
  intro l h
  rw [uB2_eq_uAltFormula, vB2_eq_vAltFormula]
  exact Matrix.isTransportDualFeasible_iff.mp
    (isTransportDualFeasible_uAltFormula_vAltFormula
      (isMonge_staircaseCostMatrix c hlam) f (Nat.succ_pos (numPosCosts c))) l h

/-- Closed-form right-hand side of the alternative column-indexed Benders cut associated with
`f`. -/
noncomputable def bendersCutB2 {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin (numPosCosts c),
    (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) *
      ((∑ l : Fin n with f k < l, (lam l - lam (f k))) +
        lam (f k) * ∑ ij : Fin n × Fin n with costLevel c ⟨k.val, by omega⟩ < c ij.1 ij.2,
          x ij.1 ij.2)

/-- Unapplied definitional equation for `bendersCutB2`. -/
lemma bendersCutB2_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) :
    bendersCutB2 c lam f = fun x ↦ ∑ k : Fin (numPosCosts c),
      (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) *
        ((∑ l : Fin n with f k < l, (lam l - lam (f k))) +
          lam (f k) *
            ∑ ij : Fin n × Fin n with costLevel c ⟨k.val, by omega⟩ < c ij.1 ij.2,
              x ij.1 ij.2) := by rfl

/-- Pointwise evaluation of `bendersCutB2`. -/
@[simp, grind =]
lemma bendersCutB2_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) (x : Matrix (Fin n) (Fin n) ℝ) :
    bendersCutB2 c lam f x = ∑ k : Fin (numPosCosts c),
      (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) *
        ((∑ l : Fin n with f k < l, (lam l - lam (f k))) +
          lam (f k) *
            ∑ ij : Fin n × Fin n with costLevel c ⟨k.val, by omega⟩ < c ij.1 ij.2,
              x ij.1 ij.2) := by rfl

/-- Sum rearrangement identity for the alternative row potentials `uB2`. -/
theorem sum_uB2_eq {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (f : Fin (numPosCosts c) → Fin n) :
    ∑ l : Fin n, uB2 c lam f l =
      ∑ k : Fin (numPosCosts c),
        (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) *
          ∑ l : Fin n with f k < l, (lam l - lam (f k)) := by
  simp only [uB2_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∀ l : Fin n,
      (if f k < l then
        (lam l - lam (f k)) *
          (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩)
       else 0) =
      (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) *
        (if f k < l then lam l - lam (f k) else 0) := fun l ↦ by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun l _ ↦ hcongr l, ← Finset.mul_sum]

/-- Sum rearrangement identity for the alternative column potentials `vB2` weighted by
`costLevelDemand`. -/
theorem sum_vB2_mul_costLevelDemand_eq {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) (f : Fin (numPosCosts c) → Fin n)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    ∑ h : Fin (numPosCosts c + 1), vB2 c lam f h * costLevelDemand c x h =
      ∑ k : Fin (numPosCosts c),
        (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) *
          (lam (f k) *
            ∑ ij : Fin n × Fin n with costLevel c ⟨k.val, by omega⟩ < c ij.1 ij.2,
              x ij.1 ij.2) := by
  simp only [vB2_apply, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let h₀ : Fin (numPosCosts c + 1) := ⟨k.val, by omega⟩
  have hltIff : ∀ h : Fin (numPosCosts c + 1), h₀ < h ↔ k.val < h.val := fun h ↦ by
    simp [h₀, Fin.lt_def]
  have hcongr : ∀ h : Fin (numPosCosts c + 1),
      (if k.val < h.val then
        lam (f k) * (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩)
       else 0) * costLevelDemand c x h =
        (costLevel c ⟨k.val + 1, by omega⟩ - costLevel c ⟨k.val, by omega⟩) *
          (lam (f k) * if h₀ < h then (1 : ℝ) * costLevelDemand c x h else 0) := fun h ↦ by
    by_cases hk : k.val < h.val
    · have hh₀ : h₀ < h := (hltIff h).mpr hk
      simp only [hk, ↓reduceIte, hh₀]; ring
    · have nhh₀ : ¬ h₀ < h := fun hh ↦ hk ((hltIff h).mp hh)
      simp only [hk, ↓reduceIte, nhh₀, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun h _ ↦ hcongr h, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter]
  have htail := sum_filter_gt_mul_costLevelDemand hc x h₀ (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at htail ⊢
  rw [htail, Finset.sum_filter]

/-- Alternative Benders cut evaluation equivalence: `staircaseBendersCut` at
`(uB2 c lam f, vB2 c lam f)` coincides with `bendersCutB2 c lam f x`. -/
theorem staircaseBendersCut_uB2_vB2 {n : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (lam : Fin n → ℝ) (f : Fin (numPosCosts c) → Fin n)
    (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    staircaseBendersCut c (uB2 c lam f) (vB2 c lam f) (x, y) = bendersCutB2 c lam f x := by
  rw [staircaseBendersCut_apply, sum_uB2_eq, sum_vB2_mul_costLevelDemand_eq hc lam f x,
    ← Finset.sum_add_distrib, bendersCutB2_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Every `f : Fin (numPosCosts c) → Fin n` defines a valid Benders optimality cut for
`staircaseSubproblemVal c lam ∘ Prod.fst` on `pMedianIntSet p c` whenever `c ≥ 0` and
`Antitone lam`. -/
theorem isBendersCut_bendersCutB2 {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) (f : Fin (numPosCosts c) → Fin n) :
    Optimization.IsBendersCut (pMedianIntSet p c)
      (staircaseSubproblemVal c lam ∘ Prod.fst) (fun xy ↦ bendersCutB2 c lam f xy.1) := by
  have hcut := isBendersCut_staircaseBendersCut (p := p) hc
    (isTransportDualFeasible_uB2_vB2 hlam f)
  rw [Optimization.isBendersCut_iff] at hcut ⊢
  intro xy hxy
  rw [← staircaseBendersCut_uB2_vB2 hc lam f xy.1 xy.2]
  exact hcut xy hxy

/-- Valid cut lower bound for the alternative formulation: for any `(x, y) ∈ pMedianIntSet p c`
(`1 ≤ p`, `c ≥ 0`, `Antitone lam`) and any `f : Fin (numPosCosts c) → Fin n`,
`bendersCutB2 c lam f x` bounds `dompCombObj` from below. -/
theorem bendersCutB2_le_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) (f : Fin (numPosCosts c) → Fin n) :
    bendersCutB2 c lam f x ≤
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  rw [← staircaseBendersCut_uB2_vB2 hc lam f x y]
  exact staircaseBendersCut_le_dompCombObj hxy hp hc (isTransportDualFeasible_uB2_vB2 hlam f)

/-- At the northwest-corner column-end map
`f* := fun k ↦ nwColEnd (fun _ ↦ 1) (costLevelDemand c x) hn ⟨k.val, _⟩`,
`(uB2 c lam f*, vB2 c lam f*)` is dual-optimal for the staircase transportation subproblem. -/
theorem isTransportDualOptimal_uB2_vB2_nwColEnd {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    (staircaseCostMatrix c lam).IsTransportDualOptimal
      (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
      (uB2 c lam (fun k ↦ nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy hp) ⟨k.val, by omega⟩))
      (vB2 c lam (fun k ↦ nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy hp) ⟨k.val, by omega⟩)) := by
  have hn : 0 < n := pos_of_mem_pMedianIntSet hxy hp
  have hq : 0 < numPosCosts c + 1 := Nat.succ_pos (numPosCosts c)
  have hs : ∀ l : Fin n, 0 ≤ (1 : ℝ) := fun _ ↦ zero_le_one
  have hd := costLevelDemand_nonneg hxy
  have hmass := sum_ones_eq_sum_costLevelDemand hc hxy
  let fStar : Fin (numPosCosts c) → Fin n :=
    fun k ↦ nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) hn ⟨k.val, by omega⟩
  have hu : uB2 c lam fStar =
      (dualForwardWithInitV (staircaseCostMatrix c lam)
        (fun _ ↦ 1) (costLevelDemand c x) hn hq 0).1 := by
    ext l
    rw [uB2_eq_uAltFormula]
    exact (dualForwardInitV_fst_eq (staircaseCostMatrix c lam) hn hq hs hd hmass l).symm
  have hv : vB2 c lam fStar =
      (dualForwardWithInitV (staircaseCostMatrix c lam)
        (fun _ ↦ 1) (costLevelDemand c x) hn hq 0).2 := by
    ext h
    rw [vB2_eq_vAltFormula]
    exact (dualForwardInitV_snd_eq (staircaseCostMatrix c lam) hn hq hs hd hmass h).symm
  change (staircaseCostMatrix c lam).IsTransportDualOptimal
    (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) (uB2 c lam fStar) (vB2 c lam fStar)
  rw [hu, hv]
  exact (dualForwardInitV_zero_eq_dualForward_shift (staircaseCostMatrix c lam)
    hn hq hs hd hmass).2 (isMonge_staircaseCostMatrix c hlam)

/-- Tight cut attainment for the alternative formulation: at the northwest-corner column-end map
`f*`, `bendersCutB2 c lam f* x` attains `dompCombObj c lam (openedFacilities y)`. -/
theorem bendersCutB2_nwColEnd_eq_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    bendersCutB2 c lam (fun k ↦ nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy hp) ⟨k.val, by omega⟩) x =
      dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp) := by
  let fStar : Fin (numPosCosts c) → Fin n := fun k ↦
    nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x)
      (pos_of_mem_pMedianIntSet hxy hp) ⟨k.val, by omega⟩
  change bendersCutB2 c lam fStar x =
    dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp)
  rw [← staircaseBendersCut_uB2_vB2 hc lam fStar x y]
  exact staircaseBendersCut_eq_of_isTransportDualOptimal hxy hp hc hlam
    (isTransportDualOptimal_uB2_vB2_nwColEnd hxy hp hc hlam)

/-! ### 5. Exponential-sized alternative formulation `(mDOMP_{sB2})` and validity -/

/-- Feasibility predicate for the column-indexed exponential-sized Benders formulation:
`(x, y) ∈ pMedianIntSet p c` and `theta` bounds `bendersCutB2 c lam f x` for all monotone
functions `f : Fin (numPosCosts c) → Fin n`. -/
def MDompSB2Feasible {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Prop :=
  (x, y) ∈ pMedianIntSet p c ∧
    ∀ f : {f : Fin (numPosCosts c) → Fin n // Monotone f},
      bendersCutB2 c lam f.1 x ≤ theta

/-- Definitional equation for `MDompSB2Feasible`. -/
lemma mDompSB2Feasible_def {n : ℕ} (p : ℕ) (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    MDompSB2Feasible p c lam theta x y =
      ((x, y) ∈ pMedianIntSet p c ∧
        ∀ f : {f : Fin (numPosCosts c) → Fin n // Monotone f},
          bendersCutB2 c lam f.1 x ≤ theta) := by rfl

/-- Logical characterization of `MDompSB2Feasible`. -/
@[simp, grind =]
lemma mDompSB2Feasible_iff {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    {theta : ℝ} {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ} :
    MDompSB2Feasible p c lam theta x y ↔
      (x, y) ∈ pMedianIntSet p c ∧
        ∀ f : {f : Fin (numPosCosts c) → Fin n // Monotone f},
          bendersCutB2 c lam f.1 x ≤ theta := by rfl

/-- Projection extracting `(x, y) ∈ pMedianIntSet p c` from `MDompSB2Feasible`. -/
theorem MDompSB2Feasible.mem_pMedianIntSet {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {theta : ℝ} {x : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hfeas : MDompSB2Feasible p c lam theta x y) :
    (x, y) ∈ pMedianIntSet p c := hfeas.1

/-- Canonical equivalence identifying bundled monotone maps `Fin (numPosCosts c) →o Fin n` with
the constraint index set of `MDompSB2Feasible`. -/
noncomputable def mDompSB2IndexEquiv {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    (Fin (numPosCosts c) →o Fin n) ≃ {f : Fin (numPosCosts c) → Fin n // Monotone f} :=
  OrderHom.equivSubtypeMonotone

/-- Unapplied definitional equation for `mDompSB2IndexEquiv`. -/
lemma mDompSB2IndexEquiv_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin (numPosCosts c) →o Fin n) :
    mDompSB2IndexEquiv c f = OrderHom.equivSubtypeMonotone f := by rfl

/-- Coordinatewise forward evaluation of `mDompSB2IndexEquiv`. -/
@[simp, grind =]
lemma coe_mDompSB2IndexEquiv_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin (numPosCosts c) →o Fin n) :
    (mDompSB2IndexEquiv c f : Fin (numPosCosts c) → Fin n) = f :=
  OrderHom.coe_equivSubtypeMonotone_apply f

/-- Inverse evaluation of `mDompSB2IndexEquiv`. -/
@[simp, grind =]
lemma mDompSB2IndexEquiv_symm_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (f : {f : Fin (numPosCosts c) → Fin n // Monotone f}) :
    (mDompSB2IndexEquiv c).symm f = ⟨f.1, f.2⟩ :=
  OrderHom.equivSubtypeMonotone_symm_apply f

/-- Every feasible solution `(theta, x, y)` of the alternative Benders model satisfies
`dompCombObj c lam (openedFacilities y) ≤ theta`. -/
theorem dompCombObj_le_of_mDompSB2Feasible {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} {theta : ℝ} (hfeas : MDompSB2Feasible p c lam theta x y)
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    dompCombObj c lam (openedFacilities y)
        (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp) ≤ theta := by
  have hxy := hfeas.mem_pMedianIntSet
  have hn : 0 < n := pos_of_mem_pMedianIntSet hxy hp
  let fStar : {f : Fin (numPosCosts c) → Fin n // Monotone f} :=
    ⟨fun k ↦ nwColEnd (fun _ : Fin n ↦ (1 : ℝ)) (costLevelDemand c x) hn ⟨k.val, by omega⟩,
      fun _ _ hab ↦ nwColEnd_monotone hn (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy)
        (sum_ones_eq_sum_costLevelDemand hc hxy) (Fin.le_def.mpr hab)⟩
  rw [← bendersCutB2_nwColEnd_eq_dompCombObj hxy hp hc hlam]
  exact hfeas.2 fStar

/-- Every `(x, y) ∈ pMedianIntSet p c` extends with
`theta := dompCombObj c lam (openedFacilities y)` to a feasible solution of the alternative
Benders model. -/
theorem mDompSB2Feasible_dompCombObj {n p : ℕ} {c x : Matrix (Fin n) (Fin n) ℝ}
    {lam y : Fin n → ℝ} (hxy : (x, y) ∈ pMedianIntSet p c) (hp : 1 ≤ p)
    (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    MDompSB2Feasible p c lam
      (dompCombObj c lam (openedFacilities y) (openedFacilities_nonempty hxy hp)) x y :=
  ⟨hxy, fun f ↦ bendersCutB2_le_dompCombObj hxy hp hc hlam f.1⟩

/-- For `1 ≤ p`, `c ≥ 0`, and `Antitone lam`, the infimal objective value of the alternative
exponential Benders model equals `dompOptVal c lam p`. -/
theorem sInf_mDompSB2_eq_dompOptVal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    sInf {theta : ℝ | ∃ x y, MDompSB2Feasible p c lam theta x y} = dompOptVal c lam p :=
  sInf_benders_eq_dompOptVal hp (MDompSB2Feasible p c lam) (fun _ _ _ h ↦ h.mem_pMedianIntSet)
    (fun h ↦ dompCombObj_le_of_mDompSB2Feasible h hp hc hlam)
    (fun hxy ↦ mDompSB2Feasible_dompCombObj hxy hp hc hlam)

/-- For `1 ≤ p ≤ n`, `c ≥ 0`, and `Antitone lam`, the alternative exponential Benders model
attains its optimal value `dompOptVal c lam p`. -/
theorem exists_mDompSB2_optimal {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hp1 : 1 ≤ p) (hpn : p ≤ n) (hc : ∀ i j, 0 ≤ c i j) (hlam : Antitone lam) :
    ∃ (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
      (hY : (openedFacilities y).Nonempty),
      MDompSB2Feasible p c lam theta x y ∧
      (openedFacilities y).card = p ∧
      theta = dompOptVal c lam p ∧
      dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam p ∧
      ∀ theta' x' y', MDompSB2Feasible p c lam theta' x' y' → theta ≤ theta' :=
  exists_benders_optimal hp1 hpn (MDompSB2Feasible p c lam) (fun _ _ _ h ↦ h.mem_pMedianIntSet)
    (fun h ↦ dompCombObj_le_of_mDompSB2Feasible h hp1 hc hlam)
    (fun hxy ↦ mDompSB2Feasible_dompCombObj hxy hp1 hc hlam)

/-- Validity of the alternative column-indexed exponential-sized Benders formulation for DOMP with
non-increasing weights: exact infimal equality with `dompOptVal c lam p` and optimal
attainment. -/
theorem transport_domp_formulation_alternative {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hp1 : 1 ≤ p) (hpn : p ≤ n) (hc : ∀ i j, 0 ≤ c i j)
    (hlam : Antitone lam) :
    sInf {theta : ℝ | ∃ x y, MDompSB2Feasible p c lam theta x y} = dompOptVal c lam p ∧
      (∃ (theta : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
        (hY : (openedFacilities y).Nonempty),
        MDompSB2Feasible p c lam theta x y ∧
        (openedFacilities y).card = p ∧
        theta = dompOptVal c lam p ∧
        dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam p ∧
        ∀ theta' x' y', MDompSB2Feasible p c lam theta' x' y' → theta ≤ theta') :=
  ⟨sInf_mDompSB2_eq_dompOptVal hp1 hc hlam, exists_mDompSB2_optimal hp1 hpn hc hlam⟩

/-! ### 6. Non-degenerate `n = 3, p = 2` joint feasibility and optimality witness -/

private lemma witness_fin3_pair_eq_cases (Y : Finset (Fin 3)) (hcard : Y.card = 2) :
    Y = ({0, 1} : Finset (Fin 3)) ∨ Y = ({0, 2} : Finset (Fin 3)) ∨
      Y = ({1, 2} : Finset (Fin 3)) := by
  have hmem : Y ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Y, hcard⟩
  have hlist : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
  rw [hlist] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Non-degenerate `n = 3, p = 2` witness with positive cost levels `0 < numPosCosts c` and
mixed-sign strictly antitone weights `lam`, jointly inhabiting `MDompSB1Feasible` and
`MDompSB2Feasible` at `dompOptVal c lam 2 = -2`, together with tight optimal dual potentials and
valid Benders cuts for both exponential formulations. -/
theorem exists_mDompSB1_mDompSB2_witness :
    ∃ (c : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ) (theta : ℝ)
      (x : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) (hY : (openedFacilities y).Nonempty)
      (f₁ : {f : Fin 3 → Fin (numPosCosts c + 1) //
        Monotone f ∧ ∀ hn : 0 < 3, f ⟨0, hn⟩ = 0})
      (f₂ : {f : Fin (numPosCosts c) → Fin 3 // Monotone f}),
      (∀ i j, 0 ≤ c i j) ∧ 0 < numPosCosts c ∧ Antitone lam ∧ 0 < lam 0 ∧ lam 2 < 0 ∧
        MDompSB1Feasible 2 c lam theta x y ∧
        MDompSB2Feasible 2 c lam theta x y ∧
        (openedFacilities y).card = 2 ∧
        theta = dompOptVal c lam 2 ∧
        dompCombObj c lam (openedFacilities y) hY = dompOptVal c lam 2 ∧
        dompOptVal c lam 2 = -2 ∧
        (staircaseCostMatrix c lam).IsTransportDualOptimal
          (fun _ : Fin 3 ↦ (1 : ℝ)) (costLevelDemand c x) (uB1 c lam f₁.1) (vB1 c lam f₁.1) ∧
        (staircaseCostMatrix c lam).IsTransportDualOptimal
          (fun _ : Fin 3 ↦ (1 : ℝ)) (costLevelDemand c x) (uB2 c lam f₂.1) (vB2 c lam f₂.1) ∧
        bendersCutB1 c lam f₁.1 x = theta ∧
        bendersCutB2 c lam f₂.1 x = theta := by
  let c : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ℝ) else ((i.val + j.val : ℕ) : ℝ)
  let lam : Fin 3 → ℝ := fun i ↦ (3 : ℝ) - 2 * (i.val : ℝ)
  have hc : ∀ i j : Fin 3, 0 ≤ c i j := fun i j ↦ by dsimp [c]; split_ifs <;> positivity
  have hnumPos : 0 < numPosCosts c := by
    rw [numPosCosts_def, Finset.card_pos]
    exact ⟨1, mem_posCostFinset_iff.mpr ⟨⟨0, 1, by simp [c]⟩, zero_lt_one⟩⟩
  have hlam : Antitone lam := fun a b hab ↦ by
    dsimp [lam]; linarith [show (a.val : ℝ) ≤ (b.val : ℝ) from by exact_mod_cast hab]
  have hY01_ne : ({0, 1} : Finset (Fin 3)).Nonempty := Finset.insert_nonempty 0 {1}
  have ha01 : allocCost c {0, 1} hY01_ne = fun i : Fin 3 ↦ if i = 2 then (2 : ℝ) else 0 := by
    ext i; fin_cases i <;> simp [allocCost_apply, c]
  have hobj01 : dompCombObj c lam {0, 1} hY01_ne = -2 := by
    have hmon : Monotone (fun i : Fin 3 ↦ if i = 2 then (2 : ℝ) else 0) := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    rw [dompCombObj_apply, ha01, orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_three]
    norm_num [lam]
  have hopt_val : dompOptVal c lam 2 = -2 := by
    refine le_antisymm ((dompOptVal_le c lam {0, 1} hY01_ne (by decide)).trans_eq hobj01) ?_
    refine le_dompOptVal c lam (by decide) (by decide) fun Y hY hcard ↦ ?_
    rcases witness_fin3_pair_eq_cases Y hcard with rfl | rfl | rfl
    · linarith [hobj01]
    · have ha02 : allocCost c {0, 2} hY = fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 0 := by
        ext i; fin_cases i <;> simp [allocCost_apply, c]
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hmon : Monotone ((fun i : Fin 3 ↦ if i = 1 then (1 : ℝ) else 0) ∘ σ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [σ, Equiv.swap_apply_def] at hab ⊢
      rw [dompCombObj_apply, ha02, ← orderedMedianFun_comp_perm lam _ σ,
        orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_three]
      simp only [Function.comp_apply, σ, Equiv.swap_apply_def, lam]
      norm_num
    · have ha12 : allocCost c {1, 2} hY = fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0 := by
        ext i; fin_cases i <;> simp [allocCost_apply, c] <;> norm_num
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      have hmon : Monotone ((fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0) ∘ σ) := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [σ, Equiv.swap_apply_def] at hab ⊢
      rw [dompCombObj_apply, ha12, ← orderedMedianFun_comp_perm lam _ σ,
        orderedMedianFun_of_monotone lam hmon, Fin.sum_univ_three]
      simp only [Function.comp_apply, σ, Equiv.swap_apply_def, lam]
      norm_num
  obtain ⟨theta, x, y, hY, hfeas1, hcardY, htheta, hcomb, _⟩ :=
    exists_mDompSB1_optimal (c := c) (lam := lam) (p := 2) (by decide) (by decide) hc hlam
  have hxy := hfeas1.mem_pMedianIntSet
  have hfeas2 : MDompSB2Feasible 2 c lam theta x y := by
    rw [htheta, ← hcomb]; exact mDompSB2Feasible_dompCombObj hxy (by decide) hc hlam
  have hq : 0 < numPosCosts c + 1 := Nat.succ_pos (numPosCosts c)
  let f₁ : {f : Fin 3 → Fin (numPosCosts c + 1) // Monotone f ∧ ∀ hn : 0 < 3, f ⟨0, hn⟩ = 0} :=
    ⟨nwRowStart (fun _ : Fin 3 ↦ (1 : ℝ)) (costLevelDemand c x) hq,
      nwRowStart_monotone hq (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy)
        (sum_ones_eq_sum_costLevelDemand hc hxy),
      fun hn ↦ nwRowStart_zero _ _ hn hq⟩
  let f₂ : {f : Fin (numPosCosts c) → Fin 3 // Monotone f} :=
    ⟨fun k ↦ nwColEnd (fun _ : Fin 3 ↦ (1 : ℝ)) (costLevelDemand c x)
        (pos_of_mem_pMedianIntSet hxy (by decide)) ⟨k.val, by omega⟩,
      fun _ _ hab ↦ nwColEnd_monotone (pos_of_mem_pMedianIntSet hxy (by decide))
        (fun _ ↦ zero_le_one) (costLevelDemand_nonneg hxy)
        (sum_ones_eq_sum_costLevelDemand hc hxy) (Fin.le_def.mpr hab)⟩
  have hcut1 : bendersCutB1 c lam f₁.1 x = theta := by
    rw [htheta, ← hcomb]; exact bendersCutB1_nwRowStart_eq_dompCombObj hxy (by decide) hc hlam
  have hcut2 : bendersCutB2 c lam f₂.1 x = theta := by
    rw [htheta, ← hcomb]; exact bendersCutB2_nwColEnd_eq_dompCombObj hxy (by decide) hc hlam
  exact ⟨c, lam, theta, x, y, hY, f₁, f₂, hc, hnumPos, hlam, by norm_num [lam],
    by norm_num [lam], hfeas1, hfeas2, hcardY, htheta, hcomb, hopt_val,
    isTransportDualOptimal_uB1_vB1_nwRowStart hxy (by decide) hc hlam,
    isTransportDualOptimal_uB2_vB2_nwColEnd hxy (by decide) hc hlam, hcut1, hcut2⟩

end Papers.arxiv_2602_15151
