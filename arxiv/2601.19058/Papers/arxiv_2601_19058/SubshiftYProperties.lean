module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19058.SubshiftY

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Orbit Structure and Polynomial Word Complexity of the Subshift $(Y, \sigma)$

This module formalizes Section 3 (`\label{const}`, Lemmas `\label{4.1}`--`\label{4.2}`,
Theorem `\label{Y}`) and Lemma `\label{exist1}` of Arantha Ranu, *Failure of the Gibbs
inequality for continuous potentials* (`arXiv:2601.19058`):

1. **Lemma 3.1 (`\label{4.1}`)**: `exists_shift_mem_cyl_alpha_beta_pow`.
2. **Lemma 3.2 (`\label{4.2}`)**: `mem_range_codingMap_of_no_beta_tails`.
3. **Theorem 3.3 (`\label{Y}`)**: `mem_subshiftY_trichotomy` (trichotomy for $y \in Y$).
4. **Lemma 5.1 (`\label{exist1}`)**: `subshiftLanguage` and `card_subshiftLanguage_le`
   ($|\mathcal{L}_d(Y)| \le 2(d + 1)^3$).

## Main declarations

- `Papers.«arxiv-2601.19058».subshiftLanguage`,
  `Papers.«arxiv-2601.19058».exists_shift_mem_cyl_alpha_beta_pow`,
  `Papers.«arxiv-2601.19058».mem_range_codingMap_of_no_beta_tails`,
  `Papers.«arxiv-2601.19058».mem_subshiftY_trichotomy`,
  `Papers.«arxiv-2601.19058».card_subshiftLanguage_le`.

## Source correspondence

Corresponds to Section 3 (`\label{const}`, Lemmas `\label{4.1}`--`\label{4.2}`,
Theorem `\label{Y}`) and Lemma `\label{exist1}` of `main.tex`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-! ### 3. Structure of `Y` (Lemmas `4.1`, `4.2`, Theorem `Y`) and Word Complexity -/

/-- **Lemma 3.1 (`\label{4.1}`)**: If $l \ge 5$ and $y \in Y$ does not end in $\overline{\beta}$
(i.e. $\forall i > 0, (y)_i^\infty \ne \overline{\beta}$), then there exists $K \in \mathbb{N}$ such
that $(\sigma^K(y))_{-1} = \alpha$ and $(\sigma^K(y))_0 = \dots = (\sigma^K(y))_{l-1} = \beta$. -/
theorem exists_shift_mem_cyl_alpha_beta_pow {l : ℕ} (hl : 5 ≤ l) {y : FullShiftSpace}
    (hy : y ∈ subshiftY.carrier) (hnot_right : ∀ i : ℕ, 0 < i → ∃ k ≥ i, y (k : ℤ) = false) :
    ∃ K : ℕ, (fullShiftMap^[K]) y (-1) = false ∧
      ∀ j < l, (fullShiftMap^[K]) y (j : ℤ) = true := by
  obtain ⟨q, hq_pos, hyq⟩ := hnot_right 1 zero_lt_one
  let yTilde := (fullShiftMap^[q]) y
  have hyTilde_mem : yTilde ∈ subshiftY.carrier := by
    dsimp only [yTilde]
    clear hyq
    induction q with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact mapsTo_fullShiftMap_subshiftY hy
      · rw [Function.iterate_succ_apply']
        exact mapsTo_fullShiftMap_subshiftY (ih (by omega))
  have hyTilde0 : yTilde 0 = false := by
    simp only [yTilde, fullShiftMap_iterate_apply, zero_add]
    exact hyq
  have hex_seq : ∀ n : ℕ, ∃ x : OdometerSpace,
      ∀ k : ℤ, |k| ≤ (n : ℤ) → codingMap x k = yTilde k := by
    intro n
    rw [carrier_subshiftY, mem_closure_iff] at hyTilde_mem
    let U : Set FullShiftSpace := {z | ∀ k : ℤ, |k| ≤ (n : ℤ) → z k = yTilde k}
    have hU_open : IsOpen U := by
      have hU_eq : U = cylinder (Finset.Icc (-(n : ℤ)) (n : ℤ)) yTilde := by
        ext z; simp only [U, SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_Icc, abs_le,
          Set.mem_ofPred_eq]
      rw [hU_eq]; exact isOpen_cylinder _ _
    obtain ⟨_, hmemU, x, rfl⟩ := hyTilde_mem U hU_open fun _ _ ↦ rfl
    exact ⟨x, hmemU⟩
  choose xSeq hxSeq using hex_seq
  have hex_k : ∀ n : ℕ, ∃ k < 2 ^ l, (odometerMap^[k]) (xSeq n) ∈ zeroCyl l := fun n ↦ by
    simpa [zeroCyl_def] using PiNat.exists_lt_two_pow_odometer_iterate_mem_wordCylinder
      (xSeq n) (List.replicate l false)
  choose kSeq hkSeq_lt hkSeq_cyl using hex_k
  have hkSeq_pos : ∀ n ≥ 1, 0 < kSeq n := by
    intro n hn
    by_contra h0
    have hk0 : kSeq n = 0 := by omega
    have hx0_cyl : xSeq n ∈ zeroCyl l := by simpa [hk0] using hkSeq_cyl n
    have hx0_bit : codingMap (xSeq n) 0 = true := by
      rw [codingMap_apply, zpow_zero, codingBit_eq_true_iff]
      exact Set.mem_iUnion₂.mpr ⟨l, hl, mem_odometerBlock_iff.mpr ⟨0, by omega, hx0_cyl⟩⟩
    have hmatch0 := hxSeq n 0 (by simp)
    rw [hx0_bit, hyTilde0] at hmatch0
    simp at hmatch0
  obtain ⟨p, hinf⟩ := Finite.exists_infinite_fiber (fun m : ℕ ↦
    (⟨kSeq (m + 1), hkSeq_lt (m + 1)⟩ : Fin (2 ^ l)))
  have hinf_set : Set.Infinite ((fun m : ℕ ↦
      (⟨kSeq (m + 1), hkSeq_lt (m + 1)⟩ : Fin (2 ^ l))) ⁻¹' {p}) :=
    Set.infinite_coe_iff.mp hinf
  have hp_lt : p.1 < 2 ^ l := p.2
  have hp_pos : 0 < p.1 := by
    obtain ⟨m, hm⟩ := hinf_set.nonempty
    have := congrArg Fin.val hm
    dsimp only at this
    rw [← this]
    exact hkSeq_pos (m + 1) (by omega)
  have hyTilde_ones : ∀ j < l, (fullShiftMap^[p.1]) yTilde (j : ℤ) = true := by
    intro j hj
    let M : ℕ := p.1 + l + 1
    have hunb := Set.infinite_iff_exists_gt.mp hinf_set M
    obtain ⟨m, hm_eq, hm_gt⟩ := hunb
    have hkp : kSeq (m + 1) = p.1 := congrArg Fin.val hm_eq
    have hx_cyl : (odometerMap^[p.1]) (xSeq (m + 1)) ∈ zeroCyl l := hkp ▸ hkSeq_cyl (m + 1)
    have hbit_true : codingMap (xSeq (m + 1)) ((p.1 + j : ℕ) : ℤ) = true := by
      rw [codingMap_apply_nat, codingBit_eq_true_iff]
      refine Set.mem_iUnion₂.mpr ⟨l, hl, mem_odometerBlock_iff.mpr ⟨j, hj, ?_⟩⟩
      have hstep : (odometerMap.symm^[j]) ((odometerMap^[p.1 + j]) (xSeq (m + 1))) =
          (odometerMap^[p.1]) (xSeq (m + 1)) := by
        rw [add_comm p.1 j, Function.iterate_add_apply, odometerMap_symm_iterate_iterate]
      rwa [hstep]
    have habs : |((p.1 + j : ℕ) : ℤ)| = ((p.1 + j : ℕ) : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
    have hmatch := hxSeq (m + 1) ((p.1 + j : ℕ) : ℤ) (by omega)
    rw [fullShiftMap_iterate_apply]
    have hidx : (j : ℤ) + (p.1 : ℤ) = ((p.1 + j : ℕ) : ℤ) := by omega
    rw [hidx, ← hmatch, hbit_true]
  have hqp_ones : ∀ j < l, y ((q + p.1 + j : ℕ) : ℤ) = true := by
    intro j hj
    have h := hyTilde_ones j hj
    simp only [yTilde, fullShiftMap_iterate_apply] at h
    have hidx : (j : ℤ) + (p.1 : ℤ) + (q : ℤ) = ((q + p.1 + j : ℕ) : ℤ) := by omega
    rwa [hidx] at h
  let S_false := (Finset.range (q + p.1)).filter fun r : ℕ ↦ y (r : ℤ) = false
  have hS_ne : S_false.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hyq⟩⟩
  let r := S_false.max' hS_ne
  have hr_mem := Finset.mem_filter.mp (S_false.max'_mem hS_ne)
  have hr_lt : r < q + p.1 := Finset.mem_range.mp hr_mem.1
  have hyr : y (r : ℤ) = false := hr_mem.2
  refine ⟨r + 1, ?_, ?_⟩
  · rw [fullShiftMap_iterate_apply]
    have hidx : (-1 : ℤ) + ((r + 1 : ℕ) : ℤ) = (r : ℤ) := by omega
    rw [hidx, hyr]
  · intro j hj
    rw [fullShiftMap_iterate_apply]
    have hidx : (j : ℤ) + ((r + 1 : ℕ) : ℤ) = ((r + 1 + j : ℕ) : ℤ) := by omega
    rw [hidx]
    by_cases hlt_qp : r + 1 + j < q + p.1
    · by_contra hnot_true
      have hfalse : y ((r + 1 + j : ℕ) : ℤ) = false := by
        cases h : y ((r + 1 + j : ℕ) : ℤ) <;> simp_all
      have hmem_S : r + 1 + j ∈ S_false :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_qp, hfalse⟩
      have hle_max := S_false.le_max' (r + 1 + j) hmem_S
      omega
    · push Not at hlt_qp
      have hdiff : r + 1 + j - (q + p.1) < l := by omega
      have heq_idx : r + 1 + j = q + p.1 + (r + 1 + j - (q + p.1)) := by omega
      rw [heq_idx]
      exact hqp_ones _ hdiff

/-- **Lemma 3.2 (`\label{4.2}`)**: If $y \in Y$ has neither an infinite right $\beta$-tail nor an
infinite left $\beta$-tail, then $y \in \Phi(X)$. -/
theorem mem_range_codingMap_of_no_beta_tails {y : FullShiftSpace} (hy : y ∈ subshiftY.carrier)
    (_hnot_right : ∀ i : ℕ, 0 < i → ∃ k ≥ i, y (k : ℤ) = false)
    (hnot_left : ∀ j : ℕ, 0 < j → ∃ k ≥ j, y (-(k : ℤ)) = false) :
    y ∈ Set.range codingMap := by
  have hzpow_shift : ∀ (k : ℤ) (z : FullShiftSpace) (q : ℤ),
      (fullShiftMap.toEquiv ^ k) z q = z (q + k) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro z q; simp
    | succ m ih =>
      intro z q
      rw [zpow_add, zpow_one]
      change (fullShiftMap.toEquiv ^ (m : ℤ)) (fullShiftMap z) q = z (q + ((m : ℤ) + 1))
      rw [ih, fullShiftMap_apply]
      exact congrArg z (by omega)
    | pred m ih =>
      intro z q
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      change (fullShiftMap.toEquiv ^ (-(m : ℤ))) (fullShiftMap.symm z) q = z (q + (-(m : ℤ) + -1))
      rw [ih, fullShiftMap_symm_apply]
      exact congrArg z (by omega)
  have hex_seq : ∀ n : ℕ, ∃ x : OdometerSpace,
      ∀ k : ℤ, |k| ≤ (n : ℤ) → codingMap x k = y k := by
    intro n
    rw [carrier_subshiftY, mem_closure_iff] at hy
    let U : Set FullShiftSpace := {z | ∀ k : ℤ, |k| ≤ (n : ℤ) → z k = y k}
    have hU_open : IsOpen U := by
      have hU_eq : U = cylinder (Finset.Icc (-(n : ℤ)) (n : ℤ)) y := by
        ext z; simp only [U, SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_Icc, abs_le,
          Set.mem_ofPred_eq]
      rw [hU_eq]; exact isOpen_cylinder _ _
    obtain ⟨_, hmemU, x, rfl⟩ := hy U hU_open fun _ _ ↦ rfl
    exact ⟨x, hmemU⟩
  choose xTilde hxTilde using hex_seq
  obtain ⟨x, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq
    (fun n : ℕ ↦ Set.mem_univ (xTilde n))
  let xSeq : ℕ → OdometerSpace := fun k ↦ xTilde (φ k)
  have hφ_ge : ∀ k : ℕ, k ≤ φ k := hφ_mono.id_le
  have hcod_lim : ∀ p : ℤ, ∀ᶠ k in atTop, codingMap (xSeq k) p = y p := by
    intro p
    filter_upwards [Filter.eventually_ge_atTop p.natAbs] with k hk
    have hpk : |p| ≤ (k : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    exact hxTilde (φ k) p (by have := hφ_ge k; omega)
  refine ⟨x, funext fun p ↦ ?_⟩
  let xp := (odometerMap.toEquiv ^ p) x
  let xSeq_p : ℕ → OdometerSpace := fun k ↦ (odometerMap.toEquiv ^ p) (xSeq k)
  let yp := (fullShiftMap.toEquiv ^ p) y
  have hpow_cont : Continuous ⇑(odometerMap.toEquiv ^ p) := by
    induction p using Int.induction_on with
    | zero => simpa using continuous_id
    | succ m ih =>
      rw [zpow_add, zpow_one]
      exact ih.comp odometerMap.continuous
    | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      exact ih.comp odometerMap.symm.continuous
  have hxp_lim : Tendsto xSeq_p atTop (𝓝 xp) :=
    (hpow_cont.tendsto x).comp hφ_lim
  have hcod_xp : ∀ q : ℤ, ∀ᶠ k in atTop, codingMap (xSeq_p k) q = yp q := by
    intro q
    have hidx : yp q = y (q + p) := hzpow_shift p y q
    have hcod_idx : ∀ k : ℕ, codingMap (xSeq_p k) q = codingMap (xSeq k) (q + p) := by
      intro k
      simp only [xSeq_p, codingMap_apply]
      congr 1
      change ((odometerMap.toEquiv ^ q) * (odometerMap.toEquiv ^ p)) (xSeq k) =
        (odometerMap.toEquiv ^ (q + p)) (xSeq k)
      rw [← zpow_add]
    simp_rw [hcod_idx, hidx]
    exact hcod_lim (q + p)
  have hgoal_eq : codingMap x p = codingMap xp 0 := by
    simp [xp, codingMap_apply]
  have hyp0 : yp 0 = y p := by simpa using hzpow_shift p y 0
  rw [hgoal_eq, ← hyp0]
  cases hyp : yp 0 with
  | false =>
    rw [codingMap_apply, zpow_zero, codingBit_eq_false_iff]
    have hev : ∀ᶠ k in atTop, xSeq_p k ∈ odometerTargetᶜ := by
      filter_upwards [hcod_xp 0] with k hk
      rw [hyp] at hk
      rw [codingMap_apply, zpow_zero, codingBit_eq_false_iff] at hk
      exact hk
    exact isOpen_odometerTarget.isClosed_compl.mem_of_tendsto hxp_lim hev
  | true =>
    rw [codingMap_apply, zpow_zero, codingBit_eq_true_iff]
    obtain ⟨m_l, hm_l_ge, hy_neg⟩ := hnot_left (p.natAbs + 1) (by omega)
    let l : ℕ := (p + (m_l : ℤ)).toNat
    have hl_pos : 0 < l := by omega
    have hpl_eq : p - (l : ℤ) = -(m_l : ℤ) := by omega
    have hyp_neg_l : yp (-(l : ℤ)) = false := by
      have h1 : yp (-(l : ℤ)) = y (-(l : ℤ) + p) := hzpow_shift p y (-(l : ℤ))
      rw [h1, show -(l : ℤ) + p = p - (l : ℤ) by omega, hpl_eq, hy_neg]
    let m₀ : ℕ := max 5 l
    have hev_approx : ∀ᶠ k in atTop, xSeq_p k ∈ odometerApprox m₀ := by
      filter_upwards [hcod_xp 0, hcod_xp (-(l : ℤ))] with k hk0 hkl
      rw [hyp, codingMap_apply, zpow_zero, codingBit_eq_true_iff] at hk0
      rw [hyp_neg_l, codingMap_apply_neg_nat, codingBit_eq_false_iff] at hkl
      obtain ⟨i, hi5, hblock⟩ := Set.mem_iUnion₂.mp hk0
      obtain ⟨j, hj, hcyl⟩ := mem_odometerBlock_iff.mp hblock
      have hj_lt_l : j < l := by
        by_contra hjl
        push Not at hjl
        apply hkl
        refine Set.mem_iUnion₂.mpr ⟨i, hi5, mem_odometerBlock_iff.mpr ⟨j - l, by omega, ?_⟩⟩
        have hstep : (odometerMap.symm^[j - l]) ((odometerMap.symm^[l]) (xSeq_p k)) =
            (odometerMap.symm^[j]) (xSeq_p k) := by
          rw [← Function.iterate_add_apply, show j - l + l = j by omega]
        rwa [hstep]
      have hm₀_ge5 : 5 ≤ m₀ := le_max_left 5 l
      have hj_lt_m₀ : j < m₀ := lt_of_lt_of_le hj_lt_l (le_max_right 5 l)
      refine Set.mem_iUnion₂.mpr ⟨min i m₀, Finset.mem_Icc.mpr ⟨by omega, min_le_right i m₀⟩, ?_⟩
      refine mem_odometerBlock_iff.mpr ⟨j, lt_min hj hj_lt_m₀, ?_⟩
      exact zeroCyl_anti (min_le_left i m₀) hcyl
    exact odometerApprox_subset_odometerTarget m₀
      ((isClopen_odometerApprox m₀).isClosed.mem_of_tendsto hxp_lim hev_approx)

/-- **Theorem 3.3 (`\label{Y}`)**: Every point $y \in Y = \overline{\Phi(X)}$ satisfies at least one
of: (1) $y \in \Phi(X)$, (2) $\exists i > 0,\, (y)_i^\infty = \overline{\beta}$, or
(3) $\exists j > 0,\, (y)_{-\infty}^{-j} = \overline{\beta}$. -/
theorem mem_subshiftY_trichotomy {y : FullShiftSpace} (hy : y ∈ subshiftY.carrier) :
    y ∈ Set.range codingMap ∨
      (∃ i : ℕ, 0 < i ∧ ∀ k ≥ i, y (k : ℤ) = true) ∨
      (∃ j : ℕ, 0 < j ∧ ∀ k ≥ j, y (-(k : ℤ)) = true) := by
  by_cases hright : ∃ i : ℕ, 0 < i ∧ ∀ k ≥ i, y (k : ℤ) = true
  · exact Or.inr (Or.inl hright)
  by_cases hleft : ∃ j : ℕ, 0 < j ∧ ∀ k ≥ j, y (-(k : ℤ)) = true
  · exact Or.inr (Or.inr hleft)
  push Not at hright hleft
  refine Or.inl (mem_range_codingMap_of_no_beta_tails hy (fun i hi ↦ ?_) (fun j hj ↦ ?_))
  · obtain ⟨k, hk, hne⟩ := hright i hi
    refine ⟨k, hk, ?_⟩
    cases h : y (k : ℤ) <;> simp_all
  · obtain ⟨k, hk, hne⟩ := hleft j hj
    refine ⟨k, hk, ?_⟩
    cases h : y (-(k : ℤ)) <;> simp_all

/-! ### 4. Polynomial word complexity of `Y` (Lemma `\label{exist1}`) -/

/-- The finite set $\mathcal{L}_d(Y)$ of words of length $d$ occurring in $Y$, represented as
functions `Fin d → Bool`. -/
noncomputable def subshiftLanguage (d : ℕ) : Finset (Fin d → Bool) :=
  @Finset.filter (Fin d → Bool)
    (fun w ↦ ∃ y ∈ subshiftY.carrier, ∀ i : Fin d, y (i.1 : ℤ) = w i)
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_subshiftLanguage_iff {d : ℕ} {w : Fin d → Bool} :
    w ∈ subshiftLanguage d ↔ ∃ y ∈ subshiftY.carrier, ∀ i : Fin d, y (i.1 : ℤ) = w i := by
  simp only [subshiftLanguage, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_subshiftLanguage_iff_exists_codingMap {d : ℕ} {w : Fin d → Bool} :
    w ∈ subshiftLanguage d ↔ ∃ x : OdometerSpace, ∀ i : Fin d, codingMap x (i.1 : ℤ) = w i := by
  rw [mem_subshiftLanguage_iff]
  constructor
  · rintro ⟨y, hy, hw⟩
    rw [carrier_subshiftY, mem_closure_iff] at hy
    let U : Set FullShiftSpace := {z | ∀ i : Fin d, z (i.1 : ℤ) = w i}
    have hU_open : IsOpen U := by
      have hU_eq : U = cylinder ((Finset.univ : Finset (Fin d)).image fun i ↦ (i.1 : ℤ)) y := by
        ext z
        simp only [U, SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_image, Finset.mem_univ,
          true_and, Set.mem_ofPred_eq]
        constructor
        · intro h _ hmem
          rcases hmem with ⟨i, rfl⟩
          exact (h i).trans (hw i).symm
        · intro h i
          exact (h (i.1 : ℤ) ⟨i, rfl⟩).trans (hw i)
      rw [hU_eq]; exact isOpen_cylinder _ _
    obtain ⟨_, hmemU, x, rfl⟩ := hy U hU_open hw
    exact ⟨x, hmemU⟩
  · rintro ⟨x, hx⟩
    exact ⟨codingMap x, range_codingMap_subset_subshiftY (Set.mem_range_self x), hx⟩

/-- **Lemma 5.1 (`\label{exist1}`)**: For every $d \in \mathbb{N}$, the number of length-$d$ words
in $Y$ satisfies $|\mathcal{L}_d(Y)| \le 2(d + 1)^3$. -/
theorem card_subshiftLanguage_le (d : ℕ) :
    (subshiftLanguage d).card ≤ 2 * (d + 1) ^ 3 := by
  by_cases hd0 : d = 0
  · subst hd0
    calc (subshiftLanguage 0).card ≤ (Finset.univ : Finset (Fin 0 → Bool)).card :=
          Finset.card_le_univ _
      _ = 1 := by simp
      _ ≤ 2 * (0 + 1) ^ 3 := by norm_num
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let k : ℕ := Nat.log 2 d
  have hk_le : 2 ^ k ≤ d := Nat.pow_log_le_self 2 hd0
  have hk_gt : d < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  let paramType := Fin (2 ^ (k + 1)) × Fin (d + 1) × Fin (d + 1)
  let decode : paramType → (Fin d → Bool) := fun ⟨c, v₀, v₁⟩ r ↦
    let q₀ := (2 ^ (k + 1) - c.1) % 2 ^ (k + 1)
    if r.1 < v₀.1 ∨ (q₀ ≤ r.1 ∧ r.1 < v₁.1) then true
    else @decide (∃ i ∈ Finset.Icc 5 k, (c.1 + r.1) % 2 ^ i < i) (Classical.propDecidable _)
  have hsub : subshiftLanguage d ⊆ Finset.univ.image decode := by
    intro w hw
    obtain ⟨x, hx⟩ := mem_subshiftLanguage_iff_exists_codingMap.mp hw
    let c : Fin (2 ^ (k + 1)) := ⟨PiNat.binaryPrefixVal (k + 1) x, PiNat.binaryPrefixVal_lt _ _⟩
    let q₀ : ℕ := (2 ^ (k + 1) - c.1) % 2 ^ (k + 1)
    have hq₀_unique : ∀ r < d, (odometerMap^[r]) x ∈ zeroCyl (k + 1) → r = q₀ := by
      intro r hrd hr_cyl
      rw [iterate_mem_zeroCyl_iff_mod] at hr_cyl
      have hc_lt : c.1 < 2 ^ (k + 1) := c.2
      have hr_lt : r < 2 ^ (k + 1) := lt_trans hrd hk_gt
      have hmod1 : (c.1 + q₀) % 2 ^ (k + 1) = 0 := by
        by_cases hc0 : c.1 = 0
        · simp [q₀, hc0]
        · have hsub_lt : 2 ^ (k + 1) - c.1 < 2 ^ (k + 1) := by omega
          simp [q₀, Nat.mod_eq_of_lt hsub_lt]
      have hmod_eq : Nat.ModEq (2 ^ (k + 1)) (c.1 + r) (c.1 + q₀) := by
        change (c.1 + r) % 2 ^ (k + 1) = (c.1 + q₀) % 2 ^ (k + 1)
        rw [hr_cyl, hmod1]
      have hsub := Nat.ModEq.add_left_cancel' c.1 hmod_eq
      change r % 2 ^ (k + 1) = q₀ % 2 ^ (k + 1) at hsub
      rwa [Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))] at hsub
    let k_min : ℕ := max 5 (k + 1)
    let S_neg := @Finset.filter ℕ
      (fun v ↦ ∃ i ≥ k_min, ∃ j₀ < i, v ≤ i - j₀ ∧ (odometerMap.symm^[j₀]) x ∈ zeroCyl i)
      (Classical.decPred _) (Finset.Icc 1 d)
    have hmem_Sneg : ∀ v, v ∈ S_neg ↔ v ∈ Finset.Icc 1 d ∧
        ∃ i ≥ k_min, ∃ j₀ < i, v ≤ i - j₀ ∧ (odometerMap.symm^[j₀]) x ∈ zeroCyl i :=
      fun v ↦ @Finset.mem_filter _ _ (Classical.decPred _) _ _
    let v₀_nat : ℕ := if h : S_neg.Nonempty then S_neg.max' h else 0
    have hv₀_le : v₀_nat ≤ d := by
      unfold v₀_nat; split_ifs with h
      · exact (Finset.mem_Icc.mp ((hmem_Sneg _).mp (S_neg.max'_mem h)).1).2
      · exact Nat.zero_le d
    let S_pos := @Finset.filter ℕ
      (fun v ↦ ∃ i ≥ k_min, v - q₀ ≤ i ∧ (odometerMap^[q₀]) x ∈ zeroCyl i)
      (Classical.decPred _) (Finset.Icc (q₀ + 1) d)
    have hmem_Spos : ∀ v, v ∈ S_pos ↔ v ∈ Finset.Icc (q₀ + 1) d ∧
        ∃ i ≥ k_min, v - q₀ ≤ i ∧ (odometerMap^[q₀]) x ∈ zeroCyl i :=
      fun v ↦ @Finset.mem_filter _ _ (Classical.decPred _) _ _
    let v₁_nat : ℕ := if h : S_pos.Nonempty then S_pos.max' h else 0
    have hv₁_le : v₁_nat ≤ d := by
      unfold v₁_nat; split_ifs with h
      · exact (Finset.mem_Icc.mp ((hmem_Spos _).mp (S_pos.max'_mem h)).1).2
      · exact Nat.zero_le d
    refine Finset.mem_image.mpr ⟨⟨c, ⟨v₀_nat, Nat.lt_succ_of_le hv₀_le⟩,
      ⟨v₁_nat, Nat.lt_succ_of_le hv₁_le⟩⟩, Finset.mem_univ _, ?_⟩
    ext r
    have hr_lt_d : r.1 < d := r.2
    rw [← hx r, codingMap_apply_nat]
    have herr_iff : (∃ i ≥ k_min, (odometerMap^[r.1]) x ∈ odometerBlock i) ↔
        r.1 < v₀_nat ∨ (q₀ ≤ r.1 ∧ r.1 < v₁_nat) := by
      constructor
      · rintro ⟨i, hi_kmin, hblock⟩
        obtain ⟨j, hj_i, hcyl_i⟩ := mem_odometerBlock_iff.mp hblock
        have hi_k1 : k + 1 ≤ i := le_trans (le_max_right 5 (k + 1)) hi_kmin
        by_cases hj_le_r : j ≤ r.1
        · right
          have hiter_eq : (odometerMap.symm^[j]) ((odometerMap^[r.1]) x) =
              (odometerMap^[r.1 - j]) x := by
            have hr_eq : r.1 = j + (r.1 - j) := by omega
            conv_lhs => rw [hr_eq, Function.iterate_add_apply, odometerMap_symm_iterate_iterate]
          rw [hiter_eq] at hcyl_i
          have hrj_q₀ : r.1 - j = q₀ :=
            hq₀_unique (r.1 - j) (by omega) (zeroCyl_anti hi_k1 hcyl_i)
          have hmem_Spos' : r.1 + 1 ∈ S_pos :=
            (hmem_Spos _).mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              i, hi_kmin, by omega, hrj_q₀ ▸ hcyl_i⟩
          have hne_Spos : S_pos.Nonempty := ⟨r.1 + 1, hmem_Spos'⟩
          have hle_max := S_pos.le_max' (r.1 + 1) hmem_Spos'
          simp only [v₁_nat, hne_Spos, ↓reduceDIte]
          omega
        · left
          push Not at hj_le_r
          have hiter_eq : (odometerMap.symm^[j]) ((odometerMap^[r.1]) x) =
              (odometerMap.symm^[j - r.1]) x := by
            have hj_eq : j = (j - r.1) + r.1 := by omega
            conv_lhs => rw [hj_eq, Function.iterate_add_apply, odometerMap_symm_iterate_iterate]
          rw [hiter_eq] at hcyl_i
          have hmem_Sneg' : r.1 + 1 ∈ S_neg :=
            (hmem_Sneg _).mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              i, hi_kmin, j - r.1, by omega, by omega, hcyl_i⟩
          have hne_Sneg : S_neg.Nonempty := ⟨r.1 + 1, hmem_Sneg'⟩
          have hle_max := S_neg.le_max' (r.1 + 1) hmem_Sneg'
          simp only [v₀_nat, hne_Sneg, ↓reduceDIte]
          omega
      · rintro (hr_lt_v₀ | ⟨hq₀_le_r, hr_lt_v₁⟩)
        · have hne_Sneg : S_neg.Nonempty := by
            by_contra hemp; simp [v₀_nat, hemp] at hr_lt_v₀
          have hv₀_spec := (hmem_Sneg _).mp (S_neg.max'_mem hne_Sneg)
          simp only [v₀_nat, hne_Sneg, ↓reduceDIte] at hr_lt_v₀
          obtain ⟨i, hi_kmin, j₀, hj₀_lt, hv₀_le_sub, hcyl_j₀⟩ := hv₀_spec.2
          refine ⟨i, hi_kmin, mem_odometerBlock_iff.mpr ⟨j₀ + r.1, by omega, ?_⟩⟩
          have hiter_eq : (odometerMap.symm^[j₀ + r.1]) ((odometerMap^[r.1]) x) =
              (odometerMap.symm^[j₀]) x := by
            rw [Function.iterate_add_apply, odometerMap_symm_iterate_iterate]
          rwa [hiter_eq]
        · have hne_Spos : S_pos.Nonempty := by
            by_contra hemp; simp [v₁_nat, hemp] at hr_lt_v₁
          have hv₁_spec := (hmem_Spos _).mp (S_pos.max'_mem hne_Spos)
          simp only [v₁_nat, hne_Spos, ↓reduceDIte] at hr_lt_v₁
          obtain ⟨i, hi_kmin, hv₁_sub_le, hcyl_q₀⟩ := hv₁_spec.2
          refine ⟨i, hi_kmin, mem_odometerBlock_iff.mpr ⟨r.1 - q₀, by omega, ?_⟩⟩
          have hiter_eq : (odometerMap.symm^[r.1 - q₀]) ((odometerMap^[r.1]) x) =
              (odometerMap^[q₀]) x := by
            have hr_eq : (odometerMap^[r.1]) x =
                (odometerMap^[r.1 - q₀]) ((odometerMap^[q₀]) x) := by
              have hsum : r.1 = (r.1 - q₀) + q₀ := by omega
              conv_lhs => rw [hsum, Function.iterate_add_apply]
            rw [hr_eq, odometerMap_symm_iterate_iterate]
          rwa [hiter_eq]
    dsimp only [decode]
    split_ifs with hcond
    · symm
      obtain ⟨i, hi_kmin, hblock⟩ := herr_iff.mpr hcond
      rw [codingBit_eq_true_iff]
      have hi5 : 5 ≤ i := le_trans (le_max_left 5 (k + 1)) hi_kmin
      exact Set.mem_iUnion₂.mpr ⟨i, hi5, hblock⟩
    · have hnot_err : ¬∃ i ≥ k_min, (odometerMap^[r.1]) x ∈ odometerBlock i :=
        fun herr ↦ hcond (herr_iff.mp herr)
      have hiff_approx : (odometerMap^[r.1]) x ∈ odometerTarget ↔
          (odometerMap^[r.1]) x ∈ odometerApprox k := by
        refine ⟨fun hA ↦ ?_, fun hAk ↦ odometerApprox_subset_odometerTarget k hAk⟩
        obtain ⟨i, hi5, hblock⟩ := Set.mem_iUnion₂.mp hA
        have hi_le_k : i ≤ k := by
          by_contra hgt_k
          apply hnot_err
          exact ⟨i, max_le hi5 (by omega), hblock⟩
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi5, hi_le_k⟩, hblock⟩
      have happrox_iff : (odometerMap^[r.1]) x ∈ odometerApprox k ↔
          ∃ i ∈ Finset.Icc 5 k, (c.1 + r.1) % 2 ^ i < i := by
        simp only [odometerApprox_def, Set.mem_iUnion, Finset.mem_Icc, exists_prop,
          odometerBlock_mem_iff_binaryPrefixVal]
        refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
        have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod i r.1 x
        change PiNat.binaryPrefixVal i ((odometerMap^[r.1]) x) % 2 ^ i =
          (PiNat.binaryPrefixVal i x + r.1) % 2 ^ i at hmod
        rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt i _)] at hmod
        have hci : PiNat.binaryPrefixVal i x = c.1 % 2 ^ i :=
          binaryPrefixVal_mod_two_pow_of_le (by omega) x
        rw [hmod, hci, Nat.mod_add_mod]
      by_cases hex : ∃ i ∈ Finset.Icc 5 k, (c.1 + r.1) % 2 ^ i < i
      · have htrue : codingBit ((odometerMap^[r.1]) x) = true :=
          codingBit_eq_true_iff.mpr (hiff_approx.mpr (happrox_iff.mpr hex))
        rw [htrue, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact hex
      · have hfalse : codingBit ((odometerMap^[r.1]) x) = false :=
          codingBit_eq_false_iff.mpr fun hA ↦ hex (happrox_iff.mp (hiff_approx.mp hA))
        rw [hfalse, @decide_eq_false_iff_not _ (Classical.propDecidable _)]
        exact hex
  calc (subshiftLanguage d).card
      ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset paramType).card := Finset.card_image_le
    _ = 2 ^ (k + 1) * ((d + 1) * (d + 1)) := by simp [paramType]
    _ ≤ 2 * d * ((d + 1) * (d + 1)) := by
        have hpow : 2 ^ (k + 1) ≤ 2 * d := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hk_le
        exact Nat.mul_le_mul_right _ hpow
    _ ≤ 2 * (d + 1) ^ 3 := by nlinarith

end Papers.arxiv_2601_19058
