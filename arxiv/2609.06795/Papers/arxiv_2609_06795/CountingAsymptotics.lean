module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.SpectralAsymptotics
public import Papers.arxiv_2609_06795.UniqueExpansions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counting Asymptotics for First and Second Terms (`S(X)`, `Tp(X)`, `Sp(X)`, `S(v : X)`)

This module formalizes Sections 6.1–6.2 of Sungkon Chang, "Generalized Zeckendorf expansions of
the 2nd order" (`arXiv:2609.06795`): `#T(X) = X + 1`, growth bounds for `errTerm g h`,
`#S(X) = r X + O(E(X))` (`thm:S(X)`), `#R_G(X) = r X + O(E(X))` under unique expansions,
`U_n = #T_p(H_{n+1} - 1)` (`prop:Un`, `cor:un`, plus the counterexample for `#T_p(H_{n+1} - 1)`
when `β₀ < 1`), `#T_p(X) = v X + O(∑_{k=1}^n β₀^k)` (`thm:Tp(X)`),
`#S_p(X) = v r X + O(∑_{k=1}^n β₀^k)` (`cor:Sp`, repairing the source exponent typo `β₀^n`
to `β₀^k`), shift identities `a1Const_shift` and `rConst_shift`,
`#S_p^{k+1}(X) = v r ω^k X + O(E(X))` (`cor:Gm`), and
`#S(v : X) = v r ω^{v.length} X + O(E(X))` (`prop:S(v,X)`).
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Private spectral and analytic helpers -/

private theorem hseq_pos {g h : ℕ} (hg : 0 < g) (k : ℕ) : 0 < HSeq g h k :=
  (inHClass_def.mp (inHClass_HSeq hg)).1 k

private theorem isRecurrenceSeq_HSeq (g h : ℕ) : IsRecurrenceSeq g h (HSeq g h) := by
  rw [HSeq_def]; exact isRecurrenceSeq_recSeq g h 1 (g + 1)

private theorem recSeq_pos_of_init {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) (k : ℕ) : 0 < G k := by
  rw [isRecurrenceSeq_iff] at hG
  induction k using Nat.twoStepInduction with
  | zero => exact hG0
  | one => exact hG1
  | more n _ ih1 => rw [hG n]; exact Nat.add_pos_left (Nat.mul_pos hg ih1) _

private theorem isRecurrenceSeq_shift {g h : ℕ} {G : ℕ → ℕ} (hG : IsRecurrenceSeq g h G)
    (m : ℕ) : IsRecurrenceSeq g h (fun k ↦ G (k + m)) :=
  isRecurrenceSeq_iff.mpr fun k ↦ by
    simpa [Nat.add_assoc, Nat.add_comm 2 m, Nat.add_comm 1 m] using
      isRecurrenceSeq_iff.mp hG (k + m)

private theorem betaAbs_le_charRootAlpha (g h : ℕ) : betaAbs g h ≤ charRootAlpha g h := by
  rw [betaAbs_def, charRootAlpha_def, charRootBeta_def]
  have hg_le : (g : ℝ) ≤ Real.sqrt ((g : ℝ) ^ 2 + 4 * (h : ℝ)) :=
    (Real.sqrt_sq (Nat.cast_nonneg g)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (h : ℝ) from Nat.cast_nonneg h]))
  rw [abs_of_nonpos (by linarith)]; linarith [show (0 : ℝ) ≤ (g : ℝ) from Nat.cast_nonneg g]

private theorem gammaConst_pos_of_one_lt_betaAbs {g h : ℕ} (hβ : 1 < betaAbs g h) :
    0 < gammaConst g h := by
  rw [gammaConst_def, Real.logb]
  exact div_pos (Real.log_pos hβ)
    (Real.log_pos (lt_of_lt_of_le hβ (betaAbs_le_charRootAlpha g h)))

private theorem errTerm_of_lt {g h : ℕ} (hβ : betaAbs g h < 1) (X : ℕ) : errTerm g h X = 1 := by
  rw [errTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ h]

private theorem errTerm_of_eq {g h : ℕ} (hβ : betaAbs g h = 1) (X : ℕ) :
    errTerm g h X = Real.log (X : ℝ) := by
  rw [errTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hβ.not_lt,
    ite_eq_left_iff.mpr fun h ↦ absurd hβ h]

private theorem errTerm_of_gt {g h : ℕ} (hβ : 1 < betaAbs g h) (X : ℕ) :
    errTerm g h X = (X : ℝ) ^ gammaConst g h := by
  rw [errTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hβ.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hβ.ne']

private theorem errTerm_nonneg (g h X : ℕ) : 0 ≤ errTerm g h X := by
  rw [errTerm_def]; split_ifs
  · exact zero_le_one
  · rcases eq_or_ne X 0 with rfl | hX0 <;>
      [simp; exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hX0)]
  · exact Real.rpow_nonneg (Nat.cast_nonneg X) _

private theorem errTerm_le_natCast {g h X : ℕ} (hg : 0 < g) (hh : 0 < h) (hX : 1 ≤ X) :
    errTerm g h X ≤ (X : ℝ) := by
  rw [errTerm_def]; split_ifs
  · exact_mod_cast hX
  · linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hX : (0 : ℝ) < (X : ℝ))]
  · exact (Real.rpow_le_self_of_one_le (by exact_mod_cast hX)
      (gammaConst_lt_one hg hh).le).trans (by simp)

private theorem bigO_errTerm_bounds {g h : ℕ} {f : ℕ → ℝ} (hf : f =O[Filter.atTop] errTerm g h) :
    ∃ C > 0, ∃ X₀ : ℕ, ∀ X ≥ X₀, |f X| ≤ C * errTerm g h X := by
  rcases Filter.eventually_atTop.mp (Asymptotics.isBigO_iff.mp hf).choose_spec with ⟨X₀, hX₀⟩
  refine ⟨max (Asymptotics.isBigO_iff.mp hf).choose 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), X₀, fun X hX ↦ ?_⟩
  have h1 := hX₀ X hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (errTerm_nonneg g h X)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (errTerm_nonneg g h X))

private theorem sum_range_shift_eq_Icc (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ j ∈ Finset.Icc 1 m, f j := by
  have hIcc : Finset.Icc 1 m = (Finset.range m).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_map]; rfl

/-! ### Part 1: First term (`lem:m`, `thm:S(X)`, and unique-expansion corollary) -/

/-- `evalSeq (HSeq g h)` restricts to a bijection from `TSet g h X` onto `Set.Iic X`. -/
theorem tSet_bijOn_Iic {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (X : ℕ) :
    Set.BijOn (evalSeq (HSeq g h)) (TSet g h X) (Set.Iic X) := by
  have hfund := isFundamentalSeq_def.mp (isFundamentalSeq_HSeq hg hh)
  refine ⟨fun _ hε ↦ (mem_tSet_iff.mp hε).2,
    hfund.injOn.mono fun _ hε ↦ (mem_tSet_iff.mp hε).1, fun y hy ↦ ?_⟩
  rcases hfund.surjOn (Set.mem_univ y) with ⟨ε, hε, rfl⟩
  exact ⟨ε, mem_tSet_iff.mpr ⟨hε, hy⟩, rfl⟩

/-- `TSet g h X` is finite for all `0 < g`, `0 < h`, and `X : ℕ`. -/
theorem tSet_finite {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (X : ℕ) : (TSet g h X).Finite :=
  ((Set.finite_Iic X).subset (tSet_bijOn_Iic hg hh X).image_eq.subset).of_finite_image
    (tSet_bijOn_Iic hg hh X).injOn

/-- Exact cardinality `#T(X) = X + 1` for `0 < g`, `0 < h`. -/
theorem tCard_eq_add_one {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (X : ℕ) :
    tCard g h X = X + 1 := by
  rw [tCard_def, (tSet_bijOn_Iic hg hh X).ncard_eq]
  have hIic : Set.Iic X = ↑(Finset.range (X + 1)) := by
    ext y; simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_range]; omega
  rw [hIic, Set.ncard_coe_finset, Finset.card_range]

/-- Monotonicity of `errTerm g h` on `[2, ∞)`. -/
theorem errTerm_mono_of_two_le {g h X Y : ℕ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    errTerm g h X ≤ errTerm g h Y := by
  rw [errTerm_def, errTerm_def]; split_ifs with hlt heq
  · exact le_rfl
  · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hXY)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast hXY)
      (gammaConst_pos_of_one_lt_betaAbs (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))).le

/-- Scaling bound for `errTerm g h`: if `2 ≤ X` and `(Y : ℝ) ≤ K * X` with `K > 0`,
then `errTerm g h Y ≤ C * errTerm g h X` for a constant `C > 0` depending only on `(g, h, K)`. -/
theorem errTerm_le_mul_of_le_mul {g h : ℕ} {K : ℝ} (hK : 0 < K) :
    ∃ C > 0, ∀ X Y : ℕ, 2 ≤ X → (Y : ℝ) ≤ K * (X : ℝ) →
      errTerm g h Y ≤ C * errTerm g h X := by
  let K' := max K 1
  have hK'1 : 1 ≤ K' := le_max_right K 1; have hK'pos : 0 < K' := lt_max_of_lt_left hK
  let C : ℝ := max 1 (max (Real.log K' / Real.log 2 + 1) (K' ^ gammaConst g h))
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC1, fun X Y hX hYX ↦ ?_⟩
  have hYX' := hYX.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Nat.cast_nonneg X))
  rcases lt_trichotomy (betaAbs g h) 1 with hlt | heq | hgt
  · simp only [errTerm_of_lt hlt]; linarith
  · simp only [errTerm_of_eq heq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogX := Real.log_le_log (by norm_num) (by exact_mod_cast hX : (2 : ℝ) ≤ X)
    by_cases hY2 : Y ≤ 1
    · have hlogY0 : Real.log (Y : ℝ) ≤ 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hY2 with rfl | rfl <;> simp
      exact hlogY0.trans (mul_nonneg (zero_le_one.trans hC1) (hlog2.le.trans hlogX))
    · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hlogY_le : Real.log (Y : ℝ) ≤ Real.log K' + Real.log (X : ℝ) := by
        rw [← Real.log_mul hK'pos.ne' hXpos.ne']
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) hYX'
      have hlogK'_le : Real.log K' ≤ (Real.log K' / Real.log 2) * Real.log (X : ℝ) :=
        (div_mul_cancel₀ _ hlog2.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hlogX (div_nonneg (Real.log_nonneg hK'1) hlog2.le))
      have hC_le : Real.log K' / Real.log 2 + 1 ≤ C :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      nlinarith [hlog2.le.trans hlogX]
  · simp only [errTerm_of_gt hgt]
    refine ((Real.rpow_le_rpow (Nat.cast_nonneg Y) hYX'
      (gammaConst_pos_of_one_lt_betaAbs hgt).le).trans_eq
      (Real.mul_rpow hK'pos.le (Nat.cast_nonneg X))).trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg (Nat.cast_nonneg X) _))

/-- Scaling bound on `errTerm g h ⌊C * X⌋₊` for `C > 0` and all sufficiently large `X`. -/
theorem errTerm_mul_le {g h : ℕ} {C : ℝ} (hC : 0 < C) :
    ∃ C' > 0, ∃ X₀ : ℕ, ∀ X ≥ X₀, errTerm g h ⌊C * (X : ℝ)⌋₊ ≤ C' * errTerm g h X := by
  obtain ⟨C', hC'pos, hbound⟩ := errTerm_le_mul_of_le_mul (g := g) (h := h) hC
  exact ⟨C', hC'pos, 2,
    fun X hX ↦ hbound X _ hX (Nat.floor_le (mul_nonneg hC.le (Nat.cast_nonneg X)))⟩

/-- Sublinearity `errTerm g h X = o(X)` as `X → ∞` for `0 < g`, `0 < h`. -/
theorem errTerm_isLittleO_id {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    (fun X : ℕ ↦ errTerm g h X) =o[Filter.atTop] (fun X : ℕ ↦ (X : ℝ)) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  rcases lt_trichotomy (betaAbs g h) 1 with hlt | heq | hgt
  · exact (funext (errTerm_of_lt hlt)) ▸
      (Asymptotics.isLittleO_const_id_atTop 1).comp_tendsto ht
  · exact (funext (errTerm_of_eq heq)) ▸ Real.isLittleO_log_id_atTop.comp_tendsto ht
  · have hlo : (fun x : ℝ ↦ x ^ gammaConst g h) =o[Filter.atTop] id := by
      refine Asymptotics.isLittleO_of_tendsto'
        ((Filter.eventually_gt_atTop 0).mono fun _ hx h ↦ absurd h hx.ne')
        ((tendsto_rpow_neg_atTop (sub_pos.mpr (gammaConst_lt_one hg hh))).congr' ?_)
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      rw [id_eq, show x ^ gammaConst g h / x = x ^ gammaConst g h / x ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_sub hx, neg_sub]
    exact (funext (errTerm_of_gt hgt)) ▸ hlo.comp_tendsto ht

/-- Bounded-order subset of `NNB B` is finite. -/
theorem finite_nnb_ord_le (B N : ℕ) : {τ ∈ NNB B | ord τ ≤ N}.Finite := by
  refine (finite_nnb_le B (Finsupp.single N 1)).subset fun τ hτ ↦ ⟨hτ.1, le_of_lt ?_⟩
  refine toColex_lt_of_ord_lt ?_; rw [ord_single one_ne_zero]; exact Nat.lt_succ_of_le hτ.2

/-- `SSet g h G X` is finite whenever `0 < g`, `0 < h`, `IsRecurrenceSeq g h G`,
`0 < G 0`, and `0 < G 1`. -/
theorem sSet_finite {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) (X : ℕ) :
    (SSet g h G X).Finite := by
  obtain ⟨C, hC⟩ := ord_le_logb_add_const hg hh hG hG0 hG1
  let N := Nat.ceil (Real.logb (charRootAlpha g h) (max X 1 : ℕ) + C)
  refine (finite_nnb_ord_le (baseBound g h) N).subset fun ε hε ↦
    ⟨mem_e_mem_nnb (mem_sSet_iff.mp hε).1, Nat.cast_le.mp ((hC (max X 1) (le_max_right X 1) ε
      (mem_sSet_iff.mpr ⟨(mem_sSet_iff.mp hε).1,
        (mem_sSet_iff.mp hε).2.trans (le_max_left X 1)⟩)).trans (Nat.le_ceil _))⟩

private theorem evalSeq_sub_ratio_bound {g h : ℕ} (hh : 0 < h) (G₁ G₂ : ℕ → ℕ) (ratio : ℝ)
    (hpt : ∃ C > 0, ∀ k : ℕ, |(G₁ k : ℝ) - ratio * (G₂ k : ℝ)| ≤ C * betaAbs g h ^ (k + 1)) :
    ∃ C > 0, ∀ ε ∈ E g h,
      |(evalSeq G₁ ε : ℝ) - ratio * (evalSeq G₂ ε : ℝ)| ≤
        C * ∑ k ∈ Finset.Icc 1 (ord ε), betaAbs g h ^ k := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := hpt; let M : ℕ := max g (h - 1)
  refine ⟨C₁ * ((M : ℝ) + 1), by positivity, fun ε hε ↦ ?_⟩
  have hM : ∀ k, (ε k : ℝ) ≤ (M : ℝ) := fun k ↦ by
    have hlt := mem_nnb_iff.mp (mem_e_mem_nnb hε) k; rw [baseBound_def] at hlt
    exact_mod_cast (by omega : ε k ≤ M)
  rw [evalSeq_eq_sum_range (le_refl (ord ε)), evalSeq_eq_sum_range (le_refl (ord ε))]
  push_cast; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range (ord ε), ((ε k : ℝ) * (G₁ k : ℝ) - ratio * ((ε k : ℝ) * (G₂ k : ℝ)))|
      ≤ ∑ k ∈ Finset.range (ord ε), |(ε k : ℝ) * ((G₁ k : ℝ) - ratio * (G₂ k : ℝ))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by ring_nf)
    _ ≤ ∑ k ∈ Finset.range (ord ε), (M : ℝ) * (C₁ * betaAbs g h ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul (hM k) (hC₁ k) (abs_nonneg _) (Nat.cast_nonneg M)
    _ ≤ C₁ * ((M : ℝ) + 1) * ∑ j ∈ Finset.Icc 1 (ord ε), betaAbs g h ^ j := by
          rw [← sum_range_shift_eq_Icc, Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦
            (mul_le_mul_of_nonneg_right (by linarith : (M : ℝ) ≤ (M : ℝ) + 1)
              (mul_nonneg hC₁pos.le (pow_nonneg (betaAbs_pos (g := g) hh).le (k + 1)))).trans_eq
              (by ring)

private theorem sSet_bidirectional_inclusion {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    ∃ Ehi Elo : ℝ, 0 ≤ Ehi ∧ 0 ≤ Elo ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      SSet g h G X ⊆ TSet g h ⌊rConst g h G * (X : ℝ) + Ehi * errTerm g h X⌋₊ ∧
      TSet g h ⌊rConst g h G * (X : ℝ) - Elo * errTerm g h X⌋₊ ⊆ SSet g h G X ∧
      (rConst g h G / 2) * (X : ℝ) ≤ rConst g h G * (X : ℝ) - Elo * errTerm g h X := by
  obtain ⟨Cg, _, hCg⟩ := evalSeq_sub_ratio_bound hh G (HSeq g h)
    (a1Const g h G / a0Const g h) (G_eq_ratio_H_add_err hh hG)
  obtain ⟨Ch, hCh_pos, hCh⟩ := evalSeq_sub_ratio_bound hh (HSeq g h) G
    (a0Const g h / a1Const g h G) (H_eq_ratio_G_add_err hh hG hG0 hG1)
  obtain ⟨C0g, hC0g⟩ := sum_betaAbs_le_mul_errTerm hg hh hG hG0 hG1
  obtain ⟨C0h, hC0h⟩ := sum_betaAbs_le_mul_errTerm hg hh (isRecurrenceSeq_HSeq g h)
    (by simp) (by simp)
  have hr_pos := rConst_pos (g := g) hh hG0 hG1
  have hr_eq : a0Const g h / a1Const g h G = rConst g h G := a0Const_div_a1Const_eq_rConst hh
  obtain ⟨Csc, _, hCsc⟩ := errTerm_le_mul_of_le_mul (g := g) (h := h) hr_pos
  let C0g' := max C0g 0; let C0h' := max C0h 0
  let Ehi : ℝ := rConst g h G * Cg * C0g'; let Elo : ℝ := Ch * C0h' * Csc
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp ((errTerm_isLittleO_id hg hh).bound
    (show (0 : ℝ) < rConst g h G / (2 * (Elo + 1)) by positivity))
  let X₀ := max 2 (max X₁ (Nat.ceil (4 / rConst g h G)))
  refine ⟨Ehi, Elo, by positivity, by positivity, X₀, le_max_left _ _, fun X hX ↦ ?_⟩
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX; have herr_nn := errTerm_nonneg g h X
  have herr_le : errTerm g h X ≤ (rConst g h G / (2 * (Elo + 1))) * (X : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg herr_nn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X)]
      using hX₁ X ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hX)
  have hElo_err : Elo * errTerm g h X ≤ (rConst g h G / 2) * (X : ℝ) :=
    (mul_le_mul (show Elo ≤ Elo + 1 by linarith) herr_le herr_nn (by positivity)).trans_eq
      (by have hE1 : Elo + 1 ≠ 0 := by positivity
          field_simp)
  have hhalf : (rConst g h G / 2) * (X : ℝ) ≤ rConst g h G * (X : ℝ) - Elo * errTerm g h X := by
    linarith
  have hsub_ge : 2 ≤ rConst g h G * (X : ℝ) - Elo * errTerm g h X := by
    have hrX4 := mul_le_mul_of_nonneg_left
      (Nat.ceil_le.mp ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hX)) hr_pos.le
    rw [mul_div_cancel₀ _ hr_pos.ne'] at hrX4; linarith
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_, hhalf⟩
  · rcases mem_sSet_iff.mp hε with ⟨hεE, hεX⟩
    have hinv : (a1Const g h G / a0Const g h) * rConst g h G = 1 := by
      rw [← hr_eq, div_mul_div_cancel₀ (a0Const_pos (g := g) hh).ne',
        div_self (a1Const_pos (g := g) hh hG0 hG1).ne']
    have h1 : (a1Const g h G / a0Const g h) * (evalSeq (HSeq g h) ε : ℝ) ≤
        (X : ℝ) + Cg * (C0g' * errTerm g h X) := by
      have : (evalSeq G ε : ℝ) ≤ (X : ℝ) := by exact_mod_cast hεX
      have := (hC0g X hX2 ε hε).trans (mul_le_mul_of_nonneg_right (le_max_left C0g 0) herr_nn)
      nlinarith [(abs_le.mp (hCg ε hεE)).1]
    have h2 := mul_le_mul_of_nonneg_left h1 hr_pos.le
    rw [← mul_assoc, mul_comm (rConst g h G), hinv, one_mul] at h2
    exact mem_tSet_iff.mpr ⟨hεE, Nat.le_floor (h2.trans_eq (by simp only [Ehi]; ring))⟩
  · let Ylo := ⌊rConst g h G * (X : ℝ) - Elo * errTerm g h X⌋₊
    rcases mem_tSet_iff.mp hε with ⟨hεE, hεY⟩
    have hYlo_fl := Nat.floor_le (le_trans (by positivity) hhalf)
    have herr_scale := hCsc X Ylo hX2 (by linarith [mul_nonneg (by positivity : 0 ≤ Elo) herr_nn])
    have herr_sum := (hC0h Ylo (Nat.le_floor hsub_ge) ε (mem_sSet_iff.mpr ⟨hεE, hεY⟩)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C0h 0) (errTerm_nonneg g h Ylo))
    have h3 : Ch * ∑ k ∈ Finset.Icc 1 (ord ε), betaAbs g h ^ k ≤ Elo * errTerm g h X :=
      (mul_le_mul_of_nonneg_left herr_sum hCh_pos.le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr_scale (le_max_right C0h 0))
          hCh_pos.le).trans_eq (by simp only [Elo]; ring))
    have hG_le : rConst g h G * (evalSeq G ε : ℝ) ≤ rConst g h G * (X : ℝ) := by
      have : (evalSeq (HSeq g h) ε : ℝ) ≤ (Ylo : ℝ) := by exact_mod_cast hεY
      have := (abs_le.mp (hCh ε hεE)).1; rw [hr_eq] at this; linarith
    exact mem_sSet_iff.mpr ⟨hεE, by exact_mod_cast le_of_mul_le_mul_left hG_le hr_pos⟩

private theorem card_isBigO_errTerm_of_squeeze {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1)
    (card ref : ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (href : (fun Y : ℕ ↦ (ref Y : ℝ) - c * (Y : ℝ)) =O[Filter.atTop] errTerm g h)
    (hle : ∀ X Y : ℕ, SSet g h G X ⊆ TSet g h Y → card X ≤ ref Y)
    (hge : ∀ X Y : ℕ, TSet g h Y ⊆ SSet g h G X → ref Y ≤ card X) :
    (fun X : ℕ ↦ (card X : ℝ) - c * rConst g h G * (X : ℝ)) =O[Filter.atTop] errTerm g h := by
  obtain ⟨Ehi, Elo, hEhi, hElo, X₀, hX₀2, hinc⟩ := sSet_bidirectional_inclusion hg hh hG hG0 hG1
  obtain ⟨Ctp, _, Y₀, hY₀⟩ := bigO_errTerm_bounds href
  have hr_pos := rConst_pos (g := g) hh hG0 hG1
  obtain ⟨Csc_lo, _, hCsc_lo⟩ := errTerm_le_mul_of_le_mul (g := g) (h := h) hr_pos
  obtain ⟨Csc_hi, _, hCsc_hi⟩ :=
    errTerm_le_mul_of_le_mul (g := g) (h := h) (show 0 < rConst g h G + Ehi by positivity)
  obtain ⟨C1, _, X₁, hX₁⟩ := bigO_errTerm_bounds (one_isBigO_errTerm g h)
  let X₃ := max (max X₀ X₁) (Nat.ceil (2 * (Y₀ : ℝ) / rConst g h G))
  let C : ℝ := max (c * Ehi + Ctp * Csc_hi) (c * Elo + c * C1 + Ctp * Csc_lo)
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨X₃, fun X hX ↦ ?_⟩⟩
  have hX₀ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hX2 : 2 ≤ X := hX₀2.trans hX₀; have herr_pos := errTerm_pos_of_two_le g h hX2
  rcases hinc X hX₀ with ⟨hsub_hi, hsub_lo, hhalf⟩
  let Yhi := ⌊rConst g h G * (X : ℝ) + Ehi * errTerm g h X⌋₊
  let Ylo := ⌊rConst g h G * (X : ℝ) - Elo * errTerm g h X⌋₊
  have hcard_hi : (card X : ℝ) ≤ (ref Yhi : ℝ) := by exact_mod_cast hle X Yhi hsub_hi
  have hcard_lo : (ref Ylo : ℝ) ≤ (card X : ℝ) := by exact_mod_cast hge X Ylo hsub_lo
  have hYhi_fl := Nat.floor_le (by positivity : 0 ≤ rConst g h G * (X : ℝ) + Ehi * errTerm g h X)
  have hYlo_fl_le := Nat.floor_le (le_trans (by positivity) hhalf)
  have hYhi_le : (Yhi : ℝ) ≤ (rConst g h G + Ehi) * (X : ℝ) := by
    nlinarith [errTerm_le_natCast hg hh (by omega : 1 ≤ X)]
  have hYlo_le : (Ylo : ℝ) ≤ rConst g h G * (X : ℝ) := by linarith [mul_nonneg hElo herr_pos.le]
  have hYlo_ge_Y₀ : Y₀ ≤ Ylo := Nat.le_floor (hhalf.trans' (by
    have h1 := mul_le_mul_of_nonneg_left
      (Nat.ceil_le.mp ((le_max_right _ _).trans hX)) (show 0 ≤ rConst g h G / 2 by positivity)
    exact h1.trans_eq' (by field_simp)))
  have hYhi_ge_Y₀ : Y₀ ≤ Yhi := hYlo_ge_Y₀.trans
    (Nat.floor_mono (by linarith [mul_nonneg hEhi herr_pos.le, mul_nonneg hElo herr_pos.le]))
  have htp_hi := (abs_le.mp (hY₀ Yhi hYhi_ge_Y₀)).2
  have htp_lo := (abs_le.mp (hY₀ Ylo hYlo_ge_Y₀)).1
  have herr_hi := hCsc_hi X Yhi hX2 hYhi_le; have herr_lo := hCsc_lo X Ylo hX2 hYlo_le
  have hYlo_fl : rConst g h G * (X : ℝ) - Elo * errTerm g h X - 1 ≤ (Ylo : ℝ) := by
    linarith [Nat.lt_floor_add_one (rConst g h G * (X : ℝ) - Elo * errTerm g h X)]
  have h1_le : 1 ≤ C1 * errTerm g h X := by
    simpa using hX₁ X ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hX)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg herr_pos.le, abs_le]
  exact ⟨by have : c * Elo + c * C1 + Ctp * Csc_lo ≤ C := le_max_right _ _; nlinarith [herr_pos],
    by have : c * Ehi + Ctp * Csc_hi ≤ C := le_max_left _ _; nlinarith [herr_pos]⟩

/-- `thm:S(X)`: `#S(X) = r X + O(E(X))` for `0 < g`, `0 < h`, `IsRecurrenceSeq g h G`,
`0 < G 0`, `0 < G 1`. -/
theorem sCard_isBigO_errTerm {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    (fun X : ℕ ↦ (sCard g h G X : ℝ) - rConst g h G * (X : ℝ)) =O[Filter.atTop] errTerm g h := by
  have href : (fun Y : ℕ ↦ (tCard g h Y : ℝ) - 1 * (Y : ℝ)) =O[Filter.atTop] errTerm g h := by
    simpa [tCard_eq_add_one hg hh] using one_isBigO_errTerm g h
  simpa only [one_mul] using card_isBigO_errTerm_of_squeeze hg hh hG hG0 hG1 (sCard g h G)
    (tCard g h) 1 zero_le_one href
    (fun _ Y h ↦ by rw [sCard_def, tCard_def]; exact Set.ncard_le_ncard h (tSet_finite hg hh Y))
    (fun X _ h ↦ by
      rw [sCard_def, tCard_def]; exact Set.ncard_le_ncard h (sSet_finite hg hh hG hG0 hG1 X))

/-- Finiteness of `RSet g h G ∩ Set.Iic X`. -/
theorem rSet_inter_Iic_finite {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) (X : ℕ) :
    (RSet g h G ∩ Set.Iic X).Finite := by
  refine ((sSet_finite hg hh hG hG0 hG1 X).image (evalSeq G)).subset fun n ⟨hnR, hnX⟩ ↦ ?_
  rcases mem_rSet_iff.mp hnR with ⟨_, ε, hεE, rfl⟩; exact ⟨ε, mem_sSet_iff.mpr ⟨hεE, hnX⟩, rfl⟩

/-- Under `HasUniqueExpansion g h G`, `rCard g h G X = sCard g h G X - 1` and
`0 < sCard g h G X`. -/
theorem rCard_eq_sCard_sub_one {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1)
    (huniq : HasUniqueExpansion g h G) (X : ℕ) :
    rCard g h G X = sCard g h G X - 1 ∧ 0 < sCard g h G X := by
  have hs_fin := sSet_finite hg hh hG hG0 hG1 X
  have h0S : (0 : ℕ →₀ ℕ) ∈ SSet g h G X := mem_sSet_iff.mpr ⟨zero_mem_e hg hh, by simp⟩
  have hpos_eval : ∀ {ε : ℕ →₀ ℕ}, ε ≠ 0 → 0 < evalSeq G ε := fun {ε} hne ↦ by
    have hord := ord_pos_iff.mpr hne; rw [evalSeq_eq_sum_range (le_refl (ord ε))]
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne))
      (recSeq_pos_of_init hg hG hG0 hG1 (ord ε - 1)))
      (Finset.single_le_sum (f := fun k ↦ ε k * G k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega)))
  have himg : RSet g h G ∩ Set.Iic X = evalSeq G '' (SSet g h G X \ {0}) := by
    ext n; simp only [Set.mem_inter_iff, mem_rSet_iff, Set.mem_Iic, Set.mem_image, Set.mem_sdiff,
      mem_sSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, ε, hεE, hεn⟩, hle⟩ ↦
        ⟨ε, ⟨⟨hεE, hεn ▸ hle⟩, fun h0 ↦ by simp [h0] at hεn; omega⟩, hεn⟩,
      fun ⟨ε, ⟨⟨hεE, hle⟩, hne⟩, hεn⟩ ↦ ⟨⟨hεn ▸ hpos_eval hne, ε, hεE, hεn⟩, hεn ▸ hle⟩⟩
  have hinj : Set.InjOn (evalSeq G) (SSet g h G X \ {0}) :=
    (hasUniqueExpansion_def.mp huniq).mono fun _ hε ↦ (mem_sSet_iff.mp hε.1).1
  have := Set.ncard_sdiff_singleton_add_one h0S hs_fin
  rw [rCard_def, himg, hinj.ncard_image, sCard_def]; omega

/-- Unique-expansion corollary: `#R_G(X) = r X + O(E(X))`. -/
theorem rCard_isBigO_errTerm_of_uniqueExpansion {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1)
    (huniq : HasUniqueExpansion g h G) :
    (fun X : ℕ ↦ (rCard g h G X : ℝ) - rConst g h G * (X : ℝ)) =O[Filter.atTop] errTerm g h := by
  have hsub : (fun X : ℕ ↦ (rCard g h G X : ℝ) - rConst g h G * (X : ℝ)) =
      (fun X : ℕ ↦ ((sCard g h G X : ℝ) - rConst g h G * (X : ℝ)) - 1) := by
    ext X; obtain ⟨heq, hpos⟩ := rCard_eq_sCard_sub_one hg hh hG hG0 hG1 huniq X
    rw [heq, Nat.cast_sub hpos, Nat.cast_one]; ring
  rw [hsub]; exact (sCard_isBigO_errTerm hg hh hG hG0 hG1).sub (one_isBigO_errTerm g h)

/-! ### Part 2: Second term `U_n` and `#Tp(X)` (`prop:Un`, `cor:un`, `thm:Tp(X)`) -/

/-- The counting sequence `U_n = #T_p(H_{n+1} - 1)`
(0-based: `USeq g h n = tpCard g h (HSeq g h n - 1)`). -/
noncomputable def USeq (g h n : ℕ) : ℕ :=
  tpCard g h (HSeq g h n - 1)

/-- Unfolding equation for `USeq`. -/
theorem USeq_def (g h n : ℕ) : USeq g h n = tpCard g h (HSeq g h n - 1) := by rfl

/-- `TpSet g h X` is finite for all `0 < g`, `0 < h`, and `X : ℕ`. -/
theorem tpSet_finite {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (X : ℕ) : (TpSet g h X).Finite :=
  (tSet_finite hg hh X).subset fun _ h ↦
    mem_tSet_iff.mpr ⟨(mem_tpSet_iff.mp h).1, (mem_tpSet_iff.mp h).2.1⟩

/-- `TpSet g h (HSeq g h n - 1) = {ε ∈ Ep g h | ord ε ≤ n}`. -/
theorem tpSet_HSeq_sub_one_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (n : ℕ) :
    TpSet g h (HSeq g h n - 1) = {ε ∈ Ep g h | ord ε ≤ n} := by
  ext ε; simp only [mem_tpSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hE, hle, hEp⟩ ↦ ⟨hEp, (evalSeq_HSeq_le_sub_one_iff_ord_le hg hh hE).mp hle⟩,
    fun ⟨hEp, hord⟩ ↦ ⟨mem_e_iff.mpr (.inl hEp),
      (evalSeq_HSeq_le_sub_one_iff_ord_le hg hh (mem_e_iff.mpr (.inl hEp))).mpr hord, hEp⟩⟩

private theorem ord_prependList_le_iff (v : List ℕ) (w : ℕ →₀ ℕ) (m : ℕ) :
    ord (prependList v w) ≤ m + v.length ↔ ord w ≤ m := by
  rw [ord_le_iff, ord_le_iff]
  refine ⟨fun h j hj ↦ by simpa [prependList_apply] using h (j + v.length) (by omega),
    fun h k hk ↦ ?_⟩
  rw [prependList_apply]; split_ifs <;> [omega; exact h (k - v.length) (by omega)]

/-- Initial value `USeq g h 0 = 1`. -/
theorem USeq_zero {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : USeq g h 0 = 1 := by
  rw [USeq_def, tpCard_def, tpSet_HSeq_sub_one_eq hg hh 0, show {ε ∈ Ep g h | ord ε ≤ 0} =
      {(0 : ℕ →₀ ℕ)} from Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ ord_eq_zero_iff.mp (Nat.le_zero.mp h),
        fun h ↦ h ▸ ⟨zero_mem_ep hg hh, by simp⟩⟩, Set.ncard_singleton]

/-- Initial value `USeq g h 1 = g`. -/
theorem USeq_one {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : USeq g h 1 = g := by
  have heq : {ε ∈ Ep g h | ord ε ≤ 1} =
      (fun c : ℕ ↦ prependList [c] 0) '' (Finset.range g : Set ℕ) := by
    ext ε; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun ⟨hEp, hord⟩ ↦ ?_, fun ⟨c, hc, hε⟩ ↦ hε ▸ ⟨prependList_mem_ep
      (isEpList_cons_single hc .nil) (zero_mem_ep hg hh),
      (ord_prependList_le_iff [c] 0 0).mpr (by simp)⟩⟩
    rcases ep_cases_left hEp with rfl | ⟨c, hc, w, _, rfl⟩ | ⟨c, _, w, _, rfl⟩
    · exact ⟨0, hg, by ext k; cases k <;> simp⟩
    · exact ⟨c, hc,
        (ord_eq_zero_iff.mp (Nat.le_zero.mp ((ord_prependList_le_iff [c] w 0).mp hord))) ▸ rfl⟩
    · have h1 : prependList [c, g] w 1 = 0 := eq_zero_of_ord_le (by omega)
      simp at h1; omega
  rw [USeq_def, tpCard_def, tpSet_HSeq_sub_one_eq hg hh 1, heq,
    Set.InjOn.ncard_image (fun _ _ _ _ h ↦ by simpa using congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h),
    Set.ncard_coe_finset, Finset.card_range]

private theorem ncard_biUnion_range_fin {α : Type*} (k : ℕ) (f : ℕ → Set α)
    (hfin : ∀ c < k, (f c).Finite) (hdisj : ∀ c₁ < k, ∀ c₂ < k, c₁ ≠ c₂ → Disjoint (f c₁) (f c₂))
    {m : ℕ} (hcard : ∀ c < k, (f c).ncard = m) :
    (⋃ c ∈ (Finset.range k : Set ℕ), f c).Finite ∧
      (⋃ c ∈ (Finset.range k : Set ℕ), f c).ncard = k * m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun _ hc ↦ hfin _ (by omega))
      (fun _ h₁ _ h₂ ↦ hdisj _ (by omega) _ (by omega)) (fun _ hc ↦ hcard _ (by omega))
    have hdisj_k : Disjoint (f k) (⋃ c ∈ (Finset.range k : Set ℕ), f c) :=
      Set.disjoint_iUnion_right.mpr fun c ↦ Set.disjoint_iUnion_right.mpr fun hc ↦
        hdisj k (Nat.lt_succ_self k) c (Nat.lt_succ_of_lt (by simpa using hc)) (by
          simp only [Finset.mem_coe, Finset.mem_range] at hc; omega)
    rw [Finset.range_add_one, Finset.coe_insert, Set.biUnion_insert]
    exact ⟨(hfin k (by omega)).union ih'.1, by
      rw [Set.ncard_union_eq hdisj_k (hfin k (by omega)) ih'.1, hcard k (by omega), ih'.2]; ring⟩

private theorem ncard_ep_slices {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (idx m k : ℕ)
    (step : ℕ → (ℕ →₀ ℕ) → (ℕ →₀ ℕ)) (hinj : ∀ b, Function.Injective (step b))
    (hcoord : ∀ b w, ord w ≤ m → step b w idx = b) :
    (⋃ b ∈ (Finset.range k : Set ℕ), step b '' {w ∈ Ep g h | ord w ≤ m}).Finite ∧
      (⋃ b ∈ (Finset.range k : Set ℕ), step b '' {w ∈ Ep g h | ord w ≤ m}).ncard =
        k * USeq g h m :=
  ncard_biUnion_range_fin k (fun b ↦ step b '' {w ∈ Ep g h | ord w ≤ m})
    (fun _ _ ↦ (tpSet_HSeq_sub_one_eq hg hh m ▸ tpSet_finite hg hh _).image _)
    (fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦ by
      have hm := congrArg (fun f : ℕ →₀ ℕ ↦ f idx) (h1.trans h2.symm)
      rw [hcoord b₁ w₁ hw₁.2, hcoord b₂ w₂ hw₂.2] at hm; exact hne hm)
    (fun b _ ↦ by
      rw [Set.InjOn.ncard_image (fun _ _ _ _ heq ↦ hinj b heq), ← tpSet_HSeq_sub_one_eq hg hh m,
        ← tpCard_def, ← USeq_def])

/-- Recurrence `USeq g h (n + 2) = g * USeq g h (n + 1) + h * USeq g h n` (`prop:Un`). -/
theorem USeq_rec {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (n : ℕ) :
    USeq g h (n + 2) = g * USeq g h (n + 1) + h * USeq g h n := by
  let f1 (c : ℕ) : Set (ℕ →₀ ℕ) := (fun w ↦ prependList [c] w) '' {ε ∈ Ep g h | ord ε ≤ n + 1}
  let f2 (c : ℕ) : Set (ℕ →₀ ℕ) := (fun w ↦ prependList [c, g] w) '' {ε ∈ Ep g h | ord ε ≤ n}
  have hU1 := ncard_ep_slices hg hh 0 (n + 1) g (fun c w ↦ prependList [c] w)
    (fun c _ _ h ↦ (prependList_inj_right [c]).mp h) (fun _ _ _ ↦ by simp)
  have hU2 := ncard_ep_slices hg hh 0 n h (fun c w ↦ prependList [c, g] w)
    (fun c _ _ h ↦ (prependList_inj_right [c, g]).mp h) (fun _ _ _ ↦ by simp)
  have hdisj12 : Disjoint (⋃ c ∈ (Finset.range g : Set ℕ), f1 c)
      (⋃ c ∈ (Finset.range h : Set ℕ), f2 c) := by
    rw [Set.disjoint_left]; rintro _ hx1 hx2
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_image, f1, f2] at hx1 hx2
    rcases hx1 with ⟨_, hc₁, w₁, hw₁, rfl⟩; rcases hx2 with ⟨_, _, w₂, hw₂, heq⟩
    exact prependList_single_ne_prependList_pair_g hc₁ hw₁.1 hw₂.1 heq.symm
  have heq_set : {ε ∈ Ep g h | ord ε ≤ n + 2} =
      (⋃ c ∈ (Finset.range g : Set ℕ), f1 c) ∪ (⋃ c ∈ (Finset.range h : Set ℕ), f2 c) := by
    ext ε; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_range, Set.mem_image, f1, f2]
    refine ⟨fun ⟨hEp, hord⟩ ↦ ?_, ?_⟩
    · rcases ep_cases_left hEp with rfl | ⟨c, hc, w, hw, rfl⟩ | ⟨c, hc, w, hw, rfl⟩
      · exact .inl ⟨0, hg, 0, ⟨zero_mem_ep hg hh, by simp⟩, by ext k; cases k <;> simp⟩
      · exact .inl ⟨c, hc, w, ⟨hw, (ord_prependList_le_iff [c] w (n + 1)).mp hord⟩, rfl⟩
      · exact .inr ⟨c, hc, w, ⟨hw, (ord_prependList_le_iff [c, g] w n).mp hord⟩, rfl⟩
    · rintro (⟨c, hc, w, ⟨hw, hord⟩, rfl⟩ | ⟨c, hc, w, ⟨hw, hord⟩, rfl⟩)
      · exact ⟨prependList_mem_ep (isEpList_cons_single hc .nil) hw,
          (ord_prependList_le_iff [c] w (n + 1)).mpr hord⟩
      · exact ⟨prependList_mem_ep (isEpList_cons_pair hc .nil) hw,
          (ord_prependList_le_iff [c, g] w n).mpr hord⟩
  conv_lhs => rw [USeq_def, tpCard_def, tpSet_HSeq_sub_one_eq hg hh (n + 2)]
  rw [heq_set, Set.ncard_union_eq hdisj12 hU1.1 hU2.1, hU1.2, hU2.2]

/-- Value `USeq g h 2 = g^2 + h`. -/
theorem USeq_two {g h : ℕ} (hg : 0 < g) (hh : 0 < h) : USeq g h 2 = g ^ 2 + h := by
  rw [USeq_rec hg hh 0, USeq_one hg hh, USeq_zero hg hh]; ring

/-- `USeq g h n = recSeq g h 1 g n` (`prop:Un`). -/
theorem USeq_eq_recSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (n : ℕ) :
    USeq g h n = recSeq g h 1 g n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [USeq_zero hg hh]
  | one => simp [USeq_one hg hh]
  | more k ih0 ih1 => rw [USeq_rec hg hh k, recSeq_add_two, ih0, ih1]

/-- Exact cardinality `#T_p(HSeq g h n - 1) = recSeq g h 1 g n`. -/
theorem tpCard_HSeq_sub_one_eq_recSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (n : ℕ) :
    tpCard g h (HSeq g h n - 1) = recSeq g h 1 g n :=
  (USeq_def g h n).symm ▸ USeq_eq_recSeq hg hh n

/-- Binet leading-coefficient ratio `a₁(recSeq g h 1 g) / a₀ = v`. -/
theorem a1Const_recSeq_one_div_a0Const {g h : ℕ} (hh : 0 < h) :
    a1Const g h (recSeq g h 1 g) / a0Const g h = vConst g h := by
  rw [a1Const_def, a0Const_def, recSeq_zero, recSeq_one, vConst_eq_alpha_div_add_one hh]
  have hα := charRootAlpha_ne_zero (g := g) hh; have hsq := charRootAlpha_sq g h
  have hα1 : charRootAlpha g h + 1 ≠ 0 := by linarith [charRootAlpha_pos (g := g) hh]
  have hgap := (charRootAlpha_sub_charRootBeta_pos (g := g) hh).ne'
  rw [Nat.cast_one, show (g : ℝ) * charRootAlpha g h + (h : ℝ) * 1 = charRootAlpha g h ^ 2 by
      linarith, show ((g : ℝ) + 1) * charRootAlpha g h + (h : ℝ) =
      charRootAlpha g h * (charRootAlpha g h + 1) by linear_combination -hsq]
  field_simp

/-- `cor:un` (part 1): `|U_n - v H_{n+1}| ≤ C * β₀^{n+1}`. -/
theorem USeq_sub_vConst_mul_HSeq {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    ∃ C > 0, ∀ n : ℕ,
      |(USeq g h n : ℝ) - vConst g h * (HSeq g h n : ℝ)| ≤ C * betaAbs g h ^ (n + 1) := by
  obtain ⟨C, hCpos, hC⟩ := G_eq_ratio_H_add_err hh (isRecurrenceSeq_recSeq g h 1 g)
  exact ⟨C, hCpos, fun n ↦ by
    rw [USeq_eq_recSeq hg hh n, ← a1Const_recSeq_one_div_a0Const hh]; exact hC n⟩

/-- `cor:un` (big-O form): `U_n - v H_{n+1} = O(β₀^n)`. -/
theorem USeq_sub_vConst_mul_HSeq_isBigO {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    (fun n : ℕ ↦ (USeq g h n : ℝ) - vConst g h * (HSeq g h n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ betaAbs g h ^ n) := by
  obtain ⟨C, _, hC⟩ := USeq_sub_vConst_mul_HSeq hg hh
  refine Asymptotics.isBigO_iff.mpr ⟨C * betaAbs g h, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (betaAbs_pos hh).le n)]
  exact (hC n).trans_eq (by rw [pow_succ']; ring)

/-- Corrected unconditional bound for `#T_p(HSeq g h n - 1)`:
`|#T_p(HSeq g h n - 1) - v (HSeq g h n - 1)| ≤ C * (1 + β₀^{n+1})`. -/
theorem tpCard_HSeq_sub_one_asymptotic {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    ∃ C > 0, ∀ n : ℕ,
      |(tpCard g h (HSeq g h n - 1) : ℝ) - vConst g h * ((HSeq g h n - 1 : ℕ) : ℝ)| ≤
        C * (1 + betaAbs g h ^ (n + 1)) := by
  obtain ⟨Cu, _, hCu⟩ := USeq_sub_vConst_mul_HSeq hg hh
  refine ⟨max Cu 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  rw [Nat.cast_sub (hseq_pos hg n), Nat.cast_one, ← USeq_def g h n,
    show (USeq g h n : ℝ) - vConst g h * ((HSeq g h n : ℝ) - 1) =
      ((USeq g h n : ℝ) - vConst g h * (HSeq g h n : ℝ)) + vConst g h by ring]
  have htri := (abs_add_le _ _).trans (add_le_add (hCu n)
    ((abs_of_pos (vConst_pos (g := g) hh)).symm ▸ (vConst_lt_one (g := g) hh).le))
  nlinarith [le_max_left Cu 1, le_max_right Cu 1, pow_nonneg (betaAbs_pos (g := g) hh).le (n + 1)]

/-- Under `1 ≤ betaAbs g h`, the second claim of `cor:un` (`O(β₀^n)`) holds verbatim. -/
theorem tpCard_HSeq_sub_one_asymptotic_of_one_le_betaAbs {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hβ : 1 ≤ betaAbs g h) :
    ∃ C > 0, ∀ n : ℕ,
      |(tpCard g h (HSeq g h n - 1) : ℝ) - vConst g h * ((HSeq g h n - 1 : ℕ) : ℝ)| ≤
        C * betaAbs g h ^ (n + 1) := by
  obtain ⟨C, _, hC⟩ := tpCard_HSeq_sub_one_asymptotic hg hh
  exact ⟨2 * C, by positivity, fun n ↦ (hC n).trans (by nlinarith [one_le_pow₀ hβ (n := n + 1)])⟩

/-- Counterexample witnessing that the second claim of `cor:un` fails when `β₀ < 1`:
for `(g, h) = (2, 1)`, `β₀ < 1` and `#T_p(H_{n+1} - 1) - v (H_{n+1} - 1)` converges to
`v > 0`, so it is not `O(β₀^{n+1})`. -/
theorem cor_un_tpCard_counterexample :
    betaAbs 2 1 < 1 ∧
      ¬ ∃ C > 0, ∀ n : ℕ,
        |(tpCard 2 1 (HSeq 2 1 n - 1) : ℝ) - vConst 2 1 * ((HSeq 2 1 n - 1 : ℕ) : ℝ)| ≤
          C * betaAbs 2 1 ^ (n + 1) := by
  have hg : 0 < (2 : ℕ) := Nat.zero_lt_two; have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hβ_lt : betaAbs 2 1 < 1 := by
    rw [betaAbs_eq_neg_charRootBeta hh, charRootBeta_one 2]
    have hsqrt : Real.sqrt 8 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; norm_num; linarith
  refine ⟨hβ_lt, fun ⟨C, hCpos, hC⟩ ↦ ?_⟩
  obtain ⟨Cu, _, hCu⟩ := USeq_sub_vConst_mul_HSeq hg hh
  have hv_pos : 0 < vConst 2 1 := vConst_pos hh
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < (vConst 2 1 / 2) / (C + Cu) by positivity) hβ_lt
  have hbd := hC N; rw [Nat.cast_sub (hseq_pos hg N), Nat.cast_one, ← USeq_def 2 1 N] at hbd
  have h1 := abs_sub ((USeq 2 1 N : ℝ) - vConst 2 1 * ((HSeq 2 1 N : ℝ) - 1))
    ((USeq 2 1 N : ℝ) - vConst 2 1 * (HSeq 2 1 N : ℝ))
  rw [show ((USeq 2 1 N : ℝ) - vConst 2 1 * ((HSeq 2 1 N : ℝ) - 1)) -
      ((USeq 2 1 N : ℝ) - vConst 2 1 * (HSeq 2 1 N : ℝ)) = vConst 2 1 by ring,
    abs_of_pos hv_pos] at h1
  have hsum_lt : (C + Cu) * betaAbs 2 1 ^ (N + 1) < vConst 2 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (betaAbs_pos (g := 2) hh).le hβ_lt.le
      (Nat.le_succ N)) (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left hN (by positivity)).trans_eq (by field_simp))
  linarith [hCu N]

private theorem isEpList_append_replicate_zero {g h : ℕ} (hg : 0 < g) (k : ℕ)
    {l : List ℕ} (hl : IsEpList g h l) : IsEpList g h (l ++ List.replicate k 0) := by
  induction k with
  | zero => simpa using hl
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc]; exact .snoc_single ih hg

private theorem ofList_append_single (l : List ℕ) (c : ℕ) :
    ofList (l ++ [c]) = ofList l + Finsupp.single l.length c := by
  ext i; rw [Finsupp.add_apply, ofList_apply, ofList_apply, Finsupp.single_apply]
  rcases lt_trichotomy i l.length with hi | rfl | hi
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, show l.length ≠ i by omega]
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi.le,
      List.getElem?_eq_none hi.le,
      List.getElem?_eq_none (by simp; omega : [c].length ≤ i - l.length),
      show l.length ≠ i by omega]

private theorem ofList_append_pair (l : List ℕ) (b c : ℕ) :
    ofList (l ++ [b, c]) =
      ofList l + Finsupp.single l.length b + Finsupp.single (l.length + 1) c := by
  rw [show l ++ [b, c] = (l ++ [b]) ++ [c] from by simp, ofList_append_single,
    ofList_append_single, List.length_append, List.length_singleton]

private theorem isEpList_pad {g h m : ℕ} (hg : 0 < g) {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h)
    (hord : ord w ≤ m) :
    IsEpList g h (toList w ++ List.replicate (m - ord w) 0) ∧
      ofList (toList w ++ List.replicate (m - ord w) 0) = w ∧
      (toList w ++ List.replicate (m - ord w) 0).length = m :=
  ⟨isEpList_append_replicate_zero hg _ (mem_ep_def.mp hw).2.2,
    by rw [ofList_append_replicate_zero, ofList_toList], by simp [length_toList]; omega⟩

private theorem mem_tpSet_add_single {g h m b X : ℕ} (hg : 0 < g) (hh : 0 < h) (hb : b < g)
    {w : ℕ →₀ ℕ} (hwEp : w ∈ Ep g h) (hword : ord w ≤ m)
    (hle : evalSeq (HSeq g h) w + b * HSeq g h m ≤ X) :
    w + Finsupp.single m b ∈ TpSet g h X := by
  obtain ⟨hl, heq, hlen⟩ := isEpList_pad hg hwEp hword
  have hmem := (by rw [ofList_append_single, hlen, heq] :
    ofList ((toList w ++ List.replicate (m - ord w) 0) ++ [b]) = w + Finsupp.single m b) ▸
    (ofList_mem_ep_iff hg hh _).mpr (.snoc_single hl hb)
  exact mem_tpSet_iff.mpr ⟨mem_e_iff.mpr (.inl hmem), by rwa [evalSeq_add, evalSeq_single], hmem⟩

private theorem mem_tpSet_add_pair {g h m b X : ℕ} (hg : 0 < g) (hh : 0 < h) (hb : b < h)
    {w : ℕ →₀ ℕ} (hwEp : w ∈ Ep g h) (hword : ord w ≤ m)
    (hle : evalSeq (HSeq g h) w + b * HSeq g h m + g * HSeq g h (m + 1) ≤ X) :
    w + Finsupp.single m b + Finsupp.single (m + 1) g ∈ TpSet g h X := by
  obtain ⟨hl, heq, hlen⟩ := isEpList_pad hg hwEp hword
  have hmem := (by rw [ofList_append_pair, hlen, heq] :
    ofList ((toList w ++ List.replicate (m - ord w) 0) ++ [b, g]) =
      w + Finsupp.single m b + Finsupp.single (m + 1) g) ▸
    (ofList_mem_ep_iff hg hh _).mpr (.snoc_pair hl hb)
  exact mem_tpSet_iff.mpr ⟨mem_e_iff.mpr (.inl hmem),
    by rwa [evalSeq_add, evalSeq_add, evalSeq_single, evalSeq_single], hmem⟩

private theorem isEpList_snoc_cases {g h : ℕ} {l : List ℕ} (hl : IsEpList g h l) (hne : l ≠ []) :
    (∃ l' c, c < g ∧ l = l' ++ [c] ∧ IsEpList g h l') ∨
      (∃ l' c, c < h ∧ l = l' ++ [c, g] ∧ IsEpList g h l') := by
  cases hl with
  | nil => exact absurd rfl hne
  | snoc_single hl' hc => exact .inl ⟨_, _, hc, rfl, hl'⟩
  | snoc_pair hl' hc => exact .inr ⟨_, _, hc, rfl, hl'⟩

private theorem ep_snoc_step {g h m : ℕ} (hg : 0 < g) (hh : 0 < h) {δ : ℕ →₀ ℕ}
    (hδ : δ ∈ Ep g h) (hord : ord δ ≤ m + 1) :
    (δ m < g ∧ ∃ w ∈ Ep g h, ord w ≤ m ∧ δ = w + Finsupp.single m (δ m)) ∨
      (1 ≤ m ∧ δ m = g ∧ ∃ w ∈ Ep g h, ord w ≤ m - 1 ∧ δ (m - 1) < h ∧
        δ = w + Finsupp.single (m - 1) (δ (m - 1)) + Finsupp.single m g) := by
  by_cases h0 : δ m = 0
  · refine .inl ⟨h0 ▸ hg, δ, hδ, ord_le_iff.mpr fun k hk ↦ ?_, by simp [h0]⟩
    rcases eq_or_lt_of_le hk with rfl | _ <;> [exact h0; exact eq_zero_of_ord_le (by omega)]
  · have hord_eq : ord δ = m + 1 :=
      le_antisymm hord (Nat.succ_le_of_lt (lt_ord_of_ne_zero h0))
    have hne : toList δ ≠ [] := List.ne_nil_of_length_pos (by rw [length_toList, hord_eq]; omega)
    rcases isEpList_snoc_cases (mem_ep_def.mp hδ).2.2 hne with
      ⟨l', c, hc, heq, hl'⟩ | ⟨l', c, hc, heq, hl'⟩
    · have hlen : l'.length = m := by
        have := congrArg List.length heq; simp [length_toList, hord_eq] at this; omega
      have hδ_eq := congrArg ofList heq; rw [ofList_toList, ofList_append_single, hlen] at hδ_eq
      have hord_l : ord (ofList l') ≤ m := (ord_ofList_le l').trans hlen.le
      have hm_eq : δ m = c := by
        simpa [eq_zero_of_ord_le hord_l] using congrArg (fun f : ℕ →₀ ℕ ↦ f m) hδ_eq
      exact .inl ⟨hm_eq ▸ hc, ofList l', (ofList_mem_ep_iff hg hh l').mpr hl',
        hord_l, hm_eq.symm ▸ hδ_eq⟩
    · have hlen : l'.length = m - 1 ∧ 1 ≤ m := by
        have := congrArg List.length heq; simp [length_toList, hord_eq] at this; omega
      have hδ_eq := congrArg ofList heq
      rw [ofList_toList, ofList_append_pair, hlen.1, show m - 1 + 1 = m by omega] at hδ_eq
      have hord_m : ord (ofList l') ≤ m - 1 := (ord_ofList_le l').trans hlen.1.le
      have hc_eq : δ (m - 1) = c := by
        simpa [eq_zero_of_ord_le hord_m, Finsupp.single_eq_of_ne (by omega : m - 1 ≠ m)] using
          congrArg (fun f : ℕ →₀ ℕ ↦ f (m - 1)) hδ_eq
      have hm_eq : δ m = g := by
        simpa [eq_zero_of_ord_le (hord_m.trans (Nat.sub_le m 1)),
          Finsupp.single_eq_of_ne (by omega : m ≠ m - 1)] using
          congrArg (fun f : ℕ →₀ ℕ ↦ f m) hδ_eq
      exact .inr ⟨hlen.2, hm_eq, ofList l', (ofList_mem_ep_iff hg hh l').mpr hl', hord_m,
        hc_eq ▸ hc, hc_eq.symm ▸ hδ_eq⟩

private theorem e_snoc_cases_of_ord_ge_three {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) {n : ℕ} (hord : ord ε = n) (hn : 3 ≤ n) :
    (∃ u ∈ E g h, ord u ≤ n - 1 ∧ ∃ a, 0 < a ∧ a < g ∧ ε = u + Finsupp.single (n - 1) a) ∨
      (∃ u ∈ E g h, ord u ≤ n - 2 ∧ ∃ a < h,
        ε = u + Finsupp.single (n - 2) a + Finsupp.single (n - 1) g) := by
  rcases e_cases_left hε with hEp | ⟨w, hw, rfl⟩
  · have : ε (n - 1) ≠ 0 := hord ▸ ne_zero_ord_sub_one (ord_pos_iff.mp (by omega))
    rcases ep_snoc_step hg hh hEp (m := n - 1) (by omega) with
      ⟨hlt, u, hu, hu_ord, hε_eq⟩ | ⟨_, _, u, hu, hu_ord, hlt, hε_eq⟩
    · exact .inl ⟨u, mem_e_iff.mpr (.inl hu), hu_ord, ε (n - 1), by omega, hlt, hε_eq⟩
    · exact .inr ⟨u, mem_e_iff.mpr (.inl hu), by omega, ε (n - 2), hlt,
        by rwa [show n - 1 - 1 = n - 2 by omega] at hε_eq⟩
  · have hlen_w : ord w = n - 1 := by
      have := congrArg List.length (toList_prependList_cons (a := g) (w := w) (Or.inl hg.ne'))
      simp only [length_toList, hord, List.length_cons] at this; omega
    have : w (n - 2) ≠ 0 := by
      rw [show n - 2 = ord w - 1 by omega]; exact ne_zero_ord_sub_one (ord_pos_iff.mp (by omega))
    have hprep1 : ∀ u m a, prependList [g] (u + Finsupp.single m a) =
        prependList [g] u + Finsupp.single (m + 1) a := fun u m a ↦ by
      ext k; rcases k with _ | k <;> simp [prependList_apply, Finsupp.single_apply]
    rcases ep_snoc_step hg hh hw (m := n - 2) (by omega) with
      ⟨hlt, u, hu, hu_ord, hw_eq⟩ | ⟨_, _, u, hu, hu_ord, hlt, hw_eq⟩
    · refine .inl ⟨prependList [g] u, mem_e_iff.mpr (.inr (prependList_mem_em hu)),
        ((ord_prependList_le_iff [g] u (n - 2)).mpr hu_ord).trans (by simp; omega),
        w (n - 2), by omega, hlt, ?_⟩
      conv_lhs => rw [hw_eq, hprep1, show n - 2 + 1 = n - 1 by omega]
    · rw [show n - 2 - 1 = n - 3 by omega] at hu_ord hlt hw_eq
      refine .inr ⟨prependList [g] u, mem_e_iff.mpr (.inr (prependList_mem_em hu)),
        ((ord_prependList_le_iff [g] u (n - 3)).mpr hu_ord).trans (by simp; omega),
        w (n - 3), hlt, ?_⟩
      conv_lhs => rw [hw_eq, hprep1, hprep1]
      rw [show n - 3 + 1 = n - 2 by omega, show n - 2 + 1 = n - 1 by omega]

private theorem add_single_at {w : ℕ →₀ ℕ} {m b : ℕ} (hw : ord w ≤ m) :
    (w + Finsupp.single m b) m = b := by simp [eq_zero_of_ord_le hw]

private theorem add_pair_at_fst {w : ℕ →₀ ℕ} {m b c : ℕ} (hw : ord w ≤ m) :
    (w + Finsupp.single m b + Finsupp.single (m + 1) c) m = b := by
  simp [eq_zero_of_ord_le hw, Finsupp.single_eq_of_ne (by omega : m ≠ m + 1)]

private theorem add_pair_at_snd {w : ℕ →₀ ℕ} {m b c : ℕ} (hw : ord w ≤ m) :
    (w + Finsupp.single m b + Finsupp.single (m + 1) c) (m + 1) = c := by
  simp [eq_zero_of_ord_le (hw.trans (Nat.le_succ m)),
    Finsupp.single_eq_of_ne (by omega : m + 1 ≠ m)]

private theorem ord_le_of_tpSet {g h m X' : ℕ} (hg : 0 < g) (hh : 0 < h) (hX' : X' < HSeq g h m)
    {w : ℕ →₀ ℕ} (hw : w ∈ TpSet g h X') : ord w ≤ m :=
  (evalSeq_HSeq_lt_iff_ord_le hg hh (mem_tpSet_iff.mp hw).1).mp
    (lt_of_le_of_lt (mem_tpSet_iff.mp hw).2.1 hX')

private theorem tpCard_split_single {g h m a X' X : ℕ} (hg : 0 < g) (hh : 0 < h)
    (ha : a < g) (hX' : X' < HSeq g h m) (hX : X = X' + a * HSeq g h m) :
    tpCard g h X = a * USeq g h m + tpCard g h X' := by
  let slice (b : ℕ) : Set (ℕ →₀ ℕ) := (fun w ↦ w + Finsupp.single m b) '' {w ∈ Ep g h | ord w ≤ m}
  have hU := ncard_ep_slices hg hh m m a (fun b w ↦ w + Finsupp.single m b)
    (fun _ _ _ h ↦ add_right_cancel h) (fun _ _ hw ↦ add_single_at hw)
  have htop : ((fun w ↦ w + Finsupp.single m a) '' TpSet g h X').Finite ∧
      ((fun w ↦ w + Finsupp.single m a) '' TpSet g h X').ncard = tpCard g h X' :=
    ⟨(tpSet_finite hg hh X').image _,
      by rw [Set.InjOn.ncard_image (fun _ _ _ _ heq ↦ add_right_cancel heq), tpCard_def]⟩
  have hdisj_top : Disjoint (⋃ b ∈ (Finset.range a : Set ℕ), slice b)
      ((fun w ↦ w + Finsupp.single m a) '' TpSet g h X') := by
    rw [Set.disjoint_left]; rintro _ hx1 ⟨w₂, hw₂, heq⟩
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_image, slice] at hx1
    rcases hx1 with ⟨_, _, w₁, hw₁, rfl⟩
    have hm := congrArg (fun f : ℕ →₀ ℕ ↦ f m) heq
    rw [add_single_at hw₁.2, add_single_at (ord_le_of_tpSet hg hh hX' hw₂)] at hm; omega
  have hgm : g * HSeq g h m < HSeq g h (m + 1) := match m with
    | 0 => by rw [HSeq_zero, HSeq_one]; omega
    | _ + 1 => by
        rw [HSeq_add_two]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hh (hseq_pos hg _))
  have hX_lt : X < HSeq g h (m + 1) :=
    (by nlinarith : X < (a + 1) * HSeq g h m).trans_le ((Nat.mul_le_mul_right _ ha).trans hgm.le)
  have heq_set : TpSet g h X = (⋃ b ∈ (Finset.range a : Set ℕ), slice b) ∪
      ((fun w ↦ w + Finsupp.single m a) '' TpSet g h X') := by
    ext δ; simp only [mem_tpSet_iff, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_range, Set.mem_image, slice]
    refine ⟨fun ⟨hδE, hδX, hδEp⟩ ↦ ?_, ?_⟩
    · have hord := (evalSeq_HSeq_lt_iff_ord_le hg hh hδE).mp (lt_of_le_of_lt hδX hX_lt)
      have hδm_le : δ m ≤ a := by
        by_contra hgt; rw [evalSeq_eq_sum_range hord, Finset.sum_range_succ] at hδX
        have hmul := Nat.mul_le_mul_right (HSeq g h m) (by omega : a + 1 ≤ δ m)
        rw [Nat.add_mul, one_mul] at hmul; omega
      rcases ep_snoc_step hg hh hδEp hord with ⟨_, w, hwEp, hword, hδ_eq⟩ | ⟨_, _, _⟩
      · rcases Nat.lt_or_eq_of_le hδm_le with hlt | heqm
        · exact .inl ⟨δ m, hlt, w, ⟨hwEp, hword⟩, hδ_eq.symm⟩
        · refine .inr ⟨w, ⟨mem_e_iff.mpr (.inl hwEp), ?_, hwEp⟩, by rw [← heqm, ← hδ_eq]⟩
          have := congrArg (evalSeq (HSeq g h)) hδ_eq
          rw [evalSeq_add, evalSeq_single, heqm] at this; omega
      · omega
    · rintro (⟨b, hb, w, ⟨hwEp, hword⟩, rfl⟩ | ⟨w, ⟨hwE, hwX', hwEp⟩, rfl⟩)
      · exact mem_tpSet_iff.mp (mem_tpSet_add_single hg hh (hb.trans ha) hwEp hword (by
          nlinarith [(evalSeq_HSeq_lt_iff_ord_le hg hh (mem_e_iff.mpr (.inl hwEp))).mpr hword]))
      · exact mem_tpSet_iff.mp (mem_tpSet_add_single hg hh ha hwEp
          (ord_le_of_tpSet hg hh hX' (mem_tpSet_iff.mpr ⟨hwE, hwX', hwEp⟩)) (by omega))
  rw [tpCard_def, heq_set, Set.ncard_union_eq hdisj_top hU.1 htop.1, hU.2, htop.2]

private theorem tpCard_split_pair {g h m a X' X : ℕ} (hg : 0 < g) (hh : 0 < h)
    (ha : a < h) (hX' : X' < HSeq g h m)
    (hX : X = X' + a * HSeq g h m + g * HSeq g h (m + 1)) :
    tpCard g h X = g * USeq g h (m + 1) + a * USeq g h m + tpCard g h X' := by
  let f1 (b : ℕ) : Set (ℕ →₀ ℕ) :=
    (fun w ↦ w + Finsupp.single (m + 1) b) '' {w ∈ Ep g h | ord w ≤ m + 1}
  let f2 (b : ℕ) : Set (ℕ →₀ ℕ) :=
    (fun w ↦ w + Finsupp.single m b + Finsupp.single (m + 1) g) '' {w ∈ Ep g h | ord w ≤ m}
  have hU1 := ncard_ep_slices hg hh (m + 1) (m + 1) g (fun b w ↦ w + Finsupp.single (m + 1) b)
    (fun _ _ _ h ↦ add_right_cancel h) (fun _ _ hw ↦ add_single_at hw)
  have hU2 := ncard_ep_slices hg hh m m a
    (fun b w ↦ w + Finsupp.single m b + Finsupp.single (m + 1) g)
    (fun _ _ _ h ↦ add_right_cancel (add_right_cancel h)) (fun _ _ hw ↦ add_pair_at_fst hw)
  let topSlice : Set (ℕ →₀ ℕ) :=
    (fun w ↦ w + Finsupp.single m a + Finsupp.single (m + 1) g) '' TpSet g h X'
  have htop : topSlice.Finite ∧ topSlice.ncard = tpCard g h X' :=
    ⟨(tpSet_finite hg hh X').image _, by
      rw [Set.InjOn.ncard_image (fun _ _ _ _ h ↦ add_right_cancel (add_right_cancel h)),
        tpCard_def]⟩
  have hdisj_12t : Disjoint (⋃ b ∈ (Finset.range g : Set ℕ), f1 b)
      ((⋃ b ∈ (Finset.range a : Set ℕ), f2 b) ∪ topSlice) := by
    rw [Set.disjoint_left]; rintro _ hx1 hx2
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_image, Set.mem_union,
      f1, f2, topSlice] at hx1 hx2
    rcases hx1 with ⟨_, _, w₁, hw₁, rfl⟩
    rcases hx2 with ⟨_, _, w₂, hw₂, heq⟩ | ⟨w₂, hw₂, heq⟩ <;>
      have hm := congrArg (fun f : ℕ →₀ ℕ ↦ f (m + 1)) heq
    · rw [add_single_at hw₁.2, add_pair_at_snd hw₂.2] at hm; omega
    · rw [add_single_at hw₁.2, add_pair_at_snd (ord_le_of_tpSet hg hh hX' hw₂)] at hm; omega
  have hdisj_2t : Disjoint (⋃ b ∈ (Finset.range a : Set ℕ), f2 b) topSlice := by
    rw [Set.disjoint_left]; rintro _ hx1 ⟨w₂, hw₂, heq⟩
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_image, f2] at hx1
    rcases hx1 with ⟨_, _, w₁, hw₁, rfl⟩; have hm := congrArg (fun f : ℕ →₀ ℕ ↦ f m) heq
    rw [add_pair_at_fst hw₁.2, add_pair_at_fst (ord_le_of_tpSet hg hh hX' hw₂)] at hm; omega
  have hX_lt : X < HSeq g h (m + 2) := by rw [HSeq_add_two]; nlinarith
  have heq_set : TpSet g h X = (⋃ b ∈ (Finset.range g : Set ℕ), f1 b) ∪
      ((⋃ b ∈ (Finset.range a : Set ℕ), f2 b) ∪ topSlice) := by
    ext δ; simp only [mem_tpSet_iff, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_range, Set.mem_image, f1, f2, topSlice]
    refine ⟨fun ⟨hδE, hδX, hδEp⟩ ↦ ?_, ?_⟩
    · have hord := (evalSeq_HSeq_lt_iff_ord_le hg hh hδE).mp (lt_of_le_of_lt hδX hX_lt)
      rcases ep_snoc_step hg hh hδEp hord with
        ⟨hlt_g, w, hwEp, hword, hδ_eq⟩ | ⟨_, heq_g, w, hwEp, hword, _, hδ_eq⟩
      · exact .inl ⟨δ (m + 1), hlt_g, w, ⟨hwEp, hword⟩, hδ_eq.symm⟩
      · rw [Nat.add_sub_cancel] at hword hδ_eq
        have hdm_le : δ m ≤ a := by
          by_contra hgt; rw [evalSeq_eq_sum_range hord, Finset.sum_range_succ,
            Finset.sum_range_succ, heq_g] at hδX
          have hmul := Nat.mul_le_mul_right (HSeq g h m) (by omega : a + 1 ≤ δ m)
          rw [Nat.add_mul, one_mul] at hmul; omega
        rcases Nat.lt_or_eq_of_le hdm_le with hlt_a | heq_a
        · exact .inr (.inl ⟨δ m, hlt_a, w, ⟨hwEp, hword⟩, hδ_eq.symm⟩)
        · refine .inr (.inr ⟨w, ⟨mem_e_iff.mpr (.inl hwEp), ?_, hwEp⟩, by rw [← heq_a, ← hδ_eq]⟩)
          have := congrArg (evalSeq (HSeq g h)) hδ_eq
          rw [evalSeq_add, evalSeq_add, evalSeq_single, evalSeq_single, heq_a] at this; omega
    · rintro (⟨b, hb, w, ⟨hwEp, hword⟩, rfl⟩ | ⟨b, hb, w, ⟨hwEp, hword⟩, rfl⟩ |
          ⟨w, ⟨hwE, hwX', hwEp⟩, rfl⟩)
      · exact mem_tpSet_iff.mp (mem_tpSet_add_single hg hh hb hwEp hword (by
          nlinarith [(evalSeq_HSeq_lt_iff_ord_le hg hh (mem_e_iff.mpr (.inl hwEp))).mpr hword]))
      · exact mem_tpSet_iff.mp (mem_tpSet_add_pair hg hh (hb.trans ha) hwEp hword (by
          nlinarith [(evalSeq_HSeq_lt_iff_ord_le hg hh (mem_e_iff.mpr (.inl hwEp))).mpr hword]))
      · exact mem_tpSet_iff.mp (mem_tpSet_add_pair hg hh ha hwEp
          (ord_le_of_tpSet hg hh hX' (mem_tpSet_iff.mpr ⟨hwE, hwX', hwEp⟩)) (by omega))
  rw [tpCard_def, heq_set, Set.ncard_union_eq hdisj_12t hU1.1 (hU2.1.union htop.1),
    Set.ncard_union_eq hdisj_2t hU2.1 htop.1, hU1.2, hU2.2, htop.2]; ring

private theorem sum_betaAbs_Icc_split_one {g h n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), betaAbs g h ^ k) + betaAbs g h ^ n =
      ∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by ext k; simp; omega
  rw [hIcc, Finset.sum_insert (by simp; omega)]; ring

private theorem exists_HSeq_interval {g h X : ℕ} (hg : 0 < g) (hh : 0 < h) (hX : 1 ≤ X) :
    ∃ n, 1 ≤ n ∧ HSeq g h (n - 1) ≤ X ∧ X < HSeq g h n := by
  classical
  have hex : ∃ k, X < HSeq g h k :=
    ⟨X + 1, lt_of_lt_of_le (Nat.lt_succ_self X) ((strictMono_HSeq hg hh).id_le (X + 1))⟩
  let n := Nat.find hex; have hn_lt : X < HSeq g h n := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0; have heq0 : n = 0 := (by omega); rw [heq0, HSeq_zero] at hn_lt; omega
  exact ⟨n, hn_pos, not_lt.mp (Nat.find_min hex (by omega : n - 1 < n)), hn_lt⟩

/-- `thm:Tp(X)` (uniform finite bound): `#T_p(X) = v X + O(∑_{k=1}^n β₀^k)` for
`HSeq g h (n - 1) ≤ X < HSeq g h n` (`1 ≤ n`). -/
theorem tpCard_sub_vConst_bound {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    ∃ C > 0, ∀ n X : ℕ, 1 ≤ n → HSeq g h (n - 1) ≤ X → X < HSeq g h n →
      |(tpCard g h X : ℝ) - vConst g h * (X : ℝ)| ≤
        C * ∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k := by
  obtain ⟨Cu, _, hCu⟩ := USeq_sub_vConst_mul_HSeq hg hh; have hβ_pos := betaAbs_pos (g := g) hh
  let C : ℝ := max ((HSeq g h 2 : ℝ) / betaAbs g h)
    (max (1 / betaAbs g h) (((max g h : ℕ) : ℝ) * Cu))
  have hCpos : 0 < C :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hseq_pos hg 2) hβ_pos) (le_max_left _ _)
  refine ⟨C, hCpos, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hn hX_lo hX_hi
    have hβ_le_sum : ∀ {m : ℕ}, 1 ≤ m → betaAbs g h ≤ ∑ k ∈ Finset.Icc 1 m, betaAbs g h ^ k :=
      fun {m} hm ↦ by
        simpa using Finset.single_le_sum (f := fun k ↦ betaAbs g h ^ k)
          (fun k _ ↦ pow_nonneg hβ_pos.le k) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    by_cases hn2 : n ≤ 2
    · have hX_lt2 : X < HSeq g h 2 := hX_hi.trans_le ((strictMono_HSeq hg hh).monotone hn2)
      have htp_le2 : (tpCard g h X : ℝ) ≤ (HSeq g h 2 : ℝ) := by
        rw [tpCard_def]; exact_mod_cast (Set.ncard_le_ncard (fun _ h ↦ mem_tSet_iff.mpr
          ⟨(mem_tpSet_iff.mp h).1, (mem_tpSet_iff.mp h).2.1⟩) (tSet_finite hg hh X)).trans
          (by rw [← tCard_def, tCard_eq_add_one hg hh X]; omega)
      have hdiff_le : |(tpCard g h X : ℝ) - vConst g h * (X : ℝ)| ≤ (HSeq g h 2 : ℝ) := by
        have hX_le : (X : ℝ) ≤ (HSeq g h 2 : ℝ) := by exact_mod_cast hX_lt2.le
        have : vConst g h * (X : ℝ) ≤ (HSeq g h 2 : ℝ) := by
          nlinarith [vConst_lt_one (g := g) hh, vConst_pos (g := g) hh,
            Nat.cast_nonneg (α := ℝ) X]
        exact abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ (tpCard g h X : ℝ) from Nat.cast_nonneg _],
          by linarith [mul_nonneg (vConst_pos (g := g) hh).le (Nat.cast_nonneg X)]⟩
      exact ((hdiff_le.trans_eq (by rw [div_mul_cancel₀ _ hβ_pos.ne'])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ_pos.le)).trans
        (mul_le_mul_of_nonneg_left (hβ_le_sum hn) hCpos.le)
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨ε, hεE, hεX⟩ :=
        (isFundamentalSeq_def.mp (isFundamentalSeq_HSeq hg hh)).surjOn (Set.mem_univ X)
      have hord_le : ord ε ≤ n := (evalSeq_HSeq_lt_iff_ord_le hg hh hεE).mp (hεX ▸ hX_hi)
      have hord_gt : n - 1 < ord ε := by
        by_contra hle
        have hlt := (evalSeq_HSeq_lt_iff_ord_le hg hh hεE (n := n - 1)).mpr (Nat.le_of_not_lt hle)
        omega
      have hsub_bd : ∀ {X' m' : ℕ}, 1 ≤ m' → m' < n → X' < HSeq g h m' →
          |(tpCard g h X' : ℝ) - vConst g h * (X' : ℝ)| ≤
            C * ∑ k ∈ Finset.Icc 1 m', betaAbs g h ^ k := fun {X' m'} hm' hm'n hX'_lt ↦ by
        rcases Nat.eq_zero_or_pos X' with rfl | hX'pos
        · have htp0 : tpCard g h 0 = 1 := by simpa [USeq_def, HSeq_zero] using USeq_zero hg hh
          rw [htp0, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, abs_one]
          exact ((show (1 : ℝ) = (1 / betaAbs g h) * betaAbs g h by field_simp).trans_le
            (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              hβ_pos.le)).trans (mul_le_mul_of_nonneg_left (hβ_le_sum hm') hCpos.le)
        · obtain ⟨m, hm1, hm_lo, hm_hi⟩ := exists_HSeq_interval hg hh hX'pos
          have hm_le : m ≤ m' := by
            by_contra hgt; have := (strictMono_HSeq hg hh).monotone (by omega : m' ≤ m - 1); omega
          exact (ih m (by omega) X' hm1 hm_lo hm_hi).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm_le)
              fun k _ _ ↦ pow_nonneg hβ_pos.le k) hCpos.le)
      have hU_bd : ∀ {a m' : ℕ}, a ≤ max g h →
          |(a : ℝ) * ((USeq g h m' : ℝ) - vConst g h * (HSeq g h m' : ℝ))| ≤
            C * betaAbs g h ^ (m' + 1) := fun {a m'} ha ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
        exact ((mul_le_mul (by exact_mod_cast ha) (hCu m') (abs_nonneg _)
          (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
            (pow_nonneg hβ_pos.le _))
      rcases e_snoc_cases_of_ord_ge_three hg hh hεE (by omega : ord ε = n) hn3 with
        ⟨u, huE, hu_ord, a, _, ha_g, hε_eq⟩ | ⟨u, huE, hu_ord, a, ha_h, hε_eq⟩
      · have hX'_lt := (evalSeq_HSeq_lt_iff_ord_le hg hh huE).mpr hu_ord
        have hX_eq : X = evalSeq (HSeq g h) u + a * HSeq g h (n - 1) := by
          have := congrArg (evalSeq (HSeq g h)) hε_eq
          rwa [hεX, evalSeq_add, evalSeq_single] at this
        have hU1 := hU_bd (ha_g.le.trans (le_max_left g h)) (m' := n - 1)
        rw [show n - 1 + 1 = n by omega] at hU1
        rw [show (tpCard g h X : ℝ) - vConst g h * (X : ℝ) = (a : ℝ) * ((USeq g h (n - 1) : ℝ) -
              vConst g h * (HSeq g h (n - 1) : ℝ)) + ((tpCard g h (evalSeq (HSeq g h) u) : ℝ) -
              vConst g h * (evalSeq (HSeq g h) u : ℝ))
            by rw [tpCard_split_single hg hh ha_g hX'_lt hX_eq, hX_eq]; push_cast; ring]
        exact ((abs_add_le _ _).trans
          (add_le_add hU1 (hsub_bd (by omega) (by omega) hX'_lt))).trans_eq
          (by rw [← sum_betaAbs_Icc_split_one (g := g) (h := h) hn]; ring)
      · have hX'_lt := (evalSeq_HSeq_lt_iff_ord_le hg hh huE).mpr hu_ord
        have hX_eq : X = evalSeq (HSeq g h) u + a * HSeq g h (n - 2) + g * HSeq g h (n - 1) := by
          have := congrArg (evalSeq (HSeq g h)) hε_eq
          rwa [hεX, evalSeq_add, evalSeq_add, evalSeq_single, evalSeq_single] at this
        have htp_eq : tpCard g h X = g * USeq g h (n - 1) + a * USeq g h (n - 2) +
            tpCard g h (evalSeq (HSeq g h) u) := by
          simpa only [show n - 2 + 1 = n - 1 by omega] using tpCard_split_pair hg hh ha_h hX'_lt
            (by simpa only [show n - 2 + 1 = n - 1 by omega] using hX_eq)
        have hU1 := hU_bd (le_max_left g h) (m' := n - 1)
        have hU2 := hU_bd (ha_h.le.trans (le_max_right g h)) (m' := n - 2)
        rw [show n - 1 + 1 = n by omega] at hU1; rw [show n - 2 + 1 = n - 1 by omega] at hU2
        have h1 := sum_betaAbs_Icc_split_one (g := g) (h := h) (n := n - 1) (by omega)
        rw [show n - 1 - 1 = n - 2 by omega] at h1
        rw [show (tpCard g h X : ℝ) - vConst g h * (X : ℝ) = (g : ℝ) * ((USeq g h (n - 1) : ℝ) -
              vConst g h * (HSeq g h (n - 1) : ℝ)) + (a : ℝ) * ((USeq g h (n - 2) : ℝ) -
              vConst g h * (HSeq g h (n - 2) : ℝ)) + ((tpCard g h (evalSeq (HSeq g h) u) : ℝ) -
              vConst g h * (evalSeq (HSeq g h) u : ℝ)) by rw [htp_eq, hX_eq]; push_cast; ring]
        exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hU1 hU2))
          (hsub_bd (by omega) (by omega) hX'_lt))).trans_eq
          (by rw [← sum_betaAbs_Icc_split_one (g := g) (h := h) hn, ← h1]; ring)

/-- Sum bound: for `1 ≤ n`, `2 ≤ X`, and `HSeq g h (n - 1) ≤ X`,
`∑_{k=1}^n β₀^k ≤ C * errTerm g h X`. -/
theorem sum_betaAbs_Icc_le_mul_errTerm {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    ∃ C : ℝ, ∀ n X : ℕ, 1 ≤ n → 2 ≤ X → HSeq g h (n - 1) ≤ X →
      (∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k) ≤ C * errTerm g h X := by
  obtain ⟨C, hC⟩ :=
    sum_betaAbs_le_mul_errTerm hg hh (isRecurrenceSeq_HSeq g h) (by simp) (by simp)
  refine ⟨C, fun n X _ hX hHX ↦ ?_⟩
  let δ := Finsupp.single (n - 1) 1; have hord : ord δ = n := by rw [ord_single one_ne_zero]; omega
  simpa [hord] using hC X hX δ (mem_sSet_iff.mpr ⟨mem_e_single hg hh, by simpa [δ] using hHX⟩)

/-- Reverse bound on intervals: for `1 ≤ n`, `HSeq g h (n - 1) ≤ X < HSeq g h n`,
`errTerm g h X ≤ C * ∑_{k=1}^n β₀^k`. -/
theorem errTerm_le_mul_sum_betaAbs_Icc {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    ∃ C > 0, ∀ n X : ℕ, 1 ≤ n → HSeq g h (n - 1) ≤ X → X < HSeq g h n →
      errTerm g h X ≤ C * ∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k := by
  have hβ_pos := betaAbs_pos (g := g) hh; have hα_gt1 := one_lt_charRootAlpha hg hh
  let CH : ℝ := max (a0Const g h * charRootAlpha g h + |b0Const g h| * betaAbs g h) 1
  have hCH_pos : 0 < CH := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hH_le : ∀ n : ℕ, (HSeq g h n : ℝ) ≤ CH * charRootAlpha g h ^ n := fun n ↦ by
    rw [HSeq_binet hh n, pow_succ, pow_succ]
    have hβ_le : |b0Const g h * (charRootBeta g h ^ n * charRootBeta g h)| ≤
        |b0Const g h| * betaAbs g h * charRootAlpha g h ^ n := by
      rw [abs_mul, abs_mul, abs_pow, ← betaAbs_def]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ_pos.le
        (betaAbs_lt_charRootAlpha hg hh).le n) (by positivity)).trans_eq' (by ring)
    have := le_abs_self (b0Const g h * (charRootBeta g h ^ n * charRootBeta g h))
    exact (by linarith : _ ≤ (a0Const g h * charRootAlpha g h + |b0Const g h| * betaAbs g h) *
      charRootAlpha g h ^ n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (charRootAlpha_pos hh).le n))
  rcases lt_trichotomy (betaAbs g h) 1 with hlt | heq | hgt
  · refine ⟨1 / betaAbs g h, by positivity, fun n _ hn _ _ ↦ ?_⟩
    have hle : betaAbs g h ≤ ∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k := by
      simpa using Finset.single_le_sum (f := fun k ↦ betaAbs g h ^ k)
        (fun k _ ↦ pow_nonneg hβ_pos.le k) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    rw [errTerm_of_lt hlt]
    exact (show (1 : ℝ) = (1 / betaAbs g h) * betaAbs g h by field_simp).trans_le
      (mul_le_mul_of_nonneg_left hle (by positivity))
  · refine ⟨Real.log CH + Real.log (charRootAlpha g h) + 1, by
        linarith [Real.log_nonneg (le_max_right _ _ : 1 ≤ CH), Real.log_pos hα_gt1],
      fun n X hn hX_lo hX_hi ↦ ?_⟩
    rw [errTerm_of_eq heq, show ∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k = (n : ℝ) by simp [heq]]
    have hlogCH := le_mul_of_one_le_left (Real.log_nonneg (le_max_right _ _ : 1 ≤ CH))
      (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
    have hlog_le : Real.log (X : ℝ) ≤ Real.log CH + (n : ℝ) * Real.log (charRootAlpha g h) :=
      (Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (hseq_pos hg (n - 1)) hX_lo)
        (lt_of_lt_of_le (by exact_mod_cast hX_hi) (hH_le n)).le).trans_eq (by
          rw [Real.log_mul hCH_pos.ne' (pow_ne_zero n (charRootAlpha_ne_zero hh)), Real.log_pow])
    linarith
  · have hγ_pos := gammaConst_pos_of_one_lt_betaAbs hgt
    refine ⟨CH ^ gammaConst g h, Real.rpow_pos_of_pos hCH_pos _, fun n X hn _ hX_hi ↦ ?_⟩
    have hα_swap : (charRootAlpha g h ^ n) ^ gammaConst g h = betaAbs g h ^ n := by
      rw [← Real.rpow_natCast (charRootAlpha g h) n, ← Real.rpow_mul (charRootAlpha_pos hh).le,
        mul_comm (n : ℝ), Real.rpow_mul (charRootAlpha_pos hh).le, gammaConst_def, Real.logb,
        Real.rpow_def_of_pos (charRootAlpha_pos hh),
        mul_div_cancel₀ _ (Real.log_pos hα_gt1).ne', Real.exp_log hβ_pos, Real.rpow_natCast]
    rw [errTerm_of_gt hgt]
    exact (((Real.rpow_le_rpow (Nat.cast_nonneg X) (le_trans (by exact_mod_cast hX_hi.le) (hH_le n))
      hγ_pos.le).trans_eq (by
        rw [Real.mul_rpow hCH_pos.le (pow_nonneg (charRootAlpha_pos hh).le n), hα_swap]))).trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k ↦ betaAbs g h ^ k)
        (fun k _ ↦ pow_nonneg hβ_pos.le k) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
        (Real.rpow_nonneg hCH_pos.le _))

/-- `thm:Tp(X)` (big-O form): `#T_p(X) = v X + O(E(X))`. -/
theorem tpCard_isBigO_errTerm {g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    (fun X : ℕ ↦ (tpCard g h X : ℝ) - vConst g h * (X : ℝ)) =O[Filter.atTop] errTerm g h := by
  obtain ⟨C1, hC1pos, hC1⟩ := tpCard_sub_vConst_bound hg hh
  obtain ⟨C2, hC2⟩ := sum_betaAbs_Icc_le_mul_errTerm hg hh
  refine Asymptotics.isBigO_iff.mpr
    ⟨C1 * max C2 0, Filter.eventually_atTop.mpr ⟨2, fun X hX ↦ ?_⟩⟩
  obtain ⟨n, hn1, hlo, hhi⟩ := exists_HSeq_interval hg hh (by omega : 1 ≤ X)
  have herr_nn := errTerm_nonneg g h X
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg herr_nn]
  exact (hC1 n X hn1 hlo hhi).trans ((mul_le_mul_of_nonneg_left ((hC2 n X hn1 hX hlo).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) herr_nn)) hC1pos.le).trans_eq
    (mul_assoc _ _ _).symm)

/-! ### Part 3: Shifted `Sp`, `Sp^m`, and `S(v : X)` (`cor:Sp`, `cor:Gm`, `prop:S(v,X)`) -/

/-- `SpSet g h G X` is finite whenever `0 < g`, `0 < h`, `IsRecurrenceSeq g h G`,
`0 < G 0`, and `0 < G 1`. -/
theorem spSet_finite {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) (X : ℕ) :
    (SpSet g h G X).Finite :=
  (sSet_finite hg hh hG hG0 hG1 X).subset fun _ h ↦
    mem_sSet_iff.mpr ⟨(mem_spSet_iff.mp h).1, (mem_spSet_iff.mp h).2.1⟩

/-- `cor:Sp` (big-O form): `#S_p(X) = v r X + O(E(X))`. -/
theorem spCard_isBigO_errTerm {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    (fun X : ℕ ↦ (spCard g h G X : ℝ) - vConst g h * rConst g h G * (X : ℝ)) =O[Filter.atTop]
      errTerm g h := by
  refine card_isBigO_errTerm_of_squeeze hg hh hG hG0 hG1 (spCard g h G) (tpCard g h)
    (vConst g h) (vConst_pos hh).le (tpCard_isBigO_errTerm hg hh) (fun X Y hsub ↦ ?_)
    (fun X Y hsub ↦ ?_)
  · rw [spCard_def, tpCard_def]
    exact Set.ncard_le_ncard (fun _ h ↦ let ⟨hE, hX, hEp⟩ := mem_spSet_iff.mp h
      let ⟨hE', hY⟩ := mem_tSet_iff.mp (hsub (mem_sSet_iff.mpr ⟨hE, hX⟩))
      mem_tpSet_iff.mpr ⟨hE', hY, hEp⟩) (tpSet_finite hg hh Y)
  · rw [spCard_def, tpCard_def]
    exact Set.ncard_le_ncard (fun _ h ↦ let ⟨hE, hY, hEp⟩ := mem_tpSet_iff.mp h
      let ⟨hE', hX⟩ := mem_sSet_iff.mp (hsub (mem_tSet_iff.mpr ⟨hE, hY⟩))
      mem_spSet_iff.mpr ⟨hE', hX, hEp⟩) (spSet_finite hg hh hG hG0 hG1 X)

/-- `cor:Sp` (repaired interval bound: `∑_{k=1}^n β₀^k`, repairing source typo `β₀^n`):
for `1 ≤ n` and `HSeq g h (n - 1) ≤ X < HSeq g h n`,
`|#S_p(X) - v r X| ≤ C * ∑_{k=1}^n β₀^k`. -/
theorem spCard_sub_vConst_rConst_bound {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) :
    ∃ C > 0, ∀ n X : ℕ, 1 ≤ n → HSeq g h (n - 1) ≤ X → X < HSeq g h n →
      |(spCard g h G X : ℝ) - vConst g h * rConst g h G * (X : ℝ)| ≤
        C * ∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k := by
  obtain ⟨C1, hC1pos, X₀, hC1⟩ := bigO_errTerm_bounds (spCard_isBigO_errTerm hg hh hG hG0 hG1)
  obtain ⟨C2, _, hC2⟩ := errTerm_le_mul_sum_betaAbs_Icc hg hh
  have hβ_pos := betaAbs_pos (g := g) hh
  let B₀ : ℝ := ∑ X ∈ Finset.range X₀,
    |(spCard g h G X : ℝ) - vConst g h * rConst g h G * (X : ℝ)|
  let C : ℝ := max (C1 * C2) ((B₀ + 1) / betaAbs g h)
  have hCpos : 0 < C := lt_of_lt_of_le (div_pos (add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one) hβ_pos) (le_max_right _ _)
  refine ⟨C, hCpos, fun n X hn hX_lo hX_hi ↦ ?_⟩
  by_cases hX : X₀ ≤ X
  · exact ((hC1 X hX).trans ((mul_le_mul_of_nonneg_left (hC2 n X hn hX_lo hX_hi)
      hC1pos.le).trans_eq (mul_assoc _ _ _).symm)).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Finset.sum_nonneg fun k _ ↦ pow_nonneg hβ_pos.le k))
  · have hle_B₀ := Finset.single_le_sum (f := fun Y ↦ |(spCard g h G Y : ℝ) -
        vConst g h * rConst g h G * (Y : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_of_not_le hX))
    have hβ_le : betaAbs g h ≤ ∑ k ∈ Finset.Icc 1 n, betaAbs g h ^ k := by
      simpa using Finset.single_le_sum (f := fun k ↦ betaAbs g h ^ k)
        (fun k _ ↦ pow_nonneg hβ_pos.le k) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    have h1 : B₀ + 1 ≤ C * betaAbs g h :=
      (show B₀ + 1 = ((B₀ + 1) / betaAbs g h) * betaAbs g h by field_simp).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ_pos.le)
    nlinarith [mul_le_mul_of_nonneg_left hβ_le hCpos.le]

/-- Binet leading-coefficient shift `a₁(G (· + k)) = a₁(G) * α^k`. -/
theorem a1Const_shift {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG : IsRecurrenceSeq g h G) (k : ℕ) :
    a1Const g h (fun j ↦ G (j + k)) = a1Const g h G * charRootAlpha g h ^ k := by
  rw [a1Const_def, zero_add, show 1 + k = k + 1 by ring,
    recSeq_binet hh hG (k + 1), recSeq_binet hh hG k]
  have hα := charRootAlpha_ne_zero (g := g) hh
  have hgap := (charRootAlpha_sub_charRootBeta_pos (g := g) hh).ne'
  rw [show (h : ℝ) = -(charRootAlpha g h * charRootBeta g h) by
      linarith [charRootAlpha_mul_charRootBeta g h],
    show k + 1 + 1 = k + 2 by ring]; field_simp; ring

/-- Ratio constant shift `r(G (· + k)) = r(G) * ω^k`. -/
theorem rConst_shift {g h : ℕ} {G : ℕ → ℕ} (hh : 0 < h) (hG : IsRecurrenceSeq g h G) (k : ℕ) :
    rConst g h (fun j ↦ G (j + k)) = rConst g h G * omegaConst g h ^ k := by
  rw [← a0Const_div_a1Const_eq_rConst hh, ← a0Const_div_a1Const_eq_rConst hh,
    a1Const_shift hh hG k, omegaConst_def, div_pow, one_pow]; ring

/-- `prependList (List.replicate k 0)` bijects `SpSet g h (fun j ↦ G (j + k)) X` onto
`SpShiftSet g h G k X`. -/
theorem spShiftSet_bijOn {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (k X : ℕ) :
    Set.BijOn (prependList (List.replicate k 0))
      (SpSet g h (fun j ↦ G (j + k)) X) (SpShiftSet g h G k X) := by
  have heval : ∀ w, evalSeq G (prependList (List.replicate k 0) w) =
      evalSeq (fun j ↦ G (j + k)) w := fun w ↦ by
    rw [evalSeq_prependList, List.length_replicate,
      show ofList (List.replicate k 0) = 0 by simpa using ofList_append_replicate_zero [] k,
      evalSeq_zero, zero_add]
  refine ⟨fun w hw ↦ ?_, fun _ _ _ _ heq ↦ (prependList_inj_right _).mp heq, fun ε hε ↦ ?_⟩
  · rcases mem_spSet_iff.mp hw with ⟨_, hwX, hwEp⟩
    have hmem := prependList_mem_ep (isEpList_append_replicate_zero hg k .nil) hwEp
    exact mem_spShiftSet_iff.mpr
      ⟨mem_spSet_iff.mpr ⟨mem_e_iff.mpr (.inl hmem), (heval w).symm ▸ hwX, hmem⟩, w, hwEp, rfl⟩
  · rcases mem_spShiftSet_iff.mp hε with ⟨hεSp, w, hwEp, rfl⟩
    exact ⟨w, mem_spSet_iff.mpr ⟨mem_e_iff.mpr (.inl hwEp),
      (heval w) ▸ (mem_spSet_iff.mp hεSp).2.1, hwEp⟩, rfl⟩

/-- `SpShiftSet g h G k X` is finite. -/
theorem spShiftSet_finite {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) (k X : ℕ) :
    (SpShiftSet g h G k X).Finite :=
  (spSet_finite hg hh hG hG0 hG1 X).subset fun _ hε ↦ (mem_spShiftSet_iff.mp hε).1

/-- `#S_p^{k+1}(X) = #S_p^{(k)}(X)`. -/
theorem spShiftCard_eq_spCard {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (k X : ℕ) :
    spShiftCard g h G k X = spCard g h (fun j ↦ G (j + k)) X := by
  rw [spShiftCard_def, spCard_def, (spShiftSet_bijOn hg k X).ncard_eq]

/-- `cor:Gm`: `#S_p^{k+1}(X) = v r ω^k X + O(E(X))`. -/
theorem spShiftCard_isBigO_errTerm {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) (k : ℕ) :
    (fun X : ℕ ↦ (spShiftCard g h G k X : ℝ) -
        vConst g h * rConst g h G * omegaConst g h ^ k * (X : ℝ)) =O[Filter.atTop]
      errTerm g h := by
  rw [show (fun X : ℕ ↦ (spShiftCard g h G k X : ℝ) -
        vConst g h * rConst g h G * omegaConst g h ^ k * (X : ℝ)) =
      (fun X : ℕ ↦ (spCard g h (fun j ↦ G (j + k)) X : ℝ) -
        vConst g h * rConst g h (fun j ↦ G (j + k)) * (X : ℝ)) from
      funext fun X ↦ by rw [spShiftCard_eq_spCard hg k X, rConst_shift hh hG k]; ring]
  exact spCard_isBigO_errTerm hg hh (isRecurrenceSeq_shift hG k)
    (recSeq_pos_of_init hg hG hG0 hG1 (0 + k)) (recSeq_pos_of_init hg hG hG0 hG1 (1 + k))

/-- `prependList v` bijects `SpSet g h (fun j ↦ G (j + v.length)) (X - evalSeq G (ofList v))`
onto `SVSet g h G v X` whenever `IsEList g h v` and `evalSeq G (ofList v) ≤ X`. -/
theorem svSet_bijOn {g h : ℕ} {G : ℕ → ℕ} {v : List ℕ} (hv : IsEList g h v) {X : ℕ}
    (hX : evalSeq G (ofList v) ≤ X) :
    Set.BijOn (prependList v)
      (SpSet g h (fun j ↦ G (j + v.length)) (X - evalSeq G (ofList v))) (SVSet g h G v X) :=
  ⟨fun _ hw ↦ let ⟨_, hwX, hwEp⟩ := mem_spSet_iff.mp hw
    mem_svSet_iff.mpr ⟨prependList_mem_e_of_isEList hv hwEp,
      by rw [evalSeq_prependList]; omega, _, hwEp, rfl⟩,
    fun _ _ _ _ heq ↦ (prependList_inj_right v).mp heq,
    fun _ hε ↦ let ⟨_, hεX, w, hwEp, heq⟩ := mem_svSet_iff.mp hε
    ⟨w, mem_spSet_iff.mpr ⟨mem_e_iff.mpr (.inl hwEp),
      by rw [heq, evalSeq_prependList] at hεX; omega, hwEp⟩, heq.symm⟩⟩

/-- `SVSet g h G v X` is finite. -/
theorem svSet_finite {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1) (v : List ℕ) (X : ℕ) :
    (SVSet g h G v X).Finite :=
  (sSet_finite hg hh hG hG0 hG1 X).subset fun _ hε ↦
    mem_sSet_iff.mpr ⟨(mem_svSet_iff.mp hε).1, (mem_svSet_iff.mp hε).2.1⟩

/-- Exact reduction `#S(v : X) = #S_p^{(v.length)}(X - v · G)` for `v · G ≤ X`. -/
theorem svCard_eq_spCard_sub {g h : ℕ} {G : ℕ → ℕ} {v : List ℕ} (hv : IsEList g h v)
    {X : ℕ} (hX : evalSeq G (ofList v) ≤ X) :
    svCard g h G v X = spCard g h (fun j ↦ G (j + v.length)) (X - evalSeq G (ofList v)) := by
  rw [svCard_def, spCard_def, (svSet_bijOn hv hX).ncard_eq]

/-- `prop:S(v,X)`: for `v : List ℕ` with `IsEList g h v` and `1 ≤ v.length`,
`#S(v : X) = v r ω^{v.length} X + O(E(X))`. -/
theorem svCard_isBigO_errTerm {g h : ℕ} {G : ℕ → ℕ} (hg : 0 < g) (hh : 0 < h)
    (hG : IsRecurrenceSeq g h G) (hG0 : 0 < G 0) (hG1 : 0 < G 1)
    {v : List ℕ} (hv : IsEList g h v) (_hv_len : 1 ≤ v.length) :
    (fun X : ℕ ↦ (svCard g h G v X : ℝ) -
        vConst g h * rConst g h G * omegaConst g h ^ v.length * (X : ℝ)) =O[Filter.atTop]
      errTerm g h := by
  let c := evalSeq G (ofList v); let G' := fun j ↦ G (j + v.length)
  obtain ⟨Csp, hCsp_pos, Y₀, hCsp⟩ := bigO_errTerm_bounds
    (spCard_isBigO_errTerm hg hh (isRecurrenceSeq_shift hG v.length)
      (recSeq_pos_of_init hg hG hG0 hG1 (0 + v.length))
      (recSeq_pos_of_init hg hG hG0 hG1 (1 + v.length)))
  obtain ⟨C1, _, X₁, hC1⟩ := bigO_errTerm_bounds (one_isBigO_errTerm g h)
  let K : ℝ := vConst g h * rConst g h G' * (c : ℝ)
  refine Asymptotics.isBigO_iff.mpr ⟨Csp + |K| * C1,
    Filter.eventually_atTop.mpr ⟨max (max (c + Y₀) (c + 2)) X₁, fun X hX ↦ ?_⟩⟩
  have hcY₀ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hc2 := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX
  have hbd1 := (hCsp (X - c) (by omega)).trans (mul_le_mul_of_nonneg_left
    (errTerm_mono_of_two_le (g := g) (h := h) (by omega) (Nat.sub_le X c)) hCsp_pos.le)
  have h1 : 1 ≤ C1 * errTerm g h X := by simpa using hC1 X ((le_max_right _ _).trans hX)
  rw [show (svCard g h G v X : ℝ) - vConst g h * rConst g h G * omegaConst g h ^ v.length * (X : ℝ)
      = ((spCard g h G' (X - c) : ℝ) - vConst g h * rConst g h G' * ((X - c : ℕ) : ℝ)) - K by
        rw [svCard_eq_spCard_sub hv (by omega), Nat.cast_sub (by omega)]; dsimp only [G', c, K]
        rw [rConst_shift hh hG v.length]; ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (errTerm_nonneg g h X)]
  exact (abs_sub _ _).trans (by
    nlinarith [abs_nonneg K, show |K| * 1 ≤ |K| * (C1 * errTerm g h X) from
      mul_le_mul_of_nonneg_left h1 (abs_nonneg K)])

end Papers.arxiv_2609_06795
