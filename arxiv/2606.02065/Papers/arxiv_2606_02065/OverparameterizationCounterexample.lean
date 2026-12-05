module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.OverparameterizationGeometry

/-! # Case 1 Erratum: Literal `+`-Sign Counterexample for Theorem 1

Refutation of the literal `+`-sign weight transformation printed in Theorem 1
(`main.tex:287–294`) by constructing a regular, general-position planar site family `φ : ℕ → ℝ² × ℝ`
(via inductive avoidance of pairwise lines and 3-site circles) together with a countable diagram-
equivalent site set `ψ` that cannot arise from the `+`-sign formula for any `λ > 0`, `c`, `z`.

## Main declarations
- `overparameterization_laguerre_hard_counterexample`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 3 (`main.tex:287–294`). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2606_02065

section CaseOneCounterexample

private lemma plane_norm_sq {x : EuclideanSpace ℝ (Fin 2)} :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma plane_inner {x y : EuclideanSpace ℝ (Fin 2)} :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private def ceDir (m : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match m with
  | 0 => !₂[2, 1]
  | 1 => !₂[-1, 2]
  | 2 => !₂[-1, -3]

private lemma ceDir_one_bounds (m : Fin 3) : 1 ≤ |ceDir m 1| ∧ |ceDir m 1| ≤ 3 := by
  fin_cases m <;> norm_num [ceDir]

private lemma ceDir_one_sub_ge_one {m₁ m₂ : Fin 3} (hne : m₁ ≠ m₂) :
    1 ≤ |ceDir m₁ 1 - ceDir m₂ 1| := by
  fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd rfl hne | norm_num [ceDir]

private def ceGoodT (n : ℕ) (prev : Fin n → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  let m : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
  let scale : ℝ := (10 : ℝ) ^ (n / 3)
  let p : EuclideanSpace ℝ (Fin 2) := !₂[ceDir m 0 * scale + t, ceDir m 1 * scale]
  t ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ i j : Fin n, i < j → p ∉ affineSpan ℝ ({prev i, prev j} : Set _)) ∧
    (∀ i j k : Fin n, i < j → j < k →
      ∀ (y : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        ‖prev i - y‖ ^ 2 = r → ‖prev j - y‖ ^ 2 = r → ‖prev k - y‖ ^ 2 = r →
        ‖p - y‖ ^ 2 ≠ r)

private def ceNextPt (n : ℕ) (prev : Fin n → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  match n with
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[-1, 0]
  | 3 => !₂[0, -2]
  | k + 4 =>
    let _ := Classical.propDecidable (∃ t : ℝ, ceGoodT (k + 4) prev t)
    let n' := k + 4
    let m : Fin 3 := ⟨n' % 3, Nat.mod_lt n' (by decide)⟩
    let scale : ℝ := (10 : ℝ) ^ (n' / 3)
    if h : ∃ t : ℝ, ceGoodT n' prev t then
      !₂[ceDir m 0 * scale + Classical.choose h, ceDir m 1 * scale]
    else
      !₂[ceDir m 0 * scale + 1 / 2, ceDir m 1 * scale]

private def cePrefix : ∀ n : ℕ, Fin n → EuclideanSpace ℝ (Fin 2)
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (cePrefix n) (ceNextPt n (cePrefix n))

private def ceX (n : ℕ) : EuclideanSpace ℝ (Fin 2) := ceNextPt n (cePrefix n)

private lemma cePrefix_apply (n : ℕ) (i : Fin n) : cePrefix n i = ceX i.1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.lastCases with
    | last => simp [cePrefix, ceX]
    | cast j => simp [cePrefix, ih j]

private lemma ceX_zero : ceX 0 = !₂[1, 0] := rfl
private lemma ceX_one : ceX 1 = !₂[0, 1] := rfl
private lemma ceX_two : ceX 2 = !₂[-1, 0] := rfl
private lemma ceX_three : ceX 3 = !₂[0, -2] := rfl

private lemma ceX_y_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      let m : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩
      let scale : ℝ := (10 : ℝ) ^ (n / 3)
      ceX n = !₂[ceDir m 0 * scale + t, ceDir m 1 * scale] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only [ceX, ceNextPt]
  split_ifs with h
  · exact ⟨Classical.choose h, (Classical.choose_spec h).1, rfl⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma ceX_y_bound (n : ℕ) :
    (n < 4 → |ceX n 1| ≤ 2) ∧
      (4 ≤ n → (10 : ℝ) ^ (n / 3) ≤ |ceX n 1| ∧
        |ceX n 1| ≤ 3 * (10 : ℝ) ^ (n / 3)) := by
  constructor
  · intro hn
    interval_cases n <;> simp [ceX_zero, ceX_one, ceX_two, ceX_three]
  · intro hn
    obtain ⟨t, _, ht⟩ := ceX_y_ge_four hn
    dsimp only at ht
    rw [ht]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs : (0 : ℝ) < (10 : ℝ) ^ (n / 3) := by positivity
    rw [abs_mul, abs_of_pos hs]
    obtain ⟨hb1, hb2⟩ := ceDir_one_bounds ⟨n % 3, Nat.mod_lt n (by decide)⟩
    exact ⟨by nlinarith, by nlinarith⟩

private lemma ceX_y_diff_ge_seven {i j : ℕ} (hij : i < j) (hj : 4 ≤ j) :
    7 ≤ |ceX j 1 - ceX i 1| := by
  obtain ⟨h1, h2⟩ := (ceX_y_bound j).2 hj
  have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ (j / 3) := by
    have hd : 1 ≤ j / 3 := by omega
    calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (10 : ℝ) ^ (j / 3) := by gcongr; norm_num
  by_cases hi : i < 4
  · have hi_bd := (ceX_y_bound i).1 hi
    have htri := abs_sub_abs_le_abs_sub (ceX j 1) (ceX i 1)
    linarith
  · push Not at hi
    obtain ⟨hi1, hi2⟩ := (ceX_y_bound i).2 hi
    by_cases hdiv : i / 3 = j / 3
    · obtain ⟨ti, _, hti⟩ := ceX_y_ge_four hi
      obtain ⟨tj, _, htj⟩ := ceX_y_ge_four hj
      dsimp only at hti htj
      rw [hti, htj]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hmod : i % 3 ≠ j % 3 := by omega
      have hm_ne : (⟨j % 3, Nat.mod_lt j (by decide)⟩ : Fin 3) ≠
          ⟨i % 3, Nat.mod_lt i (by decide)⟩ :=
        fun h ↦ hmod (congrArg Fin.val h).symm
      rw [hdiv, ← sub_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ) ^ (j / 3))]
      have hdiff1 := ceDir_one_sub_ge_one hm_ne
      nlinarith
    · have hd_lt : i / 3 + 1 ≤ j / 3 := by omega
      have hpow : (10 : ℝ) ^ (i / 3) * 10 ≤ (10 : ℝ) ^ (j / 3) := by
        calc (10 : ℝ) ^ (i / 3) * 10 = (10 : ℝ) ^ (i / 3 + 1) := (pow_succ _ _).symm
          _ ≤ (10 : ℝ) ^ (j / 3) := by gcongr; norm_num
      have htri := abs_sub_abs_le_abs_sub (ceX j 1) (ceX i 1)
      have h10_i : (10 : ℝ) ≤ (10 : ℝ) ^ (i / 3) := by
        have hd : 1 ≤ i / 3 := by omega
        calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (10 : ℝ) ^ (i / 3) := by gcongr; norm_num
      nlinarith

private lemma ceX_dist_ge_sqrt_two {i j : ℕ} (hne : i ≠ j) :
    Real.sqrt 2 ≤ ‖ceX i - ceX j‖ := by
  wlog hij : i < j
  · rw [norm_sub_rev]
    exact this hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  by_cases hj : 4 ≤ j
  · have hy := ceX_y_diff_ge_seven hij hj
    have hcomp : |ceX j 1 - ceX i 1| ≤ ‖ceX j - ceX i‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (ceX j - ceX i) 1
    have hsq2 : Real.sqrt 2 ≤ 7 := by
      rw [Real.sqrt_le_iff]; norm_num
    rw [norm_sub_rev]
    linarith
  · push Not at hj
    have hi : i < 4 := by omega
    have hsq : (2 : ℝ) ≤ ‖ceX i - ceX j‖ ^ 2 := by
      interval_cases i <;> interval_cases j <;> try omega
      all_goals
        simp [ceX_zero, ceX_one, ceX_two, ceX_three, plane_norm_sq, PiLp.sub_apply]
        norm_num
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩

private lemma ceX_injective : Function.Injective ceX := by
  intro i j hij
  by_contra hne
  have h1 := ceX_dist_ge_sqrt_two hne
  rw [hij, sub_self, norm_zero] at h1
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  linarith

private lemma not_mem_affineSpan_pair_of_det_ne_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    c ∉ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hc
  rw [← vsub_vadd c a, AffineSubspace.vadd_mem_iff_mem_direction _
    (mem_affineSpan ℝ (by simp)), direction_affineSpan, vectorSpan_pair,
    Submodule.mem_span_singleton] at hc
  obtain ⟨s, hs⟩ := hc
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hs
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hs
  simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  apply hdet
  linear_combination (b 1 - a 1) * h0 - (b 0 - a 0) * h1

private lemma det_ne_zero_of_not_mem_affineSpan_pair {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hc : c ∉ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 := by
  intro hdet
  apply hc
  rw [← vsub_vadd c a, AffineSubspace.vadd_mem_iff_mem_direction _
    (mem_affineSpan ℝ (by simp)), direction_affineSpan, vectorSpan_pair,
    Submodule.mem_span_singleton]
  have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra! h0
    apply hab
    ext k; fin_cases k <;> simp [sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2]
  rcases hne with h0 | h1
  · refine ⟨-((c 0 - a 0) / (b 0 - a 0)), ?_⟩
    ext k
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h0]; ring
    · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h0]; linear_combination -hdet
  · refine ⟨-((c 1 - a 1) / (b 1 - a 1)), ?_⟩
    ext k
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h1]; linear_combination hdet
    · simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h1]; ring

private lemma finite_line_inter_horiz {a b : EuclideanSpace ℝ (Fin 2)}
    (baseX yVal : ℝ) (ha : a 1 ≠ yVal) :
    {t : ℝ | !₂[baseX + t, yVal] ∈ affineSpan ℝ ({a, b} : Set _)}.Finite := by
  let S : Set ℝ := {t : ℝ | !₂[baseX + t, yVal] ∈ affineSpan ℝ ({a, b} : Set _)}
  refine Set.Subsingleton.finite (s := S) fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [mem_ofPred_eq, ← vsub_vadd (!₂[baseX + t₁, yVal]) a,
    AffineSubspace.vadd_mem_iff_mem_direction _ (mem_affineSpan ℝ (by simp)),
    direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at ht₁
  rw [mem_ofPred_eq, ← vsub_vadd (!₂[baseX + t₂, yVal]) a,
    AffineSubspace.vadd_mem_iff_mem_direction _ (mem_affineSpan ℝ (by simp)),
    direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at ht₂
  obtain ⟨s₁, hs₁⟩ := ht₁
  obtain ⟨s₂, hs₂⟩ := ht₂
  have hx1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hs₁
  have hy1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hs₁
  have hx2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hs₂
  have hy2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hs₂
  simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx1 hy1 hx2 hy2
  have hab1 : a 1 - b 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hy1
    exact ha (by linarith)
  have hs_eq : s₁ = s₂ := mul_right_cancel₀ hab1 (by linarith)
  subst hs_eq
  linarith

private lemma finite_circle_inter_horiz {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hnc : c ∉ affineSpan ℝ ({a, b} : Set _)) (baseX yVal : ℝ) :
    {t : ℝ | ∃ (y : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      ‖a - y‖ ^ 2 = r ∧ ‖b - y‖ ^ 2 = r ∧ ‖c - y‖ ^ 2 = r ∧
      ‖!₂[baseX + t, yVal] - y‖ ^ 2 = r}.Finite := by
  let Y : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | ‖a - y‖ ^ 2 = ‖b - y‖ ^ 2 ∧ ‖a - y‖ ^ 2 = ‖c - y‖ ^ 2}
  have hY_sub : Y.Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    have hdet := det_ne_zero_of_not_mem_affineSpan_pair hab hnc
    have heq1 : 2 * ⟪y₂ - y₁, b - a⟫ = 0 := by
      have h1 := hy₁.1; have h2 := hy₂.1
      simp only [plane_norm_sq, PiLp.sub_apply] at h1 h2
      rw [plane_inner]; simp only [PiLp.sub_apply]; linarith
    have heq2 : 2 * ⟪y₂ - y₁, c - a⟫ = 0 := by
      have h1 := hy₁.2; have h2 := hy₂.2
      simp only [plane_norm_sq, PiLp.sub_apply] at h1 h2
      rw [plane_inner]; simp only [PiLp.sub_apply]; linarith
    rw [plane_inner] at heq1 heq2
    simp only [PiLp.sub_apply] at heq1 heq2
    have hv0 : y₂ 0 - y₁ 0 = 0 := by
      have hmul : ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) *
          (y₂ 0 - y₁ 0) = 0 := by
        linear_combination ((c 1 - a 1) / 2) * heq1 - ((b 1 - a 1) / 2) * heq2
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hv1 : y₂ 1 - y₁ 1 = 0 := by
      have hmul : ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) *
          (y₂ 1 - y₁ 1) = 0 := by
        linear_combination -((c 0 - a 0) / 2) * heq1 + ((b 0 - a 0) / 2) * heq2
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    ext k; fin_cases k <;> simp [Fin.isValue] <;> linarith
  by_cases hYne : Y.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hYne
    let r₀ := ‖a - y₀‖ ^ 2
    let d₀ := r₀ - (yVal - y₀ 1) ^ 2
    refine (Set.Finite.subset
      (s := {y₀ 0 - baseX + Real.sqrt d₀, y₀ 0 - baseX - Real.sqrt d₀}) (by simp) ?_)
    rintro t ⟨y, r, ha_r, hb_r, hc_r, ht_r⟩
    have hy_eq : y = y₀ := hY_sub ⟨ha_r.trans hb_r.symm, ha_r.trans hc_r.symm⟩ hy₀
    have hr_eq : r = r₀ := by rw [← ha_r, hy_eq]
    rw [hy_eq, hr_eq] at ht_r
    rw [plane_norm_sq] at ht_r
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at ht_r
    have hsq : (baseX + t - y₀ 0) ^ 2 = d₀ := by dsimp [d₀]; linarith
    have hd_nn : 0 ≤ d₀ := hsq ▸ sq_nonneg _
    have hsq2 : (baseX + t - y₀ 0) ^ 2 = (Real.sqrt d₀) ^ 2 := by
      rw [hsq, Real.sq_sqrt hd_nn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg <;>
      simp only [mem_insert_iff, mem_singleton_iff]
    · left; linarith
    · right; linarith
  · refine Set.Finite.subset (s := ∅) finite_empty ?_
    rintro t ⟨y, r, ha_r, hb_r, hc_r, _⟩
    exact hYne ⟨y, ha_r.trans hb_r.symm, ha_r.trans hc_r.symm⟩

private lemma ceX_noncollinear_and_nonconcyclic :
    (∀ i j k : ℕ, i < j → j < k →
      ceX k ∉ affineSpan ℝ ({ceX i, ceX j} : Set _)) ∧
    (∀ i j k l : ℕ, i < j → j < k → k < l →
      ∀ (y : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        ‖ceX i - y‖ ^ 2 = r → ‖ceX j - y‖ ^ 2 = r → ‖ceX k - y‖ ^ 2 = r →
        ‖ceX l - y‖ ^ 2 ≠ r) := by
  have hmain : ∀ n : ℕ,
      (∀ i j k : ℕ, i < j → j < k → k ≤ n →
        ceX k ∉ affineSpan ℝ ({ceX i, ceX j} : Set _)) ∧
      (∀ i j k l : ℕ, i < j → j < k → k < l → l ≤ n →
        ∀ (y : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
          ‖ceX i - y‖ ^ 2 = r → ‖ceX j - y‖ ^ 2 = r → ‖ceX k - y‖ ^ 2 = r →
          ‖ceX l - y‖ ^ 2 ≠ r) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i j k _ _ hk ↦ by omega, fun i j k l _ _ _ hl ↦ by omega⟩
    | succ m ih =>
      by_cases hm4 : m + 1 < 4
      · refine ⟨fun i j k hij hjk hk ↦ ?_, fun i j k l hij hjk hkl hl ↦ ?_⟩
        · by_cases hkm : k ≤ m
          · exact ih.1 i j k hij hjk hkm
          · have hk_eq : k = m + 1 := by omega
            subst hk_eq
            have hm3 : m < 3 := by omega
            have hj4 : j < 4 := by omega
            have hi4 : i < 4 := by omega
            apply not_mem_affineSpan_pair_of_det_ne_zero
            interval_cases m <;> interval_cases i <;> interval_cases j <;> try omega
            all_goals simp [ceX_zero, ceX_one, ceX_two, ceX_three]
            all_goals norm_num
        · by_cases hlm : l ≤ m
          · exact ih.2 i j k l hij hjk hkl hlm
          · have hl_eq : l = m + 1 := by omega
            have hi0 : i = 0 := by omega
            have hj1 : j = 1 := by omega
            have hk2 : k = 2 := by omega
            have hl3 : l = 3 := by omega
            subst hi0; subst hj1; subst hk2; subst hl3
            intro y r h0 h1 h2 h3
            simp only [ceX_zero, ceX_one, ceX_two, ceX_three, plane_norm_sq, PiLp.sub_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 h2 h3
            linarith
      · have hgood : ∃ t : ℝ, ceGoodT (m + 1) (cePrefix (m + 1)) t := by
          have h4 : 4 ≤ m + 1 := by omega
          set n' := m + 1
          set mod3 : Fin 3 := ⟨n' % 3, Nat.mod_lt n' (by decide)⟩
          set scale : ℝ := (10 : ℝ) ^ (n' / 3)
          set baseX : ℝ := ceDir mod3 0 * scale
          set yVal : ℝ := ceDir mod3 1 * scale
          let bad1 : Set ℝ := ⋃ (p : Fin n' × Fin n'),
            if p.1 < p.2 then
              {t : ℝ | !₂[baseX + t, yVal] ∈
                affineSpan ℝ ({cePrefix n' p.1, cePrefix n' p.2} : Set _)}
            else ∅
          let bad2 : Set ℝ := ⋃ (q : Fin n' × Fin n' × Fin n'),
            if q.1 < q.2.1 ∧ q.2.1 < q.2.2 then
              {t : ℝ | ∃ (y : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
                ‖cePrefix n' q.1 - y‖ ^ 2 = r ∧ ‖cePrefix n' q.2.1 - y‖ ^ 2 = r ∧
                ‖cePrefix n' q.2.2 - y‖ ^ 2 = r ∧ ‖!₂[baseX + t, yVal] - y‖ ^ 2 = r}
            else ∅
          have hbad1 : bad1.Finite := Set.finite_iUnion fun p ↦ by
            split_ifs with hp
            · have hy_ne : ∀ idx : Fin n', cePrefix n' idx 1 ≠ yVal := by
                intro idx
                rw [cePrefix_apply]
                have hdiff := ceX_y_diff_ge_seven idx.isLt h4
                obtain ⟨_, _, ht⟩ := ceX_y_ge_four h4
                have hy_eq : ceX n' 1 = yVal := by
                  dsimp only at ht; rw [ht]; simp [yVal, mod3, scale]
                intro heq
                rw [hy_eq, heq, sub_self, abs_zero] at hdiff
                linarith
              exact finite_line_inter_horiz baseX yVal (hy_ne p.1)
            · exact finite_empty
          have hbad2 : bad2.Finite := Set.finite_iUnion fun q ↦ by
            split_ifs with hq
            · rw [cePrefix_apply, cePrefix_apply, cePrefix_apply]
              exact finite_circle_inter_horiz
                (fun heq ↦ Fin.ne_of_lt hq.1 (Fin.ext (ceX_injective heq)))
                (ih.1 q.1.1 q.2.1.1 q.2.2.1 hq.1 hq.2 (Nat.le_of_lt_succ q.2.2.isLt))
                baseX yVal
            · exact finite_empty
          obtain ⟨t, ht_oo, ht_n⟩ :=
            ((Set.Ioo_infinite zero_lt_one).sdiff (hbad1.union hbad2)).nonempty
          refine ⟨t, ht_oo, fun i j hij ↦ ?_, fun i j k hij hjk y r ha hb hc hd ↦ ?_⟩
          · intro hmem
            apply ht_n
            left
            refine mem_iUnion.mpr ⟨(i, j), ?_⟩
            rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd hij h_abs]
            exact hmem
          · apply ht_n
            right
            refine mem_iUnion.mpr ⟨(i, j, k), ?_⟩
            rw [ite_eq_left_iff.mpr fun h_abs ↦ absurd ⟨hij, hjk⟩ h_abs]
            exact ⟨y, r, ha, hb, hc, hd⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ m + 1 by omega)
        have hgood' : ∃ t : ℝ, ceGoodT (k + 4) (cePrefix (k + 4)) t := hk ▸ hgood
        let t0 := Classical.choose hgood'
        have hspec : ceGoodT (k + 4) (cePrefix (k + 4)) t0 := Classical.choose_spec hgood'
        have hce : ceX (k + 4) = !₂[ceDir ⟨(k + 4) % 3, Nat.mod_lt _ (by decide)⟩ 0 *
            (10 : ℝ) ^ ((k + 4) / 3) + t0,
            ceDir ⟨(k + 4) % 3, Nat.mod_lt _ (by decide)⟩ 1 *
            (10 : ℝ) ^ ((k + 4) / 3)] := by
          dsimp only [ceX, ceNextPt]
          split_ifs; rfl
        refine ⟨fun i j k' hij hjk hk_le ↦ ?_, fun i j k' l hij hjk hkl hl_le ↦ ?_⟩
        · by_cases hkm : k' ≤ m
          · exact ih.1 i j k' hij hjk hkm
          · have hk_eq : k' = m + 1 := by omega
            subst hk_eq
            rw [hk, hce]
            simpa [cePrefix_apply] using
              hspec.2.1 ⟨i, by omega⟩ ⟨j, by omega⟩ (Fin.mk_lt_mk.mpr hij)
        · by_cases hlm : l ≤ m
          · exact ih.2 i j k' l hij hjk hkl hlm
          · have hl_eq : l = m + 1 := by omega
            subst hl_eq
            rw [hk, hce]
            simpa [cePrefix_apply] using
              hspec.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k', by omega⟩
                (Fin.mk_lt_mk.mpr hij) (Fin.mk_lt_mk.mpr hjk)
  exact ⟨fun i j k hij hjk ↦ (hmain k).1 i j k hij hjk le_rfl,
    fun i j k l hij hjk hkl ↦ (hmain l).2 i j k l hij hjk hkl le_rfl⟩

private lemma ceX_convexHull_univ : convexHull ℝ (Set.range ceX) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  obtain ⟨m, hm2, hm_big⟩ : ∃ m : ℕ, 2 ≤ m ∧ 100 * (|z 0| + |z 1| + 1) ≤ (10 : ℝ) ^ m := by
    obtain ⟨m0, hm0⟩ :=
      pow_unbounded_of_one_lt (100 * (|z 0| + |z 1| + 1)) (by norm_num : (1 : ℝ) < 10)
    refine ⟨max 2 m0, le_max_left _ _, le_trans hm0.le ?_⟩
    exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  set M : ℝ := (10 : ℝ) ^ m
  have hM : 100 ≤ M := by
    have : (0 : ℝ) ≤ |z 0| + |z 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  obtain ⟨t0, ht0, h0⟩ := ceX_y_ge_four (show 4 ≤ 3 * m by omega)
  obtain ⟨t1, ht1, h1⟩ := ceX_y_ge_four (show 4 ≤ 3 * m + 1 by omega)
  obtain ⟨t2, ht2, h2⟩ := ceX_y_ge_four (show 4 ≤ 3 * m + 2 by omega)
  have hd0 : (3 * m) / 3 = m := by omega
  have hd1 : (3 * m + 1) / 3 = m := by omega
  have hd2 : (3 * m + 2) / 3 = m := by omega
  have hm0 : (3 * m) % 3 = 0 := by omega
  have hm1 : (3 * m + 1) % 3 = 1 := by omega
  have hm2' : (3 * m + 2) % 3 = 2 := by omega
  dsimp only at h0 h1 h2
  have hp0 : ceX (3 * m) = !₂[2 * M + t0, M] := by
    rw [h0]; simp [hd0, hm0, ceDir, M]
  have hp1 : ceX (3 * m + 1) = !₂[-M + t1, 2 * M] := by
    rw [h1]; simp [hd1, hm1, ceDir, M]
  have hp2 : ceX (3 * m + 2) = !₂[-M + t2, -3 * M] := by
    rw [h2]; simp [hd2, hm2', ceDir, M]
  let p0 := ceX (3 * m)
  let p1 := ceX (3 * m + 1)
  let p2 := ceX (3 * m + 2)
  let u1 := p1 - p0
  let u2 := p2 - p0
  let rhs := z - (1 / 3 : ℝ) • (p0 + p1 + p2)
  let det := u1 0 * u2 1 - u1 1 * u2 0
  have hu1_0 : u1 0 = -3 * M + (t1 - t0) := by
    dsimp only [u1, p0, p1]; rw [hp0, hp1]; simp; ring
  have hu1_1 : u1 1 = M := by
    dsimp only [u1, p0, p1]; rw [hp0, hp1]; simp; ring
  have hu2_0 : u2 0 = -3 * M + (t2 - t0) := by
    dsimp only [u2, p0, p2]; rw [hp0, hp2]; simp; ring
  have hu2_1 : u2 1 = -4 * M := by
    dsimp only [u2, p0, p2]; rw [hp0, hp2]; simp; ring
  have hdet_eq : det = 15 * M ^ 2 + M * (-4 * (t1 - t0) - (t2 - t0)) := by
    dsimp only [det]; rw [hu1_0, hu1_1, hu2_0, hu2_1]; ring
  have hdet_pos : 14 * M ^ 2 ≤ det := by
    have hdiff1 : |t1 - t0| ≤ 1 := abs_sub_lt_iff.mpr ⟨by linarith [ht1.2, ht0.1],
      by linarith [ht0.2, ht1.1]⟩ |>.le
    have hdiff2 : |t2 - t0| ≤ 1 := abs_sub_lt_iff.mpr ⟨by linarith [ht2.2, ht0.1],
      by linarith [ht0.2, ht2.1]⟩ |>.le
    have hbd : -5 ≤ -4 * (t1 - t0) - (t2 - t0) := by
      have := abs_le.mp hdiff1; have := abs_le.mp hdiff2; linarith
    nlinarith
  have h14_pos : 0 < 14 * M ^ 2 := by positivity
  have hdet_pos0 : 0 < det := lt_of_lt_of_le h14_pos hdet_pos
  have hdet_ne : det ≠ 0 := hdet_pos0.ne'
  let b1 : ℝ := (rhs 0 * u2 1 - rhs 1 * u2 0) / det
  let b2 : ℝ := (u1 0 * rhs 1 - u1 1 * rhs 0) / det
  have hrhs0 : |rhs 0| ≤ |z 0| + 1 := by
    have hp_sum0 : (p0 + p1 + p2) 0 = t0 + t1 + t2 := by
      dsimp only [p0, p1, p2]; rw [hp0, hp1, hp2]; simp; ring
    simp only [rhs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hp_sum0]
    have h1 : |t0 + t1 + t2| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2]
    have := abs_sub (z 0) ((1 / 3 : ℝ) * (t0 + t1 + t2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
    linarith
  have hrhs1 : |rhs 1| ≤ |z 1| := by
    have hp_sum1 : (p0 + p1 + p2) 1 = 0 := by
      dsimp only [p0, p1, p2]; rw [hp0, hp1, hp2]; simp; ring
    have hrhs1_eq : rhs 1 = z 1 := by
      dsimp only [rhs]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hp_sum1, mul_zero, sub_zero]
    rw [hrhs1_eq]
  have hu2_0_abs : |u2 0| ≤ 4 * M := by
    rw [hu2_0, abs_le]
    constructor <;> linarith [ht2.1, ht2.2, ht0.1, ht0.2]
  have hu1_0_abs : |u1 0| ≤ 4 * M := by
    rw [hu1_0, abs_le]
    constructor <;> linarith [ht1.1, ht1.2, ht0.1, ht0.2]
  have hb1_abs : |b1| ≤ 1 / 10 := by
    dsimp only [b1]
    rw [abs_div, abs_of_pos hdet_pos0, div_le_iff₀ hdet_pos0]
    have hnum : |rhs 0 * u2 1 - rhs 1 * u2 0| ≤ 4 * M * (|z 0| + |z 1| + 1) := by
      calc |rhs 0 * u2 1 - rhs 1 * u2 0|
          ≤ |rhs 0 * u2 1| + |rhs 1 * u2 0| := abs_sub _ _
        _ = |rhs 0| * |u2 1| + |rhs 1| * |u2 0| := by simp only [abs_mul]
        _ ≤ (|z 0| + 1) * (4 * M) + |z 1| * (4 * M) := by
          rw [hu2_1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by positivity : 0 < M)]
          gcongr
        _ = 4 * M * (|z 0| + |z 1| + 1) := by ring
    have h1 : 4 * M * (|z 0| + |z 1| + 1) ≤ (1 / 10 : ℝ) * (14 * M ^ 2) := by nlinarith
    linarith
  have hb2_abs : |b2| ≤ 1 / 10 := by
    dsimp only [b2]
    rw [abs_div, abs_of_pos hdet_pos0, div_le_iff₀ hdet_pos0]
    have hnum : |u1 0 * rhs 1 - u1 1 * rhs 0| ≤ 4 * M * (|z 0| + |z 1| + 1) := by
      calc |u1 0 * rhs 1 - u1 1 * rhs 0|
          ≤ |u1 0 * rhs 1| + |u1 1 * rhs 0| := abs_sub _ _
        _ = |u1 0| * |rhs 1| + |u1 1| * |rhs 0| := by simp only [abs_mul]
        _ ≤ (4 * M) * |z 1| + M * (|z 0| + 1) := by
          rw [hu1_1, abs_of_pos (by positivity : 0 < M)]
          gcongr
        _ ≤ 4 * M * (|z 0| + |z 1| + 1) := by nlinarith [abs_nonneg (z 0)]
    have h1 : 4 * M * (|z 0| + |z 1| + 1) ≤ (1 / 10 : ℝ) * (14 * M ^ 2) := by nlinarith
    linarith
  let w : Fin 3 → ℝ := ![1 / 3 - b1 - b2, 1 / 3 + b1, 1 / 3 + b2]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, p2]
  have hw0 : ∀ i : Fin 3, 0 ≤ w i := by
    intro i
    have h1 := abs_le.mp hb1_abs
    have h2 := abs_le.mp hb2_abs
    fin_cases i <;> dsimp [w] <;> linarith
  have hws : ∑ i : Fin 3, w i = 1 := by
    simp [Fin.sum_univ_three, w]; ring
  have hcomb : (Finset.univ : Finset (Fin 3)).centerMass w pts = z := by
    rw [Finset.centerMass, hws, inv_one, one_smul, Fin.sum_univ_three]
    ext k
    have hw0' : w 0 = 1 / 3 - b1 - b2 := rfl
    have hw1' : w 1 = 1 / 3 + b1 := rfl
    have hw2' : w 2 = 1 / 3 + b2 := rfl
    have hpts0 : pts 0 = p0 := rfl
    have hpts1 : pts 1 = p1 := rfl
    have hpts2 : pts 2 = p2 := rfl
    simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hw0', hw1', hw2', hpts0, hpts1, hpts2]
    have hcomb_eq : (1 / 3 - b1 - b2) * p0 k + (1 / 3 + b1) * p1 k + (1 / 3 + b2) * p2 k =
        (1 / 3 : ℝ) * (p0 + p1 + p2) k + b1 * u1 k + b2 * u2 k := by
      simp [u1, u2]; ring
    rw [hcomb_eq]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · have h0_eq : b1 * u1 0 + b2 * u2 0 = rhs 0 := by
        dsimp only [b1, b2]
        field_simp [hdet_ne]
        dsimp only [det]; ring
      rw [add_assoc, h0_eq]; simp [rhs]; ring
    · have h1_eq : b1 * u1 1 + b2 * u2 1 = rhs 1 := by
        dsimp only [b1, b2]
        field_simp [hdet_ne]
        dsimp only [det]; ring
      rw [add_assoc, h1_eq]; simp [rhs]; ring
  rw [← hcomb]
  refine Finset.centerMass_mem_convexHull _ (fun i _ ↦ hw0 i) (by rw [hws]; exact zero_lt_one)
    (fun i _ ↦ ?_)
  fin_cases i <;> simp [pts, p0, p1, p2]

/-- Case 1 erratum (`main.tex:287–294`): the literal `+` signs printed in Theorem 1 (`h'_i` with
`+ λ(λ - 1) ‖x_i‖² + 2 λ ⟨x_i, c⟩`) are false even under all regularity, general-position,
countability, and nonempty-cell hypotheses. -/
theorem overparameterization_laguerre_hard_counterexample :
    ∃ (φ : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ),
      Function.Injective (fun n ↦ (φ n).1) ∧
      (∀ n, 0 < (φ n).2) ∧
      IsRegularSiteSet (Set.range φ) ∧
      IsGeneralPositionSiteSet 2 (Set.range φ) ∧
      (∀ p ∈ Set.range φ, (Metric.laguerreCell (Set.range φ) p).Nonempty) ∧
      ∃ ψ : Set (EuclideanSpace ℝ (Fin 2) × ℝ),
        ψ.Countable ∧
        (∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty) ∧
        Metric.laguerreDiagram (Set.range φ) = Metric.laguerreDiagram ψ ∧
        ¬ ∃ lam > 0, ∃ (c : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
          ψ = (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            (lam • p.1 + c,
              lam * p.2 + lam * (lam - 1) * ‖p.1‖ ^ 2 + 2 * lam * ⟪p.1, c⟫ + z)) ''
            Set.range φ := by
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ := fun n ↦ (ceX n, 1)
  have hfst : Prod.fst '' Set.range φ = Set.range ceX := by
    ext x; simp [φ]
  have hreg : IsRegularSiteSet (Set.range φ) := by
    refine isRegularSiteSet_iff.mpr ⟨?_, fun y t ↦ ?_⟩
    · rw [hfst, ceX_convexHull_univ]
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖y‖ + Real.sqrt (max (t - 1) 0) + 1 < N :=
        exists_nat_gt _
      have hsub : {p ∈ Set.range φ | Metric.laguerreWeightPower y p ≤ t} ⊆
          φ '' ((Finset.range (3 * (N + 4)) : Finset ℕ) : Set ℕ) := by
        rintro p ⟨⟨n, rfl⟩, hpow⟩
        refine ⟨n, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra! hge
        have hn4 : 4 ≤ n := by omega
        have hy_bd := (ceX_y_bound n).2 hn4
        have hcomp : |ceX n 1| ≤ ‖ceX n‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ceX n) 1
        have h10_ge : ((n / 3 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (n / 3) := by
          have hk : ∀ k : ℕ, (k : ℝ) ≤ (10 : ℝ) ^ k := by
            intro k; induction k with
            | zero => norm_num
            | succ k ih =>
              push_cast
              have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              rw [pow_succ']
              linarith
          exact hk (n / 3)
        have hn_div : (N + 4 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by
          have : 3 * (N + 4) ≤ n := hge
          exact_mod_cast (by omega : N + 4 ≤ n / 3)
        have hnorm_ce : ‖y‖ + Real.sqrt (max (t - 1) 0) + 1 < ‖ceX n‖ := by linarith
        have hdiff : Real.sqrt (max (t - 1) 0) + 1 < ‖y - ceX n‖ := by
          have heq : ceX n = (ceX n - y) + y := by abel
          have htri3 : ‖ceX n‖ ≤ ‖ceX n - y‖ + ‖y‖ := by
            calc ‖ceX n‖ = ‖(ceX n - y) + y‖ := by rw [← heq]
              _ ≤ ‖ceX n - y‖ + ‖y‖ := norm_add_le _ _
          rw [norm_sub_rev] at htri3
          linarith
        have hsq : max (t - 1) 0 < ‖y - ceX n‖ ^ 2 := by
          have h0 : 0 ≤ Real.sqrt (max (t - 1) 0) := Real.sqrt_nonneg _
          have h1 : Real.sqrt (max (t - 1) 0) ^ 2 < ‖y - ceX n‖ ^ 2 :=
            pow_lt_pow_left₀ (by linarith) h0 two_ne_zero
          rw [Real.sq_sqrt (le_max_right _ _)] at h1
          exact h1
        simp only [φ, Metric.laguerreWeightPower_apply] at hpow
        linarith [le_max_left (t - 1) 0]
      exact (Finset.finite_toSet _).image φ |>.subset hsub
  have hgp : IsGeneralPositionSiteSet 2 (Set.range φ) := by
    refine isGeneralPositionSiteSet_iff.mpr ⟨?_, ?_⟩
    · intro k hk V hV T hT_sub hT_mem
      have hk2 : k = 2 := by
        rw [Set.mem_Icc] at hk; omega
      subst hk2
      by_contra! hcard
      have h3 : 3 ≤ T.card := hcard
      obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23⟩ :=
        Finset.two_lt_card_iff.mp h3
      obtain ⟨i1, rfl⟩ := hT_sub (Finset.mem_coe.mpr hp1)
      obtain ⟨i2, rfl⟩ := hT_sub (Finset.mem_coe.mpr hp2)
      obtain ⟨i3, rfl⟩ := hT_sub (Finset.mem_coe.mpr hp3)
      have hne12 : i1 ≠ i2 := fun h ↦ h12 (by subst h; rfl)
      have hne13 : i1 ≠ i3 := fun h ↦ h13 (by subst h; rfl)
      have hne23 : i2 ≠ i3 := fun h ↦ h23 (by subst h; rfl)
      have hsort : ∀ (a b c : ℕ), a < b → b < c →
          ceX a ∈ V → ceX b ∈ V → ceX c ∈ V → False := by
        intro a b c hab hbc haV hbV hcV
        have hle : affineSpan ℝ ({ceX a, ceX b} : Set _) ≤ V := by
          refine affineSpan_le.mpr ?_
          intro x hx
          rcases hx with rfl | rfl <;> assumption
        have hdir_le : (affineSpan ℝ ({ceX a, ceX b} : Set _)).direction ≤ V.direction :=
          AffineSubspace.direction_le hle
        have hfin1 : Module.finrank ℝ (affineSpan ℝ ({ceX a, ceX b} : Set _)).direction = 1 := by
          rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
          exact finrank_span_singleton (sub_ne_zero.mpr (ceX_injective.ne hab.ne))
        have hdir_eq : (affineSpan ℝ ({ceX a, ceX b} : Set _)).direction = V.direction :=
          Submodule.eq_of_le_of_finrank_le hdir_le (by linarith)
        have hV_eq : affineSpan ℝ ({ceX a, ceX b} : Set _) = V :=
          AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
            ⟨ceX a, mem_affineSpan ℝ (by simp)⟩ hle
        exact ceX_noncollinear_and_nonconcyclic.1 a b c hab hbc (hV_eq ▸ hcV)
      have hp_a := hT_mem (φ i1) hp1
      have hp_b := hT_mem (φ i2) hp2
      have hp_c := hT_mem (φ i3) hp3
      rcases lt_trichotomy i1 i2 with h12' | rfl | h21'
      · rcases lt_trichotomy i2 i3 with h23' | rfl | h32'
        · exact hsort i1 i2 i3 h12' h23' hp_a hp_b hp_c
        · exact hne23 rfl
        · rcases lt_trichotomy i1 i3 with h13' | rfl | h31'
          · exact hsort i1 i3 i2 h13' h32' hp_a hp_c hp_b
          · exact hne13 rfl
          · exact hsort i3 i1 i2 h31' h12' hp_c hp_a hp_b
      · exact hne12 rfl
      · rcases lt_trichotomy i1 i3 with h13' | rfl | h31'
        · exact hsort i2 i1 i3 h21' h13' hp_b hp_a hp_c
        · exact hne13 rfl
        · rcases lt_trichotomy i2 i3 with h23' | rfl | h32'
          · exact hsort i2 i3 i1 h23' h31' hp_b hp_c hp_a
          · exact hne23 rfl
          · exact hsort i3 i2 i1 h32' h21' hp_c hp_b hp_a
    · intro y t T hT_sub hT_eq
      by_contra! hcard
      have h4 : 4 ≤ T.card := hcard
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h4
      obtain ⟨p0, p1, p2, p3, hne01, hne02, hne03, hne12, hne13, hne23, hs_eq⟩ :=
        Finset.card_eq_four.mp hs_card
      have hp0 : p0 ∈ T := hs_sub (hs_eq ▸ by simp)
      have hp1 : p1 ∈ T := hs_sub (hs_eq ▸ by simp)
      have hp2 : p2 ∈ T := hs_sub (hs_eq ▸ by simp)
      have hp3 : p3 ∈ T := hs_sub (hs_eq ▸ by simp)
      obtain ⟨i0, rfl⟩ := hT_sub (Finset.mem_coe.mpr hp0)
      obtain ⟨i1, rfl⟩ := hT_sub (Finset.mem_coe.mpr hp1)
      obtain ⟨i2, rfl⟩ := hT_sub (Finset.mem_coe.mpr hp2)
      obtain ⟨i3, rfl⟩ := hT_sub (Finset.mem_coe.mpr hp3)
      let idx : Finset ℕ := {i0, i1, i2, i3}
      have hidx_card : idx.card = 4 := by
        refine Finset.card_eq_four.mpr ⟨i0, i1, i2, i3, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
          intro h <;> subst h <;> simp_all
      let ord := idx.orderEmbOfFin hidx_card
      have h01 : ord 0 < ord 1 := ord.strictMono (by decide)
      have h12 : ord 1 < ord 2 := ord.strictMono (by decide)
      have h23 : ord 2 < ord 3 := ord.strictMono (by decide)
      have hpow : ∀ k : Fin 4, ‖ceX (ord k) - y‖ ^ 2 = t - 1 := by
        intro k
        have hk_mem : ord k ∈ idx := Finset.orderEmbOfFin_mem idx hidx_card k
        have h_in_T : φ (ord k) ∈ T := by
          simp only [idx, Finset.mem_insert, Finset.mem_singleton] at hk_mem
          rcases hk_mem with h | h | h | h <;> rw [h] <;> assumption
        have hwp := hT_eq _ h_in_T
        simp only [φ, Metric.laguerreWeightPower_apply] at hwp
        rw [norm_sub_rev]
        linarith
      exact ceX_noncollinear_and_nonconcyclic.2 (ord 0) (ord 1) (ord 2) (ord 3) h01 h12 h23
        y (t - 1) (hpow 0) (hpow 1) (hpow 2) (hpow 3)
  have hφ_ne : ∀ p ∈ Set.range φ, (Metric.laguerreCell (Set.range φ) p).Nonempty := by
    rintro _ ⟨n, rfl⟩
    refine ⟨ceX n, ?_⟩
    rintro _ ⟨m, rfl⟩
    simp only [φ, Metric.laguerreWeightPower_apply, sub_self, norm_zero, sq, mul_zero, zero_add]
    linarith [sq_nonneg ‖ceX n - ceX m‖]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let ψ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    Metric.laguerreTransform 2 e₁ 0 '' Set.range φ
  refine ⟨φ, ceX_injective, fun _ ↦ zero_lt_one, hreg, hgp, hφ_ne, ψ, ?_, ?_, ?_, ?_⟩
  · exact (Set.countable_range φ).image _
  · rintro _ ⟨p, hp, rfl⟩
    rw [Metric.laguerreCell_image_laguerreTransform two_pos]
    exact hφ_ne p hp
  · exact (Metric.laguerreDiagram_image_laguerreTransform two_pos e₁ 0 _).symm
  · rintro ⟨lam, hlam, c, z, hψ_eq⟩
    let fPlus : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun p ↦ (lam • p.1 + c,
        lam * p.2 + lam * (lam - 1) * ‖p.1‖ ^ 2 + 2 * lam * ⟪p.1, c⟫ + z)
    have hψ_fst : Prod.fst '' ψ = (fun n ↦ (2 : ℝ) • ceX n + e₁) '' Set.univ := by
      ext x; simp [ψ, φ]
    have hf_fst : Prod.fst '' (fPlus '' Set.range φ) =
        (fun n ↦ lam • ceX n + c) '' Set.univ := by
      ext x; simp [fPlus, φ]
    have hfst_eq : (fun n ↦ lam • ceX n + c) '' Set.univ =
        (fun n ↦ (2 : ℝ) • ceX n + e₁) '' Set.univ := by
      rw [← hf_fst, ← hψ_fst, hψ_eq]
    have hlam2 : lam = 2 := by
      have hmem0 : lam • ceX 0 + c ∈ (fun n ↦ (2 : ℝ) • ceX n + e₁) '' Set.univ :=
        hfst_eq ▸ ⟨0, mem_univ _, rfl⟩
      have hmem1 : lam • ceX 1 + c ∈ (fun n ↦ (2 : ℝ) • ceX n + e₁) '' Set.univ :=
        hfst_eq ▸ ⟨1, mem_univ _, rfl⟩
      obtain ⟨m0, _, hm0⟩ := hmem0
      obtain ⟨m1, _, hm1⟩ := hmem1
      dsimp only at hm0 hm1
      have hm_ne : m0 ≠ m1 := by
        intro h
        subst h
        have hce : ceX 0 = ceX 1 := by
          have : lam • ceX 0 = lam • ceX 1 := by
            calc lam • ceX 0 = (lam • ceX 0 + c) - c := by abel
              _ = (lam • ceX 1 + c) - c := by rw [← hm0, ← hm1]
              _ = lam • ceX 1 := by abel
          exact smul_right_injective _ hlam.ne' this
        exact absurd (ceX_injective hce) (by decide)
      have hge1 : 2 * Real.sqrt 2 ≤ lam * Real.sqrt 2 := by
        have hdist : ‖(2 : ℝ) • ceX m0 + e₁ - ((2 : ℝ) • ceX m1 + e₁)‖ =
            2 * ‖ceX m0 - ceX m1‖ := by
          rw [show (2 : ℝ) • ceX m0 + e₁ - ((2 : ℝ) • ceX m1 + e₁) =
            (2 : ℝ) • (ceX m0 - ceX m1) by module, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have hdistL : ‖(lam • ceX 0 + c) - (lam • ceX 1 + c)‖ = lam * ‖ceX 0 - ceX 1‖ := by
          rw [show (lam • ceX 0 + c) - (lam • ceX 1 + c) = lam • (ceX 0 - ceX 1) by module,
            norm_smul, Real.norm_of_nonneg hlam.le]
        have h01 : ‖ceX 0 - ceX 1‖ = Real.sqrt 2 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
          simp [ceX_zero, ceX_one, plane_norm_sq]; norm_num
        rw [← hm0, ← hm1, hdist] at hdistL
        rw [h01] at hdistL
        have := ceX_dist_ge_sqrt_two hm_ne
        linarith
      have hmem20 : (2 : ℝ) • ceX 0 + e₁ ∈ (fun n ↦ lam • ceX n + c) '' Set.univ :=
        hfst_eq.symm ▸ ⟨0, mem_univ _, rfl⟩
      have hmem21 : (2 : ℝ) • ceX 1 + e₁ ∈ (fun n ↦ lam • ceX n + c) '' Set.univ :=
        hfst_eq.symm ▸ ⟨1, mem_univ _, rfl⟩
      obtain ⟨k0, _, hk0⟩ := hmem20
      obtain ⟨k1, _, hk1⟩ := hmem21
      dsimp only at hk0 hk1
      have hk_ne : k0 ≠ k1 := by
        intro h
        subst h
        have hce : ceX 0 = ceX 1 := by
          have : (2 : ℝ) • ceX 0 = (2 : ℝ) • ceX 1 := by
            calc (2 : ℝ) • ceX 0 = ((2 : ℝ) • ceX 0 + e₁) - e₁ := by abel
              _ = ((2 : ℝ) • ceX 1 + e₁) - e₁ := by rw [← hk0, ← hk1]
              _ = (2 : ℝ) • ceX 1 := by abel
          exact smul_right_injective _ two_ne_zero this
        exact absurd (ceX_injective hce) (by decide)
      have hle1 : lam * Real.sqrt 2 ≤ 2 * Real.sqrt 2 := by
        have hdist : ‖(lam • ceX k0 + c) - (lam • ceX k1 + c)‖ = lam * ‖ceX k0 - ceX k1‖ := by
          rw [show (lam • ceX k0 + c) - (lam • ceX k1 + c) = lam • (ceX k0 - ceX k1) by module,
            norm_smul, Real.norm_of_nonneg hlam.le]
        have hdist2 : ‖((2 : ℝ) • ceX 0 + e₁) - ((2 : ℝ) • ceX 1 + e₁)‖ =
            2 * ‖ceX 0 - ceX 1‖ := by
          rw [show ((2 : ℝ) • ceX 0 + e₁) - ((2 : ℝ) • ceX 1 + e₁) =
            (2 : ℝ) • (ceX 0 - ceX 1) by module, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h01 : ‖ceX 0 - ceX 1‖ = Real.sqrt 2 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
          simp [ceX_zero, ceX_one, plane_norm_sq]; norm_num
        rw [hk0, hk1, hdist2] at hdist
        rw [h01] at hdist
        have := ceX_dist_ge_sqrt_two hk_ne
        nlinarith [Real.sqrt_nonneg 2]
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      nlinarith
    subst hlam2
    let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (c - e₁)
    let v : EuclideanSpace ℝ (Fin 2) := c + u + e₁
    let R : ℝ := -(2 * ‖u‖ ^ 2 + 4 * ⟪u, e₁⟫ + z) / 4
    have hcirc : ∀ n : ℕ, ‖ceX n‖ ^ 2 + ⟪ceX n, v⟫ = R := by
      intro n
      have hf_in : fPlus (φ n) ∈ ψ := hψ_eq ▸ ⟨φ n, ⟨n, rfl⟩, rfl⟩
      rcases hf_in with ⟨_, ⟨m, rfl⟩, hm_eq⟩
      have hm1 : (2 : ℝ) • ceX m + e₁ = (2 : ℝ) • ceX n + c :=
        congrArg Prod.fst hm_eq
      have hxm : ceX m = ceX n + u := by
        have h2 : (2 : ℝ) • ceX m = (2 : ℝ) • (ceX n + u) := by
          calc (2 : ℝ) • ceX m = ((2 : ℝ) • ceX m + e₁) - e₁ := by abel
            _ = ((2 : ℝ) • ceX n + c) - e₁ := by rw [hm1]
            _ = (2 : ℝ) • (ceX n + u) := by
              dsimp only [u]; module
        exact smul_right_injective _ two_ne_zero h2
      have hm2 : (2 : ℝ) * 1 - 2 * (2 - 1) * ‖ceX m‖ ^ 2 - 2 * 2 * ⟪ceX m, e₁⟫ + 0 =
          2 * 1 + 2 * (2 - 1) * ‖ceX n‖ ^ 2 + 2 * 2 * ⟪ceX n, c⟫ + z :=
        congrArg Prod.snd hm_eq
      rw [hxm, norm_add_sq_real, inner_add_left] at hm2
      have hv_inner : ⟪ceX n, v⟫ = ⟪ceX n, c⟫ + ⟪ceX n, u⟫ + ⟪ceX n, e₁⟫ := by
        dsimp only [v]; simp only [inner_add_right]
      dsimp only [R]
      linarith
    have h0 := hcirc 0
    have h1 := hcirc 1
    have h2 := hcirc 2
    have h3 := hcirc 3
    simp only [ceX_zero, ceX_one, ceX_two, ceX_three, plane_norm_sq, plane_inner,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 h2 h3
    linarith

/-- Case 1 erratum (`main.tex:341`): the literal sign-flipped transformation `f₀` printed in
Section 4 (`+ (1/λ₀)(1/λ₀ - 1) ‖x‖² - (2/λ₀) ⟨x, c₀/λ₀⟩`) does NOT preserve Laguerre cells or
Laguerre diagrams in general (here tested on a 4-site planar configuration at `λ₀ = 2`, `c₀ = 0`).
-/
theorem f0_literal_not_diagram_invariant :
    let φ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      {(!₂[0, 0], 0), (!₂[2, 0], 0), (!₂[0, 2], 1 / 2), (!₂[2, 2], 0)}
    let f0Lit : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun p ↦ ((1 / 2 : ℝ) • p.1, (1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * ‖p.1‖ ^ 2)
    Metric.laguerreDiagram (f0Lit '' φ) ≠ Metric.laguerreDiagram φ := by
  intro φ f0Lit hdiag
  let p₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[0, 0], 0)
  have hp₀ : p₀ ∈ φ := by simp [φ, p₀]
  have hy₀ : !₂[0, 0] ∈ Metric.laguerreCell φ p₀ := by
    intro q hq
    rcases hq with rfl | rfl | rfl | rfl
    · simp [p₀]
    · simp [p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply]
    · simp [p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply]; norm_num
    · simp [p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply]
  have hcell_mem : Metric.laguerreCell φ p₀ ∈ Metric.laguerreDiagram (f0Lit '' φ) :=
    hdiag ▸ Metric.laguerreCell_mem_laguerreDiagram hp₀ ⟨!₂[0, 0], hy₀⟩
  rcases hcell_mem with ⟨q, ⟨p, hp, rfl⟩, hcell_eq, _⟩
  rcases hp with rfl | rfl | rfl | rfl
  · have h10_in : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.laguerreCell φ p₀ := by
      intro q hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp [p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply] <;> norm_num
    have h10_f0 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.laguerreCell (f0Lit '' φ) (f0Lit (!₂[0, 0], 0)) :=
      hcell_eq ▸ h10_in
    have hle := h10_f0 (f0Lit (!₂[2, 0], 0)) ⟨(!₂[2, 0], 0), by simp [φ], rfl⟩
    simp only [f0Lit, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hle
    norm_num at hle
  · have hhalf_in : (!₂[1, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.laguerreCell φ p₀ := by
      intro q hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp [p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply] <;> norm_num
    have hhalf_f0 : (!₂[1, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.laguerreCell (f0Lit '' φ) (f0Lit (!₂[2, 0], 0)) :=
      hcell_eq ▸ hhalf_in
    have hle := hhalf_f0 (f0Lit (!₂[2, 2], 0)) ⟨(!₂[2, 2], 0), by simp [φ], rfl⟩
    simp only [f0Lit, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hle
    norm_num at hle
  · have h00_f0 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.laguerreCell (f0Lit '' φ) (f0Lit (!₂[0, 2], 1 / 2)) :=
      hcell_eq ▸ hy₀
    have hle := h00_f0 (f0Lit p₀) ⟨p₀, hp₀, rfl⟩
    simp only [f0Lit, p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hle
    norm_num at hle
  · have h0m1_in : (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.laguerreCell φ p₀ := by
      intro q hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp [p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply] <;> norm_num
    have h0m1_f0 : (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.laguerreCell (f0Lit '' φ) (f0Lit (!₂[2, 2], 0)) :=
      hcell_eq ▸ h0m1_in
    have hle := h0m1_f0 (f0Lit p₀) ⟨p₀, hp₀, rfl⟩
    simp only [f0Lit, p₀, Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hle
    norm_num at hle

/-- Section 2 typo check (`main.tex:138`): the printed expression `2 * π ^ (d / 2) / Γ(1 + d / 2)`
differs from the true unit-ball volume `unitBallVol d = π ^ (d / 2) / Γ(d / 2 + 1)` at `d = 2`. -/
theorem kappa_typo_counterexample :
    2 * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma (1 + (2 : ℝ) / 2) ≠ unitBallVol 2 := by
  rw [unitBallVol_two]
  norm_num [Real.Gamma_add_one, Real.Gamma_one]

end CaseOneCounterexample

end Papers.arxiv_2606_02065
end
