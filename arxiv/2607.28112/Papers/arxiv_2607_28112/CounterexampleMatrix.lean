module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.BMTWeightMatrix

/-!
# Explicit Non-Constant Non-Quasianalytic Weight Matrix Below a Gevrey Threshold

Formalizes the quotient-growth helpers for moderate growth and Gevrey sequences, the abstract
block-constant quotient sequence construction `(i)`–`(v)` (`CounterQuotParams`), the concrete
construction `a_j = j!`, `b_j = j` (`\eqref{exampledef}`), the three-way Gevrey little-o
equivalence (`[genLegendreconjBMT]` Lemma 5.8(i)&(iii)), and all parts `(a)`–`(e)` of
`Proposition \ref{counterexample}` (`\eqref{counterexampleequ}`). All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_28112.hasModGrowth1D_implies_stepQuot_double_le`,
  `rpow_le_stepQuot_of_isLCSeq`, `stepQuot_gevreySeq_le_pow_root`: quotient-growth bounds.
- `Papers.arxiv_2607_28112.CounterQuotParams`, `counterBlockIdx`, `genCounterQuot`,
  `genCounterSeq`: abstract block-constant quotient sequence framework.
- `Papers.arxiv_2607_28112.counterQuot`, `counterSeq`, `counterWeight`, `counterMatrix`,
  `counterQuotParams_factorial`: concrete counterexample family for `s > 1`.
- `Papers.arxiv_2607_28112.weightFunLittleO_bmtMatrixWeight_iff`,
  `weightFunLittleO_iff_matrixLittleO_gevrey`: equivalence of Gevrey little-o conditions.
- `Papers.arxiv_2607_28112.isLCSeq_counterSeq`, `isStdLCMatrix_counterMatrix`,
  `isNonQuasianalytic_counterSeq`, `isNonQuasianalyticMatrix1D_counterMatrix`,
  `not_hasModGrowth1D_counterSeq`, `not_isConstantMatrix1D_counterMatrix`,
  `seqLittleO1D_counterSeq_gevreySeq`, `weightFunLittleO_counterWeight_gevrey`,
  `matrixLittleO1D_counterMatrix_bmtGevrey`, `matrixLittleO1D_counterMatrix_constGevrey`,
  `hasMatrixRoumieuMG1D_counterMatrix`, `hasMatrixBeurlingMG1D_counterMatrix`,
  `proposition_counterexample`: `Proposition \ref{counterexample}` parts `(a)`–`(e)`.

## Source correspondence & errata

- `Convolvedweights.tex`:
  - Section 4.3 (`Proposition \ref{counterexample}`, `\eqref{exampledef}`,
    `\eqref{counterexampleequ}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter Finset Set
open scoped Topology

/-! ### Moderate-Growth Quotient Bounds and Gevrey Root Estimates -/

private lemma stepQuot_prod_Icc_eq_div {m : ℕ → ℝ} (hm : IsPosSeq1D m) {a b : ℕ}
    (hab : a ≤ b) : ∏ i ∈ Finset.Icc (a + 1) b, stepQuot m i = m b / m a := by
  have hm_pos := isPosSeq1D_iff.mp hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero =>
    rw [add_zero, Finset.Icc_eq_empty (by omega), Finset.prod_empty, div_self (hm_pos a).ne']
  | succ k ih =>
    rw [← add_assoc, Finset.prod_Icc_succ_top (by omega), ih (by omega), stepQuot_succ]
    field_simp [(hm_pos a).ne', (hm_pos (a + k)).ne']

private lemma isLCSeq_le_stepQuot_pow {m : ℕ → ℝ} (hlc : IsLCSeq m) (p : ℕ) :
    m p ≤ (stepQuot m p) ^ p := by
  have hm_lc := (isLCSeq_iff.mp hlc).1
  have hm_norm := isNormalized1D_iff.mp (isLCSeq_iff.mp hlc).2.1
  have hm_pos := (isWeightSeq1D_iff.mp (isLCSeq_iff.mp hlc).2.2).1
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [hm_norm.1]
  · have hmono := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hm_lc).2
    have hdiv := div_zero_eq_prod_stepQuot hm_pos p
    rw [hm_norm.1, div_one] at hdiv
    rw [hdiv]
    have hprod : ∏ i ∈ Finset.Icc 1 p, stepQuot m i ≤ ∏ _i ∈ Finset.Icc 1 p, stepQuot m p :=
      Finset.prod_le_prod₀ (fun i _ ↦ (stepQuot_pos hm_pos i).le) fun i hi ↦
        hmono (mem_Ici.mpr (Finset.mem_Icc.mp hi).1) (mem_Ici.mpr hp) (Finset.mem_Icc.mp hi).2
    simpa [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] using hprod

/-- Moderate growth of a sequence in `ℒ𝒞` implies a uniform bound `μ_{2p} ≤ C * μ_p`. -/
theorem hasModGrowth1D_implies_stepQuot_double_le {m : ℕ → ℝ} (hlc : IsLCSeq m)
    (hmg : HasModGrowth1D m) :
    ∃ C ≥ (1 : ℝ), ∀ p ≥ (1 : ℕ), stepQuot m (2 * p) ≤ C * stepQuot m p := by
  have hm_lc := (isLCSeq_iff.mp hlc).1
  have hm_pos := (isWeightSeq1D_iff.mp (isLCSeq_iff.mp hlc).2.2).1
  have hpos := isPosSeq1D_iff.mp hm_pos
  have hmono := (isLogConvex1D_iff_monotoneOn_stepQuot.mp hm_lc).2
  rcases hasModGrowth1D_iff.mp hmg with ⟨C, hC, hb⟩
  refine ⟨C ^ 4, one_le_pow₀ hC, fun p hp ↦ ?_⟩
  have hμ2p_pos : 0 ≤ stepQuot m (2 * p) := (stepQuot_pos hm_pos (2 * p)).le
  have hμp_pos : 0 ≤ stepQuot m p := (stepQuot_pos hm_pos p).le
  have h1 : (stepQuot m (2 * p)) ^ (2 * p) ≤ m (4 * p) / m (2 * p) := by
    rw [← stepQuot_prod_Icc_eq_div hm_pos (show 2 * p ≤ 4 * p by omega)]
    have hprod : ∏ _i ∈ Finset.Icc (2 * p + 1) (4 * p), stepQuot m (2 * p) ≤
        ∏ i ∈ Finset.Icc (2 * p + 1) (4 * p), stepQuot m i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hμ2p_pos) fun i hi ↦ by
        have hi_mem := Finset.mem_Icc.mp hi
        exact hmono (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
    simpa [Finset.prod_const, Nat.card_Icc,
      show 4 * p + 1 - (2 * p + 1) = 2 * p by omega] using hprod
  have h2 : m (4 * p) / m (2 * p) ≤ C ^ (4 * p + 1) * m (2 * p) := by
    rw [div_le_iff₀ (hpos (2 * p))]
    simpa [show 2 * p + 2 * p = 4 * p by omega, mul_assoc] using hb (2 * p) (2 * p)
  have h3 : m (2 * p) ≤ C ^ (2 * p + 1) * (m p) ^ 2 := by
    simpa [two_mul, sq, mul_assoc] using hb p p
  have h4 : (m p) ^ 2 ≤ (stepQuot m p) ^ (2 * p) := by
    have hpow := pow_le_pow_left₀ (hpos p).le (isLCSeq_le_stepQuot_pow hlc p) 2
    rwa [← pow_mul, mul_comm p 2] at hpow
  have hCpow : C ^ (6 * p + 2) ≤ (C ^ 4) ^ (2 * p) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  have hcomb : (stepQuot m (2 * p)) ^ (2 * p) ≤ (C ^ 4 * stepQuot m p) ^ (2 * p) := calc
    (stepQuot m (2 * p)) ^ (2 * p)
        ≤ C ^ (4 * p + 1) * m (2 * p) := h1.trans h2
    _ ≤ C ^ (4 * p + 1) * (C ^ (2 * p + 1) * (m p) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C ^ (6 * p + 2) * (m p) ^ 2 := by
        rw [← mul_assoc, ← pow_add, show 4 * p + 1 + (2 * p + 1) = 6 * p + 2 by omega]
    _ ≤ (C ^ 4) ^ (2 * p) * (stepQuot m p) ^ (2 * p) :=
        mul_le_mul hCpow h4 (sq_nonneg (m p)) (by positivity)
    _ = (C ^ 4 * stepQuot m p) ^ (2 * p) := (mul_pow (C ^ 4) (stepQuot m p) (2 * p)).symm
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hcomb

/-- For every `m ∈ ℒ𝒞` and `p ≥ 1`, the root `m_p^{1/p}` is bounded above by `μ_p`. -/
theorem rpow_le_stepQuot_of_isLCSeq {m : ℕ → ℝ} (hlc : IsLCSeq m) :
    ∀ p ≥ (1 : ℕ), (m p) ^ ((p : ℝ)⁻¹) ≤ stepQuot m p := by
  intro p hp
  have hm_pos := (isWeightSeq1D_iff.mp (isLCSeq_iff.mp hlc).2.2).1
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr := Real.rpow_le_rpow (isPosSeq1D_iff.mp hm_pos p).le (isLCSeq_le_stepQuot_pow hlc p)
    (inv_nonneg.mpr (Nat.cast_nonneg p))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (stepQuot_pos hm_pos p).le, mul_inv_cancel₀ hp0,
    Real.rpow_one] at hr

/-- For `s > 0`, `p^s ≤ e^s * (p!^s)^{1/p}` for all `p ≥ 1`. -/
theorem stepQuot_gevreySeq_le_pow_root {s : ℝ} (hs : 0 < s) :
    ∃ A ≥ (1 : ℝ), ∀ p ≥ (1 : ℕ), (p : ℝ) ^ s ≤ A * (gevreySeq s p) ^ ((p : ℝ)⁻¹) := by
  refine ⟨(Real.exp 1) ^ s, Real.one_le_rpow (Real.one_le_exp zero_le_one) hs.le, fun p hp ↦ ?_⟩
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (p : ℝ) ^ p ≤ (Real.exp 1) ^ p * (p.factorial : ℝ) := by
    have hdiv : (p : ℝ) ^ p / (p.factorial : ℝ) ≤ (Real.exp 1) ^ p :=
      (Real.pow_div_factorial_le_exp (p : ℝ) (Nat.cast_nonneg p) p).trans_eq
        (by rw [← mul_one (p : ℝ), Real.exp_nat_mul])
    exact (div_le_iff₀ (Nat.cast_pos.mpr p.factorial_pos)).mp hdiv
  have hr := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg p) p) hexp
    (mul_nonneg hs.le (inv_nonneg.mpr (Nat.cast_nonneg p)))
  rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p),
    mul_left_comm (p : ℝ) s, mul_inv_cancel₀ hp0, mul_one,
    Real.mul_rpow (pow_nonneg (Real.exp_pos 1).le p) (Nat.cast_nonneg p.factorial),
    ← Real.rpow_natCast (Real.exp 1), ← Real.rpow_mul (Real.exp_pos 1).le,
    mul_left_comm (p : ℝ) s, mul_inv_cancel₀ hp0, mul_one] at hr
  simpa [gevreySeq_def, ← Real.rpow_mul (Nat.cast_nonneg p.factorial), mul_comm s] using hr

/-! ### Abstract Block-Constant Quotient Sequence Construction `(i)`–`(v)` -/

/-- Structural conditions `(i)`–`(v)` on index-parameter pairs `(a, b)` at order `s`. -/
def CounterQuotParams (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) : Prop :=
  a 1 = 1 ∧ b 1 = 1 ∧ (∀ j ≥ (1 : ℕ), 0 < b j) ∧
    StrictMonoOn a (Ici 1) ∧ StrictMonoOn b (Ici 1) ∧ Tendsto b atTop atTop ∧
    MonotoneOn (fun j : ℕ ↦ (a j : ℝ) ^ s / b j) (Ici 1) ∧
    Tendsto (fun j : ℕ ↦ (a j : ℝ) ^ s / b j) atTop atTop ∧
    (∃ j₀ ≥ (1 : ℕ), ∀ j ≥ j₀,
      (a (j + 1) : ℝ) ≤ (a j : ℝ) ^ s / ((2 : ℝ) ^ j * b j) + (a j : ℝ)) ∧
    Tendsto (fun j : ℕ ↦ (a (j + 1) : ℝ) / (a j : ℝ)) atTop atTop ∧
    (∀ B : ℝ, ∃ j ≥ (1 : ℕ), B < ((a (j + 1) : ℝ) ^ s / b (j + 1)) / ((a j : ℝ) ^ s / b j))

theorem counterQuotParams_def (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) :
    CounterQuotParams a b s =
      (a 1 = 1 ∧ b 1 = 1 ∧ (∀ j ≥ (1 : ℕ), 0 < b j) ∧
        StrictMonoOn a (Ici 1) ∧ StrictMonoOn b (Ici 1) ∧ Tendsto b atTop atTop ∧
        MonotoneOn (fun j : ℕ ↦ (a j : ℝ) ^ s / b j) (Ici 1) ∧
        Tendsto (fun j : ℕ ↦ (a j : ℝ) ^ s / b j) atTop atTop ∧
        (∃ j₀ ≥ (1 : ℕ), ∀ j ≥ j₀,
          (a (j + 1) : ℝ) ≤ (a j : ℝ) ^ s / ((2 : ℝ) ^ j * b j) + (a j : ℝ)) ∧
        Tendsto (fun j : ℕ ↦ (a (j + 1) : ℝ) / (a j : ℝ)) atTop atTop ∧
        (∀ B : ℝ, ∃ j ≥ (1 : ℕ), B < ((a (j + 1) : ℝ) ^ s / b (j + 1)) /
          ((a j : ℝ) ^ s / b j))) := by
  rfl

@[simp, grind =]
theorem counterQuotParams_iff {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ} :
    CounterQuotParams a b s ↔
      a 1 = 1 ∧ b 1 = 1 ∧ (∀ j ≥ (1 : ℕ), 0 < b j) ∧
        StrictMonoOn a (Ici 1) ∧ StrictMonoOn b (Ici 1) ∧ Tendsto b atTop atTop ∧
        MonotoneOn (fun j : ℕ ↦ (a j : ℝ) ^ s / b j) (Ici 1) ∧
        Tendsto (fun j : ℕ ↦ (a j : ℝ) ^ s / b j) atTop atTop ∧
        (∃ j₀ ≥ (1 : ℕ), ∀ j ≥ j₀,
          (a (j + 1) : ℝ) ≤ (a j : ℝ) ^ s / ((2 : ℝ) ^ j * b j) + (a j : ℝ)) ∧
        Tendsto (fun j : ℕ ↦ (a (j + 1) : ℝ) / (a j : ℝ)) atTop atTop ∧
        (∀ B : ℝ, ∃ j ≥ (1 : ℕ), B < ((a (j + 1) : ℝ) ^ s / b (j + 1)) /
          ((a j : ℝ) ^ s / b j)) :=
  Iff.rfl

/-- Unique block index `j ≥ 1` with `a j ≤ p < a (j + 1)` (returning `0` at `p = 0`). -/
def counterBlockIdx (a : ℕ → ℕ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 p).filter (fun j ↦ a j ≤ p)).sup id

theorem counterBlockIdx_def (a : ℕ → ℕ) (p : ℕ) :
    counterBlockIdx a p = ((Finset.Icc 1 p).filter (fun j ↦ a j ≤ p)).sup id := by
  rfl

@[simp, grind =]
theorem counterBlockIdx_zero (a : ℕ → ℕ) : counterBlockIdx a 0 = 0 := by
  simp [counterBlockIdx_def]

private lemma nat_finset_sup_id_mem (s : Finset ℕ) (hs : s.Nonempty) : s.sup id ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hx ih =>
    by_cases hne : s.Nonempty
    · rw [Finset.sup_insert]
      change max x (s.sup id) ∈ insert x s
      rcases le_total x (s.sup id) with hle | hle
      · rw [sup_eq_right.mpr hle]; exact Finset.mem_insert_of_mem (ih hne)
      · rw [sup_eq_left.mpr hle]; exact Finset.mem_insert_self x s
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne; simp

private lemma le_of_strictMonoOn_Ici_one {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha_mono : StrictMonoOn a (Ici 1)) : ∀ j ≥ (1 : ℕ), j ≤ a j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => simp [ha1]
  | succ k ih =>
    have hk : 1 ≤ 1 + k := by omega
    have hlt := ha_mono (mem_Ici.mpr hk) (mem_Ici.mpr (by omega)) (by omega : 1 + k < 1 + (k + 1))
    have := ih hk
    omega

/-- Block index bounds: `1 ≤ j`, `a j ≤ p`, and `p < a (j + 1)` for `p ≥ 1`. -/
theorem counterBlockIdx_spec {a : ℕ → ℕ} (ha1 : a 1 = 1) (ha_mono : StrictMonoOn a (Ici 1))
    {p : ℕ} (hp : 1 ≤ p) :
    1 ≤ counterBlockIdx a p ∧ a (counterBlockIdx a p) ≤ p ∧ p < a (counterBlockIdx a p + 1) := by
  let S : Finset ℕ := (Finset.Icc 1 p).filter (fun j ↦ a j ≤ p)
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp⟩, by omega⟩
  have hjS : counterBlockIdx a p ∈ S := nat_finset_sup_id_mem S ⟨1, h1S⟩
  have hj_mem := Finset.mem_filter.mp hjS
  have hj_Icc := Finset.mem_Icc.mp hj_mem.1
  refine ⟨hj_Icc.1, hj_mem.2, ?_⟩
  by_contra hle
  push Not at hle
  have hj1_le : counterBlockIdx a p + 1 ≤ a (counterBlockIdx a p + 1) :=
    le_of_strictMonoOn_Ici_one ha1 ha_mono (counterBlockIdx a p + 1) (by omega)
  have hj1S : counterBlockIdx a p + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj1_le.trans hle⟩, hle⟩
  have hsup : counterBlockIdx a p + 1 ≤ counterBlockIdx a p := Finset.le_sup (f := id) hj1S
  omega

/-- Uniqueness of the block index: if `1 ≤ j` and `a j ≤ p < a (j + 1)`, then
`counterBlockIdx a p = j`. -/
theorem counterBlockIdx_eq_of_mem {a : ℕ → ℕ} (ha1 : a 1 = 1) (ha_mono : StrictMonoOn a (Ici 1))
    {j p : ℕ} (hj : 1 ≤ j) (hlo : a j ≤ p) (hhi : p < a (j + 1)) :
    counterBlockIdx a p = j := by
  have hp : 1 ≤ p := (le_of_strictMonoOn_Ici_one ha1 ha_mono j hj).trans hlo |> fun h ↦ by omega
  obtain ⟨hk1, hklo, hkhi⟩ := counterBlockIdx_spec ha1 ha_mono hp
  rcases lt_trichotomy j (counterBlockIdx a p) with hlt | heq | hgt
  · have hmono := ha_mono.monotoneOn (mem_Ici.mpr (by omega : 1 ≤ j + 1))
      (mem_Ici.mpr hk1) (by omega)
    omega
  · exact heq.symm
  · have hmono := ha_mono.monotoneOn (mem_Ici.mpr (by omega : 1 ≤ counterBlockIdx a p + 1))
      (mem_Ici.mpr hj) (by omega)
    omega

/-- Monotonicity of `counterBlockIdx a` on `[1, ∞)`. -/
theorem counterBlockIdx_mono {a : ℕ → ℕ} (ha1 : a 1 = 1) (ha_mono : StrictMonoOn a (Ici 1)) :
    MonotoneOn (counterBlockIdx a) (Ici 1) := fun p hp q hq hpq ↦ by
  obtain ⟨hj1, hjlo, _⟩ := counterBlockIdx_spec ha1 ha_mono (mem_Ici.mp hp)
  have hjq : counterBlockIdx a p ≤ a (counterBlockIdx a p) :=
    le_of_strictMonoOn_Ici_one ha1 ha_mono (counterBlockIdx a p) hj1
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hj1, hjq.trans (hjlo.trans hpq)⟩, hjlo.trans hpq⟩)

/-- Divergence of `counterBlockIdx a` as `p → ∞`. -/
theorem counterBlockIdx_tendsto {a : ℕ → ℕ} (ha1 : a 1 = 1) (ha_mono : StrictMonoOn a (Ici 1)) :
    Tendsto (counterBlockIdx a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨max 1 (a (max N 1)), fun p hp ↦ ?_⟩
  have h1 : 1 ≤ p := (le_max_left _ _).trans hp
  have haN : a (max N 1) ≤ p := (le_max_right _ _).trans hp
  have hleN : max N 1 ≤ a (max N 1) :=
    le_of_strictMonoOn_Ici_one ha1 ha_mono (max N 1) (le_max_right _ _)
  have hmem : max N 1 ∈ (Finset.Icc 1 p).filter (fun j ↦ a j ≤ p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_max_right _ _, hleN.trans haN⟩, haN⟩
  exact (le_max_left N 1).trans (Finset.le_sup (f := id) hmem)

/-- Abstract block-constant quotient sequence `\eqref{exampledef}` for `(a, b, s)`. -/
noncomputable def genCounterQuot (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 1 else (a (counterBlockIdx a p) : ℝ) ^ s / b (counterBlockIdx a p)

theorem genCounterQuot_def (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) (p : ℕ) :
    genCounterQuot a b s p =
      if p = 0 then 1 else (a (counterBlockIdx a p) : ℝ) ^ s / b (counterBlockIdx a p) := by
  rfl

@[simp, grind =]
theorem genCounterQuot_zero (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) : genCounterQuot a b s 0 = 1 := by
  rw [genCounterQuot_def]; simp

/-- Block evaluation of `genCounterQuot` when `1 ≤ j` and `a j ≤ p < a (j + 1)`. -/
theorem genCounterQuot_eq_of_mem {a : ℕ → ℕ} (ha1 : a 1 = 1) (ha_mono : StrictMonoOn a (Ici 1))
    (b : ℕ → ℝ) (s : ℝ) {j p : ℕ} (hj : 1 ≤ j) (hlo : a j ≤ p) (hhi : p < a (j + 1)) :
    genCounterQuot a b s p = (a j : ℝ) ^ s / b j := by
  have hp : 1 ≤ p := (le_of_strictMonoOn_Ici_one ha1 ha_mono j hj).trans hlo |> fun h ↦ by omega
  rw [genCounterQuot_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    counterBlockIdx_eq_of_mem ha1 ha_mono hj hlo hhi]

/-- Abstract sequence `M_p = ∏_{i=1}^p μ_i` built from `genCounterQuot`. -/
noncomputable def genCounterSeq (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) (p : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 p, genCounterQuot a b s i

theorem genCounterSeq_def (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) (p : ℕ) :
    genCounterSeq a b s p = ∏ i ∈ Finset.Icc 1 p, genCounterQuot a b s i := by
  rfl

@[simp, grind =]
theorem genCounterSeq_zero (a : ℕ → ℕ) (b : ℕ → ℝ) (s : ℝ) : genCounterSeq a b s 0 = 1 := by
  simp [genCounterSeq_def]

private lemma genCounterQuot_one_of_params {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) : genCounterQuot a b s 1 = 1 := by
  rcases counterQuotParams_iff.mp hp with ⟨ha1, hb1, _, ha_mono, _⟩
  have h12 : a 1 < a (1 + 1) := ha_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega)
  rw [genCounterQuot_eq_of_mem ha1 ha_mono b s le_rfl (by omega) (by omega), ha1, hb1]
  simp

private lemma genCounterQuot_pos_of_params {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) (p : ℕ) : 0 < genCounterQuot a b s p := by
  rcases counterQuotParams_iff.mp hp with ⟨ha1, _, hb_pos, ha_mono, _⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp
  · obtain ⟨hj1, _, _⟩ := counterBlockIdx_spec ha1 ha_mono hp_pos
    have hja := le_of_strictMonoOn_Ici_one ha1 ha_mono _ hj1
    rw [genCounterQuot_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp_pos.ne']
    exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s) (hb_pos _ hj1)

private lemma genCounterSeq_pos_of_params {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) : IsPosSeq1D (genCounterSeq a b s) :=
  isPosSeq1D_iff.mpr fun p ↦ by
    rw [genCounterSeq_def]
    exact Finset.prod_pos fun i _ ↦ genCounterQuot_pos_of_params hp i

/-- Step quotients of `genCounterSeq a b s` agree with `genCounterQuot a b s` for `p ≥ 1`. -/
theorem stepQuot_genCounterSeq_eq {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) {p : ℕ} (hp1 : 1 ≤ p) :
    stepQuot (genCounterSeq a b s) p = genCounterQuot a b s p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp1
  rw [add_comm 1 k, stepQuot_succ, genCounterSeq_def, genCounterSeq_def,
    Finset.prod_Icc_succ_top (by omega)]
  have hpos := isPosSeq1D_iff.mp (genCounterSeq_pos_of_params hp) k
  rw [genCounterSeq_def] at hpos
  exact mul_div_cancel_left₀ _ hpos.ne'

private lemma tendsto_const_inv_rpow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun p : ℕ ↦ c ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa using Tendsto.rpow tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hc.ne')

private lemma isWeightSeq1D_of_tendsto_stepQuot {m : ℕ → ℝ} (hm : IsPosSeq1D m)
    (htop : Tendsto (stepQuot m) atTop atTop) : IsWeightSeq1D m := by
  refine isWeightSeq1D_iff.mpr ⟨hm, tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
  let B₀ : ℝ := max B 1
  have hB₀ : 1 ≤ B₀ := le_max_right B 1
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp htop (2 * B₀)
  let K₁ : ℕ := max K 1
  let c : ℝ := m (K₁ - 1) / (2 * B₀) ^ (K₁ - 1)
  have hpos := isPosSeq1D_iff.mp hm
  have hc_pos : 0 < c := div_pos (hpos (K₁ - 1)) (pow_pos (by linarith) _)
  obtain ⟨P, hP⟩ := eventually_atTop.mp
    ((tendsto_const_inv_rpow hc_pos).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max K₁ P, fun p hp ↦ ?_⟩
  have hpK : K₁ ≤ p := (le_max_left _ _).trans hp
  have hpP : P ≤ p := (le_max_right _ _).trans hp
  have hprod : c * (2 * B₀) ^ p ≤ m p := by
    have hdiv := stepQuot_prod_Icc_eq_div hm (show K₁ - 1 ≤ p by omega)
    have hcard : (Finset.Icc (K₁ - 1 + 1) p).card = p - (K₁ - 1) := by
      rw [Nat.card_Icc]; omega
    have hlow : (2 * B₀) ^ (p - (K₁ - 1)) ≤ ∏ i ∈ Finset.Icc (K₁ - 1 + 1) p, stepQuot m i := by
      have hp' : ∏ _i ∈ Finset.Icc (K₁ - 1 + 1) p, (2 * B₀) ≤
          ∏ i ∈ Finset.Icc (K₁ - 1 + 1) p, stepQuot m i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun i hi ↦
          hK i (le_trans (le_max_left K 1) (by have := (Finset.mem_Icc.mp hi).1; omega))
      simpa [Finset.prod_const, hcard] using hp'
    rw [hdiv, le_div_iff₀ (hpos (K₁ - 1))] at hlow
    have heq : c * (2 * B₀) ^ p = (2 * B₀) ^ (p - (K₁ - 1)) * m (K₁ - 1) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_eq_iff (pow_pos (by linarith) (K₁ - 1)).ne',
        mul_right_comm ((2 * B₀) ^ (p - (K₁ - 1))), ← pow_add,
        show p - (K₁ - 1) + (K₁ - 1) = p by omega]
      ring
    exact heq.symm ▸ hlow
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hr := Real.rpow_le_rpow (by positivity) hprod (inv_nonneg.mpr hp_pos.le)
  rw [Real.mul_rpow hc_pos.le (pow_nonneg (by linarith) p), ← Real.rpow_natCast (2 * B₀),
    ← Real.rpow_mul (by linarith), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hr
  have hhalf : B₀ ≤ c ^ ((p : ℝ)⁻¹) * (2 * B₀) := by nlinarith [hP p hpP]
  exact (le_max_left B 1).trans (hhalf.trans hr)

/-- Under `CounterQuotParams a b s`, `genCounterSeq a b s` belongs to `ℒ𝒞`. -/
theorem isLCSeq_genCounterSeq {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) : IsLCSeq (genCounterSeq a b s) := by
  rcases counterQuotParams_iff.mp hp with ⟨ha1, _, _, ha_mono, _, _, hq_mono, hq_top, _⟩
  have hpos := genCounterSeq_pos_of_params hp
  have hmono : MonotoneOn (stepQuot (genCounterSeq a b s)) (Ici 1) := fun p hp' q hq' hpq ↦ by
    rw [stepQuot_genCounterSeq_eq hp hp', stepQuot_genCounterSeq_eq hp hq',
      genCounterQuot_def, genCounterQuot_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := mem_Ici.mp hp'; omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := mem_Ici.mp hq'; omega)]
    exact hq_mono (mem_Ici.mpr (counterBlockIdx_spec ha1 ha_mono hp').1)
      (mem_Ici.mpr (counterBlockIdx_spec ha1 ha_mono hq').1)
      (counterBlockIdx_mono ha1 ha_mono hp' hq' hpq)
  have hstep_top : Tendsto (stepQuot (genCounterSeq a b s)) atTop atTop := by
    have hq_comp :
        Tendsto (fun p : ℕ ↦ (a (counterBlockIdx a p) : ℝ) ^ s / b (counterBlockIdx a p))
          atTop atTop :=
      hq_top.comp (counterBlockIdx_tendsto ha1 ha_mono)
    refine hq_comp.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp1
    rw [stepQuot_genCounterSeq_eq hp hp1, genCounterQuot_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  exact isLCSeq_iff.mpr ⟨isLogConvex1D_iff_monotoneOn_stepQuot.mpr ⟨hpos, hmono⟩,
    isNormalized1D_iff.mpr ⟨genCounterSeq_zero a b s, by
      simp [genCounterSeq_def, genCounterQuot_one_of_params hp]⟩,
    isWeightSeq1D_of_tendsto_stepQuot hpos hstep_top⟩

private lemma ico_partition_eq_biUnion {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha_mono : StrictMonoOn a (Ici 1)) {J : ℕ} (hJ : 1 ≤ J) :
    Finset.Ico 1 (a J) = (Finset.Ico 1 J).biUnion (fun j ↦ Finset.Ico (a j) (a (j + 1))) := by
  ext p
  simp only [Finset.mem_Ico, Finset.mem_biUnion]
  constructor
  · rintro ⟨hp1, hpJ⟩
    obtain ⟨hj1, hjlo, hjhi⟩ := counterBlockIdx_spec ha1 ha_mono hp1
    refine ⟨counterBlockIdx a p, ⟨hj1, ?_⟩, hjlo, hjhi⟩
    by_contra hge
    push Not at hge
    have hmono := ha_mono.monotoneOn (mem_Ici.mpr hJ) (mem_Ici.mpr hj1) hge
    omega
  · rintro ⟨j, ⟨hj1, hjJ⟩, hlo, hhi⟩
    have h1j := ha_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hj1) hj1
    have hjJ' := ha_mono.monotoneOn (mem_Ici.mpr (by omega : 1 ≤ j + 1)) (mem_Ici.mpr hJ) hjJ
    omega

/-- Under `CounterQuotParams a b s`, `genCounterSeq a b s` is non-quasianalytic. -/
theorem isNonQuasianalytic1D_genCounterSeq {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) : IsNonQuasianalytic1D (genCounterSeq a b s) := by
  rcases counterQuotParams_iff.mp hp with
    ⟨ha1, _, hb_pos, ha_mono, _, _, _, _, ⟨j₀, hj₀, hiii⟩, _⟩
  rw [isNonQuasianalytic1D_iff]
  let f : ℕ → ℝ := fun p ↦ (genCounterQuot a b s p)⁻¹
  have hf_nn : ∀ p : ℕ, 0 ≤ f p := fun p ↦ inv_nonneg.mpr (genCounterQuot_pos_of_params hp p).le
  have hsum_eq : ∀ p : ℕ, (stepQuot (genCounterSeq a b s) (p + 1))⁻¹ = f (p + 1) := fun p ↦ by
    dsimp only [f]; rw [stepQuot_genCounterSeq_eq hp (by omega)]
  simp_rw [hsum_eq]
  let C₀ : ℝ := ∑ j ∈ Finset.Ico 1 j₀, ∑ p ∈ Finset.Ico (a j) (a (j + 1)), f p
  refine summable_of_sum_range_le (fun p ↦ hf_nn (p + 1)) (c := C₀ + 2) fun N ↦ ?_
  let J : ℕ := N + j₀
  have hJ : 1 ≤ J := by omega
  have hN_le : N + 1 ≤ a J :=
    (show N + 1 ≤ J by omega).trans (le_of_strictMonoOn_Ici_one ha1 ha_mono J hJ)
  have hrange : ∑ p ∈ Finset.range N, f (p + 1) = ∑ q ∈ Finset.Ico 1 (N + 1), f q := by
    refine Finset.sum_nbij (· + 1) (fun p hp ↦ by
        simp only [Finset.mem_range] at hp; simp only [Finset.mem_Ico]; omega)
      (fun p₁ _ p₂ _ h ↦ Nat.succ_inj.mp h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    rw [Finset.mem_coe, Finset.mem_Ico] at hq
    exact ⟨q - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  have hsub : Finset.Ico 1 (N + 1) ⊆ Finset.Ico 1 (a J) :=
    Finset.Ico_subset_Ico_right hN_le
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 J) : Set ℕ)
      (fun j ↦ Finset.Ico (a j) (a (j + 1))) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Ico] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := ha_mono.monotoneOn (mem_Ici.mpr (by omega : 1 ≤ j₁ + 1))
        (mem_Ici.mpr hj₂.1) hlt
      omega
    · have hmono := ha_mono.monotoneOn (mem_Ici.mpr (by omega : 1 ≤ j₂ + 1))
        (mem_Ici.mpr hj₁.1) hgt
      omega
  have hpart : ∑ q ∈ Finset.Ico 1 (a J), f q =
      ∑ j ∈ Finset.Ico 1 J, ∑ q ∈ Finset.Ico (a j) (a (j + 1)), f q := by
    rw [ico_partition_eq_biUnion ha1 ha_mono hJ, Finset.sum_biUnion hdisj]
  have hsplit : Finset.Ico 1 J = Finset.Ico 1 j₀ ∪ Finset.Ico j₀ J := by
    ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj_split : Disjoint (Finset.Ico 1 j₀) (Finset.Ico j₀ J) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  have hblock : ∀ j ≥ j₀, ∑ q ∈ Finset.Ico (a j) (a (j + 1)), f q ≤ (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := hj₀.trans hj
    have haj_le : a j ≤ a (j + 1) :=
      (ha_mono (mem_Ici.mpr hj1) (mem_Ici.mpr (by omega)) (by omega)).le
    have hconst : ∀ q ∈ Finset.Ico (a j) (a (j + 1)), f q = b j / (a j : ℝ) ^ s := fun q hq ↦ by
      rw [Finset.mem_Ico] at hq
      dsimp only [f]
      rw [genCounterQuot_eq_of_mem ha1 ha_mono b s hj1 hq.1 hq.2, inv_div]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub haj_le]
    have hja : 1 ≤ a j := (hj1.trans (le_of_strictMonoOn_Ici_one ha1 ha_mono j hj1))
    have hajs_pos : 0 < (a j : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s
    have hdiff : (a (j + 1) : ℝ) - (a j : ℝ) ≤ (a j : ℝ) ^ s / ((2 : ℝ) ^ j * b j) := by
      linarith [hiii j hj]
    calc ((a (j + 1) : ℝ) - (a j : ℝ)) * (b j / (a j : ℝ) ^ s)
        ≤ ((a j : ℝ) ^ s / ((2 : ℝ) ^ j * b j)) * (b j / (a j : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_right hdiff (div_nonneg (hb_pos j hj1).le hajs_pos.le)
      _ = (1 / 2 : ℝ) ^ j := by
          rw [one_div, inv_pow]; field_simp [hajs_pos.ne', (hb_pos j hj1).ne']
  have htail : ∑ j ∈ Finset.Ico j₀ J, ∑ q ∈ Finset.Ico (a j) (a (j + 1)), f q ≤ 2 := by
    calc ∑ j ∈ Finset.Ico j₀ J, ∑ q ∈ Finset.Ico (a j) (a (j + 1)), f q
        ≤ ∑ j ∈ Finset.Ico j₀ J, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j hj ↦
          hblock j (Finset.mem_Ico.mp hj).1
      _ ≤ ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun _ _ _ ↦ by positivity)
      _ ≤ 2 := by
          have hgeom : ∀ k : ℕ,
              ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ k := by
            intro k
            induction k with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
          rw [hgeom J]
          linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ J by positivity]
  calc ∑ p ∈ Finset.range N, f (p + 1)
      = ∑ q ∈ Finset.Ico 1 (N + 1), f q := hrange
    _ ≤ ∑ q ∈ Finset.Ico 1 (a J), f q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ hf_nn _)
    _ = C₀ + ∑ j ∈ Finset.Ico j₀ J, ∑ q ∈ Finset.Ico (a j) (a (j + 1)), f q := by
        rw [hpart, hsplit, Finset.sum_union hdisj_split]
    _ ≤ C₀ + 2 := add_le_add le_rfl htail

/-- Under `CounterQuotParams a b s`, `genCounterSeq a b s` does not satisfy moderate growth. -/
theorem not_hasModGrowth1D_genCounterSeq {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) : ¬ HasModGrowth1D (genCounterSeq a b s) := by
  intro hmg
  rcases counterQuotParams_iff.mp hp with ⟨ha1, _, hb_pos, ha_mono, _, _, _, _, _, hiv, hv⟩
  obtain ⟨C, hC, hdouble⟩ :=
    hasModGrowth1D_implies_stepQuot_double_le (isLCSeq_genCounterSeq hp) hmg
  obtain ⟨J₀, hJ₀⟩ := tendsto_atTop_atTop.mp hiv 2
  let J₁ : ℕ := max J₀ 1
  let B : ℝ := C + ∑ k ∈ Finset.Ico 1 J₁,
    ((a (k + 1) : ℝ) ^ s / b (k + 1)) / ((a k : ℝ) ^ s / b k)
  obtain ⟨j, hj1, hBj⟩ := hv B
  have hj_ge : J₁ ≤ j := by
    by_contra hlt
    push Not at hlt
    have hmem : j ∈ Finset.Ico 1 J₁ := Finset.mem_Ico.mpr ⟨hj1, hlt⟩
    have hnn : ∀ k ∈ Finset.Ico 1 J₁,
        0 ≤ ((a (k + 1) : ℝ) ^ s / b (k + 1)) / ((a k : ℝ) ^ s / b k) := fun k hk ↦ by
      have hk1 := (Finset.mem_Ico.mp hk).1
      have hka := le_of_strictMonoOn_Ici_one ha1 ha_mono k hk1
      have hk1a := le_of_strictMonoOn_Ici_one ha1 ha_mono (k + 1) (by omega)
      exact div_nonneg
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s) (hb_pos (k + 1) (by omega)).le)
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s) (hb_pos k hk1).le)
    have hle_sum : ((a (j + 1) : ℝ) ^ s / b (j + 1)) / ((a j : ℝ) ^ s / b j) ≤ B :=
      (Finset.single_le_sum hnn hmem).trans (le_add_of_nonneg_left (by linarith))
    linarith
  have hjJ₀ : J₀ ≤ j + 1 := (le_max_left J₀ 1).trans (by omega)
  have h2a : 2 * a (j + 1) ≤ a (j + 2) := by
    have hr := hJ₀ (j + 1) hjJ₀
    have ha_pos : (0 : ℝ) < a (j + 1) :=
      Nat.cast_pos.mpr ((by omega : 1 ≤ j + 1).trans (le_of_strictMonoOn_Ici_one ha1 ha_mono _
        (by omega)))
    have hr' := (le_div_iff₀ ha_pos).mp hr
    exact_mod_cast (by linarith : (2 : ℝ) * (a (j + 1) : ℝ) ≤ (a (j + 2) : ℝ))
  have haj_lt : a j < a (j + 1) := ha_mono (mem_Ici.mpr hj1) (mem_Ici.mpr (by omega)) (by omega)
  have ha1_lt : 1 < a (j + 1) := by
    have h1j : 1 ≤ a j := hj1.trans (le_of_strictMonoOn_Ici_one ha1 ha_mono j hj1)
    omega
  let p : ℕ := a (j + 1) - 1
  have hp_ge1 : 1 ≤ p := by omega
  have hp_mem : a j ≤ p ∧ p < a (j + 1) := ⟨by omega, by omega⟩
  have h2p_mem : a (j + 1) ≤ 2 * p ∧ 2 * p < a (j + 2) := ⟨by omega, by omega⟩
  have hμp : stepQuot (genCounterSeq a b s) p = (a j : ℝ) ^ s / b j := by
    rw [stepQuot_genCounterSeq_eq hp hp_ge1,
      genCounterQuot_eq_of_mem ha1 ha_mono b s hj1 hp_mem.1 hp_mem.2]
  have hμ2p : stepQuot (genCounterSeq a b s) (2 * p) = (a (j + 1) : ℝ) ^ s / b (j + 1) := by
    rw [stepQuot_genCounterSeq_eq hp (by omega),
      genCounterQuot_eq_of_mem ha1 ha_mono b s (by omega) h2p_mem.1 h2p_mem.2]
  have hq_pos : 0 < (a j : ℝ) ^ s / b j := by
    have h1j : 1 ≤ a j := hj1.trans (le_of_strictMonoOn_Ici_one ha1 ha_mono j hj1)
    exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s) (hb_pos j hj1)
  have hdiv : ((a (j + 1) : ℝ) ^ s / b (j + 1)) / ((a j : ℝ) ^ s / b j) ≤ C := by
    rw [div_le_iff₀ hq_pos, ← hμp, ← hμ2p]
    exact hdouble p hp_ge1
  have hCB : C ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ by
    have hk1 := (Finset.mem_Ico.mp hk).1
    exact div_nonneg
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s) (hb_pos (k + 1) (by omega)).le)
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) s) (hb_pos k hk1).le))
  linarith

/-- Under `CounterQuotParams a b s` with `s > 0`, `genCounterSeq a b s ◁ gevreySeq s`. -/
theorem seqLittleO1D_genCounterSeq_gevreySeq {a : ℕ → ℕ} {b : ℕ → ℝ} {s : ℝ}
    (hp : CounterQuotParams a b s) (hs : 0 < s) :
    SeqLittleO1D (genCounterSeq a b s) (gevreySeq s) := by
  rcases counterQuotParams_iff.mp hp with ⟨ha1, _, hb_pos, ha_mono, _, hb_top, _⟩
  rw [seqLittleO1D_iff_tendsto (genCounterSeq_pos_of_params hp)
    (isPosSeq1D_iff.mpr (gevreySeq_pos s))]
  have hquot : Tendsto (fun p : ℕ ↦ genCounterQuot a b s p / (p : ℝ) ^ s) atTop (𝓝 0) := by
    have hbinv : Tendsto (fun p : ℕ ↦ (b (counterBlockIdx a p))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hb_top.comp (counterBlockIdx_tendsto ha1 ha_mono))
    refine squeeze_zero' ?_ ?_ hbinv
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp1
      exact div_nonneg (genCounterQuot_pos_of_params hp p).le
        (Real.rpow_nonneg (Nat.cast_nonneg p) s)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp1
      obtain ⟨hj1, hjlo, _⟩ := counterBlockIdx_spec ha1 ha_mono hp1
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp1) s
      have ha_le : (a (counterBlockIdx a p) : ℝ) ^ s ≤ (p : ℝ) ^ s :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hjlo) hs.le
      rw [genCounterQuot_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), div_div,
        div_le_iff₀ (mul_pos (hb_pos _ hj1) hp_pos), inv_mul_eq_div,
        mul_div_cancel_left₀ _ (hb_pos _ hj1).ne']
      exact ha_le
  obtain ⟨A, hA, hG⟩ := stepQuot_gevreySeq_le_pow_root hs
  refine squeeze_zero' ?_ ?_ (by simpa using hquot.const_mul A)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with p _
    exact Real.rpow_nonneg (div_nonneg
      ((isPosSeq1D_iff.mp (genCounterSeq_pos_of_params hp) p).le) (gevreySeq_pos s p).le) _
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp1
    have hGp : 0 < (gevreySeq s p) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (gevreySeq_pos s p) _
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp1) s
    have hnum : (genCounterSeq a b s p) ^ ((p : ℝ)⁻¹) ≤ genCounterQuot a b s p := by
      rw [← stepQuot_genCounterSeq_eq hp hp1]
      exact rpow_le_stepQuot_of_isLCSeq (isLCSeq_genCounterSeq hp) p hp1
    have hden : (p : ℝ) ^ s / A ≤ (gevreySeq s p) ^ ((p : ℝ)⁻¹) :=
      (div_le_iff₀ (by linarith)).mpr ((hG p hp1).trans_eq (mul_comm _ _))
    rw [Real.div_rpow (isPosSeq1D_iff.mp (genCounterSeq_pos_of_params hp) p).le
      (gevreySeq_pos s p).le]
    calc (genCounterSeq a b s p) ^ ((p : ℝ)⁻¹) / (gevreySeq s p) ^ ((p : ℝ)⁻¹)
        ≤ genCounterQuot a b s p / ((p : ℝ) ^ s / A) :=
          div_le_div₀ (genCounterQuot_pos_of_params hp p).le hnum
            (div_pos hp_pos (by linarith)) hden
      _ = A * (genCounterQuot a b s p / (p : ℝ) ^ s) := by field_simp [hp_pos.ne']

/-! ### Concrete Construction `a_j = j!`, `b_j = j` for `s > 1` -/

/-- Concrete quotient sequence `\eqref{exampledef}` with `a_j = j!` and `b_j = j`. -/
noncomputable def counterQuot (s : ℝ) (p : ℕ) : ℝ :=
  genCounterQuot Nat.factorial (fun j ↦ (j : ℝ)) s p

theorem counterQuot_def (s : ℝ) (p : ℕ) :
    counterQuot s p = genCounterQuot Nat.factorial (fun j ↦ (j : ℝ)) s p := by
  rfl

@[simp, grind =]
theorem counterQuot_zero (s : ℝ) : counterQuot s 0 = 1 := by
  rw [counterQuot_def, genCounterQuot_zero]

/-- Concrete weight sequence `counterSeq s p := ∏ i ∈ Finset.Icc 1 p, counterQuot s i`. -/
noncomputable def counterSeq (s : ℝ) (p : ℕ) : ℝ :=
  genCounterSeq Nat.factorial (fun j ↦ (j : ℝ)) s p

theorem counterSeq_def (s : ℝ) (p : ℕ) :
    counterSeq s p = ∏ i ∈ Finset.Icc 1 p, counterQuot s i := by
  rfl

@[simp, grind =]
theorem counterSeq_zero (s : ℝ) : counterSeq s 0 = 1 := by
  simp [counterSeq_def]

theorem counterSeq_eq_genCounterSeq (s : ℝ) :
    counterSeq s = genCounterSeq Nat.factorial (fun j ↦ (j : ℝ)) s := by
  rfl

/-- Associated weight function `counterWeight s := assocFun1D (counterSeq s)`. -/
noncomputable def counterWeight (s : ℝ) : ℝ → ℝ := assocFun1D (counterSeq s)

theorem counterWeight_def (s : ℝ) : counterWeight s = assocFun1D (counterSeq s) := by rfl

@[simp, grind =]
theorem counterWeight_apply (s t : ℝ) : counterWeight s t = assocFun1D (counterSeq s) t := by rfl

/-- Associated BMT weight matrix `counterMatrix s := bmtMatrixWeight (counterWeight s)`. -/
noncomputable def counterMatrix (s : ℝ) : ℝ → ℕ → ℝ := bmtMatrixWeight (counterWeight s)

theorem counterMatrix_def (s : ℝ) : counterMatrix s = bmtMatrixWeight (counterWeight s) := by rfl

theorem counterMatrix_apply (s ℓ : ℝ) (p : ℕ) :
    counterMatrix s ℓ p = bmtMatrixWeight (counterWeight s) ℓ p := by
  rfl

private lemma strictMonoOn_factorial_Ici : StrictMonoOn Nat.factorial (Ici 1) := by
  intro a ha b hb hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero =>
    rw [add_zero, Nat.factorial_succ]
    have ha1 : 1 ≤ a := mem_Ici.mp ha
    have hfac := a.factorial_pos
    nlinarith
  | succ k ih =>
    have ha1 : 1 ≤ a := mem_Ici.mp ha
    have hlt1 := ih (mem_Ici.mpr (by omega)) (by omega)
    have hlt2 : (a + k + 1).factorial < (a + k + 1 + 1).factorial := by
      rw [Nat.factorial_succ (a + k + 1)]
      have hfac := (a + k + 1).factorial_pos
      nlinarith
    exact hlt1.trans (by simpa [add_assoc] using hlt2)

/-- Block evaluation of `counterQuot s p` for `1 ≤ j` and `j! ≤ p < (j + 1)!`. -/
theorem counterQuot_eq_of_mem (s : ℝ) {j p : ℕ} (hj : 1 ≤ j) (hlo : j.factorial ≤ p)
    (hhi : p < (j + 1).factorial) :
    counterQuot s p = (j.factorial : ℝ) ^ s / (j : ℝ) :=
  genCounterQuot_eq_of_mem rfl strictMonoOn_factorial_Ici (fun k ↦ (k : ℝ)) s hj hlo hhi

@[simp, grind =]
theorem counterQuot_one (s : ℝ) : counterQuot s 1 = 1 := by
  rw [counterQuot_eq_of_mem s le_rfl (by decide) (by decide)]
  simp

@[simp, grind =]
theorem counterSeq_one (s : ℝ) : counterSeq s 1 = 1 := by
  simp [counterSeq_def]

private lemma nat_sq_le_two_pow : ∀ j ≥ (4 : ℕ), j ^ 2 ≤ 2 ^ j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : 4 ≤ 4 + k := by omega
    have h1 := ih hk
    rw [sq] at h1
    rw [← add_assoc, pow_succ' 2, sq,
      show (4 + k + 1) * (4 + k + 1) = (4 + k) * (4 + k) + 2 * (4 + k) + 1 by ring]
    nlinarith

private lemma pow_le_factorial_add {N : ℕ} : ∀ k : ℕ, N ^ k ≤ (N + k).factorial := by
  intro k
  induction k with
  | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos N)
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- Verification of all conditions `(i)`–`(v)` for `a_j = j!`, `b_j = j`, and any `s > 1`. -/
theorem counterQuotParams_factorial {s : ℝ} (hs : 1 < s) :
    CounterQuotParams Nat.factorial (fun j ↦ (j : ℝ)) s := by
  refine counterQuotParams_iff.mpr ⟨rfl, by simp, fun j hj ↦ Nat.cast_pos.mpr (by omega),
    strictMonoOn_factorial_Ici, fun _ _ _ _ h ↦ Nat.cast_lt.mpr h,
    tendsto_natCast_atTop_atTop, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => simp
    | succ k ih =>
      have ha1 : 1 ≤ a := mem_Ici.mp ha
      have hprev := ih (mem_Ici.mpr (by omega)) (by omega)
      refine hprev.trans ?_
      have hj : 1 ≤ a + k := by omega
      have hfac_pos : (0 : ℝ) < (a + k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hj_pos : (0 : ℝ) < a + k := by positivity
      have hj1_pos : (0 : ℝ) < (a + k : ℕ) + 1 := by positivity
      have hpow1 : ((a + k : ℝ) + 1) / (a + k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hj_pos]
        exact_mod_cast (by omega : a + k + 1 ≤ 2 * (a + k))
      have hpow2 : (2 : ℝ) ≤ ((a + k : ℝ) + 1) ^ s := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ ((a + k : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow zero_le_two
              (by exact_mod_cast (by omega : 2 ≤ a + k + 1)) zero_le_one
          _ ≤ ((a + k : ℝ) + 1) ^ s := Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ a + k + 1)) hs.le
      have hstep : ((((a + k : ℕ).factorial : ℝ) ^ s) / (a + k : ℝ)) ≤
          (((a + k + 1 : ℕ).factorial : ℝ) ^ s) / ((a + k + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) hfac_pos.le,
          div_le_div_iff₀ hj_pos (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right (hpow1.trans hpow2)
          (Real.rpow_pos_of_pos hfac_pos s).le
        rw [div_mul_eq_mul_div, div_le_iff₀ hj_pos] at hmul
        simpa [Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm, mul_left_comm] using hmul
      simpa [← add_assoc] using hstep
  · have hcomp : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (s - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hcomp
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hj_le : (j : ℝ) ≤ (j.factorial : ℝ) := by
      have hnat : ∀ k ≥ 1, k ≤ k.factorial := fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction m with
        | zero => simp
        | succ m ih =>
          rw [← add_assoc, Nat.factorial_succ]
          exact (by omega : 1 + m + 1 ≤ (1 + m + 1) * 1).trans
            (Nat.mul_le_mul_left _ (Nat.factorial_pos _))
      exact_mod_cast hnat j hj
    calc (j : ℝ) ^ (s - 1) = (j : ℝ) ^ s / (j : ℝ) := by
          rw [Real.rpow_sub hj_pos, Real.rpow_one]
      _ ≤ (j.factorial : ℝ) ^ s / (j : ℝ) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hj_pos.le hj_le (by linarith)) hj_pos.le
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((tendsto_rpow_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 8)
    let N₁ : ℕ := max N 4
    have hN₁ : 8 ≤ (N₁ : ℝ) ^ (s - 1) :=
      (hN N₁ (le_max_left _ _)).trans' le_rfl
    refine ⟨max (3 * N₁) 4, by omega, fun j hj ↦ ?_⟩
    have hjN₁ : N₁ ≤ j := by omega
    have hfac_pow : (N₁ : ℝ) ^ (j - N₁) ≤ (j.factorial : ℝ) := by
      have hnat : N₁ ^ (j - N₁) ≤ j.factorial := by
        simpa [Nat.add_sub_cancel' hjN₁] using pow_le_factorial_add (N := N₁) (j - N₁)
      exact_mod_cast hnat
    have hfac_rpow : (8 : ℝ) ^ (j - N₁) ≤ (j.factorial : ℝ) ^ (s - 1) := by
      have hr := Real.rpow_le_rpow (by positivity) hfac_pow (sub_pos.mpr hs).le
      rw [← Real.rpow_natCast (N₁ : ℝ), ← Real.rpow_mul (Nat.cast_nonneg N₁),
        mul_comm ((j - N₁ : ℕ) : ℝ) (s - 1), Real.rpow_mul (Nat.cast_nonneg N₁),
        Real.rpow_natCast] at hr
      exact (pow_le_pow_left₀ (by positivity) hN₁ _).trans hr
    have hsq : j ^ 2 ≤ 2 ^ j := nat_sq_le_two_pow j (by omega)
    have h8N : 8 ^ N₁ ≤ 2 ^ j := by
      have hpow : 3 * N₁ ≤ j := by omega
      calc 8 ^ N₁ = (2 ^ 3) ^ N₁ := by norm_num
        _ = 2 ^ (3 * N₁) := (pow_mul 2 3 N₁).symm
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hpow
    have hnat_bound : 8 ^ N₁ * (2 ^ j * j ^ 2) ≤ 8 ^ j := by
      calc 8 ^ N₁ * (2 ^ j * j ^ 2)
          ≤ 2 ^ j * (2 ^ j * 2 ^ j) := Nat.mul_le_mul h8N (Nat.mul_le_mul_left _ hsq)
        _ = 8 ^ j := by rw [← mul_pow, ← mul_pow, show 2 * (2 * 2) = 8 by norm_num]
    have hreal_bound : (2 : ℝ) ^ j * (j : ℝ) ^ 2 ≤ (8 : ℝ) ^ (j - N₁) := by
      have hr :
          (8 : ℝ) ^ N₁ * ((2 : ℝ) ^ j * (j : ℝ) ^ 2) ≤ (8 : ℝ) ^ N₁ * (8 : ℝ) ^ (j - N₁) := by
        rw [← pow_add, show N₁ + (j - N₁) = j by omega]
        exact_mod_cast hnat_bound
      exact le_of_mul_le_mul_left hr (by positivity)
    have hstep_pow : (2 : ℝ) ^ j * (j : ℝ) ^ 2 ≤ (j.factorial : ℝ) ^ (s - 1) :=
      hreal_bound.trans hfac_rpow
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hfac_pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
    have hmul_fac : (j : ℝ) * (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ s / ((2 : ℝ) ^ j * j) := by
      rw [le_div_iff₀ (by positivity)]
      calc (j : ℝ) * (j.factorial : ℝ) * ((2 : ℝ) ^ j * (j : ℝ))
          = ((2 : ℝ) ^ j * (j : ℝ) ^ 2) * (j.factorial : ℝ) := by ring
        _ ≤ (j.factorial : ℝ) ^ (s - 1) * (j.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hstep_pow hfac_pos.le
        _ = (j.factorial : ℝ) ^ s := by
            rw [Real.rpow_sub hfac_pos, Real.rpow_one, div_mul_cancel₀ _ hfac_pos.ne']
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith
  · have hsucc : (fun j : ℕ ↦ ((j + 1).factorial : ℝ) / (j.factorial : ℝ)) =
        fun j : ℕ ↦ (j : ℝ) + 1 := by
      ext j
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr j.factorial_ne_zero)]
    rw [hsucc]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · intro B
    let j : ℕ := max 1 (Nat.ceil (max B 0) + 1)
    have hj1 : 1 ≤ j := le_max_left _ _
    have hBj : B < (j : ℝ) := by
      have hceil : max B 0 ≤ Nat.ceil (max B 0) := Nat.le_ceil _
      have hj_ge : Nat.ceil (max B 0) + 1 ≤ j := le_max_right _ _
      have : (Nat.ceil (max B 0) : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj_ge
      linarith [le_max_left B 0]
    refine ⟨j, hj1, hBj.trans_le ?_⟩
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hfac_pos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr j.factorial_pos
    have hpow_ge : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (s - 1) :=
      Real.one_le_rpow (by linarith) (sub_pos.mpr hs).le
    have hratio : (((j + 1).factorial : ℝ) ^ s / ((j + 1 : ℕ) : ℝ)) /
        ((j.factorial : ℝ) ^ s / (j : ℝ)) = (j : ℝ) * ((j : ℝ) + 1) ^ (s - 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.mul_rpow (by positivity) hfac_pos.le,
        Real.rpow_sub (by positivity : (0 : ℝ) < (j : ℝ) + 1), Real.rpow_one]
      have hfs : (j.factorial : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hfac_pos s).ne'
      field_simp [hfs, hj_pos.ne', (by positivity : (j : ℝ) + 1 ≠ 0)]
    rw [hratio]
    exact le_mul_of_one_le_right hj_pos.le hpow_ge

/-- Strict positivity of `counterSeq s p` for `s > 1`. -/
theorem counterSeq_pos {s : ℝ} (hs : 1 < s) : IsPosSeq1D (counterSeq s) :=
  genCounterSeq_pos_of_params (counterQuotParams_factorial hs)

/-- Step quotient recovery `stepQuot (counterSeq s) p = counterQuot s p` for `p ≥ 1`, `s > 1`. -/
theorem stepQuot_counterSeq_eq {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : 1 ≤ p) :
    stepQuot (counterSeq s) p = counterQuot s p :=
  stepQuot_genCounterSeq_eq (counterQuotParams_factorial hs) hp

/-! ### Equivalence of Gevrey Little-O Conditions -/

private lemma seqLittleO1D_congr_right {a b u : ℕ → ℝ} (hab : SeqEquiv1D a b) :
    SeqLittleO1D u a ↔ SeqLittleO1D u b := by
  have h1 : ∀ {x y : ℕ → ℝ}, SeqLeGrowth1D x y → SeqLittleO1D u x → SeqLittleO1D u y := by
    intro x y hxy hux
    rw [seqLittleO1D_iff] at hux ⊢
    intro h hh
    rcases seqLeGrowth1D_iff.mp hxy with ⟨D, hD, hbd⟩
    have hD_pos : 0 < D := by linarith
    rcases hux (h / D) (div_pos hh hD_pos) with ⟨C, hC, huc⟩
    refine ⟨C * D, by nlinarith, fun p ↦ ?_⟩
    calc u p ≤ C * (h / D) ^ p * x p := huc p
      _ ≤ C * (h / D) ^ p * (D ^ (p + 1) * y p) :=
          mul_le_mul_of_nonneg_left (hbd p) (by positivity)
      _ = C * D * h ^ p * y p := by
          rw [div_pow, pow_succ']; field_simp [hD_pos.ne']
  exact ⟨h1 (seqEquiv1D_iff.mp hab).1, h1 (seqEquiv1D_iff.mp hab).2⟩

private lemma weightFunLittleO_congr_left {σ₁ σ₂ τ : ℝ → ℝ} (h : WeightFunEquiv σ₁ σ₂)
    (hσ₁ : ∀ᶠ t in atTop, 0 < σ₁ t) (hσ₂ : ∀ᶠ t in atTop, 0 < σ₂ t)
    (hτ : ∀ᶠ t in atTop, 0 ≤ τ t) :
    WeightFunLittleO σ₁ τ ↔ WeightFunLittleO σ₂ τ := by
  have hstep : ∀ {a b : ℝ → ℝ}, WeightFunLe b a → (∀ᶠ t in atTop, 0 < a t) →
      (∀ᶠ t in atTop, 0 < b t) → WeightFunLittleO a τ → WeightFunLittleO b τ := by
    intro a b hle ha hb hao
    rcases weightFunLe_iff.mp hle with ⟨C, hC, hev⟩
    rw [weightFunLittleO_iff] at hao ⊢
    refine squeeze_zero' ?_ ?_ (by simpa using hao.const_mul C)
    · filter_upwards [hb, hτ] with t hbt hτt
      exact div_nonneg hτt hbt.le
    · filter_upwards [ha, hb, hτ, hev] with t hat hbt hτt hba
      rw [mul_div_assoc', div_le_div_iff₀ hbt hat]
      exact (mul_le_mul_of_nonneg_left hba hτt).trans_eq (by ring)
  exact ⟨hstep (weightFunEquiv_iff.mp h).2 hσ₁ hσ₂,
    hstep (weightFunEquiv_iff.mp h).1 hσ₂ hσ₁⟩

private lemma weightFunLittleO_congr_right {σ τ₁ τ₂ : ℝ → ℝ} (h : WeightFunEquiv τ₁ τ₂)
    (hσ : ∀ᶠ t in atTop, 0 < σ t) (hτ₁ : ∀ᶠ t in atTop, 0 ≤ τ₁ t)
    (hτ₂ : ∀ᶠ t in atTop, 0 ≤ τ₂ t) :
    WeightFunLittleO σ τ₁ ↔ WeightFunLittleO σ τ₂ := by
  have hstep : ∀ {a b : ℝ → ℝ}, WeightFunLe a b → (∀ᶠ t in atTop, 0 ≤ b t) →
      WeightFunLittleO σ a → WeightFunLittleO σ b := by
    intro a b hle hb hσa
    rcases weightFunLe_iff.mp hle with ⟨C, hC, hev⟩
    rw [weightFunLittleO_iff] at hσa ⊢
    refine squeeze_zero' ?_ ?_ (by simpa using hσa.const_mul C)
    · filter_upwards [hσ, hb] with t hσt hbt
      exact div_nonneg hbt hσt.le
    · filter_upwards [hσ, hev] with t hσt hab
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hab hσt.le
  exact ⟨hstep (weightFunEquiv_iff.mp h).1 hτ₂, hstep (weightFunEquiv_iff.mp h).2 hτ₁⟩

/-- General equivalence `σ ◁ τ ↔ M_σ ◁ M_τ` for BMT weights `σ, τ ∈ 𝒲₀` when `τ` satisfies
`(ω₁)` and `(ω₆)`. -/
theorem weightFunLittleO_bmtMatrixWeight_iff {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ)
    (hτ : IsBMTWeight τ) (hτ1 : HasOmega1 τ) (hτ6 : HasOmega6 τ) :
    WeightFunLittleO σ τ ↔ MatrixLittleO1D (bmtMatrixWeight σ) (bmtMatrixWeight τ) := by
  have hWτ_const : IsConstantMatrix1D (bmtMatrixWeight τ) :=
    (hasOmega6_bmtMatrixWeight_iff_isConstantMatrix1D hτ).mp hτ6
  have hτ_top : Tendsto τ atTop atTop := hτ.hasOmega0.tendsto_atTop
  have hσ_top : Tendsto σ atTop atTop := hσ.hasOmega0.tendsto_atTop
  have hwτ1 := isWeightSeq1D_bmtMatrixWeight hτ zero_lt_one
  have hweqτ1 := weightFunEquiv_bmtMatrixWeight_assocFun1D hτ zero_lt_one
  have hτ1_om1 : HasOmega1 (assocFun1D (bmtMatrixWeight τ 1)) :=
    hweqτ1.hasOmega1 (fun _ _ ↦ assocFun1D_nonneg _ _) (assocFun1D_monoOn_Ici hwτ1) hτ_top hτ1
  have hτ1_om6 : HasOmega6 (assocFun1D (bmtMatrixWeight τ 1)) :=
    hweqτ1.hasOmega6 (fun _ ht ↦ hτ.hasOmega0.nonneg ht) (fun _ _ ↦ assocFun1D_nonneg _ _)
      (assocFun1D_monoOn_Ici hwτ1) hτ6
  have hrow : ∀ ι > (0 : ℝ),
      SeqLittleO1D (bmtMatrixWeight σ ι) (bmtMatrixWeight τ 1) ↔ WeightFunLittleO σ τ := by
    intro ι hι
    have hlcσ := isLCSeq_iff.mp (isLCSeq_bmtMatrixWeight hσ hι)
    have hwσ := isWeightSeq1D_bmtMatrixWeight hσ hι
    have hweqσ := weightFunEquiv_bmtMatrixWeight_assocFun1D hσ hι
    have h1 : SeqLittleO1D (bmtMatrixWeight σ ι) (bmtMatrixWeight τ 1) ↔
        WeightFunLittleOComp (assocFun1D (bmtMatrixWeight σ ι))
          (assocFun1D (bmtMatrixWeight τ 1)) :=
      seqLittleO1D_iff_assocFun1D_comp hlcσ.1 hwσ hwτ1
    have h2 : WeightFunLittleOComp (assocFun1D (bmtMatrixWeight σ ι))
          (assocFun1D (bmtMatrixWeight τ 1)) ↔
        WeightFunLittleO (assocFun1D (bmtMatrixWeight σ ι))
          (assocFun1D (bmtMatrixWeight τ 1)) :=
      ⟨fun hcomp ↦ weightFunLittleO_of_weightFunLittleOComp (fun _ _ ↦ assocFun1D_nonneg _ _)
          (assocFun1D_tendsto_atTop hwσ) (fun _ _ ↦ assocFun1D_nonneg _ _) hτ1_om6 hcomp,
        fun hlo ↦ weightFunLittleOComp_of_weightFunLittleO (fun _ _ ↦ assocFun1D_nonneg _ _)
          (assocFun1D_tendsto_atTop hwσ) (assocFun1D_monoOn_Ici hwτ1) hτ1_om1 hlo⟩
    have h3 : WeightFunLittleO (assocFun1D (bmtMatrixWeight σ ι))
          (assocFun1D (bmtMatrixWeight τ 1)) ↔
        WeightFunLittleO σ τ := by
      rw [weightFunLittleO_congr_left hweqσ.symm
          ((assocFun1D_tendsto_atTop hwσ).eventually_gt_atTop 0)
          (hσ_top.eventually_gt_atTop 0)
          (eventually_atTop.mpr ⟨0, fun _ _ ↦ assocFun1D_nonneg _ _⟩),
        weightFunLittleO_congr_right hweqτ1.symm
          (hσ_top.eventually_gt_atTop 0)
          (eventually_atTop.mpr ⟨0, fun _ _ ↦ assocFun1D_nonneg _ _⟩)
          (eventually_atTop.mpr ⟨0, fun _ ht ↦ hτ.hasOmega0.nonneg ht⟩)]
    exact h1.trans (h2.trans h3)
  rw [matrixLittleO1D_iff]
  constructor
  · intro hlo ι hι ι₁ hι₁
    exact (seqLittleO1D_congr_right
      ((isConstantMatrix1D_iff.mp hWτ_const).2 1 zero_lt_one ι₁ hι₁)).mp
      ((hrow ι hι).mpr hlo)
  · intro hmat
    exact (hrow 1 zero_lt_one).mp (hmat 1 zero_lt_one 1 zero_lt_one)

private lemma gevreyWeightFun_eventually_pos {s : ℝ} :
    ∀ᶠ t in atTop, 0 < gevreyWeightFun s t :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by
    rw [gevreyWeightFun_of_pos ht]; exact Real.rpow_pos_of_pos ht _

private lemma gevreyWeightFun_eventually_nonneg {s : ℝ} :
    ∀ᶠ t in atTop, 0 ≤ gevreyWeightFun s t :=
  gevreyWeightFun_eventually_pos.mono fun _ ht ↦ ht.le

private lemma hasOmega1_assocFun1D_gevreySeq {s : ℝ} (hs : 0 < s) :
    HasOmega1 (assocFun1D (gevreySeq s)) :=
  ((weightFunEquiv_normGevreyBMT_gevrey hs).trans
    (weightFunEquiv_assocFun1D_gevreySeq hs).symm).hasOmega1
      (fun _ _ ↦ assocFun1D_nonneg _ _)
      (assocFun1D_monoOn_Ici (isLCSeq_iff.mp (isLCSeq_gevreySeq hs)).2.2)
      (isBMTWeight_normGevreyBMT hs).hasOmega0.tendsto_atTop (hasOmega1_normGevreyBMT hs)

private lemma hasOmega6_assocFun1D_gevreySeq {s : ℝ} (hs : 0 < s) :
    HasOmega6 (assocFun1D (gevreySeq s)) :=
  (hasOmega6_assocFun1D_iff_hasModGrowth1D (isLCSeq_gevreySeq hs)).mpr
    (hasModGrowth1D_gevreySeq hs)

/-- For `m ∈ ℒ𝒞` and `s > 0`, `m ◁ G^s ↔ t^{1/s} = o(ω_m(t))`. -/
theorem seqLittleO1D_gevrey_iff_weightFunLittleO {m : ℕ → ℝ} (hlc : IsLCSeq m) {s : ℝ}
    (hs : 0 < s) :
    SeqLittleO1D m (gevreySeq s) ↔ WeightFunLittleO (assocFun1D m) (gevreyWeightFun s) := by
  have hm_c := isLCSeq_iff.mp hlc
  have hm_w := hm_c.2.2
  have hgs_w : IsWeightSeq1D (gevreySeq s) := (isLCSeq_iff.mp (isLCSeq_gevreySeq hs)).2.2
  have h1 : SeqLittleO1D m (gevreySeq s) ↔
      WeightFunLittleOComp (assocFun1D m) (assocFun1D (gevreySeq s)) :=
    seqLittleO1D_iff_assocFun1D_comp hm_c.1 hm_w hgs_w
  have h2 : WeightFunLittleOComp (assocFun1D m) (assocFun1D (gevreySeq s)) ↔
      WeightFunLittleO (assocFun1D m) (assocFun1D (gevreySeq s)) :=
    ⟨fun hcomp ↦ weightFunLittleO_of_weightFunLittleOComp (fun _ _ ↦ assocFun1D_nonneg _ _)
        (assocFun1D_tendsto_atTop hm_w) (fun _ _ ↦ assocFun1D_nonneg _ _)
        (hasOmega6_assocFun1D_gevreySeq hs) hcomp,
      fun hlo ↦ weightFunLittleOComp_of_weightFunLittleO (fun _ _ ↦ assocFun1D_nonneg _ _)
        (assocFun1D_tendsto_atTop hm_w) (assocFun1D_monoOn_Ici hgs_w)
        (hasOmega1_assocFun1D_gevreySeq hs) hlo⟩
  have h3 : WeightFunLittleO (assocFun1D m) (assocFun1D (gevreySeq s)) ↔
      WeightFunLittleO (assocFun1D m) (gevreyWeightFun s) :=
    weightFunLittleO_congr_right (weightFunEquiv_assocFun1D_gevreySeq hs)
      ((assocFun1D_tendsto_atTop hm_w).eventually_gt_atTop 0)
      (eventually_atTop.mpr ⟨0, fun _ _ ↦ assocFun1D_nonneg _ _⟩)
      gevreyWeightFun_eventually_nonneg
  exact h1.trans (h2.trans h3)

/-- Equivalence between `t^{1/s} = o(ω_m(t))` and `M_{ω_m} ◁ M_{ω_{G^s}}` for `m ∈ ℒ𝒞`,
`s > 0`. -/
theorem weightFunLittleO_gevrey_iff_matrixLittleO1D_bmt {m : ℕ → ℝ} (hlc : IsLCSeq m) {s : ℝ}
    (hs : 0 < s) :
    WeightFunLittleO (assocFun1D m) (gevreyWeightFun s) ↔
      MatrixLittleO1D (bmtMatrixWeight (assocFun1D m))
        (bmtMatrixWeight (assocFun1D (gevreySeq s))) := by
  have hm_top : Tendsto (assocFun1D m) atTop atTop :=
    assocFun1D_tendsto_atTop (isLCSeq_iff.mp hlc).2.2
  have hconv : WeightFunLittleO (assocFun1D m) (gevreyWeightFun s) ↔
      WeightFunLittleO (assocFun1D m) (assocFun1D (gevreySeq s)) :=
    (weightFunLittleO_congr_right (weightFunEquiv_assocFun1D_gevreySeq hs)
      (hm_top.eventually_gt_atTop 0)
      (eventually_atTop.mpr ⟨0, fun _ _ ↦ assocFun1D_nonneg _ _⟩)
      gevreyWeightFun_eventually_nonneg).symm
  exact hconv.trans (weightFunLittleO_bmtMatrixWeight_iff (isBMTWeight_assocFun1D hlc)
    (isBMTWeight_assocFun1D (isLCSeq_gevreySeq hs)) (hasOmega1_assocFun1D_gevreySeq hs)
    (hasOmega6_assocFun1D_gevreySeq hs))

/-- Equivalence between `M_{ω_m} ◁ M_{ω_{G^s}}` and `M_{ω_m} ◁ G^s` for `s > 0`. -/
theorem matrixLittleO1D_bmtGevrey_iff_constGevrey {m : ℕ → ℝ} {s : ℝ} (hs : 0 < s) :
    MatrixLittleO1D (bmtMatrixWeight (assocFun1D m))
        (bmtMatrixWeight (assocFun1D (gevreySeq s))) ↔
      MatrixLittleO1D (bmtMatrixWeight (assocFun1D m)) (constMatrix1D (gevreySeq s)) := by
  have hgs_lc := isLCSeq_gevreySeq hs
  have hgs_const : IsConstantMatrix1D (bmtMatrixWeight (assocFun1D (gevreySeq s))) :=
    (hasOmega6_bmtMatrixWeight_iff_isConstantMatrix1D (isBMTWeight_assocFun1D hgs_lc)).mp
      (hasOmega6_assocFun1D_gevreySeq hs)
  have hrec : bmtMatrixWeight (assocFun1D (gevreySeq s)) 1 = gevreySeq s := by
    ext p; exact bmtMatrixWeight_assocFun1D_one hgs_lc p
  rw [matrixLittleO1D_iff, matrixLittleO1D_iff]
  refine forall₂_congr fun ι _ ↦ forall₂_congr fun ι₁ hι₁ ↦ ?_
  have hcm : constMatrix1D (gevreySeq s) ι₁ = gevreySeq s :=
    funext fun p ↦ constMatrix1D_apply _ _ p
  have heq : SeqEquiv1D (bmtMatrixWeight (assocFun1D (gevreySeq s)) ι₁) (gevreySeq s) := by
    simpa [hrec] using (isConstantMatrix1D_iff.mp hgs_const).2 ι₁ hι₁ 1 zero_lt_one
  rw [hcm]
  exact seqLittleO1D_congr_right heq

/-- Equivalence between `t^{1/s} = o(ω_m(t))` and `M_{ω_m} ◁ G^s` for `m ∈ ℒ𝒞`, `s > 0`. -/
theorem weightFunLittleO_gevrey_iff_matrixLittleO1D_const {m : ℕ → ℝ} (hlc : IsLCSeq m) {s : ℝ}
    (hs : 0 < s) :
    WeightFunLittleO (assocFun1D m) (gevreyWeightFun s) ↔
      MatrixLittleO1D (bmtMatrixWeight (assocFun1D m)) (constMatrix1D (gevreySeq s)) :=
  (weightFunLittleO_gevrey_iff_matrixLittleO1D_bmt hlc hs).trans
    (matrixLittleO1D_bmtGevrey_iff_constGevrey hs)

/-- Full three-way equivalence (`TFAE`) in `Proposition \ref{counterexample}` `(d)` for any
`m ∈ ℒ𝒞` and `s > 0`. -/
theorem weightFunLittleO_iff_matrixLittleO_gevrey {m : ℕ → ℝ} (hlc : IsLCSeq m) {s : ℝ}
    (hs : 0 < s) :
    List.TFAE
      [ WeightFunLittleO (assocFun1D m) (gevreyWeightFun s)
      , MatrixLittleO1D (bmtMatrixWeight (assocFun1D m))
          (bmtMatrixWeight (assocFun1D (gevreySeq s)))
      , MatrixLittleO1D (bmtMatrixWeight (assocFun1D m)) (constMatrix1D (gevreySeq s))
      ] := by
  tfae_have 1 ↔ 2 := weightFunLittleO_gevrey_iff_matrixLittleO1D_bmt hlc hs
  tfae_have 2 ↔ 3 := matrixLittleO1D_bmtGevrey_iff_constGevrey hs
  tfae_finish

/-! ### `Proposition \ref{counterexample}` Parts `(a)`–`(e)` -/

/-- `(a)` `counterSeq s ∈ ℒ𝒞` for every `s > 1`. -/
theorem isLCSeq_counterSeq {s : ℝ} (hs : 1 < s) : IsLCSeq (counterSeq s) :=
  isLCSeq_genCounterSeq (counterQuotParams_factorial hs)

/-- `(a)` `counterWeight s ∈ 𝒲₀` for every `s > 1`. -/
theorem isBMTWeight_counterWeight {s : ℝ} (hs : 1 < s) : IsBMTWeight (counterWeight s) :=
  isBMTWeight_assocFun1D (isLCSeq_counterSeq hs)

/-- `(a)` `counterMatrix s` is a standard log-convex weight matrix for every `s > 1`. -/
theorem isStdLCMatrix_counterMatrix {s : ℝ} (hs : 1 < s) : IsStdLCMatrix (counterMatrix s) :=
  isStdLCMatrix_bmtMatrixWeight (isBMTWeight_counterWeight hs)

/-- `(b)` `counterSeq s` is non-quasianalytic for every `s > 1`. -/
theorem isNonQuasianalytic_counterSeq {s : ℝ} (hs : 1 < s) :
    IsNonQuasianalytic1D (counterSeq s) :=
  isNonQuasianalytic1D_genCounterSeq (counterQuotParams_factorial hs)

/-- `(b)` `counterWeight s` satisfies `(ω_nq)` for every `s > 1`. -/
theorem hasOmegaNQ_counterWeight {s : ℝ} (hs : 1 < s) : HasOmegaNQ (counterWeight s) := by
  have hlc := isLCSeq_iff.mp (isLCSeq_counterSeq hs)
  rw [counterWeight_def]
  exact (isNonQuasianalytic1D_iff_hasOmegaNQ hlc.1 hlc.2.2).mp (isNonQuasianalytic_counterSeq hs)

/-- `(b)` `counterMatrix s` is a non-quasianalytic weight matrix for every `s > 1`. -/
theorem isNonQuasianalyticMatrix1D_counterMatrix {s : ℝ} (hs : 1 < s) :
    IsNonQuasianalyticMatrix1D (counterMatrix s) :=
  (isNonQuasianalyticMatrix1D_bmtMatrixWeight_iff (isBMTWeight_counterWeight hs)).mpr
    (hasOmegaNQ_counterWeight hs)

/-- `(c)` `counterSeq s` does not satisfy moderate growth `(mg)` for `s > 1`. -/
theorem not_hasModGrowth1D_counterSeq {s : ℝ} (hs : 1 < s) :
    ¬ HasModGrowth1D (counterSeq s) :=
  not_hasModGrowth1D_genCounterSeq (counterQuotParams_factorial hs)

/-- `(c)` `counterWeight s` does not satisfy `(ω₆)` for `s > 1`. -/
theorem not_hasOmega6_counterWeight {s : ℝ} (hs : 1 < s) : ¬ HasOmega6 (counterWeight s) := by
  rw [counterWeight_def, hasOmega6_assocFun1D_iff_hasModGrowth1D (isLCSeq_counterSeq hs)]
  exact not_hasModGrowth1D_counterSeq hs

/-- `(c)` `counterMatrix s` is non-constant for every `s > 1`. -/
theorem not_isConstantMatrix1D_counterMatrix {s : ℝ} (hs : 1 < s) :
    ¬ IsConstantMatrix1D (counterMatrix s) := by
  rw [counterMatrix_def, ← hasOmega6_bmtMatrixWeight_iff_isConstantMatrix1D
    (isBMTWeight_counterWeight hs)]
  exact not_hasOmega6_counterWeight hs

/-- `(d)` `counterSeq s ◁ G^s` for every `s > 1`. -/
theorem seqLittleO1D_counterSeq_gevreySeq {s : ℝ} (hs : 1 < s) :
    SeqLittleO1D (counterSeq s) (gevreySeq s) :=
  seqLittleO1D_genCounterSeq_gevreySeq (counterQuotParams_factorial hs) (by linarith)

/-- `(d)` `t^{1/s} = o(counterWeight s t)` as `t → +∞` for every `s > 1`. -/
theorem weightFunLittleO_counterWeight_gevrey {s : ℝ} (hs : 1 < s) :
    WeightFunLittleO (counterWeight s) (gevreyWeightFun s) := by
  rw [counterWeight_def]
  exact (seqLittleO1D_gevrey_iff_weightFunLittleO (isLCSeq_counterSeq hs) (by linarith)).mp
    (seqLittleO1D_counterSeq_gevreySeq hs)

/-- `(d)` `counterMatrix s ◁ M_{ω_{G^s}}` for every `s > 1`. -/
theorem matrixLittleO1D_counterMatrix_bmtGevrey {s : ℝ} (hs : 1 < s) :
    MatrixLittleO1D (counterMatrix s) (bmtMatrixWeight (assocFun1D (gevreySeq s))) := by
  rw [counterMatrix_def, counterWeight_def]
  exact (weightFunLittleO_gevrey_iff_matrixLittleO1D_bmt (isLCSeq_counterSeq hs)
    (by linarith)).mp (weightFunLittleO_counterWeight_gevrey hs)

/-- `(d)` `counterMatrix s ◁ G^s` (`\eqref{counterexampleequ}`) for every `s > 1`. -/
theorem matrixLittleO1D_counterMatrix_constGevrey {s : ℝ} (hs : 1 < s) :
    MatrixLittleO1D (counterMatrix s) (constMatrix1D (gevreySeq s)) := by
  rw [counterMatrix_def, counterWeight_def]
  exact (weightFunLittleO_gevrey_iff_matrixLittleO1D_const (isLCSeq_counterSeq hs)
    (by linarith)).mp (weightFunLittleO_counterWeight_gevrey hs)

/-- `(e)` `counterMatrix s` satisfies Roumieu moderate growth `(W_{\{mg\}})` for `s > 1`. -/
theorem hasMatrixRoumieuMG1D_counterMatrix {s : ℝ} (hs : 1 < s) :
    HasMatrixRoumieuMG1D (counterMatrix s) :=
  hasMatrixRoumieuMG1D_bmtMatrixWeight (isBMTWeight_counterWeight hs)

/-- `(e)` `counterMatrix s` satisfies Beurling moderate growth `(W_{(mg)})` for `s > 1`. -/
theorem hasMatrixBeurlingMG1D_counterMatrix {s : ℝ} (hs : 1 < s) :
    HasMatrixBeurlingMG1D (counterMatrix s) :=
  hasMatrixBeurlingMG1D_bmtMatrixWeight (isBMTWeight_counterWeight hs)

/-- Bundled statement of `Proposition \ref{counterexample}` for any `s > 1`. -/
theorem proposition_counterexample {s : ℝ} (hs : 1 < s) :
    counterMatrix s = bmtMatrixWeight (counterWeight s) ∧
      counterWeight s = assocFun1D (counterSeq s) ∧
      IsBMTWeight (counterWeight s) ∧
      HasOmegaNQ (counterWeight s) ∧
      IsStdLCMatrix (counterMatrix s) ∧
      IsNonQuasianalyticMatrix1D (counterMatrix s) ∧
      ¬ IsConstantMatrix1D (counterMatrix s) ∧
      WeightFunLittleO (counterWeight s) (gevreyWeightFun s) ∧
      MatrixLittleO1D (counterMatrix s) (bmtMatrixWeight (assocFun1D (gevreySeq s))) ∧
      MatrixLittleO1D (counterMatrix s) (constMatrix1D (gevreySeq s)) ∧
      HasMatrixRoumieuMG1D (counterMatrix s) ∧
      HasMatrixBeurlingMG1D (counterMatrix s) :=
  ⟨rfl, rfl, isBMTWeight_counterWeight hs, hasOmegaNQ_counterWeight hs,
    isStdLCMatrix_counterMatrix hs, isNonQuasianalyticMatrix1D_counterMatrix hs,
    not_isConstantMatrix1D_counterMatrix hs, weightFunLittleO_counterWeight_gevrey hs,
    matrixLittleO1D_counterMatrix_bmtGevrey hs, matrixLittleO1D_counterMatrix_constGevrey hs,
    hasMatrixRoumieuMG1D_counterMatrix hs, hasMatrixBeurlingMG1D_counterMatrix hs⟩

end Papers.arxiv_2607_28112
