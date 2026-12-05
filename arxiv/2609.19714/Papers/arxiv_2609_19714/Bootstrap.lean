module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19714.BootstrapBounds
public import Papers.arxiv_2609_19714.PartialRounding

/-!
# Bootstrapping Algorithm and Recursive Discrepancy Bound

This module develops the recursive bootstrapping `PMF` construction in Section 2 of Dylan J.
Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"* (`arXiv:2609.19714v1`):

1. **Beck--Fiala fallback (`beckFiala_rounding`)**: algorithmic rounding bound `≤ 2d` (`eq:linear`)
   in at most `n` deterministic steps, together with monotonicity and constant lower bounds on
   `bootstrapNext`, `bootstrapRecSize`, and `bootstrapBlockB`.
2. **Terminal and recursive bootstrapping `PMF`s (`terminalBlockPMF`, `bootstrapRecPMF`)**:
   acceptance-filtered partial rounding (`≥ 3/4` acceptance probability per subproblem via
   `terminalBlock_accept_prob` and `bootstrapStep_accept_prob`) combined with disjoint block
   decomposition along connected components of `(columnGraph A)[B]` (`glueSignVec`,
   `lem:components`) and `glueBlockSignings_norm_mulVec_sub_le_add`, establishing
   `bootstrapRecPMF_spec`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

open scoped Discrepancy Matrix

/-! ### Beck--Fiala Linear-Algebraic Rounding (`eq:linear`) and Auxiliary Bounds -/

section Helpers

private lemma mem_Icc_of_abs_le_one {n : ℕ} {z : Fin n → ℝ} (hz : ∀ j : Fin n, |z j| ≤ 1) :
    z ∈ Set.Icc (-1 : Fin n → ℝ) 1 :=
  Set.mem_Icc.mpr ⟨fun j ↦ (abs_le.mp (hz j)).1, fun j ↦ (abs_le.mp (hz j)).2⟩

private lemma norm_mulVec_zero_cols {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℝ) (v : Fin 0 → ℝ) :
    ‖A *ᵥ v‖ = 0 := by
  have h0 : A *ᵥ v = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [h0, norm_zero]

/-- Proposition (Beck--Fiala, `eq:linear`): for any `F : Matrix (Fin m) (Fin q) ℝ` with
`absColSum F j ≤ d` (`0 ≤ d`) and `z ∈ [-1, 1]^q`, `Discrepancy.beckFialaRound F d z` produces a
sign vector in at most `q` steps with `‖F *ᵥ (χ - z)‖ ≤ 2 * d`. -/
theorem beckFiala_rounding {m q : ℕ} (F : Matrix (Fin m) (Fin q) ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hF : ∀ j : Fin q, absColSum F j ≤ d) {z : Fin q → ℝ} (hz : ∀ j : Fin q, |z j| ≤ 1) :
    let χ := Discrepancy.beckFialaRound F d z
    Discrepancy.IsSignVector χ ∧
      ‖F *ᵥ (χ - z)‖ ≤ 2 * d ∧
      Discrepancy.beckFialaSteps F d z ≤ q := by
  refine ⟨Discrepancy.beckFialaRound_isSignVector F d z, ?_, ?_⟩
  · exact Discrepancy.beckFialaRound_norm_mulVec_sub_le F hd
      (fun j ↦ by simpa [absColSum_def] using hF j) (mem_Icc_of_abs_le_one hz)
  · simpa using Discrepancy.beckFialaRound_steps_le F d z

/-- Monotonicity of `bootstrapNext a` on `ℕ` when `0 ≤ a`. -/
theorem bootstrapNext_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (bootstrapNext a) := by
  intro n₁ n₂ h
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn1
  · rw [bootstrapNext_zero]; exact Nat.zero_le _
  · have hn2 : 1 ≤ n₂ := le_trans hn1 h
    rw [bootstrapNext_of_ne_zero a (Nat.pos_iff_ne_zero.mp hn1),
      bootstrapNext_of_ne_zero a (Nat.pos_iff_ne_zero.mp hn2)]
    refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ ha)
    exact add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast h))

/-- Shifting `bootstrapRecSize` left by one step:
`bootstrapRecSize a (bootstrapNext a n) r = bootstrapRecSize a n (r + 1)`. -/
theorem bootstrapRecSize_succ_left (a : ℝ) (n r : ℕ) :
    bootstrapRecSize a (bootstrapNext a n) r = bootstrapRecSize a n (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [bootstrapRecSize_succ, ih, ← bootstrapRecSize_succ]

/-- Monotonicity of `bootstrapRecSize a · r` in the initial size when `0 ≤ a`. -/
theorem bootstrapRecSize_mono {a : ℝ} (ha : 0 ≤ a) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (r : ℕ) :
    bootstrapRecSize a n₁ r ≤ bootstrapRecSize a n₂ r := by
  induction r with
  | zero => simpa using h
  | succ r ih => simp only [bootstrapRecSize_succ]; exact bootstrapNext_mono ha ih

/-- Lower bound `C_alg * √d ≤ bootstrapBlockB C_alg c_tail d N` for `0 ≤ C_alg`, `0 ≤ d`,
and `1 ≤ N`. -/
theorem bootstrapBlockB_ge_mul_sqrt {C_alg c_tail d : ℝ} {N : ℕ}
    (hC : 0 ≤ C_alg) (hd : 0 ≤ d) (hN : 1 ≤ N) :
    C_alg * √d ≤ bootstrapBlockB C_alg c_tail d N := by
  have hK0 : C_alg ≤ bootstrapConst C_alg c_tail := by
    rw [bootstrapConst_def]; exact le_max_left _ _
  have hrpow : 0 ≤ (d * Real.log (2 * (N : ℝ))) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg hd (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N)))) _
  rw [bootstrapBlockB_def]
  exact (mul_le_mul_of_nonneg_right hK0 (Real.sqrt_nonneg d)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrpow) (hC.trans hK0))

/-- Monotonicity of `bootstrapBlockB C_alg c_tail d` in `N` when `N₁ ≤ N₂` and `1 ≤ N₂`. -/
theorem bootstrapBlockB_mono {C_alg c_tail d : ℝ} (hC : 0 ≤ C_alg) (hd : 0 ≤ d)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (hN₂ : 1 ≤ N₂) :
    bootstrapBlockB C_alg c_tail d N₁ ≤ bootstrapBlockB C_alg c_tail d N₂ := by
  have hK0 : 0 ≤ bootstrapConst C_alg c_tail := by
    rw [bootstrapConst_def]; exact hC.trans (le_max_left _ _)
  rw [bootstrapBlockB_def, bootstrapBlockB_def]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.rpow_le_rpow ?_ ?_ (by norm_num)))
    hK0
  · rcases Nat.eq_zero_or_pos N₁ with rfl | hn1
    · simp
    · exact mul_nonneg hd (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N₁)))
  · refine mul_le_mul_of_nonneg_left ?_ hd
    rcases Nat.eq_zero_or_pos N₁ with rfl | hn1
    · simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N₂))
    · exact Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * N₁))
        (by exact_mod_cast (by omega : 2 * N₁ ≤ 2 * N₂))

/-- Lower bound `1000 ≤ bootstrapConst C_val c_tail_val`. -/
theorem thousand_le_bootstrapConst : (1000 : ℝ) ≤ bootstrapConst C_val c_tail_val := by
  rw [bootstrapConst_def, c_tail_val_def]
  refine le_trans ?_ (le_max_right _ _)
  have hpow : (1000 : ℝ) ^ 3 ≤ 8 / (1 / 100000000000 : ℝ) := by norm_num
  have hle := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
  refine le_trans ?_ hle
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma two_mul_le_C_mul_bootstrapBlockB_of_fallback {d : ℝ} {N : ℕ}
    (hd1 : 1 ≤ d) (hN : 1 ≤ N)
    (hfb : ¬ (d₀_val ≤ d ∧ bootstrapBlockB C_val c_tail_val d N ≤ c₀_val * d)) :
    2 * d ≤ C_val * bootstrapBlockB C_val c_tail_val d N := by
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  have hC_ge : (250 : ℝ) ≤ C_val := by rw [C_val_def]
  have hB_sqrt := bootstrapBlockB_ge_mul_sqrt (C_alg := C_val) (c_tail := c_tail_val)
    (d := d) hC0 (by linarith) hN
  by_cases hd0 : d₀_val ≤ d
  · have hlt : c₀_val * d < bootstrapBlockB C_val c_tail_val d N :=
      lt_of_not_ge fun hle ↦ hfb ⟨hd0, hle⟩
    rw [c₀_val_def, one_mul] at hlt
    nlinarith
  · rw [d₀_val_def, not_le] at hd0
    have hsqrt : 1 ≤ √d := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have h1000 := thousand_le_bootstrapConst
    have hrpow : 0 ≤ (d * Real.log (2 * (N : ℝ))) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (mul_nonneg (by linarith)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N)))) _
    have hB_ge : 1000 * √d ≤ bootstrapBlockB C_val c_tail_val d N := by
      rw [bootstrapBlockB_def]
      calc 1000 * √d ≤ bootstrapConst C_val c_tail_val * √d :=
            mul_le_mul_of_nonneg_right h1000 (Real.sqrt_nonneg d)
        _ ≤ bootstrapConst C_val c_tail_val *
              (√d + (d * Real.log (2 * (N : ℝ))) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrpow) (by linarith)
    nlinarith

end Helpers

/-! ### Terminal and Recursive Bootstrapping `PMF`s -/

section BootstrappingAlgorithm

/-- Coerce a vector `x : Fin n → ℝ` into `Discrepancy.SignVec (Fin n)`, defaulting to the
all-ones vector when `¬ Discrepancy.IsSignVector x`. -/
noncomputable def toSignVec {n : ℕ} (x : Fin n → ℝ) : Discrepancy.SignVec (Fin n) := by
  classical exact if h : Discrepancy.IsSignVector x then ⟨x, h⟩ else
    ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n)⟩

/-- Definitional formula for `toSignVec`. -/
theorem toSignVec_def {n : ℕ} (x : Fin n → ℝ) [Decidable (Discrepancy.IsSignVector x)] :
    toSignVec x = if h : Discrepancy.IsSignVector x then ⟨x, h⟩ else
      ⟨fun _ ↦ 1, Discrepancy.isSignVector_const_one (Fin n)⟩ := by
  dsimp [toSignVec]; congr!

/-- Coercing `toSignVec x` to `Fin n → ℝ` recovers `x` whenever `Discrepancy.IsSignVector x`. -/
theorem coe_toSignVec_of_isSignVector {n : ℕ} {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) :
    (toSignVec x : Fin n → ℝ) = x := by
  classical rw [toSignVec_def, dite_eq_left hx]

/-- Acceptance probability `≥ 3/4` for the terminal partial rounding test `{p | p.2 = ∅}`. -/
theorem terminalBlock_accept_prob {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {d : ℝ} {z : Fin N → ℝ}
    (hN : 1 ≤ N) (hA : ∀ r c, |A r c| ≤ 1) (hd_col : ∀ j : Fin N, absColSum A j ≤ d)
    (hz : ∀ j : Fin N, |z j| ≤ 1) (hd0 : d₀_val ≤ d)
    (hb_up : bootstrapBlockB C_val c_tail_val d N ≤ c₀_val * d) :
    let bN := bootstrapBlockB C_val c_tail_val d N
    let μ := partialRoundPMF A d bN z
    (3 : ℝ) / 4 ≤ (μ.toOuterMeasure {p | p.2 = ∅}).toReal := by
  classical
  intro bN μ
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd0; exact hd0
  have hd1 : 1 ≤ d := by linarith
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  have hb_low : C_val * √d ≤ bN := bootstrapBlockB_ge_mul_sqrt hC0 (by linarith) hN
  have hspec := partialRoundPMF_spec hA hd_col hz hd0 hb_low hb_up
  let t : Finset ((Fin N → ℝ) × Finset (Fin N)) := hspec.1.toFinset
  have ht : μ.support ⊆ (t : Set ((Fin N → ℝ) × Finset (Fin N))) := fun p hp ↦ by
    simpa [t] using hp
  have hne_sum :
      (μ.toOuterMeasure {p | p.2 ≠ ∅}).toReal ≤
        ∑ j : Fin N, (μ.toOuterMeasure {p | ({j} : Finset (Fin N)) ⊆ p.2}).toReal := by
    rw [pmf_toOuterMeasure_toReal_eq_sum μ ht {p | p.2 ≠ ∅}]
    simp_rw [pmf_toOuterMeasure_toReal_eq_sum μ ht]
    have hpt : ∀ p ∈ t.filter (fun p : (Fin N → ℝ) × Finset (Fin N) ↦ p.2 ≠ ∅),
        (μ p).toReal ≤
          ∑ j : Fin N, if ({j} : Finset (Fin N)) ⊆ p.2 then (μ p).toReal else 0 := by
      intro p hp
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hp).2
      have hj₀_sub : ({j₀} : Finset (Fin N)) ⊆ p.2 := Finset.singleton_subset_iff.mpr hj₀
      calc (μ p).toReal
          = if ({j₀} : Finset (Fin N)) ⊆ p.2 then (μ p).toReal else 0 := by simp [hj₀_sub]
        _ ≤ ∑ j : Fin N, if ({j} : Finset (Fin N)) ⊆ p.2 then (μ p).toReal else 0 :=
            Finset.single_le_sum
              (f := fun j ↦ if ({j} : Finset (Fin N)) ⊆ p.2 then (μ p).toReal else 0)
              (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
    calc ∑ p ∈ t.filter (fun p ↦ p.2 ≠ ∅), (μ p).toReal
        ≤ ∑ p ∈ t.filter (fun p ↦ p.2 ≠ ∅),
            ∑ j : Fin N, if ({j} : Finset (Fin N)) ⊆ p.2 then (μ p).toReal else 0 :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ p ∈ t,
            ∑ j : Fin N, if ({j} : Finset (Fin N)) ⊆ p.2 then (μ p).toReal else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      _ = ∑ j : Fin N,
            ∑ p ∈ t, if ({j} : Finset (Fin N)) ⊆ p.2 then (μ p).toReal else 0 := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ p ∈ t.filter (fun p ↦ ({j} : Finset (Fin N)) ⊆ p.2), (μ p).toReal := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_filter]
  have hfail : (μ.toOuterMeasure {p | p.2 ≠ ∅}).toReal ≤ 1 / 4 := by
    calc (μ.toOuterMeasure {p | p.2 ≠ ∅}).toReal
        ≤ ∑ j : Fin N, (μ.toOuterMeasure {p | ({j} : Finset (Fin N)) ⊆ p.2}).toReal := hne_sum
      _ ≤ ∑ _j : Fin N, Real.exp (-c_tail_val * bN ^ 3 / d) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have htail := hspec.2.2 {j} (by rw [Finset.coe_singleton]; exact isIndepSet_singleton A j)
          simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using htail
      _ = (N : ℝ) * Real.exp (-(c_tail_val * bN ^ 3 / d)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          congr 2; ring
      _ ≤ 1 / 4 := mul_exp_neg_terminal_le_quarter c_tail_val_pos hd1 hN
  have hcompl_eq : {p : (Fin N → ℝ) × Finset (Fin N) | p.2 = ∅}ᶜ = {p | p.2 ≠ ∅} := by
    ext p; simp
  have hadd := MeasureTheory.probReal_add_probReal_compl (μ := @PMF.toMeasure _ ⊤ μ)
    (s := {p : (Fin N → ℝ) × Finset (Fin N) | p.2 = ∅}) MeasurableSpace.measurableSet_top
  have hconv : ∀ s : Set ((Fin N → ℝ) × Finset (Fin N)),
      (@MeasureTheory.Measure.real _ ⊤ (@PMF.toMeasure _ ⊤ μ)) s = (μ.toOuterMeasure s).toReal :=
    fun s ↦ by
      simp only [MeasureTheory.Measure.real]
      rw [@PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ⊤ μ s MeasurableSpace.measurableSet_top]
  rw [hconv, hconv, hcompl_eq] at hadd
  linarith

/-- Terminal rounding distribution for a base-case block: runs `partialRoundPMF` conditioned on
`p.2 = ∅` when `1 ≤ N`, `d₀_val ≤ d`, and `bootstrapBlockB ≤ c₀_val * d`, and falls back to
`Discrepancy.beckFialaRound` otherwise. -/
noncomputable def terminalBlockPMF {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (d : ℝ) (z : Fin N → ℝ) : PMF (Discrepancy.SignVec (Fin N)) :=
  @dite _ (1 ≤ N ∧ (∀ r c, |A r c| ≤ 1) ∧ (∀ j, absColSum A j ≤ d) ∧
      (∀ j, |z j| ≤ 1) ∧ d₀_val ≤ d ∧ bootstrapBlockB C_val c_tail_val d N ≤ c₀_val * d)
    (Classical.propDecidable _)
    (fun h ↦
      let bN := bootstrapBlockB C_val c_tail_val d N
      let μ := partialRoundPMF A d bN z
      have hpos : 0 < (μ.toOuterMeasure {p | p.2 = ∅}).toReal :=
        lt_of_lt_of_le (by norm_num)
          (terminalBlock_accept_prob h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
      (acceptedPMF μ {p | p.2 = ∅} hpos).map fun p ↦ toSignVec p.1)
    (fun _ ↦ PMF.pure
      ⟨Discrepancy.beckFialaRound A d z, Discrepancy.beckFialaRound_isSignVector A d z⟩)

/-- Definitional formula for `terminalBlockPMF`. -/
theorem terminalBlockPMF_def {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (d : ℝ) (z : Fin N → ℝ)
    [Decidable (1 ≤ N ∧ (∀ r c, |A r c| ≤ 1) ∧ (∀ j, absColSum A j ≤ d) ∧
      (∀ j, |z j| ≤ 1) ∧ d₀_val ≤ d ∧ bootstrapBlockB C_val c_tail_val d N ≤ c₀_val * d)] :
    terminalBlockPMF A d z =
      if h : 1 ≤ N ∧ (∀ r c, |A r c| ≤ 1) ∧ (∀ j, absColSum A j ≤ d) ∧
          (∀ j, |z j| ≤ 1) ∧ d₀_val ≤ d ∧ bootstrapBlockB C_val c_tail_val d N ≤ c₀_val * d
      then
        let bN := bootstrapBlockB C_val c_tail_val d N
        let μ := partialRoundPMF A d bN z
        have hpos : 0 < (μ.toOuterMeasure {p | p.2 = ∅}).toReal :=
          lt_of_lt_of_le (by norm_num)
            (terminalBlock_accept_prob h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
        (acceptedPMF μ {p | p.2 = ∅} hpos).map fun p ↦ toSignVec p.1
      else PMF.pure
        ⟨Discrepancy.beckFialaRound A d z, Discrepancy.beckFialaRound_isSignVector A d z⟩ := by
  dsimp [terminalBlockPMF]; congr!

/-- Every sign vector in `(terminalBlockPMF A d z).support` satisfies the terminal discrepancy
bound `C_val * bootstrapBlockB C_val c_tail_val d (max 1 N)`. -/
theorem terminalBlockPMF_spec {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {d : ℝ} {z : Fin N → ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hd1 : 1 ≤ d) (hd_col : ∀ j : Fin N, absColSum A j ≤ d)
    (hz : ∀ j : Fin N, |z j| ≤ 1) :
    ∀ χ ∈ (terminalBlockPMF A d z).support,
      ‖A *ᵥ ((χ : Fin N → ℝ) - z)‖ ≤ C_val * bootstrapBlockB C_val c_tail_val d (max 1 N) := by
  classical
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro χ _
    rw [norm_mulVec_zero_cols, max_eq_left (Nat.zero_le 1)]
    have hB0 := bootstrapBlockB_ge_mul_sqrt (C_alg := C_val) (c_tail := c_tail_val) (d := d)
      hC0 (by linarith) le_rfl
    have hsqrt : 0 ≤ √d := Real.sqrt_nonneg d
    exact mul_nonneg hC0 (by nlinarith)
  · have hmax : max 1 N = N := max_eq_right hN
    rw [hmax, terminalBlockPMF_def]
    split_ifs with h
    · intro χ hχ
      rw [PMF.mem_support_map_iff] at hχ
      rcases hχ with ⟨p, hp, rfl⟩
      rw [mem_support_acceptedPMF_iff] at hp
      have hb_low : C_val * √d ≤ bootstrapBlockB C_val c_tail_val d N :=
        bootstrapBlockB_ge_mul_sqrt hC0 (by linarith) hN
      have hspec := (partialRoundPMF_spec hA hd_col hz h.2.2.2.2.1 hb_low h.2.2.2.2.2).2.1 p hp.2
      have hsign : Discrepancy.IsSignVector p.1 := fun j ↦
        hspec.2.1 j (by rw [hp.1]; exact Finset.notMem_empty j)
      rw [coe_toSignVec_of_isSignVector hsign]
      exact hspec.2.2
    · intro χ hχ
      rw [PMF.mem_support_pure_iff] at hχ
      subst hχ
      have hbf := (beckFiala_rounding A (by linarith) hd_col hz).2.1
      have hfb : ¬ (d₀_val ≤ d ∧ bootstrapBlockB C_val c_tail_val d N ≤ c₀_val * d) :=
        fun hc ↦ h ⟨hN, hA, hd_col, hz, hc.1, hc.2⟩
      exact hbf.trans (two_mul_le_C_mul_bootstrapBlockB_of_fallback hd1 hN hfb)

/-- Acceptance probability `≥ 3/4` for one recursive bootstrapping step (`lem:components` +
`components_bound_le_bootstrapNext`). -/
theorem bootstrapStep_accept_prob {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d s : ℝ} {z : Fin n → ℝ}
    (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hA : ∀ i j, |A i j| ≤ 1)
    (hd_col : ∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d)
    (hs_row : ∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s)
    (hz : ∀ j : Fin n, |z j| ≤ 1) (hd0 : d₀_val ≤ d)
    (hb_up : bootstrapB C_val c_tail_val d s ≤ c₀_val * d) :
    let b := bootstrapB C_val c_tail_val d s
    let μ := partialRoundPMF A d b z
    (3 : ℝ) / 4 ≤ (μ.toOuterMeasure {p | ∀ C,
      (inducedComponent (columnGraph A) p.2 C).card ≤
        bootstrapNext (bootstrapA d s) n}).toReal := by
  classical
  intro b μ
  have hd_val : 100000 ≤ d := by rw [d₀_val_def] at hd0; exact hd0
  have hd1 : 1 ≤ d := by linarith
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  have hb_low : C_val * √d ≤ b := bootstrapB_ge_mul_sqrt hC0 hd1 hs1
  have hd_abs : ∀ j : Fin n, absColSum A j ≤ d :=
    fun j ↦ absColSum_le_of_colSupportCard_le hA (hd_col j)
  have hspec := partialRoundPMF_spec hA hd_abs hz hd0 hb_low hb_up
  let Δ := max 1 (d * (s - 1))
  let K := c_tail_val * b ^ 3 / d
  obtain ⟨hK_pos, hK⟩ := two_mul_log_four_deg_sq_le_K (C_alg := C_val) c_tail_val_pos hd1 hs1
  have hdeg : ∀ v : Fin n, ((columnGraph A).degree v : ℝ) ≤ Δ := fun v ↦
    (degree_columnGraph_le (hd_col v) hs_row hs1).trans (le_max_right _ _)
  have hindep : ∀ R : Finset (Fin n), (columnGraph A).IsIndepSet (R : Set (Fin n)) →
      (μ.toOuterMeasure {p | R ⊆ p.2}).toReal ≤ Real.exp (-K * (R.card : ℝ)) := by
    intro R hR
    have htail := hspec.2.2 R hR
    simpa [K, mul_comm, mul_assoc, mul_left_comm, div_eq_mul_inv] using htail
  have hcomp := pmf_toOuterMeasure_components_bound μ (columnGraph A) Prod.snd
    (le_max_left _ _) hdeg hK_pos hK hindep
  have hsub : {p : (Fin n → ℝ) × Finset (Fin n) | ∀ C,
      ((inducedComponent (columnGraph A) p.2 C).card : ℝ) ≤
        2 * (Δ + 1) * (1 + Real.log (4 * (n : ℝ)) / K)} ⊆
      {p | ∀ C, (inducedComponent (columnGraph A) p.2 C).card ≤
        bootstrapNext (bootstrapA d s) n} := fun p hp C ↦
    components_bound_le_bootstrapNext hd1 hs1 hn hK (hp C)
  have htop : μ.toOuterMeasure {p | ∀ C, (inducedComponent (columnGraph A) p.2 C).card ≤
      bootstrapNext (bootstrapA d s) n} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))
  exact hcomp.trans (ENNReal.toReal_mono htop (μ.toOuterMeasure.mono hsub))

/-- Glue component sign vectors `χC` into a `Discrepancy.SignVec (Fin n)`. -/
noncomputable def glueSignVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card)) :
    Discrepancy.SignVec (Fin n) :=
  toSignVec (glueBlockSignings A B x χC)

/-- Definitional formula for `glueSignVec`. -/
theorem glueSignVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin n)) (x : Fin n → ℝ)
    (χC : ∀ C : ((columnGraph A).induce (B : Set (Fin n))).ConnectedComponent,
      Discrepancy.SignVec (Fin (inducedComponent (columnGraph A) B C).card)) :
    glueSignVec A B x χC = toSignVec (glueBlockSignings A B x χC) := by rfl

/-- Recursive bootstrapping distribution of depth `r` (`r` recursive partial-rounding-and-splitting
levels followed by `terminalBlockPMF`, falling back to `Discrepancy.beckFialaRound` outside the
admissible parameter regime). -/
noncomputable def bootstrapRecPMF : (r : ℕ) → ∀ {m n : ℕ},
    Matrix (Fin m) (Fin n) ℝ → ℝ → ℝ → (Fin n → ℝ) → PMF (Discrepancy.SignVec (Fin n))
  | 0, _, _, A, d, _, z => terminalBlockPMF A d z
  | r + 1, _, n, A, d, s, z =>
    @dite _ (1 ≤ n ∧ 1 ≤ s ∧ (∀ i j, |A i j| ≤ 1) ∧
        (∀ j, (colSupportCard A j : ℝ) ≤ d) ∧ (∀ i, (rowSupportCard A i : ℝ) ≤ s) ∧
        (∀ j, |z j| ≤ 1) ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d)
      (Classical.propDecidable _)
      (fun h ↦
        let μ := partialRoundPMF A d (bootstrapB C_val c_tail_val d s) z
        let accSet : Set ((Fin n → ℝ) × Finset (Fin n)) :=
          {p | ∀ C, (inducedComponent (columnGraph A) p.2 C).card ≤
            bootstrapNext (bootstrapA d s) n}
        have hpos : 0 < (μ.toOuterMeasure accSet).toReal :=
          lt_of_lt_of_le (by norm_num)
            (bootstrapStep_accept_prob h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
              h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
        (acceptedPMF μ accSet hpos).bind fun p ↦
          (piFintypePMF fun C : ((columnGraph A).induce (p.2 : Set (Fin n))).ConnectedComponent ↦
            bootstrapRecPMF r (colSubmatrix A (inducedComponent (columnGraph A) p.2 C)) d s
              (fun k ↦ p.1 ((inducedComponent (columnGraph A) p.2 C).orderEmbOfFin rfl k))).map
            (glueSignVec A p.2 p.1))
      (fun _ ↦ PMF.pure ⟨Discrepancy.beckFialaRound A d z,
        Discrepancy.beckFialaRound_isSignVector A d z⟩)

/-- Base case of `bootstrapRecPMF` at depth `0`. -/
@[simp] theorem bootstrapRecPMF_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d s : ℝ) (z : Fin n → ℝ) :
    bootstrapRecPMF 0 A d s z = terminalBlockPMF A d z := by rfl

/-- Recursive step formula for `bootstrapRecPMF` at depth `r + 1`. -/
theorem bootstrapRecPMF_succ (r : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d s : ℝ) (z : Fin n → ℝ)
    [Decidable (1 ≤ n ∧ 1 ≤ s ∧ (∀ i j, |A i j| ≤ 1) ∧
      (∀ j, (colSupportCard A j : ℝ) ≤ d) ∧ (∀ i, (rowSupportCard A i : ℝ) ≤ s) ∧
      (∀ j, |z j| ≤ 1) ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d)] :
    bootstrapRecPMF (r + 1) A d s z =
      if h : 1 ≤ n ∧ 1 ≤ s ∧ (∀ i j, |A i j| ≤ 1) ∧
          (∀ j, (colSupportCard A j : ℝ) ≤ d) ∧ (∀ i, (rowSupportCard A i : ℝ) ≤ s) ∧
          (∀ j, |z j| ≤ 1) ∧ d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d
      then
        let μ := partialRoundPMF A d (bootstrapB C_val c_tail_val d s) z
        let accSet : Set ((Fin n → ℝ) × Finset (Fin n)) :=
          {p | ∀ C, (inducedComponent (columnGraph A) p.2 C).card ≤
            bootstrapNext (bootstrapA d s) n}
        have hpos : 0 < (μ.toOuterMeasure accSet).toReal :=
          lt_of_lt_of_le (by norm_num)
            (bootstrapStep_accept_prob h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
              h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
        (acceptedPMF μ accSet hpos).bind fun p ↦
          (piFintypePMF fun C : ((columnGraph A).induce (p.2 : Set (Fin n))).ConnectedComponent ↦
            bootstrapRecPMF r (colSubmatrix A (inducedComponent (columnGraph A) p.2 C)) d s
              (fun k ↦ p.1 ((inducedComponent (columnGraph A) p.2 C).orderEmbOfFin rfl k))).map
            (glueSignVec A p.2 p.1)
      else PMF.pure ⟨Discrepancy.beckFialaRound A d z,
        Discrepancy.beckFialaRound_isSignVector A d z⟩ := by
  dsimp [bootstrapRecPMF]; congr!

/-- Every output in `(bootstrapRecPMF r A d s z).support` satisfies the recursive discrepancy
bound `C_val * r * b + C_val * bootstrapBlockB C_val c_tail_val d (max 1 N_r)`. -/
theorem bootstrapRecPMF_spec (r : ℕ) :
    ∀ {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {d s : ℝ} {z : Fin n → ℝ},
      (∀ i j, |A i j| ≤ 1) → 1 ≤ d → 1 ≤ s →
      (∀ j : Fin n, (colSupportCard A j : ℝ) ≤ d) →
      (∀ i : Fin m, (rowSupportCard A i : ℝ) ≤ s) →
      (∀ j : Fin n, |z j| ≤ 1) →
      ∀ χ ∈ (bootstrapRecPMF r A d s z).support,
        ‖A *ᵥ ((χ : Fin n → ℝ) - z)‖ ≤
          C_val * (r : ℝ) * bootstrapB C_val c_tail_val d s +
            C_val * bootstrapBlockB C_val c_tail_val d
              (max 1 (bootstrapRecSize (bootstrapA d s) n r)) := by
  have hC0 : 0 ≤ C_val := by rw [C_val_def]; norm_num
  induction r with
  | zero =>
    intro m n A d s z hA hd1 hs1 hd_col hs_row hz χ hχ
    rw [bootstrapRecPMF] at hχ
    have hd_abs : ∀ j : Fin n, absColSum A j ≤ d :=
      fun j ↦ absColSum_le_of_colSupportCard_le hA (hd_col j)
    have hterm := terminalBlockPMF_spec hA hd1 hd_abs hz χ hχ
    simpa [bootstrapRecSize_zero] using hterm
  | succ r ih =>
    intro m n A d s z hA hd1 hs1 hd_col hs_row hz χ hχ
    have ha0 : 0 ≤ bootstrapA d s := by rw [bootstrapA_def]; positivity
    have hB_nn : 0 ≤ bootstrapB C_val c_tail_val d s :=
      le_trans (mul_nonneg hC0 (Real.sqrt_nonneg d)) (bootstrapB_ge_mul_sqrt hC0 hd1 hs1)
    have hBlk_nn : 0 ≤ bootstrapBlockB C_val c_tail_val d
        (max 1 (bootstrapRecSize (bootstrapA d s) n (r + 1))) :=
      le_trans (mul_nonneg hC0 (Real.sqrt_nonneg d))
        (bootstrapBlockB_ge_mul_sqrt hC0 (by linarith) (le_max_left 1 _))
    rw [bootstrapRecPMF] at hχ
    split_ifs at hχ with h
    · rw [PMF.mem_support_bind_iff] at hχ
      rcases hχ with ⟨p, hp, hχ⟩
      rw [mem_support_acceptedPMF_iff] at hp
      rw [PMF.mem_support_map_iff] at hχ
      rcases hχ with ⟨χC, hχC, rfl⟩
      have hd_abs : ∀ j : Fin n, absColSum A j ≤ d :=
        fun j ↦ absColSum_le_of_colSupportCard_le hA (hd_col j)
      have hb_low : C_val * √d ≤ bootstrapB C_val c_tail_val d s :=
        bootstrapB_ge_mul_sqrt hC0 hd1 hs1
      have hspec := (partialRoundPMF_spec hA hd_abs hz h.2.2.2.2.2.2.1 hb_low
        h.2.2.2.2.2.2.2).2.1 p hp.2
      have hsign : Discrepancy.IsSignVector (glueBlockSignings A p.2 p.1 χC) :=
        glueBlockSignings_isSignVector A p.2 hspec.2.1 χC
      have hcoe : (glueSignVec A p.2 p.1 χC : Fin n → ℝ) = glueBlockSignings A p.2 p.1 χC :=
        coe_toSignVec_of_isSignVector hsign
      rw [hcoe]
      let E : ℝ := C_val * (r : ℝ) * bootstrapB C_val c_tail_val d s +
        C_val * bootstrapBlockB C_val c_tail_val d
          (max 1 (bootstrapRecSize (bootstrapA d s) n (r + 1)))
      have hE_nn : 0 ≤ E := by positivity
      have hblock :
          ∀ C : ((columnGraph A).induce (p.2 : Set (Fin n))).ConnectedComponent,
            ‖colSubmatrix A (inducedComponent (columnGraph A) p.2 C) *ᵥ
              ((χC C : Fin (inducedComponent (columnGraph A) p.2 C).card → ℝ) -
                fun k ↦ p.1 ((inducedComponent (columnGraph A) p.2 C).orderEmbOfFin rfl k))‖ ≤
              E := by
        intro C
        let S := inducedComponent (columnGraph A) p.2 C
        have hC_supp : χC C ∈ (bootstrapRecPMF r
            (colSubmatrix A (inducedComponent (columnGraph A) p.2 C)) d s (fun k ↦
              p.1 ((inducedComponent (columnGraph A) p.2 C).orderEmbOfFin rfl k))).support :=
          mem_support_piFintypePMF hχC C
        have hrec := ih (abs_colSubmatrix_le hA S) hd1 hs1
          (colSupportCard_colSubmatrix_le hd_col S) (rowSupportCard_colSubmatrix_real_le hs_row S)
          (fun k ↦ hspec.1 _) (χC C) hC_supp
        have hS_le : S.card ≤ bootstrapNext (bootstrapA d s) n := hp.1 C
        have hrec_le : bootstrapRecSize (bootstrapA d s) S.card r ≤
            bootstrapRecSize (bootstrapA d s) n (r + 1) := by
          rw [← bootstrapRecSize_succ_left]
          exact bootstrapRecSize_mono ha0 hS_le r
        have hBlk_mono := bootstrapBlockB_mono (C_alg := C_val) (c_tail := c_tail_val) (d := d)
          hC0 (by linarith) (max_le_max le_rfl hrec_le) (le_max_left 1 _)
        have hE_ge : C_val * (r : ℝ) * bootstrapB C_val c_tail_val d s +
            C_val * bootstrapBlockB C_val c_tail_val d
              (max 1 (bootstrapRecSize (bootstrapA d s) S.card r)) ≤ E := by
          dsimp only [E]
          gcongr
        exact hrec.trans hE_ge
      have hglue := glueBlockSignings_norm_mulVec_sub_le_add A p.2 p.1 z χC hE_nn hblock
      calc ‖A *ᵥ (glueBlockSignings A p.2 p.1 χC - z)‖
          ≤ ‖A *ᵥ (p.1 - z)‖ + E := hglue
        _ ≤ C_val * bootstrapB C_val c_tail_val d s + E := add_le_add hspec.2.2 le_rfl
        _ = C_val * ((r + 1 : ℕ) : ℝ) * bootstrapB C_val c_tail_val d s +
              C_val * bootstrapBlockB C_val c_tail_val d
                (max 1 (bootstrapRecSize (bootstrapA d s) n (r + 1))) := by
            dsimp only [E]; push_cast; ring
    · rw [PMF.mem_support_pure_iff] at hχ
      subst hχ
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [norm_mulVec_zero_cols]; positivity
      · have hd_abs : ∀ j : Fin n, absColSum A j ≤ d :=
          fun j ↦ absColSum_le_of_colSupportCard_le hA (hd_col j)
        have hbf := (beckFiala_rounding A (by linarith) hd_abs hz).2.1
        have hfb : ¬ (d₀_val ≤ d ∧ bootstrapB C_val c_tail_val d s ≤ c₀_val * d) :=
          fun hc ↦ h ⟨hn, hs1, hA, hd_col, hs_row, hz, hc.1, hc.2⟩
        by_cases hd0 : d₀_val ≤ d
        · have hlt : c₀_val * d < bootstrapB C_val c_tail_val d s :=
            lt_of_not_ge fun hle ↦ hfb ⟨hd0, hle⟩
          rw [c₀_val_def, one_mul] at hlt
          have h2C : (2 : ℝ) ≤ C_val := by rw [C_val_def]; norm_num
          have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
          have hCr : C_val ≤ C_val * ((r + 1 : ℕ) : ℝ) := le_mul_of_one_le_right hC0 hr1
          have h1 : 2 * d ≤ C_val * ((r + 1 : ℕ) : ℝ) * bootstrapB C_val c_tail_val d s := by
            calc 2 * d ≤ C_val * d := mul_le_mul_of_nonneg_right h2C (by linarith)
              _ ≤ C_val * bootstrapB C_val c_tail_val d s := mul_le_mul_of_nonneg_left hlt.le hC0
              _ ≤ (C_val * ((r + 1 : ℕ) : ℝ)) * bootstrapB C_val c_tail_val d s :=
                mul_le_mul_of_nonneg_right hCr hB_nn
          have h2 : 0 ≤ C_val * bootstrapBlockB C_val c_tail_val d
              (max 1 (bootstrapRecSize (bootstrapA d s) n (r + 1))) :=
            mul_nonneg hC0 hBlk_nn
          linarith
        · have hterm := two_mul_le_C_mul_bootstrapBlockB_of_fallback (N := max 1
              (bootstrapRecSize (bootstrapA d s) n (r + 1))) hd1 (le_max_left 1 _)
            (fun hc ↦ hd0 hc.1)
          have h1 : 0 ≤ C_val * ((r + 1 : ℕ) : ℝ) * bootstrapB C_val c_tail_val d s := by
            positivity
          linarith

end BootstrappingAlgorithm

end Papers.arxiv_2609_19714
