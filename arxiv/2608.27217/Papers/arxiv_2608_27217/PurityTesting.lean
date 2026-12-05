module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Akresh, Jacob Beckey, "Tight Bounds
   for Purity and Product Testing from Partial Transposition", arXiv:2608.27217,
   https://arxiv.org/abs/2608.27217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27217.HaarAverage
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PPT-BOTH Purity Testing Lower Bounds (Theorem 1 and Proposition 3)

Formalizes the constant-accuracy and `ε`-dependent purity-testing lower bounds against PPT-BOTH
measurements from Oren Akresh and Jacob Beckey, *Tight Bounds for Purity and Product Testing from
Partial Transposition* (`arXiv:2608.27217`, Main Text, End Matter, and Supplemental Material):

* **Theorem 1 (`thm:eps-ind-PPT-purity-LB`, `main.tex` lines 165–179, 377–425)**:
  for every `d, n ≥ 2` and every PPT-BOTH measurement `{M, 1 - M}`,
  `‖tr(M (σ^(n) - τ_d^{⊗ n}))‖ ≤ n (n - 1) / (2 d)`,
  so constant-bias purity testing under PPT-BOTH measurements requires `n = Ω(√d)` samples
  (explicitly `n ≥ √(2 d / 3)`).
* **Proposition 3 (`prop:eps-dep-purity-LB`, `main.tex` lines 211–215, 463–546)**:
  for `0 < ε ≤ 1 - 1 / d`, any PPT-BOTH `ε`-purity tester requires `n = Ω(√(d / ε))` samples
  (explicitly `n ≥ √(d / (6 ε))`).

## Main definitions

* `Papers.arxiv_2608_27217.IsPurityTester`: a two-outcome `n`-copy POVM accepting every pure
  state with probability `≥ 2/3` and accepting every `ε`-far density matrix with probability
  `≤ 1/3`.
* `Papers.arxiv_2608_27217.depolarizedPureState`: the mixed state
  `ρ_δ = (1 - δ) |0⟩⟨0| + δ τ_d`.

## Main results

* `Papers.arxiv_2608_27217.pptBoth_tail_depolarize_bias_le`: master telescoping bound for
  `σ^(n) - σ^(k) ⊗ τ_d^{⊗ (n - k)}`.
* `Papers.arxiv_2608_27217.pptBoth_purity_bias_le`: Theorem 1 bias bound
  `‖tr(M (σ^(n) - τ_d^{⊗ n}))‖ ≤ n (n - 1) / (2 d)`.
* `Papers.arxiv_2608_27217.pptBoth_purity_tester_sample_lower_bound`: Theorem 1 sample
  complexity lower bound `√(2 d / 3) ≤ n`.
* `Papers.arxiv_2608_27217.traceDistance_depolarizedPureState_pureState_ge` and
  `Papers.arxiv_2608_27217.traceDistance_depolarizedPureState_ket_zero`: exact distance
  `min_{ψ pure} d_tr(ρ_δ, |ψ⟩⟨ψ|) = δ (1 - 1 / d)`.
* `Papers.arxiv_2608_27217.pptBoth_eps_purity_bias_le` and
  `Papers.arxiv_2608_27217.pptBoth_eps_purity_tester_sample_lower_bound`: Proposition 3
  `ε`-dependent bias and sample complexity lower bound `√(d / (6 ε)) ≤ n`.
-/

public section

namespace Papers.arxiv_2608_27217

open Matrix Finset Cslib.Quantum MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {ι : Type*}

/-! ### Master telescoping identity and bias bound for `σ^(n) - σ^(k) ⊗ τ_d^{⊗ (n - k)}` -/

/-- Telescoping decomposition (`main.tex` Eq. (182)–(190), Eq. (302)–(305), Eq. (407)–(410)):
`σ^(n) - σ^(k) ⊗ τ_d^{⊗ (n - k)} = ∑_{m = k}^{n - 1} D_{m+1}(σ^(m+1)) ⊗ τ_d^{⊗ (n - m - 1)}`. -/
theorem symState_sub_tensorWithTail_eq_sum [Fintype ι] [DecidableEq ι] {k n : ℕ} (hk : k ≤ n) :
    symState ι n - tensorWithTail hk (symState ι k) (maxMixed ι) =
      ∑ m ∈ (Finset.Ico k n).attach,
        tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
          (singleDepolarize ι m.1) (maxMixed ι) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rw [tensorWithTail_self, sub_self, Finset.sum_eq_zero]
    intro m _
    have := (Finset.mem_Ico.mp m.2)
    omega
  | succ r ih =>
    by_cases hkr : k = r + 1
    · subst hkr
      rw [tensorWithTail_self, sub_self, Finset.sum_eq_zero]
      intro m _
      have := (Finset.mem_Ico.mp m.2)
      omega
    · have hk' : k ≤ r := by omega
      have hterm :
          symState ι (r + 1) - tensorWithTail hk (symState ι k) (maxMixed ι) =
            singleDepolarize ι r +
              tensorWithTail (Nat.le_succ r)
                (symState ι r - tensorWithTail hk' (symState ι k) (maxMixed ι)) (maxMixed ι) := by
        rw [singleDepolarize_eq, tensorWithTail_sub, tensorWithTail_tensorWithTail]
        abel
      rw [hterm, ih hk', tensorWithTail_sum]
      have hIco : Finset.Ico k (r + 1) = insert r (Finset.Ico k r) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hr_not : r ∉ Finset.Ico k r := by simp
      have hr_mem : r ∈ Finset.Ico k (r + 1) := by simp [hk']
      have hsum_split :
          (∑ m ∈ (Finset.Ico k (r + 1)).attach,
              tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
                (singleDepolarize ι m.1) (maxMixed ι)) =
            singleDepolarize ι r +
              ∑ m ∈ (Finset.Ico k r).attach,
                tensorWithTail (Nat.le_succ r)
                  (tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
                    (singleDepolarize ι m.1) (maxMixed ι)) (maxMixed ι) := by
        have h1 :
            (∑ m ∈ (Finset.Ico k (r + 1)).attach,
                tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
                  (singleDepolarize ι m.1) (maxMixed ι)) =
              (∑ m ∈ (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 = r),
                  tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
                    (singleDepolarize ι m.1) (maxMixed ι)) +
              (∑ m ∈ (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 ≠ r),
                  tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
                    (singleDepolarize ι m.1) (maxMixed ι)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [h1]
        congr 1
        · have hsing : (Finset.Ico k (r + 1)).attach.filter (fun m => m.1 = r) =
              {⟨r, hr_mem⟩} := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton]
            exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
          rw [hsing, Finset.sum_singleton]
          exact tensorWithTail_self _ _
        · refine Finset.sum_bij
            (fun m hm => ⟨m.1, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp m.2).1, by
              have hne : m.1 ≠ r := (Finset.mem_filter.mp hm).2
              have hlt : m.1 < r + 1 := (Finset.mem_Ico.mp m.2).2
              omega⟩⟩) ?_ ?_ ?_ ?_
          · intro _ _
            simp only [Finset.mem_attach]
          · intro m₁ _ m₂ _ h
            exact Subtype.ext (congrArg (fun x : {a // a ∈ Finset.Ico k r} => x.1) h)
          · intro m _
            have hm := Finset.mem_Ico.mp m.2
            refine ⟨⟨m.1, Finset.mem_Ico.mpr ⟨hm.1, by omega⟩⟩, ?_, Subtype.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_attach, true_and]
            omega
          · intro m _
            rw [tensorWithTail_tensorWithTail]
      exact hsum_split.symm

/-- Master telescoping PPT-BOTH bias bound: for `k ≤ n` and any PPT-BOTH effect `M`,
`‖tr(M (σ^(n) - σ^(k) ⊗ τ_d^{⊗ (n - k)}))‖ ≤ ∑_{m ∈ Ico k n} m / (d + m)`. -/
theorem pptBoth_tail_depolarize_bias_le_sum [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {k n : ℕ} (hk : k ≤ n) {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : IsPPTBothEffect M) :
    ‖(M * (symState ι n - tensorWithTail hk (symState ι k) (maxMixed ι))).trace‖ ≤
      ∑ m ∈ Finset.Ico k n, (m : ℝ) / ((Fintype.card ι : ℝ) + m) := by
  rw [symState_sub_tensorWithTail_eq_sum hk, Finset.mul_sum, trace_sum]
  have htri :
      ‖∑ m ∈ (Finset.Ico k n).attach,
          (M * tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
            (singleDepolarize ι m.1) (maxMixed ι)).trace‖ ≤
      ∑ m ∈ (Finset.Ico k n).attach,
        ‖(M * tensorWithTail (Nat.succ_le_of_lt (Finset.mem_Ico.mp m.2).2)
          (singleDepolarize ι m.1) (maxMixed ι)).trace‖ :=
    norm_sum_le _ _
  refine htri.trans ?_
  have hsum_eq :
      (∑ m ∈ Finset.Ico k n, (m : ℝ) / ((Fintype.card ι : ℝ) + m)) =
        ∑ m ∈ (Finset.Ico k n).attach, (m.1 : ℝ) / ((Fintype.card ι : ℝ) + m.1) :=
    (Finset.sum_attach (Finset.Ico k n) (fun m => (m : ℝ) / ((Fintype.card ι : ℝ) + m))).symm
  rw [hsum_eq]
  refine Finset.sum_le_sum fun m _ => ?_
  have hm_lt : m.1 < n := (Finset.mem_Ico.mp m.2).2
  have hm1 : m.1 + 1 ≤ n := Nat.succ_le_of_lt hm_lt
  set j : Fin n := Fin.castLE hm1 (Fin.last m.1)
  set T : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
    tensorWithTail hm1 (singleDepolarize ι m.1) (maxMixed ι)
  rw [← trace_partialTranspose_mul {j} M T]
  have hM_pt := (isPPTBothEffect_iff.mp hM) {j}
  have hT_herm : (partialTranspose {j} T).IsHermitian :=
    isHermitian_partialTranspose {j}
      (isHermitian_tensorWithTail hm1 (isHermitian_singleDepolarize m.1) isHermitian_maxMixed)
  have hT_tr : (partialTranspose {j} T).trace = 0 := by
    rw [trace_partialTranspose, trace_tensorWithTail, trace_singleDepolarize, zero_mul]
  have hbound := norm_trace_mul_le_half_traceNorm hM_pt.1 hM_pt.2 hT_herm hT_tr
  have hT_pt : partialTranspose {j} T =
      tensorWithTail hm1 (partialTranspose {Fin.last m.1} (singleDepolarize ι m.1))
        (maxMixed ι) :=
    partialTranspose_singleton_tensorWithTail hm1 (Fin.last m.1) (singleDepolarize ι m.1)
      (maxMixed ι)
  rw [hT_pt, traceNorm_tensorWithTail_of_isDensityMatrix hm1 _ isDensityMatrix_maxMixed] at hbound
  rw [hT_pt]
  have hlem := half_traceNorm_partialTranspose_singleDepolarize_le (ι := ι) m.1
  linarith

/-- Coarser `1 / d` bound from `pptBoth_tail_depolarize_bias_le_sum`:
`‖tr(M (σ^(n) - σ^(k) ⊗ τ_d^{⊗ (n - k)}))‖ ≤ (∑_{m ∈ Ico k n} m) / d`. -/
theorem pptBoth_tail_depolarize_bias_le [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {k n : ℕ} (hk : k ≤ n) {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : IsPPTBothEffect M) :
    ‖(M * (symState ι n - tensorWithTail hk (symState ι k) (maxMixed ι))).trace‖ ≤
      (∑ m ∈ Finset.Ico k n, (m : ℝ)) / (Fintype.card ι : ℝ) := by
  refine (pptBoth_tail_depolarize_bias_le_sum hk hM).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m _ => ?_
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdm : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) + m :=
    le_add_of_nonneg_right (Nat.cast_nonneg m)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) hd_pos hdm

/-- Exact evaluation of `∑ m ∈ Ico (n - s) n, (m : ℝ) = n * s - s * (s + 1) / 2` for `s ≤ n`
(`main.tex` Eq. (529)). -/
theorem sum_Ico_sub_eq (n s : ℕ) (hs : s ≤ n) :
    (∑ m ∈ Finset.Ico (n - s) n, (m : ℝ)) =
      (n : ℝ) * s - (s : ℝ) * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ r ih =>
    have hr : r ≤ n := by omega
    have hsplit : Finset.Ico (n - (r + 1)) n = insert (n - (r + 1)) (Finset.Ico (n - r) n) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : n - (r + 1) ∉ Finset.Ico (n - r) n := by
      simp only [Finset.mem_Ico, not_and, not_lt]
      omega
    rw [hsplit, Finset.sum_insert hnot, ih hr]
    have hsub : ((n - (r + 1) : ℕ) : ℝ) = (n : ℝ) - ((r : ℝ) + 1) := by
      have := Nat.cast_sub (R := ℝ) hs
      push_cast at this
      exact this
    rw [hsub]
    push_cast
    ring

/-! ### Theorem 1 (`thm:eps-ind-PPT-purity-LB`): Constant-accuracy PPT-BOTH purity testing -/

/-- **Theorem 1 (`thm:eps-ind-PPT-purity-LB`, general index type, `main.tex` lines 165–179,
377–425)**: for every nonempty finite `ι` (dimension `d = Fintype.card ι`), every `n : ℕ`, and
every PPT-BOTH effect `M`,
`‖tr(M (σ^(n) - τ_d^{⊗ n}))‖ ≤ n (n - 1) / (2 d)`. -/
theorem pptBoth_purity_bias_le_general [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ)
    {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : IsPPTBothEffect M) :
    ‖(M * (symState ι n - tensorPower n (maxMixed ι))).trace‖ ≤
      ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (Fintype.card ι : ℝ)) := by
  have htail : tensorWithTail (Nat.zero_le n) (symState ι 0) (maxMixed ι) =
      tensorPower n (maxMixed ι) := by
    rw [symState_zero, tensorWithTail_zero_one]
  rw [← htail]
  refine (pptBoth_tail_depolarize_bias_le (Nat.zero_le n) hM).trans ?_
  have hsum : (∑ m ∈ Finset.Ico 0 n, (m : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h := sum_Ico_sub_eq n n le_rfl
    rw [Nat.sub_self] at h
    rw [h]
    ring
  rw [hsum, div_div, mul_comm (2 : ℝ)]

/-- **Theorem 1 (`thm:eps-ind-PPT-purity-LB`, for `d ≥ 1`, arbitrary `n`, and any PPT-BOTH POVM
`{M, 1 - M}`, `main.tex` lines 165–179, 377–391)**:
`‖tr(M (σ^(n) - τ_d^{⊗ n}))‖ ≤ n (n - 1) / (2 d)`. -/
theorem pptBoth_purity_bias_le {d n : ℕ} (hd : 1 ≤ d)
    (P : POVM Bool (Fin n → Fin d)) (hP : IsPPTBothPOVM P) :
    ‖(P.effect true * (symState (Fin d) n - tensorPower n (maxMixed (Fin d)))).trace‖ ≤
      ((n : ℝ) * ((n : ℝ) - 1)) / (2 * (d : ℝ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := pptBoth_purity_bias_le_general (ι := Fin d) n ((isPPTBothPOVM_iff P).mp hP)
  simpa only [Fintype.card_fin] using h

/-- A two-outcome `n`-copy **purity tester** with distance parameter `ε`: accepts every pure
state `|ψ⟩⟨ψ|` with probability at least `2 / 3`, and accepts every density matrix `ρ` that is
`ε`-far in trace distance from all pure states with probability at most `1 / 3` (`main.tex`
lines 124–133, 151–163, 211–215). -/
structure IsPurityTester (d n : ℕ) (ε : ℝ) (P : POVM Bool (Fin n → Fin d)) : Prop where
  /-- Pure states are accepted with probability at least `2 / 3`. -/
  accept_pure : ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
    (2 / 3 : ℝ) ≤ P.densityProb (tensorPower n (pureState ψ)) true
  /-- Density matrices `ε`-far from all pure states are accepted with probability at most
  `1 / 3`. -/
  reject_far : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
    (∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 → ε ≤ traceDistance ρ (pureState ψ)) →
    P.densityProb (tensorPower n ρ) true ≤ (1 / 3 : ℝ)

/-- Every `ε`-purity tester accepts `σ^(n)` with probability at least `2 / 3`. -/
theorem IsPurityTester.densityProb_symState_ge {d n : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    {P : POVM Bool (Fin n → Fin d)} (hT : IsPurityTester d n ε P) :
    (2 / 3 : ℝ) ≤ P.densityProb (symState (Fin d) n) true := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  let μ := haarUnitary (Fin d)
  have _ : Measure.IsHaarMeasure μ := isHaarMeasure_haarUnitary (Fin d)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_haarUnitary (Fin d)
  let i₀ : Fin d := ⟨0, hd⟩
  have hhaar := haar_average_pureState_tensorPower i₀ μ n
  have hF_int := integrable_tensorPower_pureState_haarPureState_entry i₀ μ n
  rw [POVM.densityProb, ← hhaar, re_trace_mul_matrixIntegral (P.effect true) _ hF_int]
  have hle_pt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (2 / 3 : ℝ) ≤ (P.effect true * tensorPower n (pureState (haarPureState U i₀))).trace.re :=
    fun U => hT.accept_pure (haarPureState U i₀) (norm_haarPureState U i₀)
  have hint_rhs : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (P.effect true * tensorPower n (pureState (haarPureState U i₀))).trace.re) μ := by
    have hre : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (P.effect true * tensorPower n (pureState (haarPureState U i₀))).trace.re) =
        fun U => Complex.reCLM
          ((P.effect true * tensorPower n (pureState (haarPureState U i₀))).trace) := rfl
    rw [hre]
    refine Complex.reCLM.integrable_comp ?_
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (hF_int y x).const_mul _
  have hmono := integral_mono (integrable_const (2 / 3 : ℝ)) hint_rhs hle_pt
  simpa only [integral_const, probReal_univ, one_smul] using hmono

/-- **Theorem 1 sample-complexity lower bound (`thm:eps-ind-PPT-purity-LB`, `main.tex`
lines 178, 390, 401–404)**: for every `d ≥ 2`, `ε ≤ 1 - 1 / d`, and every PPT-BOTH `ε`-purity
tester on `n` copies, `√(2 d / 3) ≤ n` (so `n = Ω(√d)`). -/
theorem pptBoth_purity_tester_sample_lower_bound {d n : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : ε ≤ 1 - (d : ℝ)⁻¹) (P : POVM Bool (Fin n → Fin d))
    (hPPT : IsPPTBothPOVM P) (hT : IsPurityTester d n ε P) :
    Real.sqrt (2 * (d : ℝ) / 3) ≤ (n : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hacc : (2 / 3 : ℝ) ≤ P.densityProb (symState (Fin d) n) true :=
    hT.densityProb_symState_ge (by omega)
  have hrej : P.densityProb (tensorPower n (maxMixed (Fin d))) true ≤ (1 / 3 : ℝ) := by
    apply hT.reject_far (maxMixed (Fin d)) isDensityMatrix_maxMixed
    intro ψ hψ
    rw [traceDistance_maxMixed_pureState hψ, Fintype.card_fin]
    exact hε
  have hbias_lb : (1 / 3 : ℝ) ≤
      ‖(P.effect true * (symState (Fin d) n - tensorPower n (maxMixed (Fin d)))).trace‖ := by
    have hre : (P.effect true * (symState (Fin d) n - tensorPower n (maxMixed (Fin d)))).trace.re =
        P.densityProb (symState (Fin d) n) true -
          P.densityProb (tensorPower n (maxMixed (Fin d))) true := by
      simp [POVM.densityProb, mul_sub, trace_sub]
    have hHerm : (symState (Fin d) n - tensorPower n (maxMixed (Fin d))).IsHermitian :=
      (isHermitian_symState n).sub (isHermitian_tensorPower isHermitian_maxMixed)
    rw [norm_trace_mul_eq_abs_re_of_isHermitian (P.posSemidef true).isHermitian hHerm, hre]
    exact (by linarith : (1 / 3 : ℝ) ≤ _).trans (le_abs_self _)
  have hbias_ub := pptBoth_purity_bias_le_general (ι := Fin d) n ((isPPTBothPOVM_iff P).mp hPPT)
  rw [Fintype.card_fin] at hbias_ub
  have hsq : 2 * (d : ℝ) / 3 ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 / 3 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (d : ℝ)) := hbias_lb.trans hbias_ub
    have h2 : (1 / 3 : ℝ) * (2 * (d : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, hsq⟩

/-! ### Proposition 3 (`prop:eps-dep-purity-LB`): `ε`-dependent purity-testing lower bound -/

/-- The depolarized pure state `ρ_δ = (1 - δ) |0⟩⟨0| + δ τ_d` on `ℂ^d` (`main.tex`
line 209, Eq. (470)). -/
noncomputable def depolarizedPureState (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 - δ : ℝ) : ℂ) • pureState (ket (⟨0, hd⟩ : Fin d)) + (δ : ℂ) • maxMixed (Fin d)

/-- `ρ_δ` is a valid density matrix for `0 ≤ δ ≤ 1` and `1 ≤ d`. -/
theorem isDensityMatrix_depolarizedPureState {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : IsDensityMatrix (depolarizedPureState d hd δ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨?_, ?_⟩
  · exact (posSemidef_ofReal_smul (by linarith) (posSemidef_pureState _)).add
      (posSemidef_ofReal_smul hδ0 posSemidef_maxMixed)
  · rw [depolarizedPureState, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      trace_pureState, norm_ket, one_pow, Complex.ofReal_one, trace_maxMixed]
    push_cast
    ring

/-- Every pure state `|ψ⟩⟨ψ|` has trace distance at least `δ (1 - 1 / d)` from `ρ_δ`
(`main.tex` Eq. (474)–(478)). -/
theorem traceDistance_depolarizedPureState_pureState_ge {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    δ * (1 - (d : ℝ)⁻¹) ≤ traceDistance (depolarizedPureState d hd δ) (pureState ψ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P : Matrix (Fin d) (Fin d) ℂ := pureState ψ
  have hP_psd : P.PosSemidef := posSemidef_pureState ψ
  have hP2 : P * P = P := pureState_mul_self_of_norm_eq_one ψ hψ
  have hQ_psd : (1 - P).PosSemidef := by
    have hQ_herm : (1 - P).IsHermitian := isHermitian_one.sub hP_psd.isHermitian
    have hQ2 : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2]
      abel
    have heq : 1 - P = (1 - P)ᴴ * (1 - P) := by rw [hQ_herm.eq, hQ2]
    rw [heq]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  have htr0 : (P - depolarizedPureState d hd δ).trace = 0 := by
    rw [trace_sub, trace_pureState, hψ,
      (isDensityMatrix_depolarizedPureState hd hδ0 hδ1).trace_eq_one]
    simp
  have hbound := abs_re_trace_mul_le_half_traceNorm hP_psd hQ_psd htr0
  have htr_ket : (P * pureState (ket (⟨0, hd⟩ : Fin d))).trace.re = ‖ψ.ofLp ⟨0, hd⟩‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, Matrix.mul_apply, P, pureState_apply]
    have hterm : ∀ i : Fin d,
        (∑ j : Fin d, ψ.ofLp i * star (ψ.ofLp j) *
            ((ket (⟨0, hd⟩ : Fin d)).ofLp j * star ((ket (⟨0, hd⟩ : Fin d)).ofLp i))).re =
        if i = ⟨0, hd⟩ then ‖ψ.ofLp ⟨0, hd⟩‖ ^ 2 else 0 := by
      intro i
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · by_cases hi : i = ⟨0, hd⟩
        · subst hi
          simp only [↓reduceIte, ket_apply, star_one, mul_one]
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        · simp [ket_apply, hi]
      · intro j _ hj
        simp [ket_apply, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    simp
  have hcoord_le : ‖ψ.ofLp ⟨0, hd⟩‖ ^ 2 ≤ 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have hsingle : ‖ψ.ofLp ⟨0, hd⟩‖ ^ 2 ≤ ∑ i : Fin d, ‖ψ.ofLp i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin d => ‖ψ.ofLp i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ _)
    linarith
  have hP_max : P * maxMixed (Fin d) = (((d : ℝ)⁻¹ : ℝ) : ℂ) • P := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [maxMixed_apply]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [ite_eq_right hk, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, Fintype.card_fin]
    push_cast
    ring
  have htr_diff :
      (P * (P - depolarizedPureState d hd δ)).trace.re =
        1 - (1 - δ) * ‖ψ.ofLp ⟨0, hd⟩‖ ^ 2 - δ * (d : ℝ)⁻¹ := by
    rw [mul_sub, hP2, depolarizedPureState, mul_add, Matrix.mul_smul, Matrix.mul_smul, hP_max,
      trace_sub, trace_add, trace_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, trace_pureState, hψ]
    simp only [one_pow, Complex.ofReal_one, Complex.sub_re, Complex.add_re, Complex.one_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, htr_ket, mul_one]
    ring
  have hge_re : δ * (1 - (d : ℝ)⁻¹) ≤ (P * (P - depolarizedPureState d hd δ)).trace.re := by
    rw [htr_diff]
    nlinarith
  rw [traceDistance_comm]
  unfold traceDistance
  exact hge_re.trans ((le_abs_self _).trans hbound)

/-- The trace distance from `ρ_δ` to `|0⟩⟨0|` attains the exact minimum `δ (1 - 1 / d)`
(`main.tex` Eq. (474)–(478)). -/
theorem traceDistance_depolarizedPureState_ket_zero {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    traceDistance (depolarizedPureState d hd δ) (pureState (ket (⟨0, hd⟩ : Fin d))) =
      δ * (1 - (d : ℝ)⁻¹) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsub : depolarizedPureState d hd δ - pureState (ket (⟨0, hd⟩ : Fin d)) =
      (δ : ℂ) • (maxMixed (Fin d) - pureState (ket (⟨0, hd⟩ : Fin d))) := by
    ext i j
    simp only [depolarizedPureState, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  have htd : traceDistance (depolarizedPureState d hd δ) (pureState (ket (⟨0, hd⟩ : Fin d))) =
      δ * traceDistance (maxMixed (Fin d)) (pureState (ket (⟨0, hd⟩ : Fin d))) := by
    unfold traceDistance
    rw [hsub, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0,
      mul_div_assoc]
  rw [htd, traceDistance_maxMixed_pureState (norm_ket (⟨0, hd⟩ : Fin d)), Fintype.card_fin]

/-- Helper identity: `∑_{S ⊆ Fin n} (1 - δ)^{n - |S|} δ^{|S|} = 1`. -/
private theorem sum_pow_sub_mul_pow_card (n : ℕ) (δ : ℝ) :
    ∑ S : Finset (Fin n), (1 - δ) ^ (n - S.card) * δ ^ S.card = 1 := by
  have h := Finset.prod_add (fun _ : Fin n => δ) (fun _ : Fin n => 1 - δ) Finset.univ
  have hlhs : ∏ _i : Fin n, (δ + (1 - δ)) = 1 := by simp
  rw [hlhs] at h
  conv_rhs => rw [h]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const, Finset.prod_const]
  have hcard : (Finset.univ \ S).card = n - S.card := by
    have hsum := Finset.card_add_card_compl S
    have hsdiff : Finset.univ \ S = Sᶜ := by ext i; simp
    rw [hsdiff]
    rw [Fintype.card_fin] at hsum
    omega
  rw [hcard, mul_comm]

/-- Helper identity (`main.tex` Eq. (538)–(542)):
`∑_{S ⊆ Fin n} (1 - δ)^{n - |S|} δ^{|S|} |S| = n * δ`. -/
private theorem sum_pow_sub_mul_pow_card_mul_card (n : ℕ) (δ : ℝ) :
    ∑ S : Finset (Fin n), (1 - δ) ^ (n - S.card) * δ ^ S.card * (S.card : ℝ) = n * δ := by
  have hcard_eq : ∀ S : Finset (Fin n),
      (1 - δ) ^ (n - S.card) * δ ^ S.card * (S.card : ℝ) =
        ∑ i : Fin n, if i ∈ S then (1 - δ) ^ (n - S.card) * δ ^ S.card else 0 := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hcard_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (∑ S : Finset (Fin n), if i ∈ S then (1 - δ) ^ (n - S.card) * δ ^ S.card else 0) = δ := by
    intro i
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      let e : Finset (Fin m) ≃ {S : Finset (Fin (m + 1)) // i ∈ S} :=
        { toFun := fun T => ⟨insert i (T.map (Fin.succAboveEmb i)), Finset.mem_insert_self i _⟩
          invFun := fun S => Finset.univ.filter (fun j : Fin m => Fin.succAbove i j ∈ S.1)
          left_inv := fun T => by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_map, Fin.succAboveEmb_apply]
            have hne : Fin.succAbove i j ≠ i := Fin.succAbove_ne i j
            simp [hne, Fin.succAbove_right_injective.eq_iff]
          right_inv := fun S => by
            apply Subtype.ext
            ext k
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.succAboveEmb_apply]
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact S.2
              · exact hj
            · intro hk
              by_cases hki : k = i
              · exact Or.inl hki
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
                exact Or.inr ⟨j, hk, rfl⟩ }
      have hfilt :
          (∑ S : Finset (Fin (m + 1)),
              if i ∈ S then (1 - δ) ^ (m + 1 - S.card) * δ ^ S.card else 0) =
            ∑ S : {S : Finset (Fin (m + 1)) // i ∈ S},
              (1 - δ) ^ (m + 1 - S.1.card) * δ ^ S.1.card := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype (Finset.univ.filter fun S : Finset (Fin (m + 1)) => i ∈ S)
          (p := fun S : Finset (Fin (m + 1)) => i ∈ S) (fun _ => by simp)
          (fun S => (1 - δ) ^ (m + 1 - S.card) * δ ^ S.card)
      rw [hfilt, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      have hterm : ∀ T : Finset (Fin m),
          (1 - δ) ^ (m + 1 - (e T).1.card) * δ ^ (e T).1.card =
            δ * ((1 - δ) ^ (m - T.card) * δ ^ T.card) := by
        intro T
        have hnot : i ∉ T.map (Fin.succAboveEmb i) := by
          simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
          intro j _
          exact Fin.succAbove_ne i j
        have hcard : (e T).1.card = T.card + 1 := by
          change (insert i (T.map (Fin.succAboveEmb i))).card = T.card + 1
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
        rw [hcard, Nat.add_sub_add_right, pow_succ]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, sum_pow_sub_mul_pow_card, mul_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Proposition 3 bias bound (`prop:eps-dep-purity-LB`, `main.tex` Eq. (513)–(535))**:
for `1 ≤ d`, `0 ≤ δ ≤ 1`, any Haar probability measure `μ` on `U(d)`, and any PPT-BOTH effect `M`,
`‖tr(M (σ^(n) - 𝔼_U [(U ρ_δ Uᴴ)^{⊗ n}]))‖ ≤ n^2 δ / d`. -/
theorem pptBoth_eps_purity_bias_le {d n : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    [MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin d) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] {M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ}
    (hM : IsPPTBothEffect M) :
    ‖(M * (symState (Fin d) n -
        matrixIntegral μ (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          tensorPower n ((U : Matrix (Fin d) (Fin d) ℂ) * depolarizedPureState d hd δ *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)))).trace‖ ≤
      (n : ℝ) ^ 2 * δ / (d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let i₀ : Fin d := ⟨0, hd⟩
  have hconj_rho : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (U : Matrix (Fin d) (Fin d) ℂ) * depolarizedPureState d hd δ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ =
      ((1 - δ : ℝ) : ℂ) • pureState (haarPureState U i₀) + (δ : ℂ) • maxMixed (Fin d) := by
    intro U
    rw [depolarizedPureState, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, pureState_haarPureState_eq_conj,
      conj_unitary_maxMixed U.2]
  simp_rw [hconj_rho]
  rw [haar_average_depolarized_tensorPower i₀ μ n δ]
  have hsum1 : (∑ S : Finset (Fin n), (((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ)) = 1 := by
    have := sum_pow_sub_mul_pow_card n δ
    exact_mod_cast this
  have hdiff :
      symState (Fin d) n -
          ∑ S : Finset (Fin n),
            (((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ) • partialSymState (Fin d) S =
        ∑ S : Finset (Fin n),
          (((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ) •
            (symState (Fin d) n - partialSymState (Fin d) S) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
  rw [hdiff, Finset.mul_sum, trace_sum]
  have htri := norm_sum_le (Finset.univ : Finset (Finset (Fin n)))
    (fun S => (M * ((((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ) •
      (symState (Fin d) n - partialSymState (Fin d) S))).trace)
  refine htri.trans ?_
  have hterm : ∀ S : Finset (Fin n),
      ‖(M * ((((1 - δ) ^ (n - S.card) * δ ^ S.card : ℝ) : ℂ) •
          (symState (Fin d) n - partialSymState (Fin d) S))).trace‖ ≤
        (1 - δ) ^ (n - S.card) * δ ^ S.card * ((n : ℝ) * S.card / (d : ℝ)) := by
    intro S
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff_nn : 0 ≤ (1 - δ) ^ (n - S.card) * δ ^ S.card :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hδ0 _)
    rw [abs_of_nonneg hcoeff_nn]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq_tail S
    have hU : permOp (Fin d) n σ * (permOp (Fin d) n σ)ᴴ = 1 :=
      (mem_unitaryGroup_iff).mp (permOp_mem_unitaryGroup n σ)
    have hU' : (permOp (Fin d) n σ)ᴴ * permOp (Fin d) n σ = 1 :=
      (mem_unitaryGroup_iff').mp (permOp_mem_unitaryGroup n σ)
    let M' := permOp (Fin d) n σ * M * (permOp (Fin d) n σ)ᴴ
    have hM' : IsPPTBothEffect M' := hM.conj_permOp σ
    have htr_eq :
        (M * (symState (Fin d) n - partialSymState (Fin d) S)).trace =
          (M' * (symState (Fin d) n -
            tensorWithTail (Nat.sub_le n S.card) (symState (Fin d) (n - S.card))
              (maxMixed (Fin d)))).trace := by
      have hSle : S.card ≤ n := by
        have := Finset.card_le_univ S
        simpa [Fintype.card_fin] using this
      have hconj_S : permOp (Fin d) n σ * partialSymState (Fin d) S * (permOp (Fin d) n σ)ᴴ =
          tensorWithTail (Nat.sub_le n S.card) (symState (Fin d) (n - S.card))
            (maxMixed (Fin d)) := by
        rw [conj_permOp_partialSymState, hσ, partialSymState_tail_eq_tensorWithTail hSle]
      have hconj_diff :
          permOp (Fin d) n σ * (symState (Fin d) n - partialSymState (Fin d) S) *
              (permOp (Fin d) n σ)ᴴ =
            symState (Fin d) n -
              tensorWithTail (Nat.sub_le n S.card) (symState (Fin d) (n - S.card))
                (maxMixed (Fin d)) := by
        rw [mul_sub, sub_mul, conj_permOp_symState, hconj_S]
      rw [← hconj_diff]
      dsimp only [M']
      calc
        (M * (symState (Fin d) n - partialSymState (Fin d) S)).trace
            = (M * 1 * (symState (Fin d) n - partialSymState (Fin d) S) * 1).trace := by
                simp only [Matrix.mul_one]
        _ = (M * ((permOp (Fin d) n σ)ᴴ * permOp (Fin d) n σ) *
              (symState (Fin d) n - partialSymState (Fin d) S) *
              ((permOp (Fin d) n σ)ᴴ * permOp (Fin d) n σ)).trace := by
                rw [hU']
        _ = (permOp (Fin d) n σ * (M * ((permOp (Fin d) n σ)ᴴ * permOp (Fin d) n σ) *
              (symState (Fin d) n - partialSymState (Fin d) S) *
              (permOp (Fin d) n σ)ᴴ)).trace := by
                rw [← Matrix.mul_assoc _ _ (permOp (Fin d) n σ),
                  trace_mul_comm _ (permOp (Fin d) n σ)]
        _ = (permOp (Fin d) n σ * M * (permOp (Fin d) n σ)ᴴ *
              (permOp (Fin d) n σ * (symState (Fin d) n - partialSymState (Fin d) S) *
                (permOp (Fin d) n σ)ᴴ)).trace := by
                simp only [Matrix.mul_assoc]
    rw [htr_eq]
    refine (pptBoth_tail_depolarize_bias_le (Nat.sub_le n S.card) hM').trans ?_
    rw [Fintype.card_fin]
    have hSle : S.card ≤ n := by
      have := Finset.card_le_univ S
      simpa [Fintype.card_fin] using this
    rw [sum_Ico_sub_eq n S.card hSle]
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    have hnn : (0 : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) + 1) / 2 := by positivity
    linarith
  refine (Finset.sum_le_sum fun S _ => hterm S).trans ?_
  have hrw :
      (∑ S : Finset (Fin n),
          (1 - δ) ^ (n - S.card) * δ ^ S.card * ((n : ℝ) * S.card / (d : ℝ))) =
        ((n : ℝ) / (d : ℝ)) *
          ∑ S : Finset (Fin n), (1 - δ) ^ (n - S.card) * δ ^ S.card * (S.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hrw, sum_pow_sub_mul_pow_card_mul_card]
  ring_nf
  rfl

/-- **Proposition 3 (`prop:eps-dep-purity-LB`, `main.tex` lines 211–215, 463–546)**:
for every `d ≥ 2`, `0 < ε ≤ 1 - 1 / d`, and every PPT-BOTH `ε`-purity tester on `n` copies,
`√(d / (6 ε)) ≤ n` (in fact `√((d - 1) / (3 ε)) ≤ n`), so `n = Ω(√(d / ε))`. -/
theorem pptBoth_eps_purity_tester_sample_lower_bound {d n : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 - (d : ℝ)⁻¹) (P : POVM Bool (Fin n → Fin d))
    (hPPT : IsPPTBothPOVM P) (hT : IsPurityTester d n ε P) :
    Real.sqrt ((d : ℝ) / (6 * ε)) ≤ (n : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set δ : ℝ := ε / (1 - (d : ℝ)⁻¹)
  have h1d_pos : 0 < 1 - (d : ℝ)⁻¹ := by
    have : (1 : ℝ) - (d : ℝ)⁻¹ = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd_pos.ne']
    rw [this]
    positivity
  have hδ0 : 0 ≤ δ := div_nonneg hε0.le h1d_pos.le
  have hδ1 : δ ≤ 1 := (div_le_one h1d_pos).mpr hε1
  have hδ_eq : δ * (1 - (d : ℝ)⁻¹) = ε := div_mul_cancel₀ ε h1d_pos.ne'
  have hδ_le_2ε : δ ≤ 2 * ε := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (d : ℝ)⁻¹ := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hinv : (d : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) hd2
      linarith
    have hmul : δ * (1 / 2 : ℝ) ≤ ε := by
      calc
        δ * (1 / 2 : ℝ) ≤ δ * (1 - (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hhalf hδ0
        _ = ε := hδ_eq
    linarith
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  let μ := haarUnitary (Fin d)
  have _ : Measure.IsHaarMeasure μ := isHaarMeasure_haarUnitary (Fin d)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_haarUnitary (Fin d)
  let F : Matrix.unitaryGroup (Fin d) ℂ → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    fun U => tensorPower n ((U : Matrix (Fin d) (Fin d) ℂ) * depolarizedPureState d hd1 δ *
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ)
  have hF_int : ∀ x y, Integrable (fun U => F U x y) μ := by
    intro x y
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => F U x y) := by
      have hfun : (fun U : Matrix.unitaryGroup (Fin d) ℂ => F U x y) =
          fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            ∏ k : Fin n,
              (((1 - δ : ℝ) : ℂ) * ((U : Matrix (Fin d) (Fin d) ℂ) (x k) ⟨0, hd1⟩ *
                  star ((U : Matrix (Fin d) (Fin d) ℂ) (y k) ⟨0, hd1⟩)) +
                (δ : ℂ) * maxMixed (Fin d) (x k) (y k)) := by
        funext U
        simp only [F, tensorPower_apply]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hconj : (U : Matrix (Fin d) (Fin d) ℂ) * depolarizedPureState d hd1 δ *
            (U : Matrix (Fin d) (Fin d) ℂ)ᴴ =
            ((1 - δ : ℝ) : ℂ) • pureState (haarPureState U ⟨0, hd1⟩) +
              (δ : ℂ) • maxMixed (Fin d) := by
          rw [depolarizedPureState, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, pureState_haarPureState_eq_conj,
            conj_unitary_maxMixed U.2]
        rw [hconj, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
          smul_eq_mul, pureState_apply]
        simp_rw [haarPureState_apply]
      rw [hfun]
      refine continuous_finsetProd _ fun k _ => Continuous.add ?_ continuous_const
      refine Continuous.mul continuous_const (Continuous.mul ?_ ?_)
      · exact ((continuous_apply (⟨0, hd1⟩ : Fin d)).comp
          ((continuous_apply (x k)).comp continuous_subtype_val))
      · exact continuous_star.comp ((continuous_apply (⟨0, hd1⟩ : Fin d)).comp
          ((continuous_apply (y k)).comp continuous_subtype_val))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hacc : (2 / 3 : ℝ) ≤ P.densityProb (symState (Fin d) n) true :=
    hT.densityProb_symState_ge hd1
  have hrej_pt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (P.effect true * F U).trace.re ≤ (1 / 3 : ℝ) := by
    intro U
    have hρU : IsDensityMatrix ((U : Matrix (Fin d) (Fin d) ℂ) * depolarizedPureState d hd1 δ *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) :=
      (isDensityMatrix_depolarizedPureState hd1 hδ0 hδ1).conj_unitary U.2
    apply hT.reject_far _ hρU
    intro ψ hψ
    let ψ' : EuclideanSpace ℂ (Fin d) :=
      WithLp.toLp 2 ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ ψ.ofLp)
    have hψ'_norm : ‖ψ'‖ = 1 := by
      have hU' : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ ∈ unitaryGroup (Fin d) ℂ := by
        rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
        exact (mem_unitaryGroup_iff').mp U.2
      have h := (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU' ψ
      have heq : Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin d) (Fin d) ℂ)ᴴ ψ = ψ' := by
        ext i
        rfl
      rw [heq, hψ] at h
      exact h
    have hpure_conj : (U : Matrix (Fin d) (Fin d) ℂ) * pureState ψ' *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = pureState ψ := by
      have hUU : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
        (mem_unitaryGroup_iff).mp U.2
      have hvec : (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ ψ'.ofLp = ψ.ofLp := by
        change (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ ψ.ofLp) =
          ψ.ofLp
        rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      ext i j
      rw [pureState_apply, Matrix.mul_apply]
      have hleft : ∀ k, ((U : Matrix (Fin d) (Fin d) ℂ) * pureState ψ') i k =
          ψ.ofLp i * star (ψ'.ofLp k) := by
        intro k
        rw [Matrix.mul_apply]
        simp_rw [pureState_apply]
        calc
          ∑ a, (U : Matrix (Fin d) (Fin d) ℂ) i a * (ψ'.ofLp a * star (ψ'.ofLp k))
              = (∑ a, (U : Matrix (Fin d) (Fin d) ℂ) i a * ψ'.ofLp a) * star (ψ'.ofLp k) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => by ring
          _ = ((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ ψ'.ofLp) i * star (ψ'.ofLp k) := rfl
          _ = ψ.ofLp i * star (ψ'.ofLp k) := by rw [hvec]
      simp_rw [hleft, Matrix.conjTranspose_apply]
      calc
        ∑ k, ψ.ofLp i * star (ψ'.ofLp k) * star ((U : Matrix (Fin d) (Fin d) ℂ) j k)
            = ψ.ofLp i * star (∑ k, (U : Matrix (Fin d) (Fin d) ℂ) j k * ψ'.ofLp k) := by
                rw [star_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by
                  rw [star_mul]
                  ring
        _ = ψ.ofLp i * star (((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ ψ'.ofLp) j) := rfl
        _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hvec]
    rw [← hpure_conj, traceDistance_conj_unitary U.2, ← hδ_eq]
    exact traceDistance_depolarizedPureState_pureState_ge hd1 hδ0 hδ1 hψ'_norm
  have hrej : P.densityProb (matrixIntegral μ F) true ≤ (1 / 3 : ℝ) := by
    rw [POVM.densityProb, re_trace_mul_matrixIntegral (P.effect true) F hF_int]
    have hint_lhs : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (P.effect true * F U).trace.re) μ := by
      have hre : (fun U : Matrix.unitaryGroup (Fin d) ℂ => (P.effect true * F U).trace.re) =
          fun U => Complex.reCLM ((P.effect true * F U).trace) := rfl
      rw [hre]
      refine Complex.reCLM.integrable_comp ?_
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
        (hF_int y x).const_mul _
    have hmono := integral_mono hint_lhs (integrable_const (1 / 3 : ℝ)) hrej_pt
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have hbias_lb : (1 / 3 : ℝ) ≤
      ‖(P.effect true * (symState (Fin d) n - matrixIntegral μ F)).trace‖ := by
    have hre : (P.effect true * (symState (Fin d) n - matrixIntegral μ F)).trace.re =
        P.densityProb (symState (Fin d) n) true - P.densityProb (matrixIntegral μ F) true := by
      simp [POVM.densityProb, mul_sub, trace_sub]
    have hF_herm : (matrixIntegral μ F).IsHermitian := by
      ext x y
      rw [Matrix.conjTranspose_apply, matrixIntegral_apply, matrixIntegral_apply]
      have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, star (F U y x) = F U x y := by
        intro U
        have hU_herm : (F U).IsHermitian := isHermitian_tensorPower
          ((isDensityMatrix_depolarizedPureState hd1 hδ0 hδ1).conj_unitary
            U.2).posSemidef.isHermitian
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hU_herm.eq x) y
      rw [Complex.star_def, ← Complex.conjCLE_apply,
        ← ContinuousLinearEquiv.integral_comp_comm Complex.conjCLE]
      congr 1
      funext U
      simpa only [Complex.conjCLE_apply, ← Complex.star_def] using hpt U
    have hHerm : (symState (Fin d) n - matrixIntegral μ F).IsHermitian :=
      (isHermitian_symState n).sub hF_herm
    rw [norm_trace_mul_eq_abs_re_of_isHermitian (P.posSemidef true).isHermitian hHerm, hre]
    exact (by linarith : (1 / 3 : ℝ) ≤ _).trans (le_abs_self _)
  have hbias_ub := pptBoth_eps_purity_bias_le hd1 hδ0 hδ1 μ ((isPPTBothPOVM_iff P).mp hPPT)
  have hsq : (d : ℝ) / (6 * ε) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 / 3 : ℝ) ≤ (n : ℝ) ^ 2 * δ / (d : ℝ) := hbias_lb.trans hbias_ub
    have h2 : (1 / 3 : ℝ) * (d : ℝ) ≤ (n : ℝ) ^ 2 * δ := (le_div_iff₀ hd_pos).mp h1
    have h3 : (n : ℝ) ^ 2 * δ ≤ (n : ℝ) ^ 2 * (2 * ε) :=
      mul_le_mul_of_nonneg_left hδ_le_2ε (sq_nonneg _)
    have h4 : (d : ℝ) ≤ (n : ℝ) ^ 2 * (6 * ε) := by linarith
    exact (div_le_iff₀ (by positivity)).mpr h4
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, hsq⟩

end Papers.arxiv_2608_27217
