module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang, "An NPDo
   Approach for Tensor Block-Diagonalization", arXiv:2605.12932,
   https://arxiv.org/abs/2605.12932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12932.GaussSeidelConvergence
public import Papers.arxiv_2605_12932.LOCGConvergence

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Joint Intended-Domain 3-Mode Complex Multi-Block Witness

Intended-domain non-vacuity witness for *An NPDo Approach for Tensor Block-Diagonalization*
(`arXiv:2605.12932`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2605_12932`:

- `ptbd_three_mode_complex_multiBlock_witness`: explicit `3`-mode complex `4 × 4 × 4` tensor with
  `t = 2` diagonal blocks of sizes `(2, 1)` (`k_ℓ = 3 < 4 = n_ℓ`, non-scalar `2 × 2 × 2` leading
  block) jointly satisfying positive objective, full-rank scaled gradients `rank(ℋ_ℓ(P_*)) = k_ℓ`
  in every mode, alternating NPDo stationarity (`IsAltNPDoSeq`), LOCG sufficient ascent
  (`HasAccNPDoSufficientAscent`), isolated cluster point, global optimality, polar-KKT optimality,
  and first-order KKT optimality.

## Main declarations

* `Papers.arxiv_2605_12932.ptbd_three_mode_complex_multiBlock_witness`.

## Source correspondence

- `NPDo4TensorV2.tex` (`arXiv:2605.12932`), Problem
  `\eqref{eq:opt-PBTD}`, Theorem `\label{thm:cvg4SCF4NPDo-GS:PBTD}`, and Theorem
  `\label{thm:cvg4SCF4accNPDo-GS:PBTD}`.

## Formalization Notes

None (verified jointly consistent intended-domain witness).
-/

public section

namespace Papers.arxiv_2605_12932

open Filter Matrix Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

section IntendedDomainWitness

private lemma ptbdObj_le_tensorFrobNorm_sq {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ}
    {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {Q : FactorTuple 𝕜 n k} (hQ : Q ∈ stiefelTupleSet 𝕜 n k) :
    ptbdObj B b hk Q ≤ tensorFrobNorm B ^ 2 := by
  classical
  let D := blockDiag b hk (coreTensor B Q)
  let B_hat := Matrix.multilinearContract Q D
  have hQD : tensorFrobNorm B_hat ^ 2 = ptbdObj B b hk Q := by
    rw [ptbdObj_def, tensorFrobNorm_multilinearContract_of_isUnitaryCols
      (mem_stiefelTupleSet_iff.mp hQ) D]
  have hinner : ⟪WithLp.toLp 2 B_hat, WithLp.toLp 2 B⟫_𝕜 = ((ptbdObj B b hk Q : ℝ) : 𝕜) := by
    rw [inner_multilinearContract_eq, ← coreTensor_def, PiLp.inner_apply, ptbdObj_def,
      tensorFrobNorm_sq, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases h : ∃ s, IsInDiagBlock b hk s idx
    · simp only [D, blockDiag_apply_of_mem b hk _ h, RCLike.inner_apply]
      rw [RCLike.mul_conj, RCLike.ofReal_pow]
    · simp [D, blockDiag_apply_of_not_mem b hk _ h]
  have hsub : 0 ≤ ‖WithLp.toLp 2 (B - B_hat)‖ ^ 2 := sq_nonneg _
  rw [WithLp.toLp_sub, norm_sub_sq (𝕜 := 𝕜), inner_re_symm (𝕜 := 𝕜), hinner, RCLike.ofReal_re,
    ← tensorFrobNorm_def, ← tensorFrobNorm_def, hQD] at hsub
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Explicit 3-mode complex `4 × 4 × 4` tensor with `t = 2` blocks of sizes `b ℓ = ![2, 1]`
(`k ℓ = 3 < 4 = n ℓ` and non-scalar `2 × 2 × 2` block `b 0 0 = 2 > 1`) jointly satisfying positive
objective, `rank(ℋ_ℓ(P_star)) = k ℓ` in all modes, global optimality, polar-KKT and KKT
stationarity, alternating NPDo, LOCG sufficient ascent, and isolated cluster point. -/
theorem ptbd_three_mode_complex_multiBlock_witness :
    let n : Fin 3 → ℕ := fun _ ↦ 4
    let k : Fin 3 → ℕ := fun _ ↦ 3
    let b : Fin 3 → Fin 2 → ℕ := fun _ ↦ ![2, 1]
    let hk : ∀ ℓ : Fin 3, ∑ s : Fin 2, b ℓ s = k ℓ := fun _ ↦ by decide
    let T : ((ℓ : Fin 3) → Fin (k ℓ)) → ℂ :=
      fun α ↦ if α 0 = α 1 ∧ α 1 = α 2 then 1 else 0
    let P_star : FactorTuple ℂ n k := fun _ ↦ locgInitFactor ℂ (by decide : 3 ≤ 4)
    let B : ((ℓ : Fin 3) → Fin (n ℓ)) → ℂ := Matrix.multilinearContract P_star T
    let P : ℕ → FactorTuple ℂ n k := fun _ ↦ P_star
    b 0 0 = 2 ∧ (∀ ℓ : Fin 3, k ℓ < n ℓ) ∧ P_star ∈ stiefelTupleSet ℂ n k ∧
      ptbdObj B b hk P_star > 0 ∧
      (∀ ℓ : Fin 3, (ptbdScaledGrad B b hk P_star ℓ).rank = k ℓ) ∧
      IsAltNPDoSeq B b hk P ∧ HasAccNPDoSufficientAscent B b hk (by decide) 1 P ∧
      Metric.IsIsolatedClusterPt P P_star ∧
      IsMaxOn (ptbdObj B b hk) (stiefelTupleSet ℂ n k) P_star ∧
      IsPTBDPolarKKT B b hk P_star ∧ IsPTBDKKT B b hk P_star := by
  dsimp only
  let n : Fin 3 → ℕ := fun _ ↦ 4
  let k : Fin 3 → ℕ := fun _ ↦ 3
  let b : Fin 3 → Fin 2 → ℕ := fun _ ↦ ![2, 1]
  let hk : ∀ ℓ : Fin 3, ∑ s : Fin 2, b ℓ s = k ℓ := fun _ ↦ by decide
  let T : (Fin 3 → Fin 3) → ℂ := fun α ↦ if α 0 = α 1 ∧ α 1 = α 2 then 1 else 0
  let P_star : FactorTuple ℂ n k := fun _ ↦ locgInitFactor ℂ (by decide : 3 ≤ 4)
  let B : (Fin 3 → Fin 4) → ℂ := Matrix.multilinearContract P_star T
  let P : ℕ → FactorTuple ℂ n k := fun _ ↦ P_star
  have hP_star : P_star ∈ stiefelTupleSet ℂ n k :=
    mem_stiefelTupleSet_iff.mpr fun _ ↦ isUnitaryCols_locgInitFactor ℂ _
  have hboff : ∀ (d : Fin 3) (s : Fin 2), blockOffset (b d) s = if s = 0 then 0 else 2 := by
    intro d s; fin_cases s
    · exact blockOffset_zero _
    · rw [blockOffset_def]
      have hflt : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
      change ∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)), b d j = 2
      rw [hflt, Finset.sum_singleton]; rfl
  have hcore : coreTensor B P_star = T := by
    rw [coreTensor_def, Matrix.multilinearContract_multilinearContract,
      show (fun ℓ ↦ (P_star ℓ)ᴴ * P_star ℓ) = fun _ ↦ 1 from
        funext fun ℓ ↦ Matrix.isUnitaryCols_iff.mp (mem_stiefelTupleSet_iff.mp hP_star ℓ),
      Matrix.multilinearContract_one]
  have hbdiag_eq : blockDiag b hk T = T := by
    ext α
    by_cases hm : ∃ s, IsInDiagBlock b hk s α
    · exact blockDiag_apply_of_mem b hk T hm
    · rw [blockDiag_apply_of_not_mem b hk T hm]
      by_contra hne
      have hα : α 0 = α 1 ∧ α 1 = α 2 := by
        by_cases h : α 0 = α 1 ∧ α 1 = α 2
        · exact h
        · exfalso; apply hne; simp [T, h]
      apply hm
      by_cases hlt : (α 0).1 < 2
      · refine ⟨0, (isInDiagBlock_iff b hk 0 α).mpr fun ℓ ↦ ⟨⟨(α 0).1, hlt⟩, Fin.ext ?_⟩⟩
        rw [blockEmbed_val, hboff ℓ 0]; fin_cases ℓ <;> simp [← hα.1, ← hα.2]
      · have h2 : (α 0).1 = 2 := by
          have hlt3 : (α 0).1 < 3 := (α 0).2
          omega
        refine ⟨1, (isInDiagBlock_iff b hk 1 α).mpr fun ℓ ↦ ⟨⟨0, by decide⟩, Fin.ext ?_⟩⟩
        rw [blockEmbed_val, hboff ℓ 1]; fin_cases ℓ <;> simp [← hα.1, ← hα.2, h2]
  have hT_sq : tensorFrobNorm T ^ 2 = 3 := by
    rw [tensorFrobNorm_sq]
    let d0 : Fin 3 → Fin 3 := fun _ ↦ 0
    let d1 : Fin 3 → Fin 3 := fun _ ↦ 1
    let d2 : Fin 3 → Fin 3 := fun _ ↦ 2
    have hsupp : ∀ α : Fin 3 → Fin 3,
        ‖T α‖ ^ 2 = if α = d0 ∨ α = d1 ∨ α = d2 then 1 else 0 := fun α ↦ by
      by_cases h : α 0 = α 1 ∧ α 1 = α 2
      · have hmem : α = d0 ∨ α = d1 ∨ α = d2 := by
          have hv := (α 0).2; interval_cases h0 : (α 0).1
          · left; ext ℓ; fin_cases ℓ <;> simp [d0, ← h.1, ← h.2, h0]
          · right; left; ext ℓ; fin_cases ℓ <;> simp [d1, ← h.1, ← h.2, h0]
          · right; right; ext ℓ; fin_cases ℓ <;> simp [d2, ← h.1, ← h.2, h0]
        simp [T, h, hmem]
      · have hnot : ¬ (α = d0 ∨ α = d1 ∨ α = d2) := by
          rintro (rfl | rfl | rfl) <;> simp [d0, d1, d2] at h
        simp [T, h, hnot]
    simp_rw [hsupp]
    have h01 : d0 ≠ d1 := fun h ↦ by have := congrFun h 0; simp [d0, d1] at this
    have h02 : d0 ≠ d2 := fun h ↦ by have := congrFun h 0; simp [d0, d2] at this
    have h12 : d1 ≠ d2 := fun h ↦ by have := congrFun h 0; simp [d1, d2] at this
    rw [← Finset.sum_filter, show (Finset.univ.filter fun α ↦ α = d0 ∨ α = d1 ∨ α = d2) =
      {d0, d1, d2} by ext; simp]
    simp [h01, h02, h12]
  have hobj_star : ptbdObj B b hk P_star = 3 := by rw [ptbdObj_def, hcore, hbdiag_eq, hT_sq]
  have hmax : IsMaxOn (ptbdObj B b hk) (stiefelTupleSet ℂ n k) P_star := fun Q hQ ↦ by
    change ptbdObj B b hk Q ≤ ptbdObj B b hk P_star
    rw [hobj_star, ← hT_sq,
      ← tensorFrobNorm_multilinearContract_of_isUnitaryCols (mem_stiefelTupleSet_iff.mp hP_star) T]
    exact ptbdObj_le_tensorFrobNorm_sq B b hk hQ
  have hB_val : ∀ θ : Fin 3 → Fin 4,
      B θ = if (θ 0).1 = (θ 1).1 ∧ (θ 1).1 = (θ 2).1 ∧ (θ 0).1 < 3 then 1 else 0 := fun θ ↦ by
    change Matrix.multilinearContract P_star T θ = _; rw [Matrix.multilinearContract_apply]
    by_cases hlt3 : (θ 0).1 < 3 ∧ (θ 1).1 < 3 ∧ (θ 2).1 < 3
    · let α₀ : Fin 3 → Fin 3 := fun d ↦ ⟨(θ d).1, by
        rcases hlt3 with ⟨h0, h1, h2⟩; fin_cases d <;> assumption⟩
      rw [Finset.sum_eq_single α₀]
      · have hp1 : (∏ d : Fin 3, P_star d (θ d) (α₀ d)) = 1 :=
          Finset.prod_eq_one fun d _ ↦ by simp [P_star, locgInitFactor_apply, α₀]
        rw [hp1, one_mul]; simp [T, α₀, Fin.ext_iff, hlt3.1]
      · intro α _ hne
        have hex : ∃ d : Fin 3, P_star d (θ d) (α d) = 0 := by
          by_contra hall; push Not at hall; apply hne; ext d
          have hd := hall d; simp only [P_star, locgInitFactor_apply, Fin.ext_iff] at hd
          by_cases hdeq : (θ d).1 = (α d).1
          · exact hdeq.symm
          · simp [hdeq] at hd
        obtain ⟨d, hd0⟩ := hex; rw [Finset.prod_eq_zero (Finset.mem_univ d) hd0, zero_mul]
      · intro h; exact (h (Finset.mem_univ α₀)).elim
    · rw [Finset.sum_eq_zero fun α _ ↦ ?_]
      · have hf : ¬ ((θ 0).1 = (θ 1).1 ∧ (θ 1).1 = (θ 2).1 ∧ (θ 0).1 < 3) :=
          fun ⟨h01, h12, h0⟩ ↦ hlt3 ⟨h0, h01 ▸ h0, h12 ▸ h01 ▸ h0⟩
        simp [hf]
      · by_cases hT0 : α 0 = α 1 ∧ α 1 = α 2
        · have hex : ∃ d : Fin 3, ¬ (θ d).1 < 3 := by
            by_contra hall; push Not at hall; exact hlt3 ⟨hall 0, hall 1, hall 2⟩
          obtain ⟨d, hd3⟩ := hex
          have hd0 : P_star d (θ d) (α d) = 0 := by
            have hlt : (α d).1 < 3 := (α d).2
            have hne : (θ d).1 ≠ (α d).1 := by omega
            simp [P_star, locgInitFactor_apply, Fin.ext_iff, hne]
          rw [Finset.prod_eq_zero (Finset.mem_univ d) hd0, zero_mul]
        · simp [T, hT0]
  have hgrad_eq : ∀ ℓ : Fin 3, ptbdScaledGrad B b hk P_star ℓ = P_star ℓ := fun ℓ ↦ by
    have hC : ∀ (s : Fin 2) (i : Fin 4) (rest : (j : {j : Fin 3 // j ≠ ℓ}) → Fin (b j.1 s)),
        complModeUnfold B b hk P_star ℓ s i rest =
          if ∃ r : Fin (b ℓ s), i.1 = (blockEmbed (b ℓ) (hk ℓ) s r).1 ∧
              ∀ j : {j : Fin 3 // j ≠ ℓ}, (rest j).1 = r.1
          then 1 else 0 := fun s i rest ↦ by
      rw [complModeUnfold_apply]
      let θ₀ : (j : {j : Fin 3 // j ≠ ℓ}) → Fin 4 := fun j ↦
        Fin.castLE (by decide : 3 ≤ 4) (blockEmbed (b j.1) (hk j.1) s (rest j))
      rw [Finset.sum_eq_single θ₀]
      · have hp1 : (∏ j : {j : Fin 3 // j ≠ ℓ},
            star (colBlock (b j.1) (hk j.1) (P_star j.1) s (θ₀ j) (rest j))) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simp [colBlock_apply, P_star, locgInitFactor_apply, θ₀]
        rw [hp1, one_mul, hB_val]
        let idx : (d : Fin 3) → Fin (n d) := fun d ↦ if h : d = ℓ then h ▸ i else θ₀ ⟨d, h⟩
        have hidx_ne : ∀ (d : Fin 3) (hd : d ≠ ℓ),
            (idx d).1 = (if s = 0 then 0 else 2) + (rest ⟨d, hd⟩).1 := fun d hd ↦ by
          simp [idx, hd, θ₀, blockEmbed_val, hboff]
        have hidx_same : (idx ℓ).1 = i.1 := by simp [idx]
        by_cases hex : ∃ r : Fin (b ℓ s), i.1 = (blockEmbed (b ℓ) (hk ℓ) s r).1 ∧
            ∀ j : {j : Fin 3 // j ≠ ℓ}, (rest j).1 = r.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hex).elim]
          obtain ⟨r, hi_eq, hrest_eq⟩ := hex
          have hr_lt : (if s = 0 then 0 else 2) + r.1 < 3 := by
            have hr2 : r.1 < (![2, 1] : Fin 2 → ℕ) s := r.2
            fin_cases s <;> simp at hr2 ⊢ <;> omega
          have hall_eq : ∀ d : Fin 3, (idx d).1 = (if s = 0 then 0 else 2) + r.1 := fun d ↦ by
            by_cases hd : d = ℓ
            · rw [hd, hidx_same, hi_eq, blockEmbed_val, hboff ℓ s]
            · rw [hidx_ne d hd, hrest_eq ⟨d, hd⟩]
          have h0_eq := hall_eq 0
          have h1_eq := hall_eq 1
          have h2_eq := hall_eq 2
          have hcond : (idx 0).1 = (idx 1).1 ∧ (idx 1).1 = (idx 2).1 ∧ (idx 0).1 < 3 :=
            ⟨h0_eq.trans h1_eq.symm, h1_eq.trans h2_eq.symm, h0_eq ▸ hr_lt⟩
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hex h).elim]
          refine ite_eq_right_iff.mpr fun ⟨h01, h12, _⟩ ↦ (hex ?_).elim
          have hall012 : (idx 0).1 = (idx 1).1 ∧ (idx 1).1 = (idx 2).1 := ⟨h01, h12⟩
          let j₁ : {j : Fin 3 // j ≠ ℓ} :=
            if h0 : (0 : Fin 3) = ℓ then ⟨1, by intro h; rw [← h0] at h; exact absurd h (by decide)⟩
            else ⟨0, h0⟩
          have hj₁_eq : (idx ℓ).1 = (idx j₁.1).1 := by
            fin_cases ℓ
            · simp [j₁, hall012.1]
            · simp [j₁, hall012.1]
            · simp [j₁, hall012.1.trans hall012.2]
          have hi_val : i.1 = (if s = 0 then 0 else 2) + (rest j₁).1 := by
            rw [← hidx_same, hj₁_eq, hidx_ne j₁.1 j₁.2]
          have hj₁_lt : (rest j₁).1 < b ℓ s := (rest j₁).2
          refine ⟨⟨(rest j₁).1, hj₁_lt⟩, by rw [hi_val, blockEmbed_val, hboff ℓ s], fun j ↦ ?_⟩
          have hj_eq : (idx j.1).1 = (idx j₁.1).1 := by
            rcases j with ⟨jv, hjv⟩
            have h01' : (idx 0).1 = (idx 1).1 := hall012.1
            have h12' : (idx 1).1 = (idx 2).1 := hall012.2
            have h02' : (idx 0).1 = (idx 2).1 := h01'.trans h12'
            fin_cases jv <;> fin_cases ℓ <;>
              first
              | exact absurd rfl hjv
              | exact rfl
              | exact h01'.symm
              | exact h12'.symm
              | exact h02'.symm
          rw [hidx_ne j.1 j.2, hidx_ne j₁.1 j₁.2] at hj_eq
          exact Nat.add_left_cancel hj_eq
      · intro θ _ hne
        have hex : ∃ j : {j : Fin 3 // j ≠ ℓ},
            star (colBlock (b j.1) (hk j.1) (P_star j.1) s (θ j) (rest j)) = 0 := by
          by_contra hall; push Not at hall; apply hne; ext j
          have hj := hall j; simp only [colBlock_apply, P_star, locgInitFactor_apply] at hj
          by_cases heq : θ j = θ₀ j
          · exact congrArg Fin.val heq
          · have hval : (θ j).1 ≠ (θ₀ j).1 := fun hv ↦ heq (Fin.ext hv)
            simp only [θ₀, Fin.val_castLE] at hval
            have hj' : (if θ j = Fin.castLE (by decide : 3 ≤ 4)
                  (blockEmbed (b j.1) (hk j.1) s (rest j)) then (1 : ℂ) else 0) ≠ 0 := by
              simpa using hj
            by_cases heq' : θ j = Fin.castLE (by decide : 3 ≤ 4)
                (blockEmbed (b j.1) (hk j.1) s (rest j))
            · exact absurd (congrArg Fin.val heq') hval
            · simp [heq'] at hj'
        obtain ⟨j, hj0⟩ := hex; rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, zero_mul]
      · intro h; exact (h (Finset.mem_univ θ₀)).elim
    have hgram_block : ∀ s : Fin 2,
        modeGram B b hk P_star ℓ s * colBlock (b ℓ) (hk ℓ) (P_star ℓ) s =
          colBlock (b ℓ) (hk ℓ) (P_star ℓ) s := fun s ↦ by
      ext i r; rw [Matrix.mul_apply, colBlock_apply]
      simp only [modeGram_def, Matrix.mul_apply, conjTranspose_apply, colBlock_apply,
        P_star, locgInitFactor_apply]
      let i_r : Fin 4 := Fin.castLE (by decide : 3 ≤ 4) (blockEmbed (b ℓ) (hk ℓ) s r)
      rw [Finset.sum_eq_single i_r (fun i' _ hi' ↦ by simp [i_r, hi'])
        (fun h ↦ (h (Finset.mem_univ i_r)).elim)]
      simp only [i_r, ↓reduceIte, mul_one]
      let rest_r : (j : {j : Fin 3 // j ≠ ℓ}) → Fin (b j.1 s) := fun _ ↦ ⟨r.1, r.2⟩
      rw [Finset.sum_eq_single rest_r]
      · rw [hC s i rest_r, hC s i_r rest_r]
        have hir : ∃ r' : Fin (b ℓ s), i_r.1 = (blockEmbed (b ℓ) (hk ℓ) s r').1 ∧
            ∀ j : {j : Fin 3 // j ≠ ℓ}, (rest_r j).1 = r'.1 := ⟨r, rfl, fun _ ↦ rfl⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hir).elim, star_one, mul_one]
        by_cases hi : i = i_r
        · subst hi
          rw [ite_eq_left_iff.mpr fun h ↦ (h hir).elim]
          simp [i_r]
        · have hnot : ¬ ∃ r' : Fin (b ℓ s), i.1 = (blockEmbed (b ℓ) (hk ℓ) s r').1 ∧
              ∀ j : {j : Fin 3 // j ≠ ℓ}, (rest_r j).1 = r'.1 := by
            rintro ⟨r', hi_eq, hrest⟩
            let j₀ : {j : Fin 3 // j ≠ ℓ} :=
              if h0 : (0 : Fin 3) = ℓ then
                ⟨1, by intro h; rw [← h0] at h; exact absurd h (by decide)⟩
              else ⟨0, h0⟩
            have hr_eq : r' = r := Fin.ext (hrest j₀).symm
            subst hr_eq; exact hi (Fin.ext hi_eq)
          have hne_i : i ≠ Fin.castLE (by decide : 3 ≤ 4) (blockEmbed (b ℓ) (hk ℓ) s r) := hi
          rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim,
            ite_eq_right_iff.mpr fun hc ↦ (hne_i hc).elim]
      · intro rest _ hne; rw [hC s i_r rest]
        have hnot : ¬ ∃ r' : Fin (b ℓ s), i_r.1 = (blockEmbed (b ℓ) (hk ℓ) s r').1 ∧
            ∀ j : {j : Fin 3 // j ≠ ℓ}, (rest j).1 = r'.1 := by
          rintro ⟨r', hi_eq, hrest⟩
          have hr_eq : r' = r := (blockEmbed (b ℓ) (hk ℓ) s).injective (Fin.ext hi_eq.symm)
          subst hr_eq; exact hne (funext fun j ↦ Fin.ext (hrest j))
        rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim, star_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ rest_r)).elim
    rw [ptbdScaledGrad_def]; simp_rw [hgram_block]
    exact sum_colBlock_mul_conjTranspose (b ℓ) (hk ℓ) (P_star ℓ)
  have hpol : IsPTBDPolarKKT B b hk P_star := (isPTBDPolarKKT_iff B b hk P_star).mpr fun ℓ ↦ by
    rw [hgrad_eq ℓ]
    exact ⟨mem_stiefelTupleSet_iff.mp hP_star ℓ, 1, Matrix.PosSemidef.one, (Matrix.mul_one _).symm⟩
  have hrank : ∀ ℓ : Fin 3, (ptbdScaledGrad B b hk P_star ℓ).rank = k ℓ := fun ℓ ↦ by
    rw [hgrad_eq ℓ, Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hU := mem_stiefelTupleSet_iff.mp hP_star ℓ
    have hinj : Function.Injective (P_star ℓ).toEuclideanLin := fun x y hxy ↦ by
      have h0 : ‖(P_star ℓ).toEuclideanLin (x - y)‖ = 0 := by
        rw [map_sub, hxy, sub_self, norm_zero]
      rw [hU.norm_toEuclideanLin] at h0; exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, Fintype.card_fin]
  have halt : IsAltNPDoSeq B b hk P := (isAltNPDoSeq_iff B b hk P).mpr ⟨hP_star, fun j ↦ fun ℓ ↦ by
    rw [show gsIntermTuple (P j) (P (j + 1)) ℓ = P_star by ext d; simp [gsIntermTuple_apply, P]]
    exact (isPTBDPolarKKT_iff B b hk P_star).mp hpol ℓ⟩
  have hasc : HasAccNPDoSufficientAscent B b hk (by decide) 1 P :=
    (hasAccNPDoSufficientAscent_iff B b hk (by decide) 1 P).mpr ⟨fun _ ↦ hP_star, fun _ ↦ by
      simp [P, (accNPDoMaxGap_eq_zero_iff B b hk (by decide) hP_star).mpr hpol]⟩
  exact ⟨rfl, fun _ ↦ by decide, hP_star, by rw [hobj_star]; norm_num, hrank, halt, hasc,
    Metric.isIsolatedClusterPt_of_tendsto tendsto_const_nhds, hmax, hpol, hpol.isPTBDKKT⟩

end IntendedDomainWitness

end Papers.arxiv_2605_12932
