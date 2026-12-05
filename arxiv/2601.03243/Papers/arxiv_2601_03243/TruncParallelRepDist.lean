module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.TruncParallelRepTest
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balls-into-Bins Distance Bound (Truncated Parallel Repetition, Part 2)

Formalizes Claim `clm:thm:parallel_rep_trunc_2` of `arXiv:2601.03243` (§C.1), bounding the $\ell_2$
distance between $|\rho_x\rangle$ and $|W_x\rangle^{\otimes m}$ via an exponential Markov bound.

## Main results

* `Papers.arxiv_2601_03243.norm_sq_rhoState_sub_wPhaseTensor_le`: explicit MGF distance bound.
* `Papers.arxiv_2601_03243.clm_parallel_rep_trunc_2`: Claim `clm:thm:parallel_rep_trunc_2`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-! ### Claim `clm:thm:parallel_rep_trunc_2`: Balls-into-Bins $\ell_2$ Distance Bound -/

/-- Explicit MGF / balls-into-bins $\ell_2$ distance bound between `|ρ_x⟩` and `|W_x⟩^{⊗ m}`:
`‖rhoState t m x - wPhaseTensor m x‖^2 ≤ 4 * n * exp ((e - 1) * (m / n) - t)`. -/
theorem norm_sq_rhoState_sub_wPhaseTensor_le {n m t : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    ‖rhoState t m x - wPhaseTensor m x‖ ^ 2 ≤
      4 * (n : ℝ) * Real.exp ((Real.exp 1 - 1) * ((m : ℝ) / (n : ℝ)) - (t : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  let diffCoeff (a : Fin m → Fin n) : ℂ :=
    (∏ i : Fin n, if x i && truncParity t m (matRow (matOfSeq a) i) then (-1 : ℂ) else 1) -
    (∏ j : Fin m, if x (a j) then (-1 : ℂ) else 1)
  have hdiff_eq : rhoState t m x - wPhaseTensor m x =
      ((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
        ∑ a : Fin m → Fin n, diffCoeff a • ket (matOfSeq a) := by
    dsimp only [diffCoeff]
    rw [rhoState_eq_smul_sum, wPhaseTensor_eq_smul_sum]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => by rw [sub_smul]
  -- If every row has weight `≤ t`, then `diffCoeff a = 0`:
  have hdiff_zero : ∀ a : Fin m → Fin n,
      (∀ i : Fin n, #(Finset.univ.filter fun j : Fin m => a j = i) ≤ t) →
      diffCoeff a = 0 := by
    intro a hle
    dsimp only [diffCoeff]
    rw [prod_phase_eq_prod_rows x a, sub_eq_zero]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hwt : weight (matRow (matOfSeq a) i) ≤ t := by rw [weight_matRow_matOfSeq]; exact hle i
    simp [truncParity_eq_and, hwt]
  have hdiff_norm_le : ∀ a : Fin m → Fin n, ‖diffCoeff a‖ ≤ 2 := fun a => by
    dsimp only [diffCoeff]
    have h1 : ‖∏ i : Fin n, if x i && truncParity t m (matRow (matOfSeq a) i)
        then (-1 : ℂ) else 1‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => by
        cases x i && truncParity t m (matRow (matOfSeq a) i) <;> simp
    have h2 : ‖∏ j : Fin m, if x (a j) then (-1 : ℂ) else 1‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ => by cases x (a j) <;> simp
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, h2]; norm_num
  -- Sum squared norms over `z : BitString (m * n)`:
  let Bad : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun a => ∃ i : Fin n, t < #(Finset.univ.filter fun j : Fin m => a j = i)
  have hnorm_sq_le : ‖rhoState t m x - wPhaseTensor m x‖ ^ 2 ≤
      4 * (#Bad : ℝ) / (n : ℝ) ^ m := by
    rw [hdiff_eq, EuclideanSpace.norm_sq_eq]
    have hval : ∀ z : Fin (m * n) → Bool,
        ‖(((Real.sqrt ((n : ℝ) ^ m) : ℂ)⁻¹) •
          ∑ a : Fin m → Fin n, diffCoeff a • ket (matOfSeq a)).ofLp z‖ ^ 2 =
        if h : ∃ a : Fin m → Fin n, z = matOfSeq a then
          ((n : ℝ) ^ m)⁻¹ * ‖diffCoeff h.choose‖ ^ 2
        else 0 := by
      intro z
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        ket_apply]
      by_cases h : ∃ a : Fin m → Fin n, z = matOfSeq a
      · obtain ⟨a, rfl⟩ := h
        have hch : (⟨a, rfl⟩ : ∃ b : Fin m → Fin n, matOfSeq a = matOfSeq b).choose = a :=
          (matOfSeq_injective (⟨a, rfl⟩ : ∃ b, matOfSeq a = matOfSeq b).choose_spec).symm
        rw [dite_eq_left ⟨a, rfl⟩, hch, Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hnm_pos.le]
        · intro b _ hba
          simp [show matOfSeq a ≠ matOfSeq b from fun heq => hba (matOfSeq_injective heq).symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dite_eq_right h]
        have h0 : ∑ a : Fin m → Fin n, diffCoeff a * (if z = matOfSeq a then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [show z ≠ matOfSeq a from fun heq => h ⟨a, heq⟩]
        rw [h0, mul_zero, norm_zero, zero_pow two_ne_zero]
    simp_rw [hval]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : Fin (m * n) → Bool => ∃ a : Fin m → Fin n, z = matOfSeq a)]
    have hzero : ∑ z ∈ Finset.univ.filter (fun z : Fin (m * n) → Bool =>
          ¬∃ a : Fin m → Fin n, z = matOfSeq a),
        (if h : ∃ a : Fin m → Fin n, z = matOfSeq a then
          ((n : ℝ) ^ m)⁻¹ * ‖diffCoeff h.choose‖ ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun z hz => dite_eq_right (Finset.mem_filter.mp hz).2
    rw [hzero, add_zero]
    have hbij : ∑ z ∈ Finset.univ.filter (fun z : Fin (m * n) → Bool =>
          ∃ a : Fin m → Fin n, z = matOfSeq a),
          (if h : ∃ a : Fin m → Fin n, z = matOfSeq a then
            ((n : ℝ) ^ m)⁻¹ * ‖diffCoeff h.choose‖ ^ 2 else 0) =
        ∑ a : Fin m → Fin n, ((n : ℝ) ^ m)⁻¹ * ‖diffCoeff a‖ ^ 2 := by
      refine Finset.sum_bij (fun z hz => (Finset.mem_filter.mp hz).2.choose)
        (fun _ _ => Finset.mem_univ _)
        (fun z₁ hz₁ z₂ hz₂ h => by
          rw [(Finset.mem_filter.mp hz₁).2.choose_spec,
            (Finset.mem_filter.mp hz₂).2.choose_spec, h])
        (fun a _ => by
          have hmem : matOfSeq a ∈ Finset.univ.filter (fun z : Fin (m * n) → Bool =>
              ∃ b : Fin m → Fin n, z = matOfSeq b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩
          exact ⟨matOfSeq a, hmem,
            (matOfSeq_injective (Finset.mem_filter.mp hmem).2.choose_spec).symm⟩)
        (fun z hz => by simp [(Finset.mem_filter.mp hz).2])
    rw [hbij, ← Finset.mul_sum]
    have hsum_le : ∑ a : Fin m → Fin n, ‖diffCoeff a‖ ^ 2 ≤ 4 * (#Bad : ℝ) := by
      calc ∑ a : Fin m → Fin n, ‖diffCoeff a‖ ^ 2
          ≤ ∑ a : Fin m → Fin n, (if a ∈ Bad then (4 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun a _ => ?_
            by_cases ha : a ∈ Bad
            · rw [ite_eq_left ha]
              have := hdiff_norm_le a; nlinarith [norm_nonneg (diffCoeff a)]
            · rw [ite_eq_right ha]
              have hall : ∀ i : Fin n, #(Finset.univ.filter fun j : Fin m => a j = i) ≤ t := by
                intro i; by_contra hgt
                exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, by omega⟩⟩)
              rw [hdiff_zero a hall, norm_zero, zero_pow two_ne_zero]
        _ = 4 * (#Bad : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
              Finset.filter_mem_eq_inter, Finset.univ_inter]; ring
    calc ((n : ℝ) ^ m)⁻¹ * ∑ a : Fin m → Fin n, ‖diffCoeff a‖ ^ 2
        ≤ ((n : ℝ) ^ m)⁻¹ * (4 * (#Bad : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * (#Bad : ℝ) / (n : ℝ) ^ m := by ring
  -- Union bound over `i : Fin n` + symmetry via `Equiv.swap i 0`:
  let BadAt (i : Fin n) : Finset (Fin m → Fin n) :=
    Finset.univ.filter fun a => t < #(Finset.univ.filter fun j : Fin m => a j = i)
  have hBad_sub : Bad ⊆ Finset.univ.biUnion BadAt := by
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hi⟩⟩
  have hBadAt_eq : ∀ i : Fin n, #(BadAt i) = #(BadAt ⟨0, hn⟩) := fun i => by
    let σ := Equiv.swap i ⟨0, hn⟩
    refine Finset.card_bij (fun a _ => σ ∘ a)
      (fun a ha => by
        rw [Finset.mem_filter] at ha ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hflt : (Finset.univ.filter fun j : Fin m => (σ ∘ a) j = ⟨0, hn⟩) =
            Finset.univ.filter fun j : Fin m => a j = i := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          constructor
          · intro h; have := congrArg σ h; simpa [σ] using this
          · intro h; simp [σ, h]
        rw [hflt]; exact ha.2)
      (fun a₁ _ a₂ _ h => funext fun j => σ.injective (congrFun h j))
      (fun b hb => ⟨σ ∘ b, by
        rw [Finset.mem_filter] at hb ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hflt : (Finset.univ.filter fun j : Fin m => (σ ∘ b) j = i) =
            Finset.univ.filter fun j : Fin m => b j = ⟨0, hn⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          constructor
          · intro h; have := congrArg σ h; simpa [σ] using this
          · intro h; simp [σ, h]
        rw [hflt]; exact hb.2, funext fun j => by simp [σ]⟩)
  have hBad_card : (#Bad : ℝ) ≤ (n : ℝ) * (#(BadAt ⟨0, hn⟩) : ℝ) := by
    have h1 : #Bad ≤ ∑ i : Fin n, #(BadAt i) :=
      (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    simp_rw [hBadAt_eq] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact_mod_cast h1
  -- Exponential Markov bound for `BadAt 0` with parameter `λ = 1`:
  have hMarkov : (#(BadAt ⟨0, hn⟩) : ℝ) / (n : ℝ) ^ m ≤
      Real.exp ((Real.exp 1 - 1) * ((m : ℝ) / (n : ℝ)) - (t : ℝ)) := by
    let cnt (a : Fin m → Fin n) : ℕ := #(Finset.univ.filter fun j : Fin m => a j = ⟨0, hn⟩)
    have h1 : (#(BadAt ⟨0, hn⟩) : ℝ) * Real.exp (t : ℝ) ≤
        ∑ a : Fin m → Fin n, Real.exp (cnt a : ℝ) := by
      calc (#(BadAt ⟨0, hn⟩) : ℝ) * Real.exp (t : ℝ)
          = ∑ _a ∈ BadAt ⟨0, hn⟩, Real.exp (t : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ BadAt ⟨0, hn⟩, Real.exp (cnt a : ℝ) := by
            refine Finset.sum_le_sum fun a ha => Real.exp_le_exp.mpr ?_
            have hlt := (Finset.mem_filter.mp ha).2
            dsimp only [cnt]
            exact_mod_cast (by omega : t ≤ #(Finset.univ.filter fun j : Fin m => a j = ⟨0, hn⟩))
        _ ≤ ∑ a : Fin m → Fin n, Real.exp (cnt a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              (Real.exp_pos _).le
    have hmgf : ∑ a : Fin m → Fin n, Real.exp (cnt a : ℝ) = ((n : ℝ) - 1 + Real.exp 1) ^ m := by
      have hterm : ∀ a : Fin m → Fin n,
          Real.exp (cnt a : ℝ) = ∏ j : Fin m, if a j = ⟨0, hn⟩ then Real.exp 1 else 1 := fun a => by
        have hsum : (cnt a : ℝ) = ∑ j : Fin m, if a j = ⟨0, hn⟩ then (1 : ℝ) else 0 := by
          simp [cnt, Finset.sum_boole]
        rw [hsum, Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
      simp_rw [hterm]
      trans (∏ _j : Fin m, ∑ v : Fin n, if v = ⟨0, hn⟩ then Real.exp 1 else (1 : ℝ))
      · exact (Fintype.prod_sum fun (_j : Fin m) (v : Fin n) =>
          if v = ⟨0, hn⟩ then Real.exp 1 else (1 : ℝ)).symm
      · have hcol : ∑ v : Fin n, (if v = ⟨0, hn⟩ then Real.exp 1 else (1 : ℝ)) =
            (n : ℝ) - 1 + Real.exp 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
          simp only [↓reduceIte]
          have hrest : ∑ v ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
              (if v = ⟨0, hn⟩ then Real.exp 1 else (1 : ℝ)) = (n : ℝ) - 1 := by
            have hcongr : ∑ v ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
                (if v = ⟨0, hn⟩ then Real.exp 1 else (1 : ℝ)) =
                ∑ _v ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (1 : ℝ) :=
              Finset.sum_congr rfl fun v hv => by simp [Finset.ne_of_mem_erase hv]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn,
                Nat.cast_one]
          rw [hrest]; ring
        simp_rw [hcol]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiv_le : ((n : ℝ) - 1 + Real.exp 1) ^ m / (n : ℝ) ^ m ≤
        Real.exp ((Real.exp 1 - 1) * ((m : ℝ) / (n : ℝ))) := by
      rw [← div_pow]
      have hbase : ((n : ℝ) - 1 + Real.exp 1) / (n : ℝ) = 1 + (Real.exp 1 - 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      rw [hbase]
      have hnn : 0 ≤ 1 + (Real.exp 1 - 1) / (n : ℝ) := by
        have : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : 0 ≤ (Real.exp 1 - 1) / (n : ℝ) := by positivity
        linarith
      calc (1 + (Real.exp 1 - 1) / (n : ℝ)) ^ m
          ≤ (Real.exp ((Real.exp 1 - 1) / (n : ℝ))) ^ m :=
            pow_le_pow_left₀ hnn (by linarith [Real.add_one_le_exp ((Real.exp 1 - 1) / (n : ℝ))]) m
        _ = Real.exp ((m : ℝ) * ((Real.exp 1 - 1) / (n : ℝ))) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp ((Real.exp 1 - 1) * ((m : ℝ) / (n : ℝ))) := by congr 1; ring
    have h2 : (#(BadAt ⟨0, hn⟩) : ℝ) / (n : ℝ) ^ m ≤
        (((n : ℝ) - 1 + Real.exp 1) ^ m / (n : ℝ) ^ m) / Real.exp (t : ℝ) := by
      rw [div_div, div_le_div_iff₀ hnm_pos (mul_pos hnm_pos (Real.exp_pos _))]
      rw [hmgf] at h1
      calc (#(BadAt ⟨0, hn⟩) : ℝ) * ((n : ℝ) ^ m * Real.exp (t : ℝ))
          = ((#(BadAt ⟨0, hn⟩) : ℝ) * Real.exp (t : ℝ)) * (n : ℝ) ^ m := by ring
        _ ≤ ((n : ℝ) - 1 + Real.exp 1) ^ m * (n : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right h1 hnm_pos.le
    calc (#(BadAt ⟨0, hn⟩) : ℝ) / (n : ℝ) ^ m
        ≤ (((n : ℝ) - 1 + Real.exp 1) ^ m / (n : ℝ) ^ m) / Real.exp (t : ℝ) := h2
      _ ≤ Real.exp ((Real.exp 1 - 1) * ((m : ℝ) / (n : ℝ))) / Real.exp (t : ℝ) :=
          div_le_div_of_nonneg_right hdiv_le (Real.exp_pos _).le
      _ = Real.exp ((Real.exp 1 - 1) * ((m : ℝ) / (n : ℝ)) - (t : ℝ)) := (Real.exp_sub _ _).symm
  calc ‖rhoState t m x - wPhaseTensor m x‖ ^ 2
      ≤ 4 * (#Bad : ℝ) / (n : ℝ) ^ m := hnorm_sq_le
    _ ≤ 4 * ((n : ℝ) * (#(BadAt ⟨0, hn⟩) : ℝ)) / (n : ℝ) ^ m := by
        gcongr
    _ = 4 * (n : ℝ) * ((#(BadAt ⟨0, hn⟩) : ℝ) / (n : ℝ) ^ m) := by ring
    _ ≤ 4 * (n : ℝ) * Real.exp ((Real.exp 1 - 1) * ((m : ℝ) / (n : ℝ)) - (t : ℝ)) := by
        gcongr

/-- **Claim `clm:thm:parallel_rep_trunc_2`** (`arXiv:2601.03243`, §C.1):
for every `c ≥ 1`, `n ≥ 2`, `L = (Nat.log 2 n + 1)^c`, `m = n * L`, and
`t = 4 * (L + Nat.log 2 n + 4)`, the $\ell_2$ distance between `|ρ_x⟩` and `|W_x⟩^{⊗ m}` satisfies
`‖rhoState t m x - wPhaseTensor m x‖ ≤ Real.exp (-L - log₂ n - 5)` (and hence `≤ 2^{-L}`). -/
theorem clm_parallel_rep_trunc_2 (c : ℕ) {n : ℕ} (hn : 2 ≤ n) (x : BitString n) :
    let L := (Nat.log 2 n + 1) ^ c
    let m := n * L
    let t := 4 * (L + Nat.log 2 n + 4)
    ‖rhoState t m x - wPhaseTensor m x‖ ≤ Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 5) := by
  intro L m t
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := norm_sq_rhoState_sub_wPhaseTensor_le (m := m) (t := t) hn1 x
  have hm_div : (m : ℝ) / (n : ℝ) = (L : ℝ) := by
    dsimp only [m]; push_cast; field_simp [hn_pos.ne']
  rw [hm_div] at h1
  have hn_lt : (n : ℝ) < Real.exp ((Nat.log 2 n : ℝ) + 1) := by
    have hnat : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hcast : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hnat
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := hcast
      _ ≤ (Real.exp 1) ^ (Nat.log 2 n + 1) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp (((Nat.log 2 n + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
      _ = Real.exp ((Nat.log 2 n : ℝ) + 1) := by push_cast; ring_nf
  have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2e 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he_lt : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hsq_le : ‖rhoState t m x - wPhaseTensor m x‖ ^ 2 ≤
      (Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 5)) ^ 2 := by
    calc ‖rhoState t m x - wPhaseTensor m x‖ ^ 2
        ≤ 4 * (n : ℝ) * Real.exp ((Real.exp 1 - 1) * (L : ℝ) - (t : ℝ)) := h1
      _ ≤ Real.exp 2 * Real.exp ((Nat.log 2 n : ℝ) + 1) *
            Real.exp (2 * (L : ℝ) - (t : ℝ)) := by
          have h1' : 4 * (n : ℝ) ≤ Real.exp 2 * Real.exp ((Nat.log 2 n : ℝ) + 1) :=
            mul_le_mul h4_le hn_lt.le (by positivity) (Real.exp_pos _).le
          have h2' : Real.exp ((Real.exp 1 - 1) * (L : ℝ) - (t : ℝ)) ≤
              Real.exp (2 * (L : ℝ) - (t : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
          exact mul_le_mul h1' h2' (Real.exp_pos _).le (by positivity)
      _ = Real.exp (2 + ((Nat.log 2 n : ℝ) + 1) + (2 * (L : ℝ) - (t : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (2 * (-(L : ℝ) - (Nat.log 2 n : ℝ) - 5)) := by
          refine Real.exp_le_exp.mpr ?_
          have ht : (t : ℝ) = 4 * ((L : ℝ) + (Nat.log 2 n : ℝ) + 4) := by
            dsimp only [t]; push_cast; ring
          linarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
      _ = (Real.exp (-(L : ℝ) - (Nat.log 2 n : ℝ) - 5)) ^ 2 := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
  nlinarith [norm_nonneg (rhoState t m x - wPhaseTensor m x),
    Real.exp_pos (-(L : ℝ) - (Nat.log 2 n : ℝ) - 5)]


end Papers.arxiv_2601_03243
