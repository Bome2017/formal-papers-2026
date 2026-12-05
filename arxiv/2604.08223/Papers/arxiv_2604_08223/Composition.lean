module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.Quantum.Measurement.ReadoutOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Adversary Lower Bound and Generalized Search Composition (`§3`, `§4.1`, Appendix A)

This module formalizes Prior Theorem A (`thm:spectral-adversary-method`, `main.tex:153-163`) and
all composition lower-bound results of Section 4.1 and Appendix A (`main.tex:173-328`,
`main.tex:660-860`):

1. **Prior Theorem A (`spectral_adversary_lower_bound`, `thm:spectral-adversary-method`)**:
   - Repaired Špalek–Szegedy Theorem 3.1 bound
     `((1 - 2√(ε(1 - ε))) / 2) * SA(f) ≤ Q_ε(f)` for all `ε ∈ (0, 1 / 2)`, its `ε = 1 / 3`
     bounded-error specialization (`spectral_adversary_bounded_error_lower_bound` and
     `tarski_spectral_adversary_lower_bound`), and a concrete `1`-query 2-bit parity
     counterexample (`not_unhalved_spectral_adversary_bound`) refuting the unhalved literal
     constant of `eq:SA_lb_theorem` (`main.tex:161`).
2. **Section 4.1 & Appendix A composition theory**:
   - Lemma 1 (`uniform_adversary_optimal`, `lem:uniform-adversary-optimal`, `main.tex:226-229`).
   - Lemma 2 (`uniform_adversary_bound_in_terms_of_tile`,
     `lem:uniform-adversary-bound-in-terms-of-tile`, `main.tex:246-252`).
   - Lemma 3 (`composite_function_matrix_construction`,
     `lem:composite-function-matrix-construction`, `main.tex:273-281`).
   - Lemma 4 (`composite_matrix_respects_distinguisher`,
     `lem:composite-matrix-respects-D`, `main.tex:291-300`).
   - Theorem 2 (`composition_with_generalized_search` and
     `composition_with_generalized_search_set`, `thm:composition-with-generalized-search`,
     `main.tex:82-88`, `main.tex:308-327`).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function Matrix Cslib.Quantum PaperLib.Matrix PaperLib.Quantum

/-! ### 1. Prior Theorem A: Spectral Adversary Lower Bound & Parity Counterexample (`§3`) -/

/-- **Prior Theorem A** (`thm:spectral-adversary-method`, `main.tex:153-163`, with the sharp
Špalek–Szegedy factor `1 / 2`): for any finite alphabets `G, H` (`[Nonempty H]`), nonempty query
set `ι`, domain `S ⊆ G^ι`, function `f : S → H`, and `ε ∈ (0, 1 / 2)`, the `ε`-error quantum query
complexity satisfies `((1 - 2√(ε(1 - ε))) / 2) * SA(f) ≤ Q_ε(f)`. -/
theorem spectral_adversary_lower_bound {ι G H : Type*} [Nonempty ι] [Fintype ι] [Finite G]
    [Nonempty H] (S : Set (ι → G)) (f : S → H) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    ((1 - 2 * √(ε * (1 - ε))) / 2) * spectralAdversary S f ≤
      (quantumQueryComplexity S f ε : ℝ) := by
  classical
  obtain ⟨A, hA⟩ := exists_optimal_xorAlgorithm_rel S (fun s h ↦ h = f s)
    (fun s ↦ ⟨f s, rfl⟩) hε0.le
  set T := quantumQueryComplexity S f ε
  have hbound := one_sub_two_mul_sqrt_mul_valueSpectralAdversary_le_two_mul S f
    (xorOracleStep A.enc) (fun t ↦ (A.U t).toLinearIsometry) A.norm_ψ₀ T A.out (by linarith)
    fun s ↦ by
      have hs := hA s
      rw [XorQuantumAlgorithm.successProb_eq_measureProb,
        XorQuantumAlgorithm.finalState_eq_runValue] at hs
      exact hs
  linarith

/-- Bounded-error (`ε = 1 / 3`) specialization of Prior Theorem A:
`SA(f) / 36 ≤ Q_{1/3}(f)`. -/
theorem spectral_adversary_bounded_error_lower_bound {ι G H : Type*} [Nonempty ι] [Fintype ι]
    [Finite G] [Nonempty H] (S : Set (ι → G)) (f : S → H) :
    spectralAdversary S f / 36 ≤ (boundedErrorQuantumQueryComplexity S f : ℝ) := by
  have hmain := spectral_adversary_lower_bound S f
    (ε := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h18 := one_eighteenth_le_one_sub_two_mul_sqrt
  have hnn := valueSpectralAdversary_nonneg S f
  dsimp only [boundedErrorQuantumQueryComplexity, spectralAdversary] at hmain ⊢
  nlinarith

/-- Spectral adversary lower bound for `TARSKI(n, k)` (`1 ≤ n`, `1 ≤ k`):
`tarskiSpectralAdversary n k / 36 ≤ tarskiQuantumQueryComplexity n k`. -/
theorem tarski_spectral_adversary_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    tarskiSpectralAdversary n k / 36 ≤ (tarskiQuantumQueryComplexity n k : ℝ) := by
  classical
  have : Nonempty (GridLattice n k) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have _ := hk
  obtain ⟨A, hA⟩ := exists_optimal_xorAlgorithm_rel (MonotoneGridFns n k)
    (fun f x ↦ IsTarskiFixedPoint f.1 x)
    (fun f ↦ exists_tarskiFixedPoint hn f.2) (ε := (1 / 3 : ℝ)) (by norm_num)
  set T := tarskiQuantumQueryComplexity n k
  have hbound := one_sub_two_mul_sqrt_mul_valueSpectralAdversary_le_two_mul
    (UniqueTarskiDomain n k) (uniqueTarskiFn n k)
    (xorOracleStep A.enc) (fun t ↦ (A.U t).toLinearIsometry) A.norm_ψ₀ T A.out
    (ε := (1 / 3 : ℝ)) (by norm_num)
    fun f ↦ by
      have hf_mono : f.1 ∈ MonotoneGridFns n k := f.2.1
      have hs := hA ⟨f.1, hf_mono⟩
      rw [XorQuantumAlgorithm.successProb_eq_measureProb,
        XorQuantumAlgorithm.finalState_eq_runValue] at hs
      have hfilt : (univ.filter fun q ↦ IsTarskiFixedPoint f.1 (A.out q)) =
          (univ.filter fun q ↦ A.out q = uniqueTarskiFn n k f) := by
        ext q
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨eq_uniqueTarskiFn_of_isTarskiFixedPoint f,
          fun h ↦ h ▸ isTarskiFixedPoint_uniqueTarskiFn f⟩
      rwa [hfilt] at hs
  have h18 := one_eighteenth_le_one_sub_two_mul_sqrt
  have hnn := valueSpectralAdversary_nonneg (UniqueTarskiDomain n k) (uniqueTarskiFn n k)
  rw [tarskiSpectralAdversary_eq]
  nlinarith

/-- Two-bit parity function `parity2 : Set.univ → Fin 2` on `Fin 2 → Bool`, returning `1` when
`s 0 ≠ s 1` and `0` when `s 0 = s 1` (used to witness sharpness of the factor `1 / 2` in
Prior Theorem A). -/
@[expose] def parity2 (s : (Set.univ : Set (Fin 2 → Bool))) : Fin 2 :=
  if xor (s.1 0) (s.1 1) then 1 else 0

private theorem isSymm_hadamard {κ : Type*} {A B : Matrix κ κ ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A.hadamard B).IsSymm := by
  ext x y
  simp only [transpose_apply, hadamard_apply, hA.apply x y, hB.apply x y]

private noncomputable def hadFin2Iso :
    ValueState (Fin 2) (Fin 1 → Bool) Unit ≃ₗᵢ[ℂ] ValueState (Fin 2) (Fin 1 → Bool) Unit where
  toFun ψ := WithLp.toLp 2 fun ⟨i, a, u⟩ ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if i.val = 0 then ψ.ofLp (0, a, u) + ψ.ofLp (1, a, u)
       else ψ.ofLp (0, a, u) - ψ.ofLp (1, a, u))
  invFun ψ := WithLp.toLp 2 fun ⟨i, a, u⟩ ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if i.val = 0 then ψ.ofLp (0, a, u) + ψ.ofLp (1, a, u)
       else ψ.ofLp (0, a, u) - ψ.ofLp (1, a, u))
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, a, u⟩
    fin_cases i <;> dsimp only <;>
      simp only [WithLp.ofLp_add, Pi.add_apply, ↓reduceIte, Nat.succ_ne_self] <;> ring
  map_smul' r ψ := by
    ext ⟨i, a, u⟩
    fin_cases i <;> dsimp only <;>
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ↓reduceIte,
        Nat.succ_ne_self] <;> ring
  left_inv ψ := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
      push_cast; ring
    ext ⟨i, a, u⟩
    fin_cases i <;> dsimp only <;>
      simp only [↓reduceIte, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.succ_ne_self,
        Fin.zero_eta, Fin.mk_one] <;>
      (ring_nf; rw [hsq]; ring)
  right_inv ψ := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
      push_cast; ring
    ext ⟨i, a, u⟩
    fin_cases i <;> dsimp only <;>
      simp only [↓reduceIte, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.succ_ne_self,
        Fin.zero_eta, Fin.mk_one] <;>
      (ring_nf; rw [hsq]; ring)
  norm_map' ψ := by
    have hnn2 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hnorm_sq : ‖(WithLp.toLp 2 fun ⟨i, a, u⟩ ↦
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if i.val = 0 then ψ.ofLp (0, a, u) + ψ.ofLp (1, a, u)
           else ψ.ofLp (0, a, u) - ψ.ofLp (1, a, u)) :
        ValueState (Fin 2) (Fin 1 → Bool) Unit)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fintype.univ_punit, sum_singleton, Fin.isValue, Fin.val_zero, Fin.val_one,
        Nat.succ_ne_self, ↓reduceIte]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn2, mul_pow, hsq2,
        Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

/-- **Counterexample to the unhalved constant in literal Eq. `(5)`** (`main.tex:161`): for 2-bit
parity (`m = 2`, `G = Bool`, `H = Fin 2`, `S = Bool^2`) and `ε = 1 / 100 ∈ (0, 1 / 2)`, a `1`-query
Deutsch–Jozsa algorithm in the exact §3 bitwise-XOR model (with Eq. `(4)` index-register readout
`out (i, a, z) = i`) computes `parity2` with zero error (`Q_{1/100}(parity2) ≤ 1`), whereas
`SA(parity2) ≥ 2`, so `Q_{1/100}(parity2) < (1 - 2√(ε(1 - ε))) * SA(parity2)`. -/
theorem not_unhalved_spectral_adversary_bound :
    let S : Set (Fin 2 → Bool) := Set.univ
    let ε : ℝ := 1 / 100
    0 < ε ∧ ε < 1 / 2 ∧
      (quantumQueryComplexity S parity2 ε : ℝ) <
        (1 - 2 * √(ε * (1 - ε))) * spectralAdversary S parity2 := by
  intro S ε
  refine ⟨by norm_num [ε], by norm_num [ε], ?_⟩
  -- Step 1: `Q_{1/100}(parity2) ≤ 1` via 1-query Deutsch–Jozsa in the §3 XOR model
  have hQ_le_one : quantumQueryComplexity S parity2 ε ≤ 1 := by
    let bF : Fin 1 → Bool := fun _ ↦ false
    let bT : Fin 1 → Bool := fun _ ↦ true
    let ψ₀ : ValueState (Fin 2) (Fin 1 → Bool) Unit :=
      WithLp.toLp 2 fun ⟨i, a, _⟩ ↦ if a 0 then (-1 / 2 : ℂ) else (1 / 2 : ℂ)
    have hψ₀_norm : ‖ψ₀‖ = 1 := by
      have hsq : ‖ψ₀‖ ^ 2 = 1 := by
        have heq_b : (univ : Finset (Fin 1 → Bool)) = {bF, bT} := by
          ext a
          simp only [mem_univ, mem_insert, mem_singleton, true_iff]
          rcases ha : a 0 with _ | _
          · left; ext j; fin_cases j; exact ha
          · right; ext j; fin_cases j; exact ha
        have hne_b : bF ≠ bT := fun h ↦ by simpa [bF, bT] using congrFun h 0
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fintype.univ_punit, sum_singleton, heq_b, sum_insert (notMem_singleton.mpr hne_b),
          ψ₀, bF, bT]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    let A : XorQuantumAlgorithm (Fin 2) Bool (Fin 2) :=
      { B := 1
        W := Unit
        instFintypeW := inferInstance
        instDecidableEqW := inferInstance
        enc := fun b _ ↦ b
        enc_injective := fun b₁ b₂ h ↦ congrFun h 0
        U := fun t ↦ if t = 1 then hadFin2Iso else LinearIsometryEquiv.refl ℂ _
        ψ₀ := ψ₀
        norm_ψ₀ := hψ₀_norm
        out := fun q ↦ q.1 }
    refine quantumQueryComplexityRel_le_of_algorithm A fun s ↦ ?_
    have heq_b : (univ : Finset (Fin 1 → Bool)) = {bF, bT} := by
      ext a
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      rcases ha : a 0 with _ | _
      · left; ext j; fin_cases j; exact ha
      · right; ext j; fin_cases j; exact ha
    have hne_b : bF ≠ bT := fun h ↦ by simpa [bF, bT] using congrFun h 0
    have hprob_eq_one : A.successProb s.1 1 (fun h ↦ h = parity2 s) = 1 := by
      rw [XorQuantumAlgorithm.successProb_eq_measureProb, measureProb]
      have hne_pair : (parity2 s, bF, ()) ≠ (parity2 s, bT, ()) :=
        fun h ↦ hne_b (Prod.mk.inj (Prod.mk.inj h).2).1
      have habs2 : |Real.sqrt 2| = Real.sqrt 2 := abs_of_nonneg (Real.sqrt_nonneg 2)
      have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
        rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
      trans ∑ y ∈ ({(parity2 s, bF, ()), (parity2 s, bT, ())} : Finset _),
        ‖(A.finalState s.1 1).ofLp y‖ ^ 2
      · refine sum_congr ?_ fun _ _ ↦ rfl
        ext ⟨i, a, u⟩
        rcases u with ⟨⟩
        have ha : a = bF ∨ a = bT := by simpa [heq_b] using mem_univ a
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
          and_true, A]
        tauto
      · rw [sum_insert (notMem_singleton.mpr hne_pair), sum_singleton,
          XorQuantumAlgorithm.finalState_eq_runValue]
        dsimp only [A]
        rcases hs0 : s.1 0 with _ | _ <;> rcases hs1 : s.1 1 with _ | _ <;>
          (simp [runValue, parity2, hs0, hs1, hadFin2Iso, xorOracleStep_apply, ψ₀, bF, bT,
            habs2, mul_pow, hsq2, Complex.sq_norm, Complex.normSq_apply]; norm_num)
    rw [hprob_eq_one]
    norm_num [ε]
  -- Step 2: `2 ≤ SA(parity2)` via the complete bipartite matrix between even and odd parity
  have hSA_ge_two : (2 : ℝ) ≤ spectralAdversary S parity2 := by
    let eBool2 : (Fin 2 → Bool) ≃ S :=
      { toFun := fun x ↦ ⟨x, trivial⟩
        invFun := fun s ↦ s.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary eBool2]
    let f2 : (Fin 2 → Bool) → Fin 2 := fun x ↦ if xor (x 0) (x 1) then 1 else 0
    change (2 : ℝ) ≤ indexedSpectralAdversary id f2
    let Γ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ :=
      of fun x y ↦ if f2 x ≠ f2 y then 1 else 0
    have hΓ_sym : Γ.IsSymm := by
      ext x y
      dsimp only [Γ, transpose_apply, of_apply]
      by_cases h : f2 x = f2 y <;> simp [h, eq_comm]
    have hΓ_nn : ∀ x y, 0 ≤ Γ x y := fun x y ↦ by dsimp only [Γ, of_apply]; split_ifs <;> positivity
    have hΓ_adv : IsIndexedAdversary id f2 Γ := fun x y hne ↦ by
      have hf : f2 x ≠ f2 y := by by_contra h; simp [Γ, h] at hne
      exact ⟨fun h ↦ hf (congrArg f2 h), hf⟩
    have hcard4 : Fintype.card (Fin 2 → Bool) = 4 := by simp
    have hrow_Γ (x : Fin 2 → Bool) : ∑ y : Fin 2 → Bool, Γ x y = 2 := by
      let y₁ : Fin 2 → Bool := fun i ↦ if i = 0 then !(x 0) else x 1
      let y₂ : Fin 2 → Bool := fun i ↦ if i = 0 then x 0 else !(x 1)
      let y₀ : Fin 2 → Bool := fun i ↦ !(x i)
      have huniv4 : (univ : Finset (Fin 2 → Bool)) = {x, y₀, y₁, y₂} := by
        ext z
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        rcases hz0 : (z 0 == x 0) with _ | _ <;> rcases hz1 : (z 1 == x 1) with _ | _
        · right; left; ext i; fin_cases i <;>
            (rcases hx0 : x 0 with _ | _ <;> rcases hx1 : x 1 with _ | _ <;>
              rcases hz0' : z 0 with _ | _ <;> rcases hz1' : z 1 with _ | _ <;> simp_all [y₀])
        · right; right; left; ext i; fin_cases i <;>
            (rcases hx0 : x 0 with _ | _ <;> rcases hx1 : x 1 with _ | _ <;>
              rcases hz0' : z 0 with _ | _ <;> rcases hz1' : z 1 with _ | _ <;> simp_all [y₁])
        · right; right; right; ext i; fin_cases i <;>
            (rcases hx0 : x 0 with _ | _ <;> rcases hx1 : x 1 with _ | _ <;>
              rcases hz0' : z 0 with _ | _ <;> rcases hz1' : z 1 with _ | _ <;> simp_all [y₂])
        · left; ext i; fin_cases i <;>
            (rcases hx0 : x 0 with _ | _ <;> rcases hx1 : x 1 with _ | _ <;>
              rcases hz0' : z 0 with _ | _ <;> rcases hz1' : z 1 with _ | _ <;> simp_all)
      have hne01 : x ≠ y₀ := fun h ↦ by simpa [y₀] using congrFun h 0
      have hne02 : x ≠ y₁ := fun h ↦ by simpa [y₁] using congrFun h 0
      have hne03 : x ≠ y₂ := fun h ↦ by simpa [y₂] using congrFun h 1
      have hne12 : y₀ ≠ y₁ := fun h ↦ by simpa [y₀, y₁] using congrFun h 1
      have hne13 : y₀ ≠ y₂ := fun h ↦ by simpa [y₀, y₂] using congrFun h 0
      have hne23 : y₁ ≠ y₂ := fun h ↦ by simpa [y₁, y₂] using congrFun h 0
      rw [huniv4, sum_insert (by simp [hne01, hne02, hne03]),
        sum_insert (by simp [hne12, hne13]), sum_insert (by simp [hne23]), sum_singleton]
      rcases hx0 : x 0 with _ | _ <;> rcases hx1 : x 1 with _ | _ <;>
        simp [Γ, f2, y₀, y₁, y₂, hx0, hx1] <;> norm_num
    have hnorm_ge : (2 : ℝ) ≤ ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ := by
      let u : EuclideanSpace ℝ (Fin 2 → Bool) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
      have hu : ‖u‖ ≤ 1 := by
        rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one]
        simp [u, sum_const, hcard4]
        norm_num
      have hval : inner ℝ u (toEuclideanCLM (𝕜 := ℝ) Γ u) = 2 := by
        rw [inner_toEuclideanCLM]
        simp only [u, dotProduct, mulVec, ← sum_mul, hrow_Γ, sum_const, card_univ, hcard4,
          nsmul_eq_mul]
        norm_num
      exact hval ▸ (le_abs_self _).trans (abs_inner_toEuclideanCLM_le_opNorm Γ hu hu)
    have hmax_le : maxDistinguisherNorm id Γ ≤ 1 := by
      rw [maxDistinguisherNorm_le_iff zero_le_one]
      intro i
      refine opNorm_toEuclideanCLM_le_of_symm_pos_weights
        (isSymm_hadamard hΓ_sym (isSymm_distinguisherMatrix id i))
        (p := fun _ ↦ 1) (fun _ ↦ zero_lt_one) zero_le_one fun x ↦ ?_
      simp only [mul_one]
      -- For fixed `x` and `i`, the unique `y` with `f2 y ≠ f2 x` and `y i ≠ x i` is flipping `i`
      let y_flip : Fin 2 → Bool := Function.update x i (!(x i))
      have huniq_y : ∀ y : Fin 2 → Bool, y ≠ y_flip →
          (Γ.hadamard (distinguisherMatrix id i)) x y = 0 := fun y hy ↦ by
        rw [hadamard_apply, distinguisherMatrix_apply]
        by_cases hxi : x i ≠ y i
        · have hyi : y i = !(x i) := by
            rcases hx : x i with _ | _ <;> rcases hyb : y i with _ | _ <;> simp_all
          have hother : ∃ j : Fin 2, j ≠ i ∧ y j ≠ x j := by
            by_contra hall
            push Not at hall
            apply hy
            ext j
            by_cases hji : j = i
            · subst hji; simp [y_flip, hyi]
            · simp [y_flip, hji, hall j hji]
          obtain ⟨j, hji, hyj⟩ := hother
          have hf_eq : f2 x = f2 y := by
            fin_cases i <;> fin_cases j <;>
              rcases hx0 : x 0 with _ | _ <;> rcases hx1 : x 1 with _ | _ <;>
                rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;>
              simp_all [f2]
          simp [Γ, hf_eq]
        · simp [hxi]
      rw [sum_eq_single y_flip (fun y _ hy ↦ by rw [huniq_y y hy, abs_zero])
        (fun h ↦ (h (mem_univ _)).elim)]
      rw [hadamard_apply, distinguisherMatrix_apply]
      split_ifs
      · dsimp only [Γ, of_apply]; split_ifs <;> norm_num
      · norm_num
    have hle := le_indexedSpectralAdversary hΓ_sym hΓ_nn hΓ_adv
    rcases (maxDistinguisherNorm_nonneg id Γ).eq_or_lt with h0 | hpos
    · have hΓ0 := eq_zero_of_maxDistinguisherNorm_eq_zero hΓ_adv h0.symm
      rw [hΓ0, map_zero, norm_zero] at hnorm_ge
      linarith
    · calc
        (2 : ℝ) = 2 / 1 := by ring
        _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDistinguisherNorm id Γ :=
              div_le_div₀ (norm_nonneg _) hnorm_ge hpos hmax_le
        _ ≤ indexedSpectralAdversary id f2 := hle
  -- Step 3: Compare `Q_{1/100} ≤ 1` against `(1 - 2√(99/10000)) * 2 ≥ 8 / 5`
  have hsqrt_le : √(ε * (1 - ε)) ≤ 1 / 10 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    norm_num [ε]
  have hQ_real : (quantumQueryComplexity S parity2 ε : ℝ) ≤ 1 := by exact_mod_cast hQ_le_one
  have hc : (4 / 5 : ℝ) ≤ 1 - 2 * √(ε * (1 - ε)) := by linarith
  have hc0 : (0 : ℝ) ≤ 1 - 2 * √(ε * (1 - ε)) :=
    (by norm_num : (0 : ℝ) ≤ 4 / 5).trans hc
  calc
    (quantumQueryComplexity S parity2 ε : ℝ) ≤ 1 := hQ_real
    _ < (4 / 5 : ℝ) * 2 := by norm_num
    _ ≤ (1 - 2 * √(ε * (1 - ε))) * spectralAdversary S parity2 :=
          mul_le_mul hc hSA_ge_two (by norm_num) hc0

/-! ### 2. Composition Lower Bounds (`§4.1`, Lemmas 1–4 and Theorem 2) -/

/-- **Lemma 1** (`lem:uniform-adversary-optimal`, `main.tex:226-229`): for any generalized search
function `g`, uniform adversary matrices achieve the optimal spectral adversary bound
(`SA^U(g) = SA(g)`). -/
theorem uniform_adversary_optimal {ι Φ Ω Var : Type*} [Fintype ι] [DecidableEq Φ]
    [Fintype Ω] [DecidableEq Ω] [Fintype Var] [DecidableEq Var]
    (g : GeneralizedSearch ι Φ Ω Var) :
    g.uniformSpectralAdversary = g.spectralAdversary :=
  g.uniformSpectralAdversary_eq

/-- **Lemma 2** (`lem:uniform-adversary-bound-in-terms-of-tile`, `main.tex:246-252`): for any
generalized search function `g` over `[Nontrivial Ω]` and symmetric nonnegative tile `A`, the
adversary ratio of `Γ_g = (J_Ω - I_Ω) ⊗ₖ A` equals that of its tile `A` coordinate-by-coordinate
(and hence after taking `min_{i ∈ ι}`). -/
theorem uniform_adversary_bound_in_terms_of_tile {ι Φ Ω Var : Type*}
    [DecidableEq Φ] [Nontrivial Ω] [Fintype Ω] [DecidableEq Ω]
    [Fintype Var] [DecidableEq Var] (g : GeneralizedSearch ι Φ Ω Var)
    {A : Matrix Var Var ℝ} (hAs : A.IsSymm) (hAn : ∀ a b, 0 ≤ A a b) (i : ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
        ‖toEuclideanCLM (𝕜 := ℝ)
          ((uniformAdversaryMatrix (Ω := Ω) A).hadamard (distinguisherMatrix g.inst i))‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) A‖ /
        ‖toEuclideanCLM (𝕜 := ℝ) (A.hadamard (g.tileDistinguisher i))‖ :=
  g.opNorm_uniformAdversaryMatrix_div_eq_tile hAs hAn i

/-- Minimum-over-`i` form of **Lemma 2** (`eq:250` of `main.tex:250`). -/
theorem uniform_adversary_min_ratio_eq_tile {ι Φ Ω Var : Type*} [Fintype ι]
    [DecidableEq Φ] [Nontrivial Ω] [Fintype Ω] [DecidableEq Ω]
    [Fintype Var] [DecidableEq Var] (hι : (univ : Finset ι).Nonempty)
    (g : GeneralizedSearch ι Φ Ω Var) {A : Matrix Var Var ℝ}
    (hAs : A.IsSymm) (hAn : ∀ a b, 0 ≤ A a b) :
    (univ.inf' hι fun i ↦
      ‖toEuclideanCLM (𝕜 := ℝ) (uniformAdversaryMatrix (Ω := Ω) A)‖ /
        ‖toEuclideanCLM (𝕜 := ℝ)
          ((uniformAdversaryMatrix (Ω := Ω) A).hadamard (distinguisherMatrix g.inst i))‖) =
    (univ.inf' hι fun i ↦
      ‖toEuclideanCLM (𝕜 := ℝ) A‖ /
        ‖toEuclideanCLM (𝕜 := ℝ) (A.hadamard (g.tileDistinguisher i))‖) :=
  inf'_congr hι rfl fun i _ ↦ g.opNorm_uniformAdversaryMatrix_div_eq_tile hAs hAn i

/-- **Lemma 3** (`lem:composite-function-matrix-construction`, `main.tex:273-281`): the composition
adversary matrix `Γ_h` generated by symmetric nonnegative `Γ_f` and `A_p` satisfies
`‖Γ_h‖ = ‖Γ_f‖ * ∏ p, ‖A_p‖`. -/
theorem composite_function_matrix_construction {κ Ω X_f : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq Ω] [Fintype X_f] [DecidableEq X_f] {Var : κ → Type*} [∀ p, Fintype (Var p)]
    [∀ p, DecidableEq (Var p)] (val_f : X_f → κ → Ω) {Γ_f : Matrix X_f X_f ℝ}
    (hΓs : Γ_f.IsSymm) (hΓn : ∀ a b, 0 ≤ Γ_f a b)
    {A : ∀ p : κ, Matrix (Var p) (Var p) ℝ}
    (hAs : ∀ p, (A p).IsSymm) (hAn : ∀ p u v, 0 ≤ A p u v) :
    ‖toEuclideanCLM (𝕜 := ℝ) (compositionAdversaryMatrix val_f Γ_f A)‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) Γ_f‖ * ∏ p : κ, ‖toEuclideanCLM (𝕜 := ℝ) (A p)‖ :=
  opNorm_compositionAdversaryMatrix val_f hΓs hΓn hAs hAn

/-- **Lemma 4** (`lem:composite-matrix-respects-D`, `main.tex:291-300`): for any composite query
index `⟨p, q⟩`, `‖Γ_h ⊙ D^h_{⟨p, q⟩}‖ = ‖Γ_f ⊙ D^f_p‖ * ‖A_p ⊙ D^{A_p}_q‖ * ∏_{d ≠ p} ‖A_d‖`. -/
theorem composite_matrix_respects_distinguisher {κ Φ Ω X_f : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq Φ] [DecidableEq Ω] [Fintype X_f] [DecidableEq X_f]
    {ι Var : κ → Type*} [∀ p, Fintype (Var p)] [∀ p, DecidableEq (Var p)]
    (val_f : X_f → κ → Ω) (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p))
    {Γ_f : Matrix X_f X_f ℝ} (hΓs : Γ_f.IsSymm) (hΓn : ∀ a b, 0 ≤ Γ_f a b)
    {A : ∀ p : κ, Matrix (Var p) (Var p) ℝ}
    (hAs : ∀ p, (A p).IsSymm) (hAn : ∀ p u v, 0 ≤ A p u v)
    (p : κ) (q : ι p) :
    ‖toEuclideanCLM (𝕜 := ℝ)
        ((compositionAdversaryMatrix val_f Γ_f A).hadamard
          (distinguisherMatrix (compVal val_f g) ⟨p, q⟩))‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) (Γ_f.hadamard (distinguisherMatrix val_f p))‖ *
        ‖toEuclideanCLM (𝕜 := ℝ) ((A p).hadamard ((g p).tileDistinguisher q))‖ *
        ∏ d ∈ univ.erase p, ‖toEuclideanCLM (𝕜 := ℝ) (A d)‖ :=
  opNorm_compositionAdversaryMatrix_hadamard val_f g hΓs hΓn hAs hAn p q

/-- **Theorem 2** (`thm:composition-with-generalized-search`, `main.tex:82-88`, indexed form):
`SA(f) * min_{p ∈ κ} SA(g_p) ≤ SA(f ∘ (g_p)_p)`. -/
theorem composition_with_generalized_search {κ Φ Ω X_f Ψ : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq Φ] [Fintype Ω] [DecidableEq Ω] [Fintype X_f] [DecidableEq X_f]
    {ι Var : κ → Type*} [∀ p, Fintype (ι p)] [∀ p, Fintype (Var p)]
    [∀ p, DecidableEq (Var p)]
    (hκ : (univ : Finset κ).Nonempty) (val_f : X_f → κ → Ω) (f : X_f → Ψ)
    (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p)) :
    indexedSpectralAdversary val_f f *
        (univ.inf' hκ fun p ↦ (g p).spectralAdversary) ≤
      indexedSpectralAdversary (compVal val_f g) (compFun f) :=
  le_indexedSpectralAdversary_comp hκ val_f f g

/-- **Theorem 2** (`thm:composition-with-generalized-search`, `main.tex:82-88`, domain-subset form
on `compositeDomain` and `compositeFunction` of `def:composite-function`): for any outer domain
`S_f ⊆ Ω^κ`, function `f : S_f → Ψ`, and inner generalized search functions `g_p`,
`SA(S_f, f) * min_{p ∈ κ} SA(S_{g_p}, g_p) ≤ SA(S_h, f ∘ (g_p)_p)`. -/
theorem composition_with_generalized_search_set {κ Φ Ω Ψ : Type*} [Fintype κ]
    [Finite Φ] [Finite Ω]
    {ι Var : κ → Type*} [∀ p, Fintype (ι p)] [∀ p, Finite (Var p)]
    (hκ : (univ : Finset κ).Nonempty) (S_f : Set (κ → Ω)) (f : S_f → Ψ)
    (g : ∀ p : κ, GeneralizedSearch (ι p) Φ Ω (Var p)) :
    spectralAdversary S_f f *
        (univ.inf' hκ fun p ↦
          spectralAdversary (g p).domain (fun s ↦ (s.2.choose).1)) ≤
      spectralAdversary
        (compositeDomain S_f (fun p ↦ (g p).domain) (fun _ s ↦ (s.2.choose).1))
        (compositeFunction S_f f (fun p ↦ (g p).domain) (fun _ s ↦ (s.2.choose).1)) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : ∀ p, Fintype (Var p) := fun p ↦ Fintype.ofFinite (Var p)
  let _ : Fintype S_f := Fintype.ofFinite S_f
  have hSf : spectralAdversary S_f f =
      indexedSpectralAdversary (G := Ω) (X := S_f) Subtype.val f := by
    rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary (Equiv.refl S_f)]
    rfl
  have hSg (p : κ) : spectralAdversary (g p).domain (fun s ↦ (s.2.choose).1) =
      (g p).spectralAdversary := by
    let eg : (Ω × Var p) ≃ (g p).domain := Equiv.ofInjective (g p).inst (g p).inst_injective
    rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary eg]
    refine indexedSpectralAdversary_eq_of_equiv (Equiv.refl _) (fun _ ↦ rfl) fun y ↦ ?_
    have hspec : (g p).inst ((eg y).2.choose) = (g p).inst y := (eg y).2.choose_spec
    exact (congrArg Prod.fst ((g p).inst_injective hspec)).symm
  have hSh : spectralAdversary
      (compositeDomain S_f (fun p ↦ (g p).domain) (fun _ s ↦ (s.2.choose).1))
      (compositeFunction S_f f (fun p ↦ (g p).domain) (fun _ s ↦ (s.2.choose).1)) =
      indexedSpectralAdversary (compVal (X_f := S_f) Subtype.val g) (compFun f) := by
    let eh := compositeParamEquiv S_f g
    rw [spectralAdversary, ← indexedSpectralAdversary_eq_valueSpectralAdversary eh]
    refine indexedSpectralAdversary_eq_of_equiv (Equiv.refl _) (fun _ ↦ rfl) fun x ↦ ?_
    rw [Equiv.refl_apply, compositeFunction_apply]
    change f x.1 = f ⟨fun p ↦ ((eh x).2.choose p).choose.1, (eh x).2.choose_spec⟩
    congr 1
    ext p
    have hspec : (g p).inst (((eh x).2.choose p).choose) = (g p).inst (x.1.1 p, x.2 p) :=
      ((eh x).2.choose p).choose_spec
    exact (congrArg Prod.fst ((g p).inst_injective hspec)).symm
  rw [hSf, hSh]
  have hinf : (univ.inf' hκ fun p ↦ spectralAdversary (g p).domain (fun s ↦ (s.2.choose).1)) =
      (univ.inf' hκ fun p ↦ (g p).spectralAdversary) :=
    inf'_congr hκ rfl fun p _ ↦ hSg p
  rw [hinf]
  exact le_indexedSpectralAdversary_comp hκ Subtype.val f g

end Papers.arxiv_2604_08223
