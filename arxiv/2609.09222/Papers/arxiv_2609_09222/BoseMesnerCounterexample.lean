module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.IntegralAndBoseMesner
public import Papers.arxiv_2609_09222.AlgebraHelpers

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Unguarded Dimension Bound in Remark 19.4

This module provides a concrete counterexample to the literal unguarded dimension bound in
Section 19, Remark 19.4 (`Spec_Clay.tex:1601–1608`) of `arXiv:2609.09222`, which claims that for
every symmetric connection set $S = -S$ on a finite abelian group $G$ of order $N$ over a field
$K$ with $\mathrm{char}(K) \nmid N$, a single adjacency matrix $A$ generates at most an
$(\lfloor N/2 \rfloor + 1)$-dimensional subalgebra.

For $G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z}$
($|G| = 20$) and the connected symmetric connection set
$S = \{(1, 0, 0), (0, 1, 1), (0, 1, 4)\}$, we prove under standard Lean axioms that
$\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(G, S)) = 12 > 11 = \lfloor 20/2 \rfloor +
1$, complementing the sharp repaired bounds `finrank_spectralAlgebra_le_half_card_add_twoTorsion`
and `finrank_spectralAlgebra_le_half_add_one_of_twoTorsion_le_two` in
`Papers.arxiv_2609_09222.IntegralAndBoseMesner`.

## Main declarations

- `Papers.arxiv_2609_09222.erratum_remark_19_4_false`
-/

namespace Papers.arxiv_2609_09222

public section

open scoped BigOperators
open SimpleGraph

/-- Counterexample to the literal bound in Remark 19.4 (`Spec_Clay.tex:1601–1608`,
`arXiv:2609.09222`): on
$G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z}$
($|G| = 20$) with $K = \mathbb{Q}$ ($\mathrm{char}(\mathbb{Q}) \nmid 20$) and the connected
symmetric connection set $S = \{(1, 0, 0), (0, 1, 1), (0, 1, 4)\}$, the rational spectral algebra
has dimension $12 > 11 = \lfloor |G|/2 \rfloor + 1$. -/
theorem erratum_remark_19_4_false :
    let G := ZMod 2 × ZMod 2 × ZMod 5
    let S : Finset G := {(1, 0, 0), (0, 1, 1), (0, 1, 4)}
    IsSymmetricConnectionSet (S : Set G) ∧
      (SimpleGraph.addCayley (S : Set G)).Connected ∧
      ¬ (ringChar ℚ ∣ Fintype.card G) ∧
      Fintype.card G / 2 + 1 = 11 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) = 12 ∧
      Fintype.card G / 2 + 1 <
        Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) := by
  classical
  intro G S
  have hS_sym : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  have hconn : (SimpleGraph.addCayley (S : Set G)).Connected := by
    refine (connected_addCayley_iff_closure_eq_top hS_sym).mpr (eq_top_iff.mpr fun ⟨a, b, c⟩ _ ↦ ?_)
    have h100 : ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 5)) ∈ AddSubgroup.closure (S : Set G) :=
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide))
    have h011 : ((0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 5)) ∈ AddSubgroup.closure (S : Set G) :=
      AddSubgroup.subset_closure (Finset.mem_coe.mpr (by decide))
    have h002 : ((0 : ZMod 2), (0 : ZMod 2), (2 : ZMod 5)) ∈ AddSubgroup.closure (S : Set G) := by
      rw [show ((0 : ZMod 2), (0 : ZMod 2), (2 : ZMod 5)) = (0, 1, 1) + (0, 1, 1) from by decide]
      exact add_mem h011 h011
    have h001 : ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 5)) ∈ AddSubgroup.closure (S : Set G) := by
      rw [show ((0 : ZMod 2), (0 : ZMod 2), (1 : ZMod 5)) = (3 : ℕ) • (0, 0, 2) from by decide]
      exact nsmul_mem h002 3
    have h010 : ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 5)) ∈ AddSubgroup.closure (S : Set G) := by
      rw [show ((0 : ZMod 2), (1 : ZMod 2), (0 : ZMod 5)) = (0, 1, 1) - (0, 0, 1) from by decide]
      exact sub_mem h011 h001
    have hg : (a, b, c) = a.val • (1, 0, 0) + (b.val • (0, 1, 0) + c.val • (0, 0, 1)) := by
      ext <;> simp
    rw [hg]
    exact add_mem (nsmul_mem h100 _) (add_mem (nsmul_mem h010 _) (nsmul_mem h001 _))
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card G) := by
    rw [ringChar.eq_zero]; exact zero_dvd_iff.not.mpr Fintype.card_ne_zero
  have hcard11 : Fintype.card G / 2 + 1 = 11 := by decide
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hω5 : ω ^ 5 = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]; simp [mul_div_cancel₀]
  let mkChi (a b k : ℕ) : AddChar G ℂ :=
    { toFun := fun g ↦ (-1 : ℂ) ^ (a * g.1.val + b * g.2.1.val) * ω ^ (k * g.2.2.val)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by
        have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
        have h1 : (x + y).1.val = (x.1.val + y.1.val) % 2 := ZMod.val_add x.1 y.1
        have h2v : (x + y).2.1.val = (x.2.1.val + y.2.1.val) % 2 := ZMod.val_add x.2.1 y.2.1
        have h5v : (x + y).2.2.val = (x.2.2.val + y.2.2.val) % 5 := ZMod.val_add x.2.2 y.2.2
        have hm2 : a * (x + y).1.val + b * (x + y).2.1.val ≡
            (a * x.1.val + b * x.2.1.val) + (a * y.1.val + b * y.2.1.val) [MOD 2] := by
          rw [h1, h2v]
          calc a * ((x.1.val + y.1.val) % 2) + b * ((x.2.1.val + y.2.1.val) % 2)
              ≡ a * (x.1.val + y.1.val) + b * (x.2.1.val + y.2.1.val) [MOD 2] :=
                ((Nat.mod_modEq _ 2).mul_left a).add ((Nat.mod_modEq _ 2).mul_left b)
            _ = _ := by ring
        have hm5 : k * (x + y).2.2.val ≡ k * x.2.2.val + k * y.2.2.val [MOD 5] := by
          rw [h5v]; exact ((Nat.mod_modEq _ 5).mul_left k).trans (by rw [mul_add])
        rw [pow_eq_pow_of_modEq hm2 h2, pow_eq_pow_of_modEq hm5 hω5, pow_add, pow_add]
        ring }
  have hcs : ∀ a b k : ℕ, charSum S (mkChi a b k) =
      (((-1 : ℝ) ^ a + (-1 : ℝ) ^ b * (2 * Real.cos (2 * Real.pi * (k : ℝ) / 5)) : ℝ) : ℂ) := by
    intro a b k
    have h1 : ((1 : ZMod 2), (0 : ZMod 2), (0 : ZMod 5)) ∉
        ({(0, 1, 1), (0, 1, 4)} : Finset G) := by decide
    have h2 : ((0 : ZMod 2), (1 : ZMod 2), (1 : ZMod 5)) ∉ ({(0, 1, 4)} : Finset G) := by decide
    rw [charSum_def]
    dsimp [S]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    have hω_sum : ω ^ k + ω ^ (k * 4) =
        ((2 * Real.cos (2 * Real.pi * (k : ℝ) / 5) : ℝ) : ℂ) := by
      have hc1 : ω ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I) := by
        dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hc4 : ω ^ (k * 4) =
          Complex.exp (-(((2 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I)) := by
        dsimp [ω]; rw [← Complex.exp_nat_mul]
        have heq : ↑(k * 4) * (2 * ↑Real.pi * Complex.I / 5) =
            -(↑(2 * Real.pi * (k : ℝ) / 5) * Complex.I) + ↑k * (2 * ↑Real.pi * Complex.I) := by
          push_cast; ring
        rw [heq, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
          mul_one]
      have hneg : -(↑(2 * Real.pi * (k : ℝ) / 5) * Complex.I) =
          ((-(2 * Real.pi * (k : ℝ) / 5) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hc1, hc4, hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    have ha1 : (-1 : ℂ) ^ (a * (1 : ZMod 2).val + b * (0 : ZMod 2).val) = (-1 : ℂ) ^ a := by
      simp [show (1 : ZMod 2).val = 1 from rfl]
    have hb1 : (-1 : ℂ) ^ (a * (0 : ZMod 2).val + b * (1 : ZMod 2).val) = (-1 : ℂ) ^ b := by
      simp [show (1 : ZMod 2).val = 1 from rfl]
    simp only [mkChi, AddChar.coe_mk, show (0 : ZMod 5).val = 0 from rfl,
      show (1 : ZMod 5).val = 1 from rfl, show (4 : ZMod 5).val = 4 from rfl,
      mul_zero, pow_zero, mul_one, ha1, hb1]
    rw [← mul_add, hω_sum]
    push_cast; rfl
  let α : ℝ := (Real.sqrt 5 - 1) / 2
  let β : ℝ := -(Real.sqrt 5 + 1) / 2
  have hcos1 : 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 5) = α := by
    have h2 : 2 * Real.pi * ((1 : ℕ) : ℝ) / 5 = 2 * (Real.pi / 5) := by push_cast; ring
    rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [α]; linear_combination (1 / 4 : ℝ) * hs5
  have hcos2 : 2 * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 5) = β := by
    have h4 : 2 * Real.pi * ((2 : ℕ) : ℝ) / 5 = Real.pi - Real.pi / 5 := by push_cast; ring
    rw [h4, Real.cos_pi_sub, Real.cos_pi_div_five]
    dsimp [β]; ring
  have hsq5_lo : (2.2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq5_hi : Real.sqrt 5 < 2.25 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let roots12 : Fin 12 → ℝ :=
    ![-3, -1 + β, -1 - α, -1, 1 + β, -1 + α, 1 - α, -1 - β, 1, 1 + α, 1 - β, 3]
  have hstrict : StrictMono roots12 :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i <;> simp only [roots12, Matrix.cons_val_succ] <;> dsimp [α, β] <;> linarith
  have hk0 : ∀ a b : ℕ, (((-1 : ℝ) ^ a + (-1 : ℝ) ^ b * 2 : ℝ) : ℂ) ∈
      Finset.univ.image (charSum S : AddChar G ℂ → ℂ) := fun a b ↦ by
    refine Finset.mem_image.mpr ⟨mkChi a b 0, Finset.mem_univ _, ?_⟩
    simpa using hcs a b 0
  have hk1 : ∀ a b : ℕ, (((-1 : ℝ) ^ a + (-1 : ℝ) ^ b * α : ℝ) : ℂ) ∈
      Finset.univ.image (charSum S : AddChar G ℂ → ℂ) := fun a b ↦ by
    refine Finset.mem_image.mpr ⟨mkChi a b 1, Finset.mem_univ _, ?_⟩
    have h := hcs a b 1
    rw [hcos1] at h
    exact h
  have hk2 : ∀ a b : ℕ, (((-1 : ℝ) ^ a + (-1 : ℝ) ^ b * β : ℝ) : ℂ) ∈
      Finset.univ.image (charSum S : AddChar G ℂ → ℂ) := fun a b ↦ by
    refine Finset.mem_image.mpr ⟨mkChi a b 2, Finset.mem_univ _, ?_⟩
    have h := hcs a b 2
    rw [hcos2] at h
    exact h
  have hmem12 : ∀ i : Fin 12,
      ((roots12 i : ℝ) : ℂ) ∈ Finset.univ.image (charSum S : AddChar G ℂ → ℂ) := fun i ↦ by
    dsimp [roots12]
    fin_cases i
    · have h := hk0 1 1; rwa [show (-1 : ℝ) ^ 1 + (-1 : ℝ) ^ 1 * 2 = -3 by norm_num] at h
    · have h := hk2 1 0; rwa [show (-1 : ℝ) ^ 1 + (-1 : ℝ) ^ 0 * β = -1 + β by norm_num] at h
    · have h := hk1 1 1; rwa [show (-1 : ℝ) ^ 1 + (-1 : ℝ) ^ 1 * α = -1 - α by norm_num; ring] at h
    · have h := hk0 0 1; rwa [show (-1 : ℝ) ^ 0 + (-1 : ℝ) ^ 1 * 2 = -1 by norm_num] at h
    · have h := hk2 0 0; rwa [show (-1 : ℝ) ^ 0 + (-1 : ℝ) ^ 0 * β = 1 + β by norm_num] at h
    · have h := hk1 1 0; rwa [show (-1 : ℝ) ^ 1 + (-1 : ℝ) ^ 0 * α = -1 + α by norm_num] at h
    · have h := hk1 0 1; rwa [show (-1 : ℝ) ^ 0 + (-1 : ℝ) ^ 1 * α = 1 - α by norm_num; ring] at h
    · have h := hk2 1 1; rwa [show (-1 : ℝ) ^ 1 + (-1 : ℝ) ^ 1 * β = -1 - β by norm_num; ring] at h
    · have h := hk0 1 0; rwa [show (-1 : ℝ) ^ 1 + (-1 : ℝ) ^ 0 * 2 = 1 by norm_num] at h
    · have h := hk1 0 0; rwa [show (-1 : ℝ) ^ 0 + (-1 : ℝ) ^ 0 * α = 1 + α by norm_num] at h
    · have h := hk2 0 1; rwa [show (-1 : ℝ) ^ 0 + (-1 : ℝ) ^ 1 * β = 1 - β by norm_num; ring] at h
    · have h := hk0 0 0; rwa [show (-1 : ℝ) ^ 0 + (-1 : ℝ) ^ 0 * 2 = 3 by norm_num] at h
  have hcard_ge :
      12 ≤ Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) := by
    rw [finrank_spectralAlgebra_rat_eq_card_image_charSum hS_sym]
    have hinj : Function.Injective (fun i : Fin 12 ↦ (roots12 i : ℂ)) :=
      Complex.ofReal_injective.comp hstrict.injective
    have hle :
        ((Finset.univ : Finset (Fin 12)).image (fun i ↦ (roots12 i : ℂ))).card ≤
          (Finset.univ.image (charSum S : AddChar G ℂ → ℂ)).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hmem12 i)
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  have hcard_le :
      Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) ≤ 12 := by
    have h2 := finrank_spectralAlgebra_le_half_card_add_twoTorsion ℚ S hS_sym
    have hcardG : Fintype.card G = 20 := by decide
    have htwo : (Finset.univ.filter (fun g : G ↦ g = -g)).card = 4 := by decide
    omega
  exact ⟨hS_sym, hconn, hchar, hcard11, by omega, by omega⟩

end

end Papers.arxiv_2609_09222
