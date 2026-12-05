module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2602_15285.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_15285.PhasePolynomial

/-!
# Bilinear Quantum Circuits and Finite Field Multiplication over `GF(2^p)`

Formalization of Sec. 7, Fig. 4, and Table 2 of
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`), reusing
`Cslib.Quantum` (`Gate`, `place`, `Gate.hadamard`, `Gate.ofInvolutive`) and `Cslib.Tensor`
(`Tensor.bil`, `Tensor.restrict`, `Tensor.IsRestriction`, `Tensor.dsum`, `Tensor.Rank`,
`Tensor.Rank.dsum`, `Tensor.Rank.of_isRestriction`).

## Main definitions

* `Papers.arxiv_2602_15285.bilinearMapUnitary`,
  `Papers.arxiv_2602_15285.outputHadamardUnitary`,
  `Papers.arxiv_2602_15285.bilinearPhasePoly`: quantum unitary for
  `|a, b, c⟩ ↦ |a, b, c ⊕ G(a, b)⟩`, output-register Hadamard layer `I ⊗ H^{⊗ n_c}`, and
  bilinear cubic phase polynomial `4 ∑ G_{ijk} a_i b_j c_k` (`main.tex` §7).
* `Papers.arxiv_2602_15285.BilinearTerm`, `Papers.arxiv_2602_15285.embedBilinearTensor`:
  bilinear rank-1 terms and disjoint-block embedding into `(n_a + n_b + n_c)`-qubit phase
  polynomials (`main.tex:561, 582`).
* `Papers.arxiv_2602_15285.convTensor`, `Papers.arxiv_2602_15285.modReductionMatrix`,
  `Papers.arxiv_2602_15285.gfMultTensor`: polynomial convolution tensor `G^{conv}`,
  modular reduction matrix `R`, and field multiplication tensor `G^{GF}` (`main.tex:574–579`).
* `Papers.arxiv_2602_15285.gf2Poly2`, `Papers.arxiv_2602_15285.gf2Poly6`: defining
  irreducible polynomials `X^2 + X + 1` for `GF(2^2)` and `X^6 + X + 1` for `GF(2^6)`.

## Main results

* `Papers.arxiv_2602_15285.bilinearMapUnitary_eq_hadamard_conj_phase`: exact unitary
  identity `(I ⊗ H^{⊗ n_c}) · U_{4 f₃(G)} · (I ⊗ H^{⊗ n_c}) = U_{bil(G)}` (`main.tex:546–560`).
* `Papers.arxiv_2602_15285.bilinearFlip_preserves_sum`,
  `Papers.arxiv_2602_15285.bilinearPlus_preserves_sum`,
  `Papers.arxiv_2602_15285.hasCPRank_embedBilinearTensor_of_tensor_rank`: bilinear flip/plus
  correctness and disjoint-block embedding transfer from `Cslib.Tensor.Rank` to `HasCPRank`
  (`main.tex:561–565, 582`).
* `Papers.arxiv_2602_15285.convTensor_bil_eq_poly_mul`,
  `Papers.arxiv_2602_15285.gfMultTensor_bil_eq_poly_mod`,
  `Papers.arxiv_2602_15285.gfMultTensor_isRestriction_convTensor`,
  `Papers.arxiv_2602_15285.gfMultTensor_rank_of_convTensor_rank`: polynomial/field
  multiplication semantics and projection `G^{conv} ↦ G^{GF}` (`main.tex:574–584`).
* `Papers.arxiv_2602_15285.convTensor_karatsuba_rank`: Karatsuba recursive bound
  `Rank (3^k) (convTensor (2^k))` (`main.tex:585`).
* `Papers.arxiv_2602_15285.gfMultTensor_gf4_rank_three`,
  `Papers.arxiv_2602_15285.gfMultTensor_gf4_not_rank_two`: exact bilinear rank `3` for
  `GF(2^2)` multiplication (Fig. 4, Table 2).
* `Papers.arxiv_2602_15285.gfMultTensor_gf64_rank_fifteen`,
  `Papers.arxiv_2602_15285.hasCPRank_embed_gf64_fifteen`: direct field-tensor rank `15`
  for `GF(2^6)` multiplication (`main.tex:586`, Table 2).
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Cslib.Quantum Matrix Polynomial

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt := ZMod.val_lt x
  have hval : x.val = 0 ∨ x.val = 1 := by omega
  rcases hval with h | h
  · left; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · right; rw [← ZMod.natCast_zmod_val x, h]; rfl

private lemma poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-! ### Quantum Bilinear Map Unitary and Hadamard Conjugation (`main.tex:546–561`) -/

/-- Extract the `a`-register (`[0, na)`) from a `(na + nb + nc)`-bit string. -/
def regA {na nb nc : ℕ} (x : Fin (na + nb + nc) → Bool) : Fin na → Bool :=
  fun i ↦ x ⟨i.val, by omega⟩

/-- Extract the `b`-register (`[na, na + nb)`) from a `(na + nb + nc)`-bit string. -/
def regB {na nb nc : ℕ} (x : Fin (na + nb + nc) → Bool) : Fin nb → Bool :=
  fun j ↦ x ⟨na + j.val, by omega⟩

/-- Extract the `c`-register (`[na + nb, na + nb + nc)`) from a `(na + nb + nc)`-bit string. -/
def regC {na nb nc : ℕ} (x : Fin (na + nb + nc) → Bool) : Fin nc → Bool :=
  fun k ↦ x ⟨na + nb + k.val, by omega⟩

/-- Assemble three register bitstrings `(a, b, c)` into a `(na + nb + nc)`-bit string. -/
def joinABC {na nb nc : ℕ} (a : Fin na → Bool) (b : Fin nb → Bool) (c : Fin nc → Bool) :
    Fin (na + nb + nc) → Bool :=
  fun idx ↦
    if h1 : idx.val < na then a ⟨idx.val, h1⟩
    else if h2 : idx.val < na + nb then b ⟨idx.val - na, by omega⟩
    else c ⟨idx.val - na - nb, by omega⟩

private lemma regA_joinABC {na nb nc : ℕ} (a : Fin na → Bool) (b : Fin nb → Bool)
    (c : Fin nc → Bool) : regA (joinABC a b c) = a := by
  funext i; simp [regA, joinABC, i.isLt]

private lemma regB_joinABC {na nb nc : ℕ} (a : Fin na → Bool) (b : Fin nb → Bool)
    (c : Fin nc → Bool) : regB (joinABC a b c) = b := by
  funext j
  have h1 : ¬ (na + j.val < na) := by omega
  have h2 : na + j.val < na + nb := by omega
  simp [regB, joinABC, h1, h2]

private lemma regC_joinABC {na nb nc : ℕ} (a : Fin na → Bool) (b : Fin nb → Bool)
    (c : Fin nc → Bool) : regC (joinABC a b c) = c := by
  funext k
  have h1 : ¬ (na + nb + k.val < na) := by omega
  have h2 : ¬ (na + nb + k.val < na + nb) := by omega
  have hsub : na + nb + k.val - na - nb = k.val := by omega
  simp [regC, joinABC, h1, h2, hsub]

private lemma joinABC_reg {na nb nc : ℕ} (x : Fin (na + nb + nc) → Bool) :
    joinABC (regA x) (regB x) (regC x) = x := by
  funext idx
  simp only [joinABC, regA, regB, regC]
  split_ifs with h1 h2
  · rfl
  · congr 1; apply Fin.ext; dsimp; omega
  · congr 1; apply Fin.ext; dsimp; omega

private lemma eq_iff_reg_eq {na nb nc : ℕ} (y x : Fin (na + nb + nc) → Bool) :
    y = x ↔ regA y = regA x ∧ regB y = regB x ∧ regC y = regC x := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨ha, hb, hc⟩
    rw [← joinABC_reg y, ← joinABC_reg x, ha, hb, hc]

/-- Boolean evaluation `g(a, b) ∈ {0, 1}^{n_c}` of a binary bilinear tensor `G`:
`g(a, b)_k = ∑_{i, j} G_{ijk} a_i b_j mod 2` (`main.tex:552`). -/
def bilinearEval {na nb nc : ℕ} (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc))
    (a : Fin na → Bool) (b : Fin nb → Bool) : Fin nc → Bool :=
  fun k ↦ decide (G.bil (fun i ↦ boolToZMod2 (a i)) (fun j ↦ boolToZMod2 (b j)) k = 1)

/-- Classical reversible involution `|a, b, c⟩ ↦ |a, b, c ⊕ g(a, b)⟩` (`main.tex:548`). -/
def bilinearMapPerm {na nb nc : ℕ} (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc))
    (x : Fin (na + nb + nc) → Bool) : Fin (na + nb + nc) → Bool :=
  joinABC (regA x) (regB x) (fun k ↦ regC x k ^^ bilinearEval G (regA x) (regB x) k)

theorem bilinearMapPerm_involutive {na nb nc : ℕ}
    (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc)) :
    Function.Involutive (bilinearMapPerm G) := by
  intro x
  rw [eq_iff_reg_eq]
  simp only [bilinearMapPerm, regA_joinABC, regB_joinABC, regC_joinABC, true_and]
  funext k
  cases regC x k <;> cases bilinearEval G (regA x) (regB x) k <;> rfl

/-- Quantum unitary implementing the bilinear map `|a, b, c⟩ ↦ |a, b, c ⊕ G(a, b)⟩`
(`main.tex:548`). -/
noncomputable def bilinearMapUnitary {na nb nc : ℕ}
    (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc)) : Gate (na + nb + nc) :=
  Gate.ofInvolutive (bilinearMapPerm G) (bilinearMapPerm_involutive G)

/-- Single-wire embedding of output wire `k : Fin nc` into `Fin (na + nb + nc)`. -/
def outputWire (na nb nc : ℕ) (k : Fin nc) : Fin 1 ↪ Fin (na + nb + nc) :=
  ⟨fun _ ↦ ⟨na + nb + k.val, by omega⟩, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Output-register Hadamard layer `I_{n_a + n_b} ⊗ H^{⊗ n_c}` constructed directly as the
product of single-qubit `Cslib.Quantum.place` Hadamard gates on wires `na + nb + k`
(`main.tex:556`). -/
noncomputable def outputHadamardUnitary (na nb nc : ℕ) : Gate (na + nb + nc) :=
  ((List.finRange nc).map fun k ↦ place (outputWire na nb nc k) Gate.hadamard).prod

private lemma outputHadamard_prefix_apply (na nb nc : ℕ) :
    ∀ (m : ℕ), m ≤ nc → ∀ (y x : Fin (na + nb + nc) → Bool),
      ((((List.finRange nc).take m).map fun k ↦
          place (outputWire na nb nc k) Gate.hadamard).prod :
          Matrix (Fin (na + nb + nc) → Bool) (Fin (na + nb + nc) → Bool) ℂ) y x =
        if (∀ idx : Fin (na + nb + nc),
              (idx.val < na + nb ∨ na + nb + m ≤ idx.val) → y idx = x idx) then
          (∏ k : Fin nc, if k.val < m then
            (if regC y k && regC x k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
           else 1)
        else 0 := by
  intro m
  induction m with
  | zero =>
    intro hm y x
    simp only [List.take_zero, List.map_nil, List.prod_nil, Submonoid.coe_one,
      Matrix.one_apply, Nat.not_lt_zero, ite_false, Finset.prod_const_one]
    have hiff : (y = x) ↔ ∀ idx : Fin (na + nb + nc),
        (idx.val < na + nb ∨ na + nb + 0 ≤ idx.val) → y idx = x idx := by
      constructor
      · rintro rfl _ _; rfl
      · intro h; funext idx; exact h idx (by omega)
    simp only [hiff]
  | succ m ih =>
    intro hm y x
    have hm' : m ≤ nc := by omega
    have htake : (List.finRange nc).take (m + 1) =
        (List.finRange nc).take m ++ [⟨m, hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      Submonoid.coe_mul, Matrix.mul_apply]
    let wire : Fin (na + nb + nc) := ⟨na + nb + m, by omega⟩
    have hplace : ∀ (a b : Fin (na + nb + nc) → Bool),
        (place (outputWire na nb nc ⟨m, hm⟩) Gate.hadamard :
          Matrix (Fin (na + nb + nc) → Bool) (Fin (na + nb + nc) → Bool) ℂ) a b =
          if (∀ j : Fin (na + nb + nc), j ≠ wire → a j = b j) then
            (if a wire && b wire then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0 := by
      intro a b
      rw [place_apply, Gate.hadamard_apply]
      have hcond : (∀ j, (¬ ∃ i, outputWire na nb nc ⟨m, hm⟩ i = j) → a j = b j) ↔
          (∀ j, j ≠ wire → a j = b j) := by
        constructor
        · intro h j hj; apply h j; rintro ⟨_, rfl⟩; exact hj rfl
        · intro h j hj; apply h j; intro heq; exact hj ⟨0, heq.symm⟩
      simp only [hcond]
      rfl
    by_cases hcond : ∀ idx : Fin (na + nb + nc),
        (idx.val < na + nb ∨ na + nb + (m + 1) ≤ idx.val) → y idx = x idx
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      -- Unique intermediate `z` is `Function.update x wire (y wire)`!
      let zstar : Fin (na + nb + nc) → Bool := Function.update x wire (y wire)
      rw [Finset.sum_eq_single zstar]
      · rw [ih hm' y zstar, hplace zstar x]
        have hleft : ∀ idx : Fin (na + nb + nc),
            (idx.val < na + nb ∨ na + nb + m ≤ idx.val) → y idx = zstar idx := by
          intro idx hidx
          by_cases hEq : idx = wire
          · subst hEq; simp [zstar]
          · have hneq_val : idx.val ≠ na + nb + m := fun h ↦ hEq (Fin.ext h)
            simp only [zstar, Function.update_of_ne hEq]
            exact hcond idx (by omega)
        have hright : ∀ j : Fin (na + nb + nc), j ≠ wire → zstar j = x j := fun j hj ↦
          Function.update_of_ne hj _ x
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hleft h,
          ite_eq_left_iff.mpr fun h ↦ absurd hright h]
        have hzstar_wire : zstar wire = y wire := Function.update_self wire (y wire) x
        rw [hzstar_wire]
        -- Combine the `m` previous product factors with factor `m`.
        have hprod_eq :
            (∏ k : Fin nc, if k.val < m + 1 then
              (if regC y k && regC x k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
             else 1) =
            (∏ k : Fin nc, if k.val < m then
              (if regC y k && regC zstar k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
             else 1) *
            ((if y wire && x wire then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨m, hm⟩ : Fin nc))]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨m, hm⟩ : Fin nc))]
          have hhead : (if (⟨m, hm⟩ : Fin nc).val < m + 1 then
              (if regC y ⟨m, hm⟩ && regC x ⟨m, hm⟩ then (-1 : ℂ) else 1) *
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 1) =
            (if y wire && x wire then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
            simp [regC, wire]
          have hhead2 : (if (⟨m, hm⟩ : Fin nc).val < m then
              (if regC y ⟨m, hm⟩ && regC zstar ⟨m, hm⟩ then (-1 : ℂ) else 1) *
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 1) = 1 := by simp
          rw [hhead, hhead2, one_mul, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkne : k ≠ ⟨m, hm⟩ := (Finset.mem_erase.mp hk).1
          have hkval : k.val ≠ m := fun h ↦ hkne (Fin.ext h)
          have hiff_lt : k.val < m + 1 ↔ k.val < m := by omega
          have hz_eq : regC zstar k = regC x k := by
            have hne_w : (⟨na + nb + k.val, by omega⟩ : Fin (na + nb + nc)) ≠ wire := by
              intro h; exact hkval (by have := congrArg Fin.val h; dsimp [wire] at this; omega)
            simp [regC, zstar, Function.update_of_ne hne_w]
          simp only [hiff_lt, hz_eq]
        rw [hprod_eq]
      · intro z _ hz
        rw [ih hm' y z, hplace z x]
        by_cases h1 : ∀ idx : Fin (na + nb + nc),
            (idx.val < na + nb ∨ na + nb + m ≤ idx.val) → y idx = z idx
        · by_cases h2 : ∀ j : Fin (na + nb + nc), j ≠ wire → z j = x j
          · exfalso
            apply hz
            funext idx
            by_cases hEq : idx = wire
            · subst hEq
              simpa [zstar] using (h1 wire (Or.inr le_rfl)).symm
            · simp only [zstar, Function.update_of_ne hEq]
              exact h2 idx hEq
          · simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ zstar) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [ih hm' y z, hplace z x]
      by_cases h1 : ∀ idx : Fin (na + nb + nc),
          (idx.val < na + nb ∨ na + nb + m ≤ idx.val) → y idx = z idx
      · by_cases h2 : ∀ j : Fin (na + nb + nc), j ≠ wire → z j = x j
        · exfalso
          apply hcond
          intro idx hidx
          have hneq : idx ≠ wire := by
            intro h; have := congrArg Fin.val h; dsimp [wire] at this; omega
          exact (h1 idx (by omega)).trans (h2 idx hneq)
        · simp [h2]
      · simp [h1]

/-- Exact matrix entry formula for `I_{n_a + n_b} ⊗ H^{⊗ n_c}` (`main.tex:556`). -/
theorem outputHadamardUnitary_apply (na nb nc : ℕ) (y x : Fin (na + nb + nc) → Bool) :
    (outputHadamardUnitary na nb nc :
        Matrix (Fin (na + nb + nc) → Bool) (Fin (na + nb + nc) → Bool) ℂ) y x =
      if regA y = regA x ∧ regB y = regB x then
        (∏ k : Fin nc,
          (if regC y k && regC x k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
  have h := outputHadamard_prefix_apply na nb nc nc le_rfl y x
  have htake : (List.finRange nc).take nc = List.finRange nc :=
    List.take_of_length_le (by simp)
  rw [outputHadamardUnitary, ← htake, h]
  have hcond : (∀ idx : Fin (na + nb + nc),
      (idx.val < na + nb ∨ na + nb + nc ≤ idx.val) → y idx = x idx) ↔
      (regA y = regA x ∧ regB y = regB x) := by
    constructor
    · intro h'
      refine ⟨funext fun i ↦ h' ⟨i.val, by omega⟩ (Or.inl (show i.val < na + nb by omega)),
        funext fun j ↦ h' ⟨na + j.val, by omega⟩ (Or.inl (show na + j.val < na + nb by omega))⟩
    · rintro ⟨ha, hb⟩ idx hidx
      have hlt : idx.val < na + nb := by omega
      by_cases h1 : idx.val < na
      · exact congrFun ha ⟨idx.val, h1⟩
      · have := congrFun hb ⟨idx.val - na, by omega⟩
        simp only [regB] at this
        have heq : (⟨na + (idx.val - na), by omega⟩ : Fin (na + nb + nc)) = idx := by
          apply Fin.ext; dsimp; omega
        rwa [heq] at this
  simp only [hcond]
  split_ifs
  · refine Finset.prod_congr rfl fun k _ ↦ by simp [k.isLt]
  · rfl

/-- Pure cubic phase polynomial `f(a, b, c) = 4 ∑_{i, j, k} G_{ijk} a_i b_j c_k` (mod 8)
implementing the diagonal non-Clifford part of a bilinear map (`main.tex:559`). -/
def bilinearPhasePoly {na nb nc : ℕ} (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc))
    (x : Fin (na + nb + nc) → ZMod 2) : ZMod 8 :=
  4 * zmod2ToZMod8 (∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin nc,
    G i j k * x ⟨i.val, by omega⟩ * x ⟨na + j.val, by omega⟩ * x ⟨na + nb + k.val, by omega⟩)

private lemma phaseFactor_four_zmod2 (b : ZMod 2) :
    phaseFactor (4 * zmod2ToZMod8 b) = if b = 1 then -1 else 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [phaseFactor_zero]
  · simp [phaseFactor_four]

private lemma phaseFactor_four_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    phaseFactor (4 * zmod2ToZMod8 (∑ k ∈ s, f k)) = ∏ k ∈ s, (if f k = 1 then (-1 : ℂ) else 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phaseFactor_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, phaseFactor_four_zmod2,
      phaseFactor_four_zmod2]
    rcases zmod2_eq_zero_or_one (f a) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (∑ k ∈ s, f k) with h2 | h2 <;>
      rw [h1, h2] <;> simp

/-- **Bilinear Quantum Unitary Conjugation Theorem** (`main.tex:546–560`):
conjugating the diagonal phase unitary `U_{4 f₃(G)}` by Hadamards on the output register `c`
yields the exact bilinear map unitary `|a, b, c⟩ ↦ |a, b, c ⊕ G(a, b)⟩`. -/
theorem bilinearMapUnitary_eq_hadamard_conj_phase {na nb nc : ℕ}
    (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc)) :
    outputHadamardUnitary na nb nc * phaseUnitary (bilinearPhasePoly G) *
      outputHadamardUnitary na nb nc = bilinearMapUnitary G := by
  apply Subtype.ext
  ext y x
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hdiag : ∀ z : Fin (na + nb + nc) → Bool,
      (phaseUnitary (bilinearPhasePoly G) :
        Matrix (Fin (na + nb + nc) → Bool) (Fin (na + nb + nc) → Bool) ℂ) z z =
        ∏ k : Fin nc, if (bilinearEval G (regA z) (regB z) k && regC z k) then (-1 : ℂ) else 1 := by
    intro z
    rw [phaseUnitary_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hpoly : bilinearPhasePoly G (bitVecEquiv (na + nb + nc) z) =
        4 * zmod2ToZMod8 (∑ k : Fin nc,
          G.bil (fun i ↦ boolToZMod2 (regA z i)) (fun j ↦ boolToZMod2 (regB z j)) k *
            boolToZMod2 (regC z k)) := by
      simp only [bilinearPhasePoly, bitVecEquiv_apply, Tensor.bil, regA, regB, regC]
      congr 2
      rw [Finset.sum_comm]
      have hsw : ∀ j : Fin nb,
          (∑ i : Fin na, ∑ k : Fin nc,
            G i j k * boolToZMod2 (z ⟨i.val, by omega⟩) *
              boolToZMod2 (z ⟨na + j.val, by omega⟩) *
              boolToZMod2 (z ⟨na + nb + k.val, by omega⟩)) =
          ∑ k : Fin nc, ∑ i : Fin na,
            G i j k * boolToZMod2 (z ⟨i.val, by omega⟩) *
              boolToZMod2 (z ⟨na + j.val, by omega⟩) *
              boolToZMod2 (z ⟨na + nb + k.val, by omega⟩) := fun _ ↦ Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hpoly, phaseFactor_four_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [bilinearEval]
    rcases zmod2_eq_zero_or_one
      (G.bil (fun i ↦ boolToZMod2 (regA z i)) (fun j ↦ boolToZMod2 (regB z j)) k) with hv | hv <;>
      · simp only [hv]; cases regC z k <;> simp
  have hmul :
      ((outputHadamardUnitary na nb nc * phaseUnitary (bilinearPhasePoly G) *
          outputHadamardUnitary na nb nc : Gate (na + nb + nc)) :
          Matrix (Fin (na + nb + nc) → Bool) (Fin (na + nb + nc) → Bool) ℂ) y x =
        ∑ z : Fin (na + nb + nc) → Bool,
          (outputHadamardUnitary na nb nc : Matrix _ _ ℂ) y z *
          (phaseUnitary (bilinearPhasePoly G) : Matrix _ _ ℂ) z z *
          (outputHadamardUnitary na nb nc : Matrix _ _ ℂ) z x := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single z]
    · intro w _ hw
      rw [phaseUnitary_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hw, mul_zero, zero_mul]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  have hrhs : (bilinearMapUnitary G : Matrix _ _ ℂ) y x =
      if regA y = regA x ∧ regB y = regB x ∧
          regC y = (fun k ↦ regC x k ^^ bilinearEval G (regA x) (regB x) k) then 1 else 0 := by
    have hev : (bilinearMapUnitary G : Matrix _ _ ℂ) y x =
        if y = bilinearMapPerm G x then 1 else 0 := by
      unfold bilinearMapUnitary Gate.ofInvolutive
      rw [Gate.ofPerm_apply]
      rfl
    rw [hev]
    have hiff : (y = bilinearMapPerm G x) ↔
        (regA y = regA x ∧ regB y = regB x ∧
          regC y = (fun k ↦ regC x k ^^ bilinearEval G (regA x) (regB x) k)) := by
      rw [eq_iff_reg_eq]
      simp only [bilinearMapPerm, regA_joinABC, regB_joinABC, regC_joinABC]
    simp only [hiff]
  rw [hmul, hrhs]
  by_cases hab : regA y = regA x ∧ regB y = regB x
  · rcases hab with ⟨hA, hB⟩
    -- Reindex nonzero `z` summands via `zc : Fin nc → Bool` (`z = joinABC (regA x) (regB x) zc`).
    have hsum_c :
        (∑ z : Fin (na + nb + nc) → Bool,
          (outputHadamardUnitary na nb nc : Matrix _ _ ℂ) y z *
          (phaseUnitary (bilinearPhasePoly G) : Matrix _ _ ℂ) z z *
          (outputHadamardUnitary na nb nc : Matrix _ _ ℂ) z x) =
        ∑ zc : Fin nc → Bool,
          ∏ k : Fin nc,
            (((if regC y k && zc k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
             (if bilinearEval G (regA x) (regB x) k && zc k then (-1 : ℂ) else 1) *
             ((if zc k && regC x k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) := by
      let S : Finset (Fin (na + nb + nc) → Bool) :=
        Finset.univ.image fun zc : Fin nc → Bool ↦ joinABC (regA x) (regB x) zc
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hinj : Function.Injective (fun zc : Fin nc → Bool ↦ joinABC (regA x) (regB x) zc) := by
          intro c₁ c₂ h
          have := congrArg regC h
          simpa [regC_joinABC] using this
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun zc _ ↦ ?_
        rw [outputHadamardUnitary_apply, outputHadamardUnitary_apply, hdiag]
        simp only [regA_joinABC, regB_joinABC, regC_joinABC, hA, hB, and_self, ite_true,
          ← Finset.prod_mul_distrib]
      · intro z _ hz
        rw [outputHadamardUnitary_apply, outputHadamardUnitary_apply]
        by_cases hzab : regA z = regA x ∧ regB z = regB x
        · exfalso
          apply hz
          refine Finset.mem_image.mpr ⟨regC z, Finset.mem_univ _, ?_⟩
          rw [← hzab.1, ← hzab.2, joinABC_reg]
        · simp [hzab]
    rw [hsum_c]
    -- Factor `∑_{zc} ∏_k f k (zc k)` as `∏_k ∑_{b : Bool} f k b`!
    let fterm : Fin nc → Bool → ℂ := fun k b ↦
      ((if regC y k && b then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (if bilinearEval G (regA x) (regB x) k && b then (-1 : ℂ) else 1) *
        ((if b && regC x k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
    have hfactor : (∑ zc : Fin nc → Bool, ∏ k : Fin nc, fterm k (zc k)) =
        ∏ k : Fin nc, ∑ b : Bool, fterm k b :=
      (Fintype.prod_sum fterm).symm
    change (∑ zc : Fin nc → Bool, ∏ k : Fin nc, fterm k (zc k)) = _
    rw [hfactor]
    have hbit : ∀ k : Fin nc,
        (∑ b : Bool, fterm k b) =
        if regC y k = (regC x k ^^ bilinearEval G (regA x) (regB x) k) then 1 else 0 := by
      intro k
      dsimp only [fterm]
      rw [Fintype.sum_bool]
      set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      have hs2 : s * s = 1 / 2 := hsqrt
      cases regC y k <;> cases regC x k <;> cases bilinearEval G (regA x) (regB x) k <;>
        simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
          ite_true, ite_false] <;>
        first | (linear_combination 2 * hs2) | ring
    simp_rw [hbit]
    rw [Fintype.prod_ite_zero]
    have hiff_c : (∀ k : Fin nc, regC y k = (regC x k ^^ bilinearEval G (regA x) (regB x) k)) ↔
        (regA y = regA x ∧ regB y = regB x ∧
          regC y = (fun k ↦ regC x k ^^ bilinearEval G (regA x) (regB x) k)) := by
      simp [hA, hB, funext_iff]
    simp only [hiff_c, Finset.prod_const_one]
  · have hab' : ¬ (regA y = regA x ∧ regB y = regB x ∧
        regC y = (fun k ↦ regC x k ^^ bilinearEval G (regA x) (regB x) k)) :=
      fun h ↦ hab ⟨h.1, h.2.1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab']
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [outputHadamardUnitary_apply, outputHadamardUnitary_apply]
    by_cases h1 : regA y = regA z ∧ regB y = regB z
    · have h2 : ¬ (regA z = regA x ∧ regB z = regB x) := fun h ↦
        hab ⟨h1.1.trans h.1, h1.2.trans h.2⟩
      simp [h2]
    · simp [h1]

/-! ### Bilinear Rank-1 Terms, Flip/Plus Identities, and Embedding (`main.tex:561–583`) -/

/-- A rank-1 term `(u, v, w) ∈ 𝔽₂^{n_a} × 𝔽₂^{n_b} × 𝔽₂^{n_c}` in a bilinear CP decomposition
(`main.tex:561`). -/
@[ext]
structure BilinearTerm (na nb nc : ℕ) where
  /-- First-register factor `u ∈ 𝔽₂^{n_a}`. -/
  u : Fin na → ZMod 2
  /-- Second-register factor `v ∈ 𝔽₂^{n_b}`. -/
  v : Fin nb → ZMod 2
  /-- Third-register factor `w ∈ 𝔽₂^{n_c}`. -/
  w : Fin nc → ZMod 2

/-- Rank-1 order-3 tensor `u ⊗ v ⊗ w` associated with a `BilinearTerm`. -/
def BilinearTerm.toTensor {na nb nc : ℕ} (t : BilinearTerm na nb nc) :
    Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc) :=
  fun i j k ↦ t.u i * t.v j * t.w k

theorem BilinearTerm.toTensor_apply {na nb nc : ℕ} (t : BilinearTerm na nb nc)
    (i : Fin na) (j : Fin nb) (k : Fin nc) :
    t.toTensor i j k = t.u i * t.v j * t.w k := by rfl

/-- Sum of rank-1 tensors of a list of bilinear terms. -/
def bilinearListSum {na nb nc : ℕ} (L : List (BilinearTerm na nb nc)) :
    Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc) :=
  (L.map BilinearTerm.toTensor).sum

/-- Bilinear flip along the third axis (`main.tex:563`): preserves the exact order-3 tensor sum. -/
theorem bilinearFlip_preserves_sum {na nb nc : ℕ}
    (u₁ u₂ : Fin na → ZMod 2) (v₁ v₂ : Fin nb → ZMod 2) (z : Fin nc → ZMod 2) :
    (⟨u₁ + u₂, v₁, z⟩ : BilinearTerm na nb nc).toTensor +
      (⟨u₂, v₁ + v₂, z⟩ : BilinearTerm na nb nc).toTensor =
    (⟨u₁, v₁, z⟩ : BilinearTerm na nb nc).toTensor +
      (⟨u₂, v₂, z⟩ : BilinearTerm na nb nc).toTensor := by
  funext i j k
  simp only [Pi.add_apply, BilinearTerm.toTensor_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (u₂ i * v₁ j * z k) * h2

/-- Bilinear plus transition (`main.tex:563`): preserves the exact order-3 tensor sum. -/
theorem bilinearPlus_preserves_sum {na nb nc : ℕ} (t₁ t₂ : BilinearTerm na nb nc) :
    (⟨t₁.u + t₂.u, t₁.v, t₁.w⟩ : BilinearTerm na nb nc).toTensor +
      (⟨t₂.u, t₁.v + t₂.v, t₂.w⟩ : BilinearTerm na nb nc).toTensor +
      (⟨t₂.u, t₁.v, t₁.w + t₂.w⟩ : BilinearTerm na nb nc).toTensor =
    t₁.toTensor + t₂.toTensor := by
  funext i j k
  simp only [Pi.add_apply, BilinearTerm.toTensor_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (t₂.u i * t₁.v j * t₁.w k + t₂.u i * t₁.v j * t₂.w k) * h2

/-- Embed a bilinear factor `u ∈ 𝔽₂^{n_a}` into the first block `[0, n_a)` of `𝔽₂^{n_a+n_b+n_c}`. -/
def embedVecA {na nb nc : ℕ} (u : Fin na → ZMod 2) : Fin (na + nb + nc) → ZMod 2 :=
  fun idx ↦ if h : idx.val < na then u ⟨idx.val, h⟩ else 0

/-- Embed a bilinear factor `v ∈ 𝔽₂^{n_b}` into the second block `[n_a, n_a+n_b)`. -/
def embedVecB {na nb nc : ℕ} (v : Fin nb → ZMod 2) : Fin (na + nb + nc) → ZMod 2 :=
  fun idx ↦ if h : na ≤ idx.val ∧ idx.val < na + nb then v ⟨idx.val - na, by omega⟩ else 0

/-- Embed a bilinear factor `w ∈ 𝔽₂^{n_c}` into the third block `[n_a+n_b, n_a+n_b+n_c)`. -/
def embedVecC {na nb nc : ℕ} (w : Fin nc → ZMod 2) : Fin (na + nb + nc) → ZMod 2 :=
  fun idx ↦ if h : na + nb ≤ idx.val then w ⟨idx.val - na - nb, by omega⟩ else 0

/-- Disjoint-block embedding of a bilinear tensor `G ∈ 𝔽₂^{n_a × n_b × n_c}` into a cubic tensor
of shape `(n_a + n_b + n_c)³` (`main.tex:582`). -/
def embedBilinearTensor {na nb nc : ℕ} (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc)) :
    Tensor (ZMod 2) (Fin (na + nb + nc)) (Fin (na + nb + nc)) (Fin (na + nb + nc)) :=
  fun x y z ↦
    if hx : x.val < na then
      if hy : na ≤ y.val ∧ y.val < na + nb then
        if hz : na + nb ≤ z.val then
          G ⟨x.val, hx⟩ ⟨y.val - na, by omega⟩ ⟨z.val - na - nb, by omega⟩
        else 0
      else 0
    else 0

/-- On the disjoint block `[0, n_a) × [n_a, n_a+n_b) × [n_a+n_b, n_a+n_b+n_c)`,
`Alt(embedBilinearTensor G)` recovers `G` entry-for-entry (`main.tex:582`). -/
theorem altTensor_embedBilinearTensor_block {na nb nc : ℕ}
    (G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc)) (i : Fin na) (j : Fin nb) (k : Fin nc) :
    altTensor (embedBilinearTensor G) ⟨i.val, by omega⟩ ⟨na + j.val, by omega⟩
      ⟨na + nb + k.val, by omega⟩ = G i j k := by
  rw [altTensor_apply]
  have h1 : embedBilinearTensor G ⟨i.val, by omega⟩ ⟨na + j.val, by omega⟩
      ⟨na + nb + k.val, by omega⟩ = G i j k := by
    have hy : na ≤ na + j.val ∧ na + j.val < na + nb := ⟨Nat.le_add_right _ _, by omega⟩
    have hz : na + nb ≤ na + nb + k.val := Nat.le_add_right _ _
    simp only [embedBilinearTensor, i.isLt, hy.1, hy.2, hz, and_self, dite_true,
      Nat.add_sub_cancel_left]
    have hk : (⟨na + nb + k.val - na - nb, by omega⟩ : Fin nc) = k := Fin.ext (by dsimp; omega)
    rw [hk]
  have h2 : embedBilinearTensor G ⟨i.val, by omega⟩ ⟨na + nb + k.val, by omega⟩
      ⟨na + j.val, by omega⟩ = 0 := by
    simp [embedBilinearTensor]
  have h3 : embedBilinearTensor G ⟨na + j.val, by omega⟩ ⟨na + nb + k.val, by omega⟩
      ⟨i.val, by omega⟩ = 0 := by
    simp [embedBilinearTensor]
  have h4 : embedBilinearTensor G ⟨na + j.val, by omega⟩ ⟨i.val, by omega⟩
      ⟨na + nb + k.val, by omega⟩ = 0 := by
    have : ¬ (na + j.val < na) := by omega
    simp [embedBilinearTensor, this]
  have h5 : embedBilinearTensor G ⟨na + nb + k.val, by omega⟩ ⟨i.val, by omega⟩
      ⟨na + j.val, by omega⟩ = 0 := by
    have : ¬ (na + nb + k.val < na) := by omega
    simp [embedBilinearTensor, this]
  have h6 : embedBilinearTensor G ⟨na + nb + k.val, by omega⟩ ⟨na + j.val, by omega⟩
      ⟨i.val, by omega⟩ = 0 := by
    have : ¬ (na + nb + k.val < na) := by omega
    simp [embedBilinearTensor, this]
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Any bilinear rank-`r` decomposition (`Cslib.Tensor.Rank r G`) embeds directly into a rank-`r`
skew-symmetric CP decomposition of `Alt(embedBilinearTensor G)` (`main.tex:561, 582`). -/
theorem hasCPRank_embedBilinearTensor_of_tensor_rank {na nb nc r : ℕ}
    {G : Tensor (ZMod 2) (Fin na) (Fin nb) (Fin nc)} (h : Tensor.Rank r G) :
    HasCPRank r (altTensor (embedBilinearTensor G)) := by
  rcases h with ⟨α, β, γ, hG⟩
  rw [hasCPRank_iff]
  let terms : List (CPTerm (na + nb + nc)) :=
    (List.finRange r).map fun q ↦
      ⟨embedVecA (fun i ↦ α q i), embedVecB (fun j ↦ β q j), embedVecC (fun k ↦ γ k q)⟩
  refine ⟨⟨terms, ?_⟩, by simp [terms]⟩
  have hterm_alt : ∀ q : Fin r,
      tripleWedge (embedVecA (fun i ↦ α q i)) (embedVecB (fun j ↦ β q j))
        (embedVecC (fun k ↦ γ k q)) =
      altTensor (embedBilinearTensor (fun i j k ↦ α q i * β q j * γ k q)) := by
    intro q
    funext x y z
    rw [tripleWedge_apply, altTensor_apply]
    have hsingle : ∀ a b c : Fin (na + nb + nc),
        embedVecA (fun i ↦ α q i) a * embedVecB (fun j ↦ β q j) b * embedVecC (fun k ↦ γ k q) c =
          embedBilinearTensor (fun i j k ↦ α q i * β q j * γ k q) a b c := by
      intro a b c
      simp only [embedVecA, embedVecB, embedVecC, embedBilinearTensor]
      split_ifs <;> simp
    rw [hsingle, hsingle, hsingle, hsingle, hsingle, hsingle]
  have hsum_list : (terms.map CPTerm.toTripleWedge).sum =
      ∑ q : Fin r, altTensor (embedBilinearTensor (fun i j k ↦ α q i * β q j * γ k q)) := by
    simp only [terms, List.map_map]
    have hmap : ((List.finRange r).map fun q ↦
        tripleWedge (embedVecA (fun i ↦ α q i)) (embedVecB (fun j ↦ β q j))
          (embedVecC (fun k ↦ γ k q))).sum =
        ∑ q : Fin r, tripleWedge (embedVecA (fun i ↦ α q i)) (embedVecB (fun j ↦ β q j))
          (embedVecC (fun k ↦ γ k q)) := by
      rw [← Fin.sum_univ_def]
    simpa [Function.comp_def, CPTerm.toTripleWedge_eq, hterm_alt] using hmap
  rw [hsum_list]
  funext x y z
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  have hembed_sum : embedBilinearTensor G =
      ∑ q : Fin r, embedBilinearTensor (fun i j k ↦ α q i * β q j * γ k q) := by
    funext a b c
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [embedBilinearTensor]
    split_ifs with ha hb hc
    · rw [← hG, Tensor.restrict_unit]
    all_goals simp
  rw [hembed_sum]
  simp only [altTensor_apply, Finset.sum_apply, Finset.sum_add_distrib]

/-! ### Convolution Tensor, Modular Reduction, and `GF(2^p)` Field Tensor (`main.tex:566–586`) -/

/-- Binary polynomial of degree `< p` associated with a coefficient vector `a : Fin p → ZMod 2`. -/
noncomputable def polyOfVec {p : ℕ} (a : Fin p → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin p, Polynomial.C (a i) * Polynomial.X ^ i.val

private lemma coeff_polyOfVec {p : ℕ} (a : Fin p → ZMod 2) (m : ℕ) :
    (polyOfVec a).coeff m = if h : m < p then a ⟨m, h⟩ else 0 := by
  rw [polyOfVec, poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro i _ hi
      have hne : m ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : m ≠ i.val := fun h ↦ hm (h ▸ i.isLt)
    simp [hne]

/-- Polynomial multiplication **convolution tensor** `G^{conv} ∈ 𝔽₂^{p × p × (2p - 1)}`
with `G^{conv}_{ijℓ} = 1` iff `i + j = ℓ` (`main.tex:574`). -/
def convTensor (p : ℕ) : Tensor (ZMod 2) (Fin p) (Fin p) (Fin (2 * p - 1)) :=
  fun i j l ↦ if i.val + j.val = l.val then 1 else 0

theorem convTensor_apply (p : ℕ) (i j : Fin p) (l : Fin (2 * p - 1)) :
    convTensor p i j l = if i.val + j.val = l.val then 1 else 0 := by rfl

/-- The bilinear map of `convTensor p` computes the exact binary polynomial product `a(x) b(x)`
(`main.tex:574`). -/
theorem convTensor_bil_eq_poly_mul (p : ℕ) (a b : Fin p → ZMod 2) (l : Fin (2 * p - 1)) :
    (convTensor p).bil a b l = (polyOfVec a * polyOfVec b).coeff l.val := by
  rw [Tensor.bil, Polynomial.coeff_mul]
  have hsub : (∑ ij ∈ Finset.antidiagonal l.val,
        (polyOfVec a).coeff ij.1 * (polyOfVec b).coeff ij.2) =
      ∑ ij ∈ (Finset.antidiagonal l.val).filter (fun nm : ℕ × ℕ ↦ nm.1 < p ∧ nm.2 < p),
        (polyOfVec a).coeff ij.1 * (polyOfVec b).coeff ij.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun nm _ ↦ ?_
    simp only [coeff_polyOfVec]
    split_ifs <;> simp_all
  rw [hsub]
  have h1 : (∑ i : Fin p, ∑ j : Fin p, convTensor p i j l * a i * b j) =
      ∑ ij ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun ij ↦ ij.1.val + ij.2.val = l.val),
        a ij.1 * b ij.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [convTensor_apply]
    split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun ij _ ↦ (ij.1.val, ij.2.val)) ?_ ?_ ?_ ?_
  · intro ij hij
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2, ij.1.isLt, ij.2.isLt⟩
  · intro x _ y _ hxy
    exact Prod.ext (Fin.ext (Prod.mk.inj hxy).1) (Fin.ext (Prod.mk.inj hxy).2)
  · intro nm hnm
    rcases Finset.mem_filter.mp hnm with ⟨hanti, h1lt, h2lt⟩
    exact ⟨(⟨nm.1, h1lt⟩, ⟨nm.2, h2lt⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_antidiagonal.mp hanti⟩, rfl⟩
  · intro ij _
    simp [coeff_polyOfVec, ij.1.isLt, ij.2.isLt]

/-- Modular reduction linear map `R : 𝔽₂^{2p - 1} → 𝔽₂^p` reducing `X^ℓ mod h(X)`
(`main.tex:575`). -/
noncomputable def modReductionMatrix (h : Polynomial (ZMod 2)) (p : ℕ) :
    Matrix (Fin p) (Fin (2 * p - 1)) (ZMod 2) :=
  Matrix.of fun k l ↦ ((Polynomial.X ^ l.val : Polynomial (ZMod 2)) % h).coeff k.val

/-- Finite field multiplication **field tensor** `G^{GF} ∈ 𝔽₂^{p × p × p}` (`main.tex:578`):
`G^{GF}_{ijk} = ∑_ℓ G^{conv}_{ijℓ} R_{kℓ}`. -/
noncomputable def gfMultTensor (h : Polynomial (ZMod 2)) (p : ℕ) :
    Tensor (ZMod 2) (Fin p) (Fin p) (Fin p) :=
  fun i j k ↦ ∑ l : Fin (2 * p - 1), convTensor p i j l * modReductionMatrix h p k l

theorem gfMultTensor_apply (h : Polynomial (ZMod 2)) (p : ℕ) (i j k : Fin p) :
    gfMultTensor h p i j k =
      ∑ l : Fin (2 * p - 1), convTensor p i j l * modReductionMatrix h p k l := by rfl

/-- Exact matrix-restriction identity `G^{GF} = restrict I I R G^{conv}` (`main.tex:578, 581`). -/
theorem gfMultTensor_eq_restrict_convTensor (h : Polynomial (ZMod 2)) (p : ℕ) :
    gfMultTensor h p = Tensor.restrict 1 1 (modReductionMatrix h p) (convTensor p) := by
  funext i j k
  rw [gfMultTensor_apply, Tensor.restrict]
  symm
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun l _ ↦ by
        simp only [Matrix.one_apply_eq, one_mul, mul_comm]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun l _ ↦ by
        simp [Matrix.one_apply_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [Matrix.one_apply_ne hi']
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- `G^{GF}` is a `Cslib.Tensor.IsRestriction` of `G^{conv}` (`main.tex:581, 584`). -/
theorem gfMultTensor_isRestriction_convTensor (h : Polynomial (ZMod 2)) (p : ℕ) :
    Tensor.IsRestriction (gfMultTensor h p) (convTensor p) :=
  ⟨1, 1, modReductionMatrix h p, (gfMultTensor_eq_restrict_convTensor h p).symm⟩

/-- Any rank-`r` bilinear decomposition of `G^{conv}` induces a rank-`r` decomposition of
`G^{GF}` by projecting the third factor through `R` (`main.tex:581`). -/
theorem gfMultTensor_rank_of_convTensor_rank {h : Polynomial (ZMod 2)} {p r : ℕ}
    (hr : Tensor.Rank r (convTensor p)) : Tensor.Rank r (gfMultTensor h p) :=
  hr.of_isRestriction (gfMultTensor_isRestriction_convTensor h p)

/-- The bilinear map of `gfMultTensor h p` computes polynomial multiplication modulo `h(X)`
(`main.tex:570, 578`). -/
theorem gfMultTensor_bil_eq_poly_mod {p : ℕ} (hp : 1 ≤ p) (h : Polynomial (ZMod 2))
    (a b : Fin p → ZMod 2) (k : Fin p) :
    (gfMultTensor h p).bil a b k = ((polyOfVec a * polyOfVec b) % h).coeff k.val := by
  have hdeg : (polyOfVec a * polyOfVec b).natDegree < 2 * p - 1 ∨
      polyOfVec a * polyOfVec b = 0 := by
    by_cases hz : polyOfVec a * polyOfVec b = 0
    · exact Or.inr hz
    · left
      have hda : (polyOfVec a).natDegree ≤ p - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [coeff_polyOfVec, dite_eq_right_of_eq_false (eq_false (by omega))]
      have hdb : (polyOfVec b).natDegree ≤ p - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [coeff_polyOfVec, dite_eq_right_of_eq_false (eq_false (by omega))]
      have hmul := Polynomial.natDegree_mul_le (p := polyOfVec a) (q := polyOfVec b)
      omega
  have hexpand : polyOfVec a * polyOfVec b =
      ∑ l : Fin (2 * p - 1),
        Polynomial.C ((polyOfVec a * polyOfVec b).coeff l.val) * Polynomial.X ^ l.val := by
    ext m
    rw [poly_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hm : m < 2 * p - 1
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro l _ hl
        have hne : m ≠ l.val := fun h' ↦ hl (Fin.ext h'.symm)
        simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · symm
      have hzero : (polyOfVec a * polyOfVec b).coeff m = 0 := by
        rcases hdeg with hd | hz
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [hz, Polynomial.coeff_zero]
      rw [hzero]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : m ≠ l.val := fun h' ↦ hm (h' ▸ l.isLt)
      simp [hne]
  have hmod_sum : ∀ (s : Finset (Fin (2 * p - 1))) (c : Fin (2 * p - 1) → ZMod 2),
      (∑ l ∈ s, Polynomial.C (c l) * Polynomial.X ^ l.val) % h =
        ∑ l ∈ s, Polynomial.C (c l) * ((Polynomial.X ^ l.val : Polynomial (ZMod 2)) % h) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.add_mod, ih]
      congr 1
      rcases zmod2_eq_zero_or_one (c x) with h0 | h0 <;> simp [h0]
  conv_rhs => rw [hexpand, hmod_sum, poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul]
  rw [Tensor.bil]
  have hcomm :
      (∑ i : Fin p, ∑ j : Fin p, gfMultTensor h p i j k * a i * b j) =
      ∑ l : Fin (2 * p - 1),
        (convTensor p).bil a b l * modReductionMatrix h p k l := by
    simp only [gfMultTensor_apply, Tensor.bil, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsw : ∀ j : Fin p,
        (∑ i : Fin p, ∑ l : Fin (2 * p - 1),
          convTensor p i j l * modReductionMatrix h p k l * a i * b j) =
        ∑ l : Fin (2 * p - 1), ∑ i : Fin p,
          convTensor p i j l * modReductionMatrix h p k l * a i * b j :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [convTensor_bil_eq_poly_mul, modReductionMatrix, Matrix.of_apply]

/-! ### Karatsuba Recursive Upper Bound `Rank (3^k) (convTensor (2^k))` (`main.tex:585`) -/

/-- Karatsuba restriction step: for every `m ≥ 1`, `convTensor (2 * m)` is a
`Cslib.Tensor.IsRestriction` of `3` independent copies of `convTensor m` (`main.tex:585`). -/
theorem convTensor_double_isRestriction_dsum3 {m : ℕ} (hm : 1 ≤ m) :
    Tensor.IsRestriction (convTensor (2 * m))
      (Tensor.dsum fun _ : Fin 3 ↦ convTensor m) := by
  let α : Matrix (Fin 3 × Fin m) (Fin (2 * m)) (ZMod 2) :=
    Matrix.of fun p i ↦
      if p.1 = 0 then (if i.val = p.2.val then 1 else 0)
      else if p.1 = 1 then (if i.val = m + p.2.val then 1 else 0)
      else (if i.val = p.2.val ∨ i.val = m + p.2.val then 1 else 0)
  let γ : Matrix (Fin (2 * (2 * m) - 1)) (Fin 3 × Fin (2 * m - 1)) (ZMod 2) :=
    Matrix.of fun l p ↦
      if p.1 = 0 then (if l.val = p.2.val then 1 else 0) + (if l.val = m + p.2.val then 1 else 0)
      else if p.1 = 1 then
        (if l.val = m + p.2.val then 1 else 0) + (if l.val = 2 * m + p.2.val then 1 else 0)
      else if l.val = m + p.2.val then 1 else 0
  refine ⟨α, α, γ, ?_⟩
  funext i j l
  rw [convTensor_apply, Tensor.restrict]
  -- Simplify the direct sum over `Fin 3 × Fin m`, `Fin 3 × Fin m`, `Fin 3 × Fin (2*m-1)`.
  have hsum3 :
      (∑ p : Fin 3 × Fin m, ∑ q : Fin 3 × Fin m, ∑ r : Fin 3 × Fin (2 * m - 1),
        α p i * α q j * γ l r * (Tensor.dsum fun _ : Fin 3 ↦ convTensor m) p q r) =
      ∑ s : Fin 3, ∑ u : Fin m, ∑ v : Fin m, ∑ d : Fin (2 * m - 1),
        α (s, u) i * α (s, v) j * γ l (s, d) * convTensor m u v d := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun d _ ↦ by simp [Tensor.dsum_apply]
      · intro s3 _ hs3; exact Finset.sum_eq_zero fun d _ ↦ by
          simp [Tensor.dsum_apply, hs3.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
    · intro s2 _ hs2; exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [Tensor.dsum_apply, hs2.symm]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [hsum3, Fin.sum_univ_three]
  -- Evaluate each of the 3 Karatsuba branches `s = 0, 1, 2`.
  have hbranch : ∀ (s : Fin 3),
      (∑ u : Fin m, ∑ v : Fin m, ∑ d : Fin (2 * m - 1),
        α (s, u) i * α (s, v) j * γ l (s, d) * convTensor m u v d) =
      ∑ u : Fin m, ∑ v : Fin m,
        α (s, u) i * α (s, v) j * γ l (s, ⟨u.val + v.val, by omega⟩) := by
    intro s
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single ⟨u.val + v.val, by omega⟩]
    · simp [convTensor_apply]
    · intro d _ hd
      have hne : u.val + v.val ≠ d.val := fun h ↦ hd (Fin.ext h.symm)
      simp [convTensor_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hbranch 0, hbranch 1, hbranch 2]
  have h0 : (∑ u : Fin m, ∑ v : Fin m,
      α (0, u) i * α (0, v) j * γ l (0, ⟨u.val + v.val, by omega⟩)) =
      if i.val < m ∧ j.val < m then
        (if l.val = i.val + j.val then 1 else 0) + (if l.val = m + (i.val + j.val) then 1 else 0)
      else 0 := by
    by_cases hi : i.val < m
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · by_cases hj : j.val < m
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp [α, γ, hi, hj]
          · intro v _ hv
            have hne : j.val ≠ v.val := fun h ↦ hv (Fin.ext h.symm)
            simp [α, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hne : j.val ≠ v.val := fun h ↦ hj (h ▸ v.isLt)
          simp [α, hne]
      · intro u _ hu
        have hne : i.val ≠ u.val := fun h ↦ hu (Fin.ext h.symm)
        exact Finset.sum_eq_zero fun v _ ↦ by simp [α, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : i.val ≠ u.val := fun h ↦ hi (h ▸ u.isLt)
      simp [α, hne]
  have h1 : (∑ u : Fin m, ∑ v : Fin m,
      α (1, u) i * α (1, v) j * γ l (1, ⟨u.val + v.val, by omega⟩)) =
      if m ≤ i.val ∧ m ≤ j.val then
        (if l.val = m + ((i.val - m) + (j.val - m)) then 1 else 0) +
        (if l.val = 2 * m + ((i.val - m) + (j.val - m)) then 1 else 0)
      else 0 := by
    by_cases hi : m ≤ i.val
    · rw [Finset.sum_eq_single ⟨i.val - m, by omega⟩]
      · by_cases hj : m ≤ j.val
        · rw [Finset.sum_eq_single ⟨j.val - m, by omega⟩]
          · have hi_eq : m + (i.val - m) = i.val := by omega
            have hj_eq : m + (j.val - m) = j.val := by omega
            simp only [α, γ, Matrix.of_apply, Fin.isValue, one_ne_zero, ite_false, ite_true,
              hi, hj, and_self, hi_eq, hj_eq, one_mul]
          · intro v _ hv
            have hnej : j.val ≠ m + v.val := by
              intro h; apply hv; apply Fin.ext; dsimp; omega
            simp [α, hnej]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hnej : j.val ≠ m + v.val := by omega
          simp [α, hnej]
      · intro u _ hu
        have hnei : i.val ≠ m + u.val := by
          intro h; apply hu; apply Fin.ext; dsimp; omega
        exact Finset.sum_eq_zero fun v _ ↦ by simp [α, hnei]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      have hnei : i.val ≠ m + u.val := by omega
      simp [α, hnei]
  -- Evaluate branch 2 using `i0 = if i < m then i else i - m` (avoiding `omega` on `% m`).
  let i0 : Fin m := if hi : i.val < m then ⟨i.val, hi⟩ else ⟨i.val - m, by omega⟩
  let j0 : Fin m := if hj : j.val < m then ⟨j.val, hj⟩ else ⟨j.val - m, by omega⟩
  have hi0_or : i.val = i0.val ∨ i.val = m + i0.val := by
    dsimp only [i0]; split_ifs with hi
    · exact Or.inl rfl
    · right; dsimp; omega
  have hj0_or : j.val = j0.val ∨ j.val = m + j0.val := by
    dsimp only [j0]; split_ifs with hj
    · exact Or.inl rfl
    · right; dsimp; omega
  have h2 : (∑ u : Fin m, ∑ v : Fin m,
      α (2, u) i * α (2, v) j * γ l (2, ⟨u.val + v.val, by omega⟩)) =
      if l.val = m + (i0.val + j0.val) then 1 else 0 := by
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single j0]
      · simp only [α, γ, Matrix.of_apply, Fin.isValue, (by decide : (2 : Fin 3) ≠ 0),
          (by decide : (2 : Fin 3) ≠ 1), ite_false, hi0_or, hj0_or, ite_true, one_mul]
      · intro v _ hv
        have hnev : ¬ (j.val = v.val ∨ j.val = m + v.val) := by
          intro h; apply hv; apply Fin.ext
          rcases hj0_or with hj0' | hj0' <;> rcases h with h | h <;> omega
        simp [α, hnev]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      have hneu : ¬ (i.val = u.val ∨ i.val = m + u.val) := by
        intro h; apply hu; apply Fin.ext
        rcases hi0_or with hi0' | hi0' <;> rcases h with h | h <;> omega
      exact Finset.sum_eq_zero fun v _ ↦ by simp [α, hneu]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0, h1, h2]
  have hz2 : (2 : ZMod 2) = 0 := rfl
  have hcomm_eq : (i.val + j.val = l.val) ↔ (l.val = i.val + j.val) := eq_comm
  simp only [hcomm_eq]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · have hi0v : i0.val = i.val := by simp [i0, hi]
    have hj0v : j0.val = j.val := by simp [j0, hj]
    have hni : ¬ (m ≤ i.val) := by omega
    simp only [hi, hj, hni, hi0v, hj0v, and_self, false_and, ite_true, ite_false, add_zero]
    linear_combination (if l.val = m + (i.val + j.val) then (1 : ZMod 2) else 0) * hz2
  · have hi0v : i0.val = i.val := by simp [i0, hi]
    have hj0v : j0.val = j.val - m := by simp [j0, hj]
    have hni : ¬ (m ≤ i.val) := by omega
    have hsum_eq : m + (i.val + (j.val - m)) = i.val + j.val := by omega
    simp [hi, hj, hni, hi0v, hj0v, hsum_eq]
  · have hi0v : i0.val = i.val - m := by simp [i0, hi]
    have hj0v : j0.val = j.val := by simp [j0, hj]
    have hnj : ¬ (m ≤ j.val) := by omega
    have hsum_eq : m + (i.val - m + j.val) = i.val + j.val := by omega
    simp [hi, hnj, hi0v, hj0v, hsum_eq]
  · have hi0v : i0.val = i.val - m := by simp [i0, hi]
    have hj0v : j0.val = j.val - m := by simp [j0, hj]
    have hi' : m ≤ i.val := by omega
    have hj' : m ≤ j.val := by omega
    have hsum_eq : 2 * m + (i.val - m + (j.val - m)) = i.val + j.val := by omega
    simp only [hi, hj, hi', hj', hi0v, hj0v, hsum_eq, and_self, ite_true, ite_false, zero_add]
    linear_combination (if l.val = m + (i.val - m + (j.val - m)) then (1 : ZMod 2) else 0) * hz2

/-- **Karatsuba Recursive Rank Bound** (`main.tex:585`): for all `k : ℕ`, the polynomial
convolution tensor of size `2^k` has bilinear rank at most `3^k`. -/
theorem convTensor_karatsuba_rank (k : ℕ) :
    Tensor.Rank (3 ^ k) (convTensor (2 ^ k)) := by
  induction k with
  | zero =>
    refine ⟨1, 1, 1, ?_⟩
    funext i j l
    fin_cases i; fin_cases j; fin_cases l
    rw [Tensor.restrict_unit]
    simp [convTensor_apply, Matrix.one_apply]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    rw [hpow, h3]
    exact (ih.dsum 3).of_isRestriction (convTensor_double_isRestriction_dsum3 hpos)

/-! ### Exact `GF(2^2)` Rank `3` (Fig. 4) and `GF(2^6)` Rank `15` (`main.tex:586`, Table 2) -/

/-- Irreducible polynomial `h₂(X) = X² + X + 1` defining `GF(2²)` (Fig. 4, Table 2). -/
noncomputable def gf2Poly2 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

/-- Explicit entry table of `GF(2²)` multiplication mod `X² + X + 1` (5 nonzero entries, Fig. 4). -/
def gf4Entry (i j k : Fin 2) : ZMod 2 :=
  if k = 0 then (if i = 0 ∧ j = 0 ∨ i = 1 ∧ j = 1 then 1 else 0)
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

private lemma modReductionMatrix_gf2Poly2 :
    modReductionMatrix gf2Poly2 2 = Matrix.of ![![1, 0, 1], ![0, 1, 1]] := by
  have hdeg : gf2Poly2.natDegree = 2 := by
    simp only [gf2Poly2]
    compute_degree!
  have hmon : gf2Poly2.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [gf2Poly2, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have h0 : ((Polynomial.X ^ 0 : Polynomial (ZMod 2)) % gf2Poly2) = 1 := by
    rw [pow_zero]
    exact (Polynomial.mod_eq_self_iff hmon.ne_zero).mpr
      (by rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; decide)
  have h1 : ((Polynomial.X ^ 1 : Polynomial (ZMod 2)) % gf2Poly2) = Polynomial.X := by
    rw [pow_one]
    exact (Polynomial.mod_eq_self_iff hmon.ne_zero).mpr
      (by rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; decide)
  have h2 : ((Polynomial.X ^ 2 : Polynomial (ZMod 2)) % gf2Poly2) = Polynomial.X + 1 := by
    have hdiv : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) =
        gf2Poly2 * 1 + (Polynomial.X + 1) := by
      simp only [gf2Poly2, mul_one]
      have hz2 : (2 : Polynomial (ZMod 2)) = 0 := by ext n; simp [CharTwo.two_eq_zero]
      linear_combination -(Polynomial.X + 1) * hz2
    have hlt : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree < gf2Poly2.degree := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      have h1d : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree ≤ 1 :=
        (Polynomial.degree_add_le _ _).trans (by simp)
      exact lt_of_le_of_lt h1d (by decide)
    have hmul0 : (gf2Poly2 * 1) % gf2Poly2 = 0 :=
      EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _)
    rw [hdiv, Polynomial.add_mod, hmul0, zero_add]
    exact (Polynomial.mod_eq_self_iff hmon.ne_zero).mpr hlt
  ext k l
  rw [modReductionMatrix, Matrix.of_apply]
  fin_cases l
  · simp only [Fin.zero_eta, h0, Matrix.of_apply]
    fin_cases k <;> simp [Polynomial.coeff_one]
  · simp only [Fin.mk_one, h1, Matrix.of_apply]
    fin_cases k <;> simp [Polynomial.coeff_X]
  · change ((Polynomial.X ^ 2 : Polynomial (ZMod 2)) % gf2Poly2).coeff k.val = _
    rw [h2]
    fin_cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- Explicit table of entries of `gfMultTensor gf2Poly2 2` (5 nonzero entries, Fig. 4). -/
theorem gfMultTensor_gf4_eq (i j k : Fin 2) :
    gfMultTensor gf2Poly2 2 i j k = gf4Entry i j k := by
  rw [gfMultTensor_apply, modReductionMatrix_gf2Poly2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [convTensor_apply, gf4Entry, Fin.sum_univ_three]

/-- Exact bilinear rank upper bound for `GF(2²)` multiplication: `Rank 3` (Fig. 4, Table 2). -/
theorem gfMultTensor_gf4_rank_three : Tensor.Rank 3 (gfMultTensor gf2Poly2 2) := by
  let α : Matrix (Fin 3) (Fin 2) (ZMod 2) := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  let γ : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 0], ![1, 0, 1]]
  refine ⟨α, α, γ, ?_⟩
  funext i j k
  rw [gfMultTensor_gf4_eq, Tensor.restrict_unit]
  have hdec : ∀ i j k : Fin 2, ∑ r : Fin 3, α r i * α r j * γ k r = gf4Entry i j k := by decide
  exact hdec i j k

/-- Exact optimality for `GF(2²)`: `¬ Tensor.Rank 2 (gfMultTensor gf2Poly2 2)` (Fig. 4, Table 2). -/
theorem gfMultTensor_gf4_not_rank_two : ¬ Tensor.Rank 2 (gfMultTensor gf2Poly2 2) := by
  rintro ⟨α, β, γ, hG⟩
  -- Every nontrivial linear combination `c 0 • G(·,·,0) + c 1 • G(·,·,1)` has determinant 1.
  have hdet_nonzero : ∀ c : Fin 2 → ZMod 2, c ≠ 0 →
      (Matrix.of fun i j : Fin 2 ↦
        c 0 * gfMultTensor gf2Poly2 2 i j 0 + c 1 * gfMultTensor gf2Poly2 2 i j 1).det = 1 := by
    intro c hc
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, gfMultTensor_gf4_eq]
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
    · exfalso; apply hc; funext i; fin_cases i <;> assumption
    · rw [h0, h1]; decide
    · rw [h0, h1]; decide
    · rw [h0, h1]; decide
  -- Pick a nonzero `c` annihilating column 1 of `γ`: `c 0 * γ 0 1 + c 1 * γ 1 1 = 0`.
  have hex_c : ∃ c : Fin 2 → ZMod 2, c ≠ 0 ∧ c 0 * γ 0 1 + c 1 * γ 1 1 = 0 := by
    rcases zmod2_eq_zero_or_one (γ 0 1) with h01 | h01
    · exact ⟨![1, 0], fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0),
        by simp [h01]⟩
    · rcases zmod2_eq_zero_or_one (γ 1 1) with h11 | h11
      · exact ⟨![0, 1], fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 1),
          by simp [h11]⟩
      · exact ⟨![1, 1], fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h 0),
          by simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, h01,
            h11]; decide⟩
  rcases hex_c with ⟨c, hc0, hc_ann⟩
  -- Then `c 0 • G(·,·,0) + c 1 • G(·,·,1)` is rank ≤ 1 (`scalar • (α 0 ⊗ β 0)`), so its det is 0!
  have hdet0 : (Matrix.of fun i j : Fin 2 ↦
      c 0 * gfMultTensor gf2Poly2 2 i j 0 + c 1 * gfMultTensor gf2Poly2 2 i j 1).det = 0 := by
    have hentry : ∀ i j : Fin 2,
        c 0 * gfMultTensor gf2Poly2 2 i j 0 + c 1 * gfMultTensor gf2Poly2 2 i j 1 =
          (c 0 * γ 0 0 + c 1 * γ 1 0) * (α 0 i * β 0 j) := by
      intro i j
      rw [← hG, Tensor.restrict_unit, Tensor.restrict_unit, Fin.sum_univ_two, Fin.sum_univ_two]
      linear_combination (α 1 i * β 1 j) * hc_ann
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, hentry]
    ring
  have h1 := hdet_nonzero c hc0
  rw [hdet0] at h1
  exact zero_ne_one h1

/-- Primitive irreducible polynomial `h₆(X) = X⁶ + X + 1` defining `GF(2⁶)` (`main.tex:586`,
Table 2). -/
noncomputable def gf2Poly6 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 6 + Polynomial.X + 1

private def gf6ModRow : Fin 11 → Fin 6 → ZMod 2
  | 0 => ![1, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0]
  | 2 => ![0, 0, 1, 0, 0, 0]
  | 3 => ![0, 0, 0, 1, 0, 0]
  | 4 => ![0, 0, 0, 0, 1, 0]
  | 5 => ![0, 0, 0, 0, 0, 1]
  | 6 => ![1, 1, 0, 0, 0, 0]
  | 7 => ![0, 1, 1, 0, 0, 0]
  | 8 => ![0, 0, 1, 1, 0, 0]
  | 9 => ![0, 0, 0, 1, 1, 0]
  | 10 => ![0, 0, 0, 0, 1, 1]

private lemma modReductionMatrix_gf2Poly6 (k : Fin 6) (l : Fin 11) :
    modReductionMatrix gf2Poly6 6 k l = gf6ModRow l k := by
  have hdeg : gf2Poly6.natDegree = 6 := by
    simp only [gf2Poly6]
    compute_degree!
  have hmon : gf2Poly6.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [gf2Poly6, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hsmall : ∀ d : ℕ, d < 6 →
      ((Polynomial.X ^ d : Polynomial (ZMod 2)) % gf2Poly6) = Polynomial.X ^ d := by
    intro d hd
    refine (Polynomial.mod_eq_self_iff hmon.ne_zero).mpr ?_
    rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast hd
  have hbig : ∀ d : ℕ, d < 5 →
      ((Polynomial.X ^ (6 + d) : Polynomial (ZMod 2)) % gf2Poly6) =
        Polynomial.X ^ (d + 1) + Polynomial.X ^ d := by
    intro d hd
    have hdiv : (Polynomial.X ^ (6 + d) : Polynomial (ZMod 2)) =
        gf2Poly6 * Polynomial.X ^ d + (Polynomial.X ^ (d + 1) + Polynomial.X ^ d) := by
      simp only [gf2Poly6, add_mul, one_mul, pow_add]
      have hz2 : (2 : Polynomial (ZMod 2)) = 0 := by ext m; simp [CharTwo.two_eq_zero]
      have hx1 : (Polynomial.X : Polynomial (ZMod 2)) * Polynomial.X ^ d =
          Polynomial.X ^ (d + 1) := by
        rw [pow_succ']
      rw [hx1]
      linear_combination -(Polynomial.X ^ (d + 1) + Polynomial.X ^ d) * hz2
    have hlt : (Polynomial.X ^ (d + 1) + Polynomial.X ^ d : Polynomial (ZMod 2)).degree <
        gf2Poly6.degree := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      have hle : (Polynomial.X ^ (d + 1) + Polynomial.X ^ d : Polynomial (ZMod 2)).degree ≤
          ((d + 1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
        · rw [Polynomial.degree_X_pow]
        · rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.le_succ d
      exact lt_of_le_of_lt hle (by exact_mod_cast (by omega : d + 1 < 6))
    have hmul0 : (gf2Poly6 * Polynomial.X ^ d) % gf2Poly6 = 0 :=
      EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _)
    rw [hdiv, Polynomial.add_mod, hmul0, zero_add]
    exact (Polynomial.mod_eq_self_iff hmon.ne_zero).mpr hlt
  rw [modReductionMatrix, Matrix.of_apply]
  fin_cases l
  · change ((Polynomial.X ^ 0 : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hsmall 0 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_one]
  · change ((Polynomial.X ^ 1 : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hsmall 1 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X]
  · change ((Polynomial.X ^ 2 : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hsmall 2 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow]
  · change ((Polynomial.X ^ 3 : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hsmall 3 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow]
  · change ((Polynomial.X ^ 4 : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hsmall 4 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow]
  · change ((Polynomial.X ^ 5 : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hsmall 5 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow]
  · change ((Polynomial.X ^ (6 + 0) : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hbig 0 (by decide)]
    fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X, Polynomial.coeff_one]
  · change ((Polynomial.X ^ (6 + 1) : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hbig 1 (by decide)]
    fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · change ((Polynomial.X ^ (6 + 2) : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hbig 2 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow]
  · change ((Polynomial.X ^ (6 + 3) : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hbig 3 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow]
  · change ((Polynomial.X ^ (6 + 4) : Polynomial (ZMod 2)) % gf2Poly6).coeff k.val = _
    rw [hbig 4 (by decide)]; fin_cases k <;> simp [gf6ModRow, Polynomial.coeff_X_pow]

/-- Evaluation matrix `α : (Fin 5 × Fin 2) × Fin 6 → 𝔽₂` encoding `GF(2⁶) ≅ GF(4)[Y]/(Y³ + ...)`
at the 5 projective points `ℙ¹(GF(4)) = {0, 1, w, w + 1, ∞}` (`w = x + x³ + x⁴ + x⁵`). -/
private def gf64AlphaRow : Fin 5 → Fin 2 → Fin 6 → ZMod 2
  | 0, 0 => ![1, 0, 0, 1, 1, 0]
  | 0, 1 => ![0, 0, 0, 1, 1, 1]
  | 1, 0 => ![1, 1, 1, 0, 1, 0]
  | 1, 1 => ![0, 0, 0, 0, 0, 1]
  | 2, 0 => ![1, 0, 1, 1, 1, 0]
  | 2, 1 => ![0, 1, 1, 1, 1, 0]
  | 3, 0 => ![1, 1, 0, 0, 1, 0]
  | 3, 1 => ![0, 1, 1, 0, 0, 0]
  | 4, 0 => ![0, 0, 1, 1, 1, 0]
  | 4, 1 => ![0, 0, 0, 0, 1, 1]

/-- Interpolation-and-projection matrix `γ : Fin 6 × (Fin 5 × Fin 2) → 𝔽₂` reconstructing the
`GF(2⁶)` product from the 5 `GF(4)` pointwise multiplications. -/
private def gf64GammaRow : Fin 6 → Fin 5 → Fin 2 → ZMod 2
  | 0 => ![![1, 1], ![0, 1], ![0, 0], ![0, 0], ![0, 1]]
  | 1 => ![![0, 1], ![1, 1], ![0, 1], ![1, 0], ![1, 0]]
  | 2 => ![![0, 0], ![1, 0], ![0, 0], ![1, 0], ![0, 1]]
  | 3 => ![![1, 0], ![1, 0], ![0, 0], ![0, 1], ![0, 0]]
  | 4 => ![![0, 0], ![0, 0], ![1, 1], ![1, 0], ![1, 0]]
  | 5 => ![![0, 1], ![0, 0], ![0, 1], ![0, 1], ![0, 0]]

/-- `GF(2⁶)` multiplication is a `Cslib.Tensor.IsRestriction` of `5` independent copies of
`GF(2²)` multiplication via Lagrange interpolation over `ℙ¹(GF(4))` (`main.tex:586`, Table 2). -/
theorem gfMultTensor_gf64_isRestriction_dsum5 :
    Tensor.IsRestriction (gfMultTensor gf2Poly6 6)
      (Tensor.dsum fun _ : Fin 5 ↦ gfMultTensor gf2Poly2 2) := by
  let α : Matrix (Fin 5 × Fin 2) (Fin 6) (ZMod 2) := Matrix.of fun p i ↦ gf64AlphaRow p.1 p.2 i
  let γ : Matrix (Fin 6) (Fin 5 × Fin 2) (ZMod 2) := Matrix.of fun k p ↦ gf64GammaRow k p.1 p.2
  refine ⟨α, α, γ, ?_⟩
  funext i j k
  rw [gfMultTensor_apply, Tensor.restrict]
  have hlhs : (∑ l : Fin 11, convTensor 6 i j l * modReductionMatrix gf2Poly6 6 k l) =
      gf6ModRow ⟨i.val + j.val, by omega⟩ k := by
    rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩]
    · rw [convTensor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
        modReductionMatrix_gf2Poly6]
    · intro l _ hl
      have hne : i.val + j.val ≠ l.val := fun h ↦ hl (Fin.ext h.symm)
      rw [convTensor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs :
      (∑ p : Fin 5 × Fin 2, ∑ q : Fin 5 × Fin 2, ∑ r : Fin 5 × Fin 2,
        α p i * α q j * γ k r * (Tensor.dsum fun _ : Fin 5 ↦ gfMultTensor gf2Poly2 2) p q r) =
      ∑ s : Fin 5, ∑ u : Fin 2, ∑ v : Fin 2, ∑ z : Fin 2,
        gf64AlphaRow s u i * gf64AlphaRow s v j * gf64GammaRow k s z * gf4Entry u v z := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · refine Finset.sum_congr rfl fun z _ ↦ by
          simp [α, γ, Tensor.dsum_apply, gfMultTensor_gf4_eq]
      · intro s3 _ hs3; exact Finset.sum_eq_zero fun z _ ↦ by
          simp [Tensor.dsum_apply, hs3.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
    · intro s2 _ hs2; exact Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [Tensor.dsum_apply, hs2.symm]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [hlhs, hrhs]
  have hdec : ∀ i j k : Fin 6,
      (∑ s : Fin 5, ∑ u : Fin 2, ∑ v : Fin 2, ∑ z : Fin 2,
        gf64AlphaRow s u i * gf64AlphaRow s v j * gf64GammaRow k s z * gf4Entry u v z) =
      gf6ModRow ⟨i.val + j.val, by omega⟩ k := by
    decide
  exact hdec i j k

/-- **Direct Field-Tensor Rank 15 for `GF(2⁶)`** (`main.tex:586`, Table 2):
`gfMultTensor gf2Poly6 6` has bilinear rank at most `15` (versus convolution rank `17`). -/
theorem gfMultTensor_gf64_rank_fifteen : Tensor.Rank 15 (gfMultTensor gf2Poly6 6) :=
  (gfMultTensor_gf4_rank_three.dsum 5).of_isRestriction gfMultTensor_gf64_isRestriction_dsum5

/-- Embedding the `GF(2⁶)` field tensor yields a 15-CCZ (15-Toffoli) quantum circuit on 18 qubits
(`main.tex:586`, Table 2). -/
theorem hasCPRank_embed_gf64_fifteen :
    HasCPRank 15 (altTensor (embedBilinearTensor (gfMultTensor gf2Poly6 6))) :=
  hasCPRank_embedBilinearTensor_of_tensor_rank gfMultTensor_gf64_rank_fifteen

end Papers.arxiv_2602_15285
