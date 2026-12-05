module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29119.ComplexCircuits
import Mathlib.Tactic

/-!
# Mixed-Radix Cooley–Tukey Complex and Real-Packed DFT / IDFT Circuits

This module proves the two-factor mixed-radix Cooley–Tukey identities for `dftMatrix` and
`invDftMatrix`, builds inductive mixed-radix Cooley–Tukey complex layered circuits
(`complexDftCircuit`, `complexInvDftCircuit`), and derives the real-packed `LayeredCircuit`s
(`dftCircuit`, `invDftCircuit`) via the canonical `ComplexLayeredCircuit.toRealCircuit` embedding,
from Section 3.1 of Franchino, Moliner, and Välimäki (arXiv:2609.29119v1) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_29119.dftMatrix_mul_cooleyTukey_entry`,
  `Papers.arxiv_2609_29119.dftMatrix_mulVec_cooleyTukey`,
  `Papers.arxiv_2609_29119.invDftMatrix_mul_cooleyTukey_entry`,
  `Papers.arxiv_2609_29119.invDftMatrix_mulVec_cooleyTukey`: two-factor mixed-radix Cooley–Tukey
  identities for `dftMatrix (m * L)` and `invDftMatrix (m * L)`.
* `Papers.arxiv_2609_29119.complexDftCircuit`,
  `Papers.arxiv_2609_29119.complexInvDftCircuit`: inductive mixed-radix Cooley–Tukey complex
  layered circuits realizing `dftMatrix` and `invDftMatrix` in `factors.length` layers of complex
  width at most `r`.
* `Papers.arxiv_2609_29119.dftCircuit`, `Papers.arxiv_2609_29119.invDftCircuit`: real-packed
  Cooley–Tukey `LayeredCircuit`s obtained via `ComplexLayeredCircuit.toRealCircuit`, achieving
  depth `factors.length`, real block width at most `2 * r`, and exact evaluation of `dftMatrix` and
  `invDftMatrix`.

## Source correspondence

* Section 3.1 (lines 358–361, 413) ↔ `dftMatrix_mul_cooleyTukey_entry`,
  `dftMatrix_mulVec_cooleyTukey`, `invDftMatrix_mul_cooleyTukey_entry`,
  `invDftMatrix_mulVec_cooleyTukey`, `complexDftCircuit`, `complexInvDftCircuit`, `dftCircuit`,
  `invDftCircuit`, `dftCircuit_eval`, `invDftCircuit_eval`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Mixed-Radix Cooley–Tukey Identities -/

private lemma cexp_neg_two_pi_I_mul_nat (k : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have h : -2 * Real.pi * Complex.I * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I (-k : ℤ)

private lemma cexp_pos_two_pi_I_mul_nat (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have h : 2 * Real.pi * Complex.I * (k : ℂ) = ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]; exact Complex.exp_int_mul_two_pi_mul_I (k : ℤ)

/-- Entrywise mixed-radix Cooley–Tukey factorisation of `dftMatrix (m * L)`. -/
theorem dftMatrix_mul_cooleyTukey_entry {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (p₀ j₀ : Fin L) (p₁ j₁ : Fin m) :
    dftMatrix (m * L)
        ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩
        ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩ =
      dftMatrix L p₀ j₀ *
        Complex.exp (-2 * Real.pi * Complex.I * (p₁.val : ℂ) * (j₀.val : ℂ) / ((m * L : ℕ) : ℂ)) *
        dftMatrix m p₁ j₁ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  simp only [dftMatrix_apply]
  have h1 := cexp_neg_two_pi_I_mul_nat (p₀.val * j₁.val)
  symm
  rw [← one_mul (_ * _ * _), ← h1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; field_simp [hm0, hL0]; ring

/-- Matrix-vector mixed-radix Cooley–Tukey factorisation of `dftMatrix (m * L)`. -/
theorem dftMatrix_mulVec_cooleyTukey {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (z : Fin (m * L) → ℂ) (p₀ : Fin L) (p₁ : Fin m) :
    (dftMatrix (m * L)).mulVec z
        ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩ =
      ∑ j₀ : Fin L, dftMatrix L p₀ j₀ *
        ∑ j₁ : Fin m,
          Complex.exp (-2 * Real.pi * Complex.I * (p₁.val : ℂ) * (j₀.val : ℂ) /
            ((m * L : ℕ) : ℂ)) * dftMatrix m p₁ j₁ *
          z ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have heq :
      (∑ j : Fin (m * L),
          dftMatrix (m * L)
            ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩ j *
            z j) =
        ∑ p : Fin m × Fin L,
          dftMatrix (m * L)
            ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩
            (mixedRadixEquiv m L p) * z (mixedRadixEquiv m L p) :=
    Fintype.sum_equiv (mixedRadixEquiv m L).symm _ _ fun j ↦ by simp
  rw [heq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hmr : mixedRadixEquiv m L (j₁, j₀) =
      ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩ :=
    Fin.ext (mixedRadixEquiv_val m L (j₁, j₀))
  rw [hmr, dftMatrix_mul_cooleyTukey_entry hm hL p₀ j₀ p₁ j₁]; ring

/-- Entrywise mixed-radix Cooley–Tukey factorisation of `invDftMatrix (m * L)`. -/
theorem invDftMatrix_mul_cooleyTukey_entry {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (p₀ j₀ : Fin L) (p₁ j₁ : Fin m) :
    invDftMatrix (m * L)
        ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩
        ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩ =
      invDftMatrix L p₀ j₀ *
        Complex.exp (2 * Real.pi * Complex.I * (p₁.val : ℂ) * (j₀.val : ℂ) / ((m * L : ℕ) : ℂ)) *
        invDftMatrix m p₁ j₁ := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  simp only [invDftMatrix_apply]
  have hinv : (((m * L : ℕ) : ℂ))⁻¹ = (L : ℂ)⁻¹ * (m : ℂ)⁻¹ := by
    push_cast; rw [mul_inv, mul_comm]
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * (((j₁.val * L + j₀.val : ℕ) : ℂ)) *
          (((p₀.val * m + p₁.val : ℕ) : ℂ)) / ((m * L : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (j₀.val : ℂ) * (p₀.val : ℂ) / (L : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (p₁.val : ℂ) * (j₀.val : ℂ) / ((m * L : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (j₁.val : ℂ) * (p₁.val : ℂ) / (m : ℂ)) := by
    have h1 := cexp_pos_two_pi_I_mul_nat (p₀.val * j₁.val)
    symm
    rw [← one_mul (_ * _ * _), ← h1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hm0, hL0]; ring
  rw [hinv, hexp]; ring

/-- Matrix-vector mixed-radix Cooley–Tukey factorisation of `invDftMatrix (m * L)`. -/
theorem invDftMatrix_mulVec_cooleyTukey {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (z : Fin (m * L) → ℂ) (p₀ : Fin L) (p₁ : Fin m) :
    (invDftMatrix (m * L)).mulVec z
        ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩ =
      ∑ j₀ : Fin L, invDftMatrix L p₀ j₀ *
        ∑ j₁ : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (p₁.val : ℂ) * (j₀.val : ℂ) /
            ((m * L : ℕ) : ℂ)) * invDftMatrix m p₁ j₁ *
          z ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have heq :
      (∑ j : Fin (m * L),
          invDftMatrix (m * L)
            ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩ j *
            z j) =
        ∑ p : Fin m × Fin L,
          invDftMatrix (m * L)
            ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩
            (mixedRadixEquiv m L p) * z (mixedRadixEquiv m L p) :=
    Fintype.sum_equiv (mixedRadixEquiv m L).symm _ _ fun j ↦ by simp
  rw [heq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hmr : mixedRadixEquiv m L (j₁, j₀) =
      ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩ :=
    Fin.ext (mixedRadixEquiv_val m L (j₁, j₀))
  rw [hmr, invDftMatrix_mul_cooleyTukey_entry hm hL p₀ j₀ p₁ j₁]; ring

/-! ### 2. Inductive Mixed-Radix Cooley–Tukey Complex Circuits -/

private def stageInEquiv (k m L : ℕ) : (Σ _ : Fin (k * L), Fin m) ≃ Fin (k * (m * L)) :=
  (Equiv.sigmaEquivProd (Fin (k * L)) (Fin m)).trans <|
    (Equiv.prodCongr (mixedRadixEquiv k L).symm (Equiv.refl (Fin m))).trans <|
      (Equiv.prodAssoc (Fin k) (Fin L) (Fin m)).trans <|
        (Equiv.prodCongr (Equiv.refl (Fin k))
          ((Equiv.prodComm (Fin L) (Fin m)).trans (mixedRadixEquiv m L))).trans
          (mixedRadixEquiv k (m * L))

private def stageOutEquiv (k m L : ℕ) : Fin ((k * m) * L) ≃ (Σ _ : Fin (k * L), Fin m) :=
  (mixedRadixEquiv (k * m) L).symm.trans <|
    (Equiv.prodCongr (mixedRadixEquiv k m).symm (Equiv.refl (Fin L))).trans <|
      (Equiv.prodAssoc (Fin k) (Fin m) (Fin L)).trans <|
        (Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.prodComm (Fin m) (Fin L))).trans <|
          (Equiv.prodAssoc (Fin k) (Fin L) (Fin m)).symm.trans <|
            (Equiv.prodCongr (mixedRadixEquiv k L) (Equiv.refl (Fin m))).trans
              (Equiv.sigmaEquivProd (Fin (k * L)) (Fin m)).symm

private def stagePostEquiv (k m L : ℕ) : Fin (k * (m * L)) ≃ Fin ((k * m) * L) :=
  (mixedRadixEquiv k (m * L)).symm.trans <|
    (Equiv.prodCongr (Equiv.refl (Fin k))
      ((finCongr (Nat.mul_comm m L)).trans (mixedRadixEquiv L m).symm)).trans <|
      (Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.prodComm (Fin L) (Fin m))).trans <|
        (Equiv.prodAssoc (Fin k) (Fin m) (Fin L)).symm.trans <|
          (Equiv.prodCongr (mixedRadixEquiv k m) (Equiv.refl (Fin L))).trans
            (mixedRadixEquiv (k * m) L)

private noncomputable def complexStageLayer (k m L : ℕ)
    (stageMat : Fin L → Matrix (Fin m) (Fin m) ℂ) :
    ComplexBlockLayer (k * (m * L)) ((k * m) * L) where
  numBlocks := k * L; inDim _ := m; outDim _ := m
  mat b := stageMat ((mixedRadixEquiv k L).symm b).2
  inSrc p := some (stageInEquiv k m L p, false)
  inNoDup _ _ _ _ _ h₁ h₂ := (stageInEquiv k m L).injective
    ((Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm)
  outSrc j := some (stageOutEquiv k m L j, false)
  outNoDup _ _ _ _ _ h₁ h₂ := (stageOutEquiv k m L).injective
    ((Prod.mk.inj (Option.some.inj h₁)).1.trans (Prod.mk.inj (Option.some.inj h₂)).1.symm)

private lemma complexStageLayer_maxWidth_le (k m L : ℕ)
    (stageMat : Fin L → Matrix (Fin m) (Fin m) ℂ) :
    (complexStageLayer k m L stageMat).maxWidth ≤ m := by
  rw [ComplexBlockLayer.maxWidth_def]
  exact Finset.sup_le fun _ _ ↦ by simp [complexStageLayer]

private lemma complexStageLayer_eval (k m L : ℕ)
    (stageMat : Fin L → Matrix (Fin m) (Fin m) ℂ) (z : Fin (k * (m * L)) → ℂ)
    (a : Fin k) (p₁ : Fin m) (j₀ : Fin L) :
    (complexStageLayer k m L stageMat).eval z
        (mixedRadixEquiv (k * m) L (mixedRadixEquiv k m (a, p₁), j₀)) =
      ∑ j₁ : Fin m, stageMat j₀ p₁ j₁ *
        z (mixedRadixEquiv k (m * L) (a, ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩)) := by
  rw [ComplexBlockLayer.eval_def]
  let b : Fin (complexStageLayer k m L stageMat).numBlocks := mixedRadixEquiv k L (a, j₀)
  let p₁' : Fin ((complexStageLayer k m L stageMat).outDim b) := p₁
  have hout : (complexStageLayer k m L stageMat).outSrc
      (mixedRadixEquiv (k * m) L (mixedRadixEquiv k m (a, p₁), j₀)) =
      some (⟨b, p₁'⟩, false) := by
    simp [complexStageLayer, stageOutEquiv, b, p₁']
  rw [hout]
  dsimp only []
  rw [ComplexBlockLayer.blockOutput_def]
  have hbi : ∀ j₁ : Fin ((complexStageLayer k m L stageMat).inDim b),
      (complexStageLayer k m L stageMat).blockInput z b j₁ =
        z (mixedRadixEquiv k (m * L) (a, ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩)) := by
    intro j₁
    rw [ComplexBlockLayer.blockInput_def]
    have hin : (complexStageLayer k m L stageMat).inSrc ⟨b, j₁⟩ =
        some (mixedRadixEquiv k (m * L) (a, ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩),
          false) := by
      have hin_val : stageInEquiv k m L ⟨b, j₁⟩ =
          mixedRadixEquiv k (m * L) (a, ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩) := by
        dsimp only [stageInEquiv, b]
        simp only [Equiv.trans_apply, Equiv.sigmaEquivProd_apply, Equiv.prodCongr_apply,
          Prod.map_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply, Equiv.refl_apply,
          Equiv.prodAssoc_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
        congr 1; exact Prod.ext rfl (Fin.ext (by simp [id]))
      exact congrArg (fun x ↦ some (x, false)) hin_val
    rw [hin]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [hbi j₁]
  simp [complexStageLayer, b, p₁']

private lemma k_mul_prod_cons (k m : ℕ) (rest : List ℕ) :
    k * (m * rest.prod) = k * (m :: rest).prod := by rw [List.prod_cons]

private noncomputable def complexCooleyTukeyCirc
    (stageMat : (m L : ℕ) → Fin L → Matrix (Fin m) (Fin m) ℂ) :
    (k : ℕ) → (factors : List ℕ) → ComplexLayeredCircuit (k * factors.prod) (k * factors.prod)
  | k, [] => .nil (.id (k * ([] : List ℕ).prod))
  | k, m :: rest =>
    (ComplexLayeredCircuit.cons (complexStageLayer k m rest.prod (stageMat m rest.prod))
      ((complexCooleyTukeyCirc stageMat (k * m) rest).postcompWiring
        (MonomialWiring.ofEquiv (stagePostEquiv k m rest.prod)))).castDims
      (k_mul_prod_cons k m rest) (k_mul_prod_cons k m rest)

private lemma complexCooleyTukeyCirc_depth
    (stageMat : (m L : ℕ) → Fin L → Matrix (Fin m) (Fin m) ℂ) (k : ℕ) (factors : List ℕ) :
    (complexCooleyTukeyCirc stageMat k factors).depth = factors.length := by
  induction factors generalizing k with
  | nil => simp [complexCooleyTukeyCirc]
  | cons m rest ih =>
    rw [complexCooleyTukeyCirc, ComplexLayeredCircuit.depth_castDims,
      ComplexLayeredCircuit.depth_cons, ComplexLayeredCircuit.depth_postcompWiring, ih]
    simp [Nat.add_comm]

private lemma complexCooleyTukeyCirc_maxWidth_le {r n : ℕ}
    (stageMat : (m L : ℕ) → Fin L → Matrix (Fin m) (Fin m) ℂ)
    {factors : List ℕ} (hf : IsRadixFactorisation r n factors) (k : ℕ) :
    (complexCooleyTukeyCirc stageMat k factors).maxWidth ≤ r := by
  have hmem : ∀ m ∈ factors, 2 ≤ m ∧ m ≤ r := ((isRadixFactorisation_iff r n factors).mp hf).1
  clear hf
  induction factors generalizing k with
  | nil => simp [complexCooleyTukeyCirc]
  | cons m rest ih =>
    rw [complexCooleyTukeyCirc, ComplexLayeredCircuit.maxWidth_castDims,
      ComplexLayeredCircuit.maxWidth_cons, ComplexLayeredCircuit.maxWidth_postcompWiring]
    exact max_le (le_trans (complexStageLayer_maxWidth_le k m rest.prod _)
      (hmem m List.mem_cons_self).2)
      (ih (k * m) (fun x hx ↦ hmem x (List.mem_cons_of_mem m hx)))

private lemma complexCooleyTukeyCirc_eval
    (mat : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ) (hmat_one : mat 1 0 0 = 1)
    (hmat_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (z : Fin n₂ → ℂ) (k : Fin n₂),
      (mat n₁).mulVec (fun i ↦ z (finCongr h i)) (finCongr h.symm k) = (mat n₂).mulVec z k)
    (stageMat : (m L : ℕ) → Fin L → Matrix (Fin m) (Fin m) ℂ)
    (hct : ∀ {m L : ℕ}, 0 < m → 0 < L → ∀ (z : Fin (m * L) → ℂ) (p₀ : Fin L) (p₁ : Fin m),
      (mat (m * L)).mulVec z
          ⟨p₀.val * m + p₁.val, Nat.mul_comm L m ▸ cooleyTukey_index_lt p₀ p₁⟩ =
        ∑ j₀ : Fin L, mat L p₀ j₀ *
          ∑ j₁ : Fin m, stageMat m L j₀ p₁ j₁ *
            z ⟨j₁.val * L + j₀.val, cooleyTukey_index_lt j₁ j₀⟩)
    {factors : List ℕ} (hpos : ∀ m ∈ factors, 0 < m) (k : ℕ)
    (z : Fin (k * factors.prod) → ℂ) (a : Fin k) (p : Fin factors.prod) :
    (complexCooleyTukeyCirc stageMat k factors).eval z (mixedRadixEquiv k factors.prod (a, p)) =
      (mat factors.prod).mulVec (fun j ↦ z (mixedRadixEquiv k factors.prod (a, j))) p := by
  induction factors generalizing k with
  | nil =>
    rw [complexCooleyTukeyCirc, ComplexLayeredCircuit.eval_nil, MonomialWiring.evalComplex_id,
      ← hmat_cast List.prod_nil.symm _ p, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    have h0 : finCongr List.prod_nil.symm.symm p = 0 := Subsingleton.elim _ _
    rw [h0, hmat_one, one_mul]; congr 1
    exact congrArg (mixedRadixEquiv k _) (by congr 1)
  | cons m rest ih =>
    have hm : 0 < m := hpos m List.mem_cons_self
    have hrestPos : ∀ x ∈ rest, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem m hx)
    have hL : 0 < rest.prod := List.prod_pos hrestPos
    let p₀ : Fin rest.prod := ⟨p.val / m, Nat.div_lt_of_lt_mul (by simpa using p.isLt)⟩
    let p₁ : Fin m := ⟨p.val % m, Nat.mod_lt p.val hm⟩
    have hpval : p.val = p₀.val * m + p₁.val := (Nat.div_add_mod' p.val m).symm
    have hp_lt : p₀.val * m + p₁.val < m * rest.prod :=
      Nat.mul_comm rest.prod m ▸ cooleyTukey_index_lt p₀ p₁
    let z' : Fin (k * (m * rest.prod)) → ℂ := fun i ↦ z (finCongr (k_mul_prod_cons k m rest) i)
    rw [complexCooleyTukeyCirc, ComplexLayeredCircuit.eval_castDims]
    have hj : finCongr (k_mul_prod_cons k m rest).symm
        (mixedRadixEquiv k (m :: rest).prod (a, p)) =
        mixedRadixEquiv k (m * rest.prod) (a, ⟨p₀.val * m + p₁.val, hp_lt⟩) := by
      ext
      simp only [finCongr_apply, Fin.val_cast, mixedRadixEquiv_val]
      rw [hpval, List.prod_cons]
    rw [hj, ComplexLayeredCircuit.eval_cons, ComplexLayeredCircuit.eval_postcompWiring,
      MonomialWiring.evalComplex_ofEquiv]
    have hpost : stagePostEquiv k m rest.prod
        (mixedRadixEquiv k (m * rest.prod) (a, ⟨p₀.val * m + p₁.val, hp_lt⟩)) =
        mixedRadixEquiv (k * m) rest.prod (mixedRadixEquiv k m (a, p₁), p₀) := by
      have hp_eq : (⟨p₀.val * m + p₁.val, hp_lt⟩ : Fin (m * rest.prod)) =
          finCongr (Nat.mul_comm rest.prod m) (mixedRadixEquiv rest.prod m (p₀, p₁)) := by ext; simp
      rw [hp_eq]; simp [stagePostEquiv]
    rw [hpost, ih hrestPos (k * m) _ (mixedRadixEquiv k m (a, p₁)) p₀]
    have hsum :
        (mat rest.prod).mulVec
          (fun j₀ ↦ (complexStageLayer k m rest.prod (stageMat m rest.prod)).eval z'
            (mixedRadixEquiv (k * m) rest.prod (mixedRadixEquiv k m (a, p₁), j₀))) p₀ =
        ∑ j₀ : Fin rest.prod, mat rest.prod p₀ j₀ *
          ∑ j₁ : Fin m, stageMat m rest.prod j₀ p₁ j₁ *
            z' (mixedRadixEquiv k (m * rest.prod)
              (a, ⟨j₁.val * rest.prod + j₀.val, cooleyTukey_index_lt j₁ j₀⟩)) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j₀ _ ↦ by
        rw [complexStageLayer_eval k m rest.prod (stageMat m rest.prod) z' a p₁ j₀]
    change (mat rest.prod).mulVec
      (fun j₀ ↦ (complexStageLayer k m rest.prod (stageMat m rest.prod)).eval z'
        (mixedRadixEquiv (k * m) rest.prod (mixedRadixEquiv k m (a, p₁), j₀))) p₀ = _
    rw [hsum, ← hct hm hL (fun j ↦ z' (mixedRadixEquiv k (m * rest.prod) (a, j))) p₀ p₁]
    have hprod : m * rest.prod = (m :: rest).prod := List.prod_cons.symm
    have hp_cast : (⟨p₀.val * m + p₁.val, hp_lt⟩ : Fin (m * rest.prod)) =
        finCongr hprod.symm p := Fin.ext hpval.symm
    rw [hp_cast, ← hmat_cast hprod (fun j ↦ z (mixedRadixEquiv k (m :: rest).prod (a, j))) p]
    congr 1

private noncomputable def dftStageMat (m L : ℕ) (j₀ : Fin L) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun p₁ j₁ ↦
    Complex.exp (-2 * Real.pi * Complex.I * (p₁.val : ℂ) * (j₀.val : ℂ) / ((m * L : ℕ) : ℂ)) *
      dftMatrix m p₁ j₁

private noncomputable def invDftStageMat (m L : ℕ) (j₀ : Fin L) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun p₁ j₁ ↦
    Complex.exp (2 * Real.pi * Complex.I * (p₁.val : ℂ) * (j₀.val : ℂ) / ((m * L : ℕ) : ℂ)) *
      invDftMatrix m p₁ j₁

/-- Inductive mixed-radix Cooley–Tukey complex layered circuit computing `dftMatrix factors.prod`
in `factors.length` layers. -/
noncomputable def complexDftCircuit (factors : List ℕ) :
    ComplexLayeredCircuit factors.prod factors.prod :=
  (complexCooleyTukeyCirc dftStageMat 1 factors).castDims (Nat.one_mul _) (Nat.one_mul _)

@[simp] theorem complexDftCircuit_depth (factors : List ℕ) :
    (complexDftCircuit factors).depth = factors.length := by
  rw [complexDftCircuit, ComplexLayeredCircuit.depth_castDims, complexCooleyTukeyCirc_depth]

theorem complexDftCircuit_maxWidth_le {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) : (complexDftCircuit factors).maxWidth ≤ r := by
  rw [complexDftCircuit, ComplexLayeredCircuit.maxWidth_castDims]
  exact complexCooleyTukeyCirc_maxWidth_le dftStageMat hf 1

/-- Exact evaluation of `complexDftCircuit`: it computes `(dftMatrix factors.prod).mulVec z`
whenever every factor is strictly positive. -/
theorem complexDftCircuit_eval {factors : List ℕ} (hpos : ∀ m ∈ factors, 0 < m)
    (z : Fin factors.prod → ℂ) :
    (complexDftCircuit factors).eval z = (dftMatrix factors.prod).mulVec z := by
  ext p; rw [complexDftCircuit, ComplexLayeredCircuit.eval_castDims]
  have hp : finCongr (Nat.one_mul factors.prod).symm p =
      mixedRadixEquiv 1 factors.prod (⟨0, Nat.zero_lt_one⟩, p) := by ext; simp
  rw [hp, complexCooleyTukeyCirc_eval dftMatrix (by simp [dftMatrix_apply])
    (fun h w k ↦ by subst h; rfl) dftStageMat
    (fun hm hL w p₀ p₁ ↦ by simpa [dftStageMat] using dftMatrix_mulVec_cooleyTukey hm hL w p₀ p₁)
    hpos 1 _ ⟨0, Nat.zero_lt_one⟩ p]
  congr 1; ext j; congr 1; ext; simp

/-- Inductive mixed-radix Cooley–Tukey complex layered circuit computing
`invDftMatrix factors.prod` in `factors.length` layers. -/
noncomputable def complexInvDftCircuit (factors : List ℕ) :
    ComplexLayeredCircuit factors.prod factors.prod :=
  (complexCooleyTukeyCirc invDftStageMat 1 factors).castDims (Nat.one_mul _) (Nat.one_mul _)

@[simp] theorem complexInvDftCircuit_depth (factors : List ℕ) :
    (complexInvDftCircuit factors).depth = factors.length := by
  rw [complexInvDftCircuit, ComplexLayeredCircuit.depth_castDims, complexCooleyTukeyCirc_depth]

theorem complexInvDftCircuit_maxWidth_le {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) : (complexInvDftCircuit factors).maxWidth ≤ r := by
  rw [complexInvDftCircuit, ComplexLayeredCircuit.maxWidth_castDims]
  exact complexCooleyTukeyCirc_maxWidth_le invDftStageMat hf 1

/-- Exact evaluation of `complexInvDftCircuit`: it computes `(invDftMatrix factors.prod).mulVec z`
whenever every factor is strictly positive. -/
theorem complexInvDftCircuit_eval {factors : List ℕ} (hpos : ∀ m ∈ factors, 0 < m)
    (z : Fin factors.prod → ℂ) :
    (complexInvDftCircuit factors).eval z = (invDftMatrix factors.prod).mulVec z := by
  ext p; rw [complexInvDftCircuit, ComplexLayeredCircuit.eval_castDims]
  have hp : finCongr (Nat.one_mul factors.prod).symm p =
      mixedRadixEquiv 1 factors.prod (⟨0, Nat.zero_lt_one⟩, p) := by ext; simp
  rw [hp, complexCooleyTukeyCirc_eval invDftMatrix (by simp [invDftMatrix_apply])
    (fun h w k ↦ by subst h; rfl) invDftStageMat
    (fun hm hL w p₀ p₁ ↦ by
      simpa [invDftStageMat] using invDftMatrix_mulVec_cooleyTukey hm hL w p₀ p₁)
    hpos 1 _ ⟨0, Nat.zero_lt_one⟩ p]
  congr 1; ext j; congr 1; ext; simp

/-! ### 3. Real-Packed Cooley–Tukey Layered Circuits via `toRealCircuit` -/

/-- Inductive mixed-radix Cooley–Tukey real-packed layered circuit computing
`dftMatrix factors.prod` in `factors.length` layers. -/
noncomputable def dftCircuit (factors : List ℕ) :
    LayeredCircuit (2 * factors.prod) (2 * factors.prod) :=
  (complexDftCircuit factors).toRealCircuit

@[simp] theorem dftCircuit_depth (factors : List ℕ) :
    (dftCircuit factors).depth = factors.length := by
  rw [dftCircuit, ComplexLayeredCircuit.toRealCircuit_depth, complexDftCircuit_depth]

theorem dftCircuit_width_le {r n : ℕ} {factors : List ℕ} (hf : IsRadixFactorisation r n factors) :
    (dftCircuit factors).width ≤ 2 * r :=
  le_trans (complexDftCircuit factors).toRealCircuit_width_le
    (Nat.mul_le_mul_left 2 (complexDftCircuit_maxWidth_le hf))

/-- Exact evaluation of `dftCircuit`: it computes `dftMatrix factors.prod` on packed complex
vectors whenever every factor is strictly positive. -/
theorem dftCircuit_eval {factors : List ℕ} (hpos : ∀ m ∈ factors, 0 < m)
    (z : Fin factors.prod → ℂ) :
    packSignal ((dftCircuit factors).eval (unpackSignal z)) =
      (dftMatrix factors.prod).mulVec z := by
  rw [dftCircuit, ComplexLayeredCircuit.packSignal_toRealCircuit_eval, complexDftCircuit_eval hpos]

/-- Inductive mixed-radix Cooley–Tukey real-packed layered circuit computing
`invDftMatrix factors.prod` in `factors.length` layers. -/
noncomputable def invDftCircuit (factors : List ℕ) :
    LayeredCircuit (2 * factors.prod) (2 * factors.prod) :=
  (complexInvDftCircuit factors).toRealCircuit

@[simp] theorem invDftCircuit_depth (factors : List ℕ) :
    (invDftCircuit factors).depth = factors.length := by
  rw [invDftCircuit, ComplexLayeredCircuit.toRealCircuit_depth, complexInvDftCircuit_depth]

theorem invDftCircuit_width_le {r n : ℕ} {factors : List ℕ}
    (hf : IsRadixFactorisation r n factors) :
    (invDftCircuit factors).width ≤ 2 * r :=
  le_trans (complexInvDftCircuit factors).toRealCircuit_width_le
    (Nat.mul_le_mul_left 2 (complexInvDftCircuit_maxWidth_le hf))

/-- Exact evaluation of `invDftCircuit`: it computes `invDftMatrix factors.prod` on packed complex
vectors whenever every factor is strictly positive. -/
theorem invDftCircuit_eval {factors : List ℕ} (hpos : ∀ m ∈ factors, 0 < m)
    (z : Fin factors.prod → ℂ) :
    packSignal ((invDftCircuit factors).eval (unpackSignal z)) =
      (invDftMatrix factors.prod).mulVec z := by
  rw [invDftCircuit, ComplexLayeredCircuit.packSignal_toRealCircuit_eval,
    complexInvDftCircuit_eval hpos]

end Papers.arxiv_2609_29119
