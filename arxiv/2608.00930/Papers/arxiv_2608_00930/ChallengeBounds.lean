module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Coe Naig, Stephen A. Fenner, "Parallel
   Repetition in the Two-Player Quantum Cloning Game", arXiv:2608.00930,
   https://arxiv.org/abs/2608.00930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00930.BlockGram
public import Papers.arxiv_2608_00930.Defs
public import Papers.arxiv_2608_00930.MatrixNorm
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Challenge-Pair Bounds and the Cap Matrix

Section 3 of Eli Coe Naig and Stephen A. Fenner, *Parallel Repetition in the Two-Player Quantum
Cloning Game* (`arXiv:2608.00930`): single-coordinate calculations (`Γ^A, Γ^B, J_A, J_B`), the
directional overlap bound (Lemma `lem:chain`), tightness of the two-copy loop bound
(Proposition `prop:loop`), the cap-matrix bound (Eq. `eq:cap-bound`), the exact chain norm
`‖M_{11,00}‖ = 1/4` (Eq. `eq:M1100`), and the one-copy cap matrix norm.

## Main definitions

* `coordEquiv`: bijection grouping `R ⊗ (A ⊗ E_A) ⊗ (B ⊗ E_B)` coordinatewise as
  `(Fin n → R_j × A_j × B_j) × (E_A × E_B)`.
* `partialProjA`, `partialProjB`: relaxed projectors `\widehat{Π}^A_S`, `\widehat{Π}^B_S`
  keeping Bell tests on a subset `S ⊆ Fin n`.
* `swapUnit`, `loopResponses`: explicit two-copy swap responses realizing `‖M_{01,10}‖ = 1/2`.

## Main results

* `l2_opNorm_gammaA_mul_gammaB`: **Eq. `eq:GammaAB-norm`**, `‖Γ^A Γ^B‖ = 1/2`.
* `l2_opNorm_gammaA_add_gammaB`: `‖Γ^A + Γ^B‖ = 3/2` (used in Proposition
  `prop:challenge-independent`).
* `directional_overlap_bound_A`, `directional_overlap_bound_B`, `directional_overlap_bound`,
  `chain_overlap_bound`: **Lemma `lem:chain`** (Directional overlap bound).
* `example_00_01_bound`: Example `(00, 01)`, `‖M_{00,01}‖ ≤ 1/2`.
* `loop_bound_tight`: **Proposition `prop:loop`** (Tightness of the loop bound).
* `l2_opNorm_blockGramMatrix_le_capMatrix`, `gameValue_le_capMatrix_norm`:
  **Eq. `eq:cap-bound`**, `ω^*(QCG_2^{× n}) ≤ 2^{-n} ‖N_n‖`.
* `twoCopy_chain_norm_eq_quarter`: **Eq. `eq:M1100`**, `‖M_{11,00}‖ = 1/4` for every choice of
  response unitaries.
* `capMatrix_one_l2_opNorm`: `‖N_1‖ = 3/2`, giving `ω^*(QCG_2) ≤ 3/4`.
-/

public section

namespace Papers.arxiv_2608_00930

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

private theorem reindex_mul_cb {α β γ α' β' γ' R : Type*} [Fintype β] [Fintype β']
    [NonUnitalNonAssocSemiring R]
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β R) (B : Matrix β γ R) :
    Matrix.reindex e₁ e₂ A * Matrix.reindex e₂ e₃ B = Matrix.reindex e₁ e₃ (A * B) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e₂.symm (fun j => A (e₁.symm i) j * B j (e₃.symm k))

private theorem inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem tA_eq_sum {n : ℕ} (x y : Challenge n) :
    tA x y = ∑ j : Fin n, if x j = false ∧ y j = true then 1 else 0 := by
  rw [tA_eq_card, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext j
  simp [mem_flipSetA]

private theorem tB_eq_sum {n : ℕ} (x y : Challenge n) :
    tB x y = ∑ j : Fin n, if x j = true ∧ y j = false then 1 else 0 := by
  rw [tB_eq_card, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext j
  simp [mem_flipSetB]

/-! ### Single-coordinate calculation (Eqs. `eq:GammaAB`–`eq:GammaAB-norm`) -/

theorem isoA_conjTranspose_mul_self : isoAᴴ * isoA = (1 : Matrix Bool Bool ℂ) := by
  ext b1 b2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoA_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Cslib.Quantum.bell_apply]
  cases b1 <;> cases b2 <;>
    simp only [↓reduceIte, Complex.ofReal_inv, Bool.true_eq_false, Bool.false_eq_true, mul_zero,
      star_zero, mul_one, star_inv₀, RCLike.star_def, Complex.conj_ofReal, zero_add, add_zero,
      zero_mul]
  all_goals
    rw [inv_sqrt_two_mul_self_complex]
    norm_num

theorem isoB_conjTranspose_mul_self : isoBᴴ * isoB = (1 : Matrix Bool Bool ℂ) := by
  ext a1 a2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoB_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Cslib.Quantum.bell_apply]
  cases a1 <;> cases a2 <;>
    simp only [↓reduceIte, Complex.ofReal_inv, Bool.true_eq_false, Bool.false_eq_true, mul_zero,
      star_zero, mul_one, star_inv₀, RCLike.star_def, Complex.conj_ofReal, zero_add, add_zero,
      zero_mul]
  all_goals
    rw [inv_sqrt_two_mul_self_complex]
    norm_num

theorem gammaA_eq_isoA_mul : gammaA = isoA * isoAᴴ := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  simp only [gammaA_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, isoA_apply,
    bellProj_eq_pureState, Cslib.Quantum.pureState_apply, Fintype.sum_bool]
  cases b <;> cases b' <;> simp

theorem gammaB_eq_isoB_mul : gammaB = isoB * isoBᴴ := by
  ext ⟨r, a, b⟩ ⟨r', a', b'⟩
  simp only [gammaB_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, isoB_apply,
    bellProj_eq_pureState, Cslib.Quantum.pureState_apply, Fintype.sum_bool]
  cases a <;> cases a' <;> simp

/-- **Eq. `eq:Lambda`**: `J_A^\dagger J_B = (1/2) Λ`, where `Λ` is the computational-basis
identification `I_{Bool}`. -/
theorem isoA_conjTranspose_mul_isoB :
    isoAᴴ * isoB = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  ext b a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoA_apply, isoB_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool,
    Cslib.Quantum.bell_apply]
  cases b <;> cases a <;>
    simp only [↓reduceIte, Complex.ofReal_inv, Bool.true_eq_false, Bool.false_eq_true, mul_zero,
      star_zero, mul_one, star_inv₀, RCLike.star_def, Complex.conj_ofReal, zero_add, add_zero,
      zero_mul]
  all_goals
    exact inv_sqrt_two_mul_self_complex

theorem gammaA_isHermitian : gammaA.IsHermitian := by
  rw [gammaA_eq_isoA_mul]
  exact Matrix.isHermitian_mul_conjTranspose_self isoA

theorem gammaB_isHermitian : gammaB.IsHermitian := by
  rw [gammaB_eq_isoB_mul]
  exact Matrix.isHermitian_mul_conjTranspose_self isoB

theorem gammaA_mul_self : gammaA * gammaA = gammaA := by
  rw [gammaA_eq_isoA_mul]
  calc (isoA * isoAᴴ) * (isoA * isoAᴴ)
    _ = isoA * (isoAᴴ * isoA) * isoAᴴ := by simp only [Matrix.mul_assoc]
    _ = isoA * (1 : Matrix Bool Bool ℂ) * isoAᴴ := by rw [isoA_conjTranspose_mul_self]
    _ = isoA * isoAᴴ := by rw [Matrix.mul_one]

theorem gammaB_mul_self : gammaB * gammaB = gammaB := by
  rw [gammaB_eq_isoB_mul]
  calc (isoB * isoBᴴ) * (isoB * isoBᴴ)
    _ = isoB * (isoBᴴ * isoB) * isoBᴴ := by simp only [Matrix.mul_assoc]
    _ = isoB * (1 : Matrix Bool Bool ℂ) * isoBᴴ := by rw [isoB_conjTranspose_mul_self]
    _ = isoB * isoBᴴ := by rw [Matrix.mul_one]

theorem gammaA_ne_zero : gammaA ≠ 0 := by
  intro h
  have h0 := congrArg (fun M : Matrix SingleIdx SingleIdx ℂ => M (false, false, false)
    (false, false, false)) h
  simp only [gammaA_apply, bellProj_apply, Matrix.zero_apply, ↓reduceIte, and_self, mul_one] at h0
  norm_num at h0

/-- **Eq. `eq:GammaAB-norm`**: `‖Γ^A Γ^B‖ = 1/2`. -/
theorem l2_opNorm_gammaA_mul_gammaB : ‖gammaA * gammaB‖ = (2 : ℝ)⁻¹ := by
  rw [gammaA_eq_isoA_mul, gammaB_eq_isoB_mul]
  have hassoc : isoA * isoAᴴ * (isoB * isoBᴴ) = isoA * (isoAᴴ * isoB) * isoBᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, l2_opNorm_isometry_mul_conjTranspose isoA_conjTranspose_mul_self
    isoB_conjTranspose_mul_self, isoA_conjTranspose_mul_isoB, norm_smul, l2_opNorm_one_eq]
  norm_num

/-- `‖Γ^A + Γ^B‖ = 1 + ‖Γ^A Γ^B‖ = 3/2` (used in Proposition `prop:challenge-independent`). -/
theorem l2_opNorm_gammaA_add_gammaB : ‖gammaA + gammaB‖ = 3 / 2 := by
  rw [l2_opNorm_add_proj_eq_one_add_mul gammaA_isHermitian gammaA_mul_self
    gammaB_isHermitian gammaB_mul_self (Or.inl gammaA_ne_zero),
    l2_opNorm_gammaA_mul_gammaB]
  norm_num

/-! ### Coordinate grouping and relaxed projectors `\widehat{Π}^A`, `\widehat{Π}^B` -/

/-- Bijection grouping registers coordinate by coordinate:
`(Fin n → R_j × A_j × B_j) × (E_A × E_B) ≃ R × (A × E_A) × (B × E_B)`. -/
def coordEquiv (n : ℕ) (EA EB : Type*) :
    ((Fin n → SingleIdx) × (EA × EB)) ≃ FullIdx n EA EB where
  toFun p := (fun j => (p.1 j).1, (fun j => (p.1 j).2.1, p.2.1), (fun j => (p.1 j).2.2, p.2.2))
  invFun q := (fun j => (q.1 j, q.2.1.1 j, q.2.2.1 j), (q.2.1.2, q.2.2.2))
  left_inv p := by
    rcases p with ⟨f, ⟨ea, eb⟩⟩
    ext j <;> rfl
  right_inv q := by
    rcases q with ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩
    rfl

/-- `Π_x` factors coordinatewise into `⨂_j Γ^{x_j}_j ⊗ I_{E_A E_B}`. -/
theorem acceptProj_eq_reindex_tensorPi {n : ℕ} {EA EB : Type*}
    [DecidableEq EA] [DecidableEq EB] (x : Challenge n) :
    acceptProj (EA := EA) (EB := EB) x =
      Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB)
        (tensorPi (fun j : Fin n => if x j = false then gammaA else gammaB) ⊗ₖ
          (1 : Matrix (EA × EB) (EA × EB) ℂ)) := by
  ext ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩ ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
  simp only [acceptProj_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, tensorPi_apply, Matrix.one_apply, coordEquiv,
    Equiv.coe_fn_symm_mk, Prod.mk.injEq]
  by_cases he : ea = ea' ∧ eb = eb'
  · rcases he with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases hx : x j <;> simp [gammaA_apply, gammaB_apply]
  · simp [he]

/-- Relaxed Alice Bell projector `\widehat{Π}^A_S = ⨂_{j ∈ S} Γ^A_j ⊗ I_rest`. -/
noncomputable def partialProjA {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (S : Finset (Fin n)) : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
  Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB)
    (tensorPi (fun j : Fin n => if j ∈ S then gammaA else 1) ⊗ₖ
      (1 : Matrix (EA × EB) (EA × EB) ℂ))

/-- Relaxed Bob Bell projector `\widehat{Π}^B_S = ⨂_{j ∈ S} Γ^B_j ⊗ I_rest`. -/
noncomputable def partialProjB {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (S : Finset (Fin n)) : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
  Matrix.reindex (coordEquiv n EA EB) (coordEquiv n EA EB)
    (tensorPi (fun j : Fin n => if j ∈ S then gammaB else 1) ⊗ₖ
      (1 : Matrix (EA × EB) (EA × EB) ℂ))

private theorem partialProjA_apply {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (S : Finset (Fin n)) (r r' a a' b b' : Reg n) (ea ea' : EA) (eb eb' : EB) :
    partialProjA S (r, (a, ea), (b, eb)) (r', (a', ea'), (b', eb')) =
      if (b, eb) = (b', eb') then
        (if ea = ea' then 1 else 0) *
          ∏ j : Fin n,
            if j ∈ S then bellProj (r j, a j) (r' j, a' j)
            else if r j = r' j ∧ a j = a' j then 1 else 0
      else 0 := by
  simp only [partialProjA, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    tensorPi_apply, Matrix.one_apply, coordEquiv, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
  by_cases hbe : b = b' ∧ eb = eb'
  · rcases hbe with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, and_true]
    by_cases hea : ea = ea'
    · subst hea
      simp only [↓reduceIte, mul_one, one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S
      · simp [hj, gammaA_apply]
      · simp [hj, Matrix.one_apply, Prod.mk.injEq]
    · simp [hea]
  · rw [ite_eq_right_iff.mpr (fun h => (hbe h).elim)]
    by_cases heb : eb = eb'
    · have hbb : b ≠ b' := fun h => hbe ⟨h, heb⟩
      have hex : ∃ j : Fin n, b j ≠ b' j := by
        by_contra hall
        push Not at hall
        exact hbb (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hprod0 : (∏ k : Fin n, (if k ∈ S then gammaA else 1) (r k, a k, b k)
          (r' k, a' k, b' k)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hjs : j ∈ S
        · simp [hjs, gammaA_apply, hj]
        · simp [hjs, hj]
      rw [hprod0, zero_mul]
    · simp [heb]

private theorem partialProjB_apply {n : ℕ} {EA EB : Type*} [DecidableEq EA] [DecidableEq EB]
    (S : Finset (Fin n)) (r r' a a' b b' : Reg n) (ea ea' : EA) (eb eb' : EB) :
    partialProjB S (r, (a, ea), (b, eb)) (r', (a', ea'), (b', eb')) =
      if (a, ea) = (a', ea') then
        (if eb = eb' then 1 else 0) *
          ∏ j : Fin n,
            if j ∈ S then bellProj (r j, b j) (r' j, b' j)
            else if r j = r' j ∧ b j = b' j then 1 else 0
      else 0 := by
  simp only [partialProjB, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    tensorPi_apply, Matrix.one_apply, coordEquiv, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
  by_cases hae : a = a' ∧ ea = ea'
  · rcases hae with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, true_and]
    by_cases heb : eb = eb'
    · subst heb
      simp only [↓reduceIte, mul_one, one_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S
      · simp [hj, gammaB_apply]
      · simp [hj, Matrix.one_apply, Prod.mk.injEq]
    · simp [heb]
  · rw [ite_eq_right_iff.mpr (fun h => (hae h).elim)]
    by_cases hea : ea = ea'
    · have haa : a ≠ a' := fun h => hae ⟨h, hea⟩
      have hex : ∃ j : Fin n, a j ≠ a' j := by
        by_contra hall
        push Not at hall
        exact haa (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hprod0 : (∏ k : Fin n, (if k ∈ S then gammaB else 1) (r k, a k, b k)
          (r' k, a' k, b' k)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hjs : j ∈ S
        · simp [hjs, gammaB_apply, hj]
        · simp [hjs, hj]
      rw [hprod0, zero_mul]
    · simp [hea]

private theorem acceptProj_mul_partialProjA {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (x : Challenge n) (S : Finset (Fin n)) (hS : ∀ j ∈ S, x j = false) :
    acceptProj (EA := EA) (EB := EB) x * partialProjA S = acceptProj x := by
  rw [acceptProj_eq_reindex_tensorPi, partialProjA, reindex_mul_cb, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, tensorPi_mul]
  have hfn :
      (fun j : Fin n => (if x j = false then gammaA else gammaB) *
        (if j ∈ S then gammaA else 1)) =
      (fun j : Fin n => if x j = false then gammaA else gammaB) := by
    funext j
    by_cases hj : j ∈ S
    · simp [hj, hS j hj, gammaA_mul_self]
    · simp [hj]
  rw [hfn]

private theorem partialProjB_mul_acceptProj {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (y : Challenge n) (S : Finset (Fin n)) (hS : ∀ j ∈ S, y j = true) :
    partialProjB (EA := EA) (EB := EB) S * acceptProj y = acceptProj y := by
  rw [acceptProj_eq_reindex_tensorPi, partialProjB, reindex_mul_cb, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, tensorPi_mul]
  have hfn :
      (fun j : Fin n => (if j ∈ S then gammaB else 1) *
        (if y j = false then gammaA else gammaB)) =
      (fun j : Fin n => if y j = false then gammaA else gammaB) := by
    funext j
    by_cases hj : j ∈ S
    · simp [hj, hS j hj, gammaB_mul_self]
    · simp [hj]
  rw [hfn]

private theorem partialProjA_comm_bob {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (S : Finset (Fin n)) (V : Matrix (Reg n × EB) (Reg n × EB) ℂ) :
    partialProjA (EA := EA) (EB := EB) S *
      ((1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
        ((1 : Matrix (Reg n × EA) (Reg n × EA) ℂ) ⊗ₖ V)) =
      ((1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
        ((1 : Matrix (Reg n × EA) (Reg n × EA) ℂ) ⊗ₖ V)) *
      partialProjA S := by
  ext ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩ ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r']
  · rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single ea']
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single eb]
          · symm
            rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single ea]
                · rw [Finset.sum_eq_single b']
                  · rw [Finset.sum_eq_single eb']
                    · simp only [↓reduceIte, one_mul, partialProjA_apply]
                      ring
                    · intro eb'' _ hne; simp [partialProjA_apply, hne]
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                  · intro b'' _ hne
                    refine Finset.sum_eq_zero fun eb'' _ => ?_
                    simp [partialProjA_apply, hne]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro ea'' _ hne
                  refine Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
                  simp [Ne.symm hne]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro a'' _ hne
                refine Finset.sum_eq_zero fun ea'' _ => Finset.sum_eq_zero fun b'' _ =>
                  Finset.sum_eq_zero fun eb'' _ => ?_
                simp [Ne.symm hne]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro r'' _ hne
              refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun ea'' _ =>
                Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
              simp [Ne.symm hne]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro eb'' _ hne; simp [partialProjA_apply, Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro b'' _ hne
          refine Finset.sum_eq_zero fun eb'' _ => ?_
          simp [partialProjA_apply, Ne.symm hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro ea'' _ hne
        refine Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a'' _ hne
      refine Finset.sum_eq_zero fun ea'' _ => Finset.sum_eq_zero fun b'' _ =>
        Finset.sum_eq_zero fun eb'' _ => ?_
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro r'' _ hne
    refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun ea'' _ =>
      Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem partialProjB_comm_alice {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (S : Finset (Fin n)) (U : Matrix (Reg n × EA) (Reg n × EA) ℂ) :
    partialProjB (EA := EA) (EB := EB) S *
      ((1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
        (U ⊗ₖ (1 : Matrix (Reg n × EB) (Reg n × EB) ℂ))) =
      ((1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
        (U ⊗ₖ (1 : Matrix (Reg n × EB) (Reg n × EB) ℂ))) *
      partialProjB S := by
  ext ⟨r, ⟨a, ea⟩, ⟨b, eb⟩⟩ ⟨r', ⟨a', ea'⟩, ⟨b', eb'⟩⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r']
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single ea]
      · rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single eb']
          · symm
            rw [Finset.sum_eq_single r]
            · rw [Finset.sum_eq_single a']
              · rw [Finset.sum_eq_single ea']
                · rw [Finset.sum_eq_single b]
                  · rw [Finset.sum_eq_single eb]
                    · simp only [↓reduceIte, one_mul, mul_one, partialProjB_apply]
                      ring
                    · intro eb'' _ hne; simp [Ne.symm hne]
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                  · intro b'' _ hne
                    refine Finset.sum_eq_zero fun eb'' _ => ?_
                    simp [Ne.symm hne]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro ea'' _ hne
                  refine Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
                  simp [partialProjB_apply, hne]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro a'' _ hne
                refine Finset.sum_eq_zero fun ea'' _ => Finset.sum_eq_zero fun b'' _ =>
                  Finset.sum_eq_zero fun eb'' _ => ?_
                simp [partialProjB_apply, hne]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro r'' _ hne
              refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun ea'' _ =>
                Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
              simp [Ne.symm hne]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro eb'' _ hne; simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro b'' _ hne
          refine Finset.sum_eq_zero fun eb'' _ => ?_
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro ea'' _ hne
        refine Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
        simp [partialProjB_apply, Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a'' _ hne
      refine Finset.sum_eq_zero fun ea'' _ => Finset.sum_eq_zero fun b'' _ =>
        Finset.sum_eq_zero fun eb'' _ => ?_
      simp [partialProjB_apply, Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro r'' _ hne
    refine Finset.sum_eq_zero fun a'' _ => Finset.sum_eq_zero fun ea'' _ =>
      Finset.sum_eq_zero fun b'' _ => Finset.sum_eq_zero fun eb'' _ => ?_
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem l2_opNorm_partialProjA_mul_partialProjB_le {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (S : Finset (Fin n)) :
    ‖partialProjA (EA := EA) (EB := EB) S * partialProjB S‖ ≤ (2 : ℝ)⁻¹ ^ S.card := by
  rw [partialProjA, partialProjB, reindex_mul_cb, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    tensorPi_mul, l2_opNorm_reindex, l2_opNorm_kronecker, l2_opNorm_tensorPi]
  have hprod : (∏ j : Fin n, ‖(if j ∈ S then gammaA else 1) * (if j ∈ S then gammaB else 1)‖) =
      (2 : ℝ)⁻¹ ^ S.card := by
    have hterm : ∀ j : Fin n,
        ‖(if j ∈ S then gammaA else 1) * (if j ∈ S then gammaB else 1)‖ =
          if j ∈ S then (2 : ℝ)⁻¹ else 1 := by
      intro j
      by_cases hj : j ∈ S
      · simp [hj, l2_opNorm_gammaA_mul_gammaB]
      · simp [hj]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hprod]
  have h1 : ‖(1 : Matrix (EA × EB) (EA × EB) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  calc (2 : ℝ)⁻¹ ^ S.card * ‖(1 : Matrix (EA × EB) (EA × EB) ℂ)‖
    _ ≤ (2 : ℝ)⁻¹ ^ S.card * 1 := by gcongr
    _ = (2 : ℝ)⁻¹ ^ S.card := mul_one _

/-! ### Lemma `lem:chain`: Directional overlap bound -/

/-- First inequality of **Lemma `lem:chain` (Directional overlap bound)**:
`‖M_{x,y}‖ ≤ 2^{-t_A(x, y)}`. -/
theorem directional_overlap_bound_A {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    ‖blockGramEntry resp x y‖ ≤ (2 : ℝ)⁻¹ ^ tA x y := by
  let S := flipSetA x y
  let U := (resp.alice x : Matrix (Reg n × EA) (Reg n × EA) ℂ)
  let V := (resp.bob y : Matrix (Reg n × EB) (Reg n × EB) ℂ)
  let Sxy : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
    (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ (U ⊗ₖ V)
  have hSxy_unit : Sxy ∈ Matrix.unitaryGroup (FullIdx n EA EB) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (resp.alice x).2
    have hV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (resp.bob y).2
    simp only [Sxy, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hU, hV, Matrix.one_kronecker_one]
  let PxA : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
    (responseOp resp x)ᴴ * partialProjA S * responseOp resp x
  let PyB : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
    (responseOp resp y)ᴴ * partialProjB S * responseOp resp y
  have hPx_eq : conjugatedProj resp x * PxA = conjugatedProj resp x := by
    have hSx : responseOp resp x * (responseOp resp x)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (responseOp_mem_unitaryGroup resp x)
    rw [conjugatedProj_eq]
    calc (responseOp resp x)ᴴ * acceptProj x * responseOp resp x *
            ((responseOp resp x)ᴴ * partialProjA S * responseOp resp x)
      _ = (responseOp resp x)ᴴ * acceptProj x *
            (responseOp resp x * (responseOp resp x)ᴴ) * partialProjA S * responseOp resp x := by
          simp only [Matrix.mul_assoc]
      _ = (responseOp resp x)ᴴ * (acceptProj x * partialProjA S) * responseOp resp x := by
          rw [hSx, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (responseOp resp x)ᴴ * acceptProj x * responseOp resp x := by
          rw [acceptProj_mul_partialProjA x S (fun j hj => (mem_flipSetA.mp hj).1)]
  have hPy_eq : PyB * conjugatedProj resp y = conjugatedProj resp y := by
    have hSy : responseOp resp y * (responseOp resp y)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (responseOp_mem_unitaryGroup resp y)
    rw [conjugatedProj_eq]
    calc (responseOp resp y)ᴴ * partialProjB S * responseOp resp y *
            ((responseOp resp y)ᴴ * acceptProj y * responseOp resp y)
      _ = (responseOp resp y)ᴴ * partialProjB S *
            (responseOp resp y * (responseOp resp y)ᴴ) * acceptProj y * responseOp resp y := by
          simp only [Matrix.mul_assoc]
      _ = (responseOp resp y)ᴴ * (partialProjB S * acceptProj y) * responseOp resp y := by
          rw [hSy, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (responseOp resp y)ᴴ * acceptProj y * responseOp resp y := by
          rw [partialProjB_mul_acceptProj y S (fun j hj => (mem_flipSetA.mp hj).2)]
  have hPxA_Sxy : PxA = Sxyᴴ * partialProjA S * Sxy := by
    let Vx := (resp.bob x : Matrix (Reg n × EB) (Reg n × EB) ℂ)
    have hVx : Vxᴴ * Vx = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (resp.bob x).2
    have hVy : Vᴴ * V = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (resp.bob y).2
    let AU : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ (U ⊗ₖ (1 : Matrix (Reg n × EB) (Reg n × EB) ℂ))
    let BVx : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ ((1 : Matrix (Reg n × EA) (Reg n × EA) ℂ) ⊗ₖ Vx)
    let BVy : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ ((1 : Matrix (Reg n × EA) (Reg n × EA) ℂ) ⊗ₖ V)
    have hSx_split : responseOp resp x = AU * BVx := by
      rw [responseOp_eq]
      simp only [AU, BVx, U, Vx, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hSxy_split : Sxy = AU * BVy := by
      simp only [Sxy, AU, BVy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hBVx_unit : BVxᴴ * BVx = 1 := by
      simp only [BVx, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hVx, Matrix.one_kronecker_one]
    have hBVy_unit : BVyᴴ * BVy = 1 := by
      simp only [BVy, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hVy, Matrix.one_kronecker_one]
    have hcomm_x : partialProjA S * BVx = BVx * partialProjA S := partialProjA_comm_bob S Vx
    have hcomm_y : partialProjA S * BVy = BVy * partialProjA S := partialProjA_comm_bob S V
    have h1 : BVxᴴ * partialProjA S * BVx = partialProjA S := by
      rw [Matrix.mul_assoc, hcomm_x, ← Matrix.mul_assoc, hBVx_unit, Matrix.one_mul]
    have h2 : BVyᴴ * partialProjA S * BVy = partialProjA S := by
      rw [Matrix.mul_assoc, hcomm_y, ← Matrix.mul_assoc, hBVy_unit, Matrix.one_mul]
    have hcomm_AU_BVx : AU * BVx = BVx * AU := by
      simp only [AU, BVx, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hcomm_AU_BVy : AU * BVy = BVy * AU := by
      simp only [AU, BVy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    calc PxA
      _ = (BVx * AU)ᴴ * partialProjA S * (BVx * AU) := by
          simp only [PxA, hSx_split, hcomm_AU_BVx]
      _ = AUᴴ * (BVxᴴ * partialProjA S * BVx) * AU := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = AUᴴ * partialProjA S * AU := by rw [h1]
      _ = AUᴴ * (BVyᴴ * partialProjA S * BVy) * AU := by rw [h2]
      _ = (BVy * AU)ᴴ * partialProjA S * (BVy * AU) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Sxyᴴ * partialProjA S * Sxy := by rw [← hcomm_AU_BVy, ← hSxy_split]
  have hPyB_Sxy : PyB = Sxyᴴ * partialProjB S * Sxy := by
    let Uy := (resp.alice y : Matrix (Reg n × EA) (Reg n × EA) ℂ)
    have hUy : Uyᴴ * Uy = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (resp.alice y).2
    have hUx : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (resp.alice x).2
    let AUy : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ (Uy ⊗ₖ (1 : Matrix (Reg n × EB) (Reg n × EB) ℂ))
    let AUx : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ (U ⊗ₖ (1 : Matrix (Reg n × EB) (Reg n × EB) ℂ))
    let BV : Matrix (FullIdx n EA EB) (FullIdx n EA EB) ℂ :=
      (1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ ((1 : Matrix (Reg n × EA) (Reg n × EA) ℂ) ⊗ₖ V)
    have hSy_split : responseOp resp y = AUy * BV := by
      rw [responseOp_eq]
      simp only [AUy, BV, Uy, V, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hSxy_split : Sxy = AUx * BV := by
      simp only [Sxy, AUx, BV, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hAUy_unit : AUyᴴ * AUy = 1 := by
      simp only [AUy, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUy, Matrix.one_kronecker_one]
    have hAUx_unit : AUxᴴ * AUx = 1 := by
      simp only [AUx, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUx, Matrix.one_kronecker_one]
    have hcomm_y : partialProjB S * AUy = AUy * partialProjB S := partialProjB_comm_alice S Uy
    have hcomm_x : partialProjB S * AUx = AUx * partialProjB S := partialProjB_comm_alice S U
    have h1 : AUyᴴ * partialProjB S * AUy = partialProjB S := by
      rw [Matrix.mul_assoc, hcomm_y, ← Matrix.mul_assoc, hAUy_unit, Matrix.one_mul]
    have h2 : AUxᴴ * partialProjB S * AUx = partialProjB S := by
      rw [Matrix.mul_assoc, hcomm_x, ← Matrix.mul_assoc, hAUx_unit, Matrix.one_mul]
    calc PyB
      _ = (AUy * BV)ᴴ * partialProjB S * (AUy * BV) := by simp only [PyB, hSy_split]
      _ = BVᴴ * (AUyᴴ * partialProjB S * AUy) * BV := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = BVᴴ * partialProjB S * BV := by rw [h1]
      _ = BVᴴ * (AUxᴴ * partialProjB S * AUx) * BV := by rw [h2]
      _ = (AUx * BV)ᴴ * partialProjB S * (AUx * BV) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Sxyᴴ * partialProjB S * Sxy := by rw [← hSxy_split]
  have hprod_Sxy : PxA * PyB = Sxyᴴ * (partialProjA S * partialProjB S) * Sxy := by
    have h1 : Sxy * Sxyᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hSxy_unit
    rw [hPxA_Sxy, hPyB_Sxy]
    calc Sxyᴴ * partialProjA S * Sxy * (Sxyᴴ * partialProjB S * Sxy)
      _ = Sxyᴴ * partialProjA S * (Sxy * Sxyᴴ) * partialProjB S * Sxy := by
          simp only [Matrix.mul_assoc]
      _ = Sxyᴴ * (partialProjA S * partialProjB S) * Sxy := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hPx_norm : ‖conjugatedProj resp x‖ ≤ 1 := l2_opNorm_conjugatedProj_le_one resp x
  have hPy_norm : ‖conjugatedProj resp y‖ ≤ 1 := l2_opNorm_conjugatedProj_le_one resp y
  calc ‖blockGramEntry resp x y‖
    _ = ‖conjugatedProj resp x * conjugatedProj resp y‖ := l2_opNorm_blockGramEntry_eq resp x y
    _ = ‖(conjugatedProj resp x * PxA) * (PyB * conjugatedProj resp y)‖ := by
        rw [hPx_eq, hPy_eq]
    _ = ‖conjugatedProj resp x * (PxA * PyB) * conjugatedProj resp y‖ := by
        simp only [Matrix.mul_assoc]
    _ ≤ ‖conjugatedProj resp x * (PxA * PyB)‖ * ‖conjugatedProj resp y‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖conjugatedProj resp x‖ * ‖PxA * PyB‖) * ‖conjugatedProj resp y‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖PxA * PyB‖) * 1 := by gcongr
    _ = ‖PxA * PyB‖ := by ring
    _ = ‖Sxyᴴ * (partialProjA S * partialProjB S) * Sxy‖ := by rw [hprod_Sxy]
    _ = ‖partialProjA S * partialProjB S‖ := l2_opNorm_conj_unitary hSxy_unit _
    _ ≤ (2 : ℝ)⁻¹ ^ S.card := l2_opNorm_partialProjA_mul_partialProjB_le S
    _ = (2 : ℝ)⁻¹ ^ tA x y := by rw [tA_eq_card]

/-- Second inequality of **Lemma `lem:chain` (Directional overlap bound)**:
`‖M_{x,y}‖ ≤ 2^{-t_B(x, y)}`. -/
theorem directional_overlap_bound_B {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    ‖blockGramEntry resp x y‖ ≤ (2 : ℝ)⁻¹ ^ tB x y := by
  rw [← Matrix.l2_opNorm_conjTranspose, blockGramEntry_conjTranspose, ← tA_swap]
  exact directional_overlap_bound_A resp y x

/-- Combined **Lemma `lem:chain` (Directional overlap bound)**:
`‖M_{x,y}‖ ≤ 2^{-\max(t_A(x, y), t_B(x, y))} = (N_n)_{x,y}`. -/
theorem directional_overlap_bound {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) (x y : Challenge n) :
    ‖blockGramEntry resp x y‖ ≤ capMatrix n x y := by
  rw [capMatrix_apply]
  rcases le_total (tA x y) (tB x y) with h | h
  · rw [max_eq_right h]
    exact directional_overlap_bound_B resp x y
  · rw [max_eq_left h]
    exact directional_overlap_bound_A resp x y

/-- Chain case of **Lemma `lem:chain`**: if `(x, y)` is a chain, then `‖M_{x,y}‖ ≤ 2^{-t}`. -/
theorem chain_overlap_bound {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) {x y : Challenge n} (h : IsChain x y) :
    ‖blockGramEntry resp x y‖ ≤ (2 : ℝ)⁻¹ ^ hammingDist x y := by
  rw [← capMatrix_chain h]
  exact directional_overlap_bound resp x y

/-- Example `(00, 01)` from Section 3: `‖M_{00,01}‖ ≤ 1/2` for every choice of response
unitaries. -/
theorem example_00_01_bound {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries 2 EA EB) :
    ‖blockGramEntry resp ![false, false] ![false, true]‖ ≤ (2 : ℝ)⁻¹ := by
  have htA : tA ![false, false] ![false, true] = 1 := by
    rw [tA_eq_sum, Fin.sum_univ_two]
    simp
  simpa [htA] using directional_overlap_bound_A resp ![false, false] ![false, true]

/-! ### Proposition `prop:loop`: Tightness of the loop bound -/

/-- Swap permutation of a two-qubit register `Fin 2 → Bool`. -/
def swapReg (q : Reg 2) : Reg 2 := ![q 1, q 0]

theorem swapReg_apply (q : Reg 2) : swapReg q = ![q 1, q 0] := by rfl

theorem swapReg_swapReg (q : Reg 2) : swapReg (swapReg q) = q := by
  ext i
  fin_cases i <;> rfl

/-- The two-qubit swap unitary `SW` acting on `Reg 2 × Fin 1`. -/
def swapUnit : Matrix.unitaryGroup (Reg 2 × Fin 1) ℂ :=
  ⟨Matrix.of fun p q => if p.1 = swapReg q.1 ∧ p.2 = q.2 then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext ⟨a, ea⟩ ⟨b, eb⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one]
    fin_cases ea; fin_cases eb
    rw [Finset.sum_eq_single (swapReg a)]
    · by_cases hab : a = b
      · subst hab; simp [swapReg_swapReg]
      · have hne : (a, (0 : Fin 1)) ≠ (b, 0) := fun h => hab (by simpa using congrArg Prod.fst h)
        simp [swapReg_swapReg, hne, Ne.symm hab]
    · intro c _ hne
      have hne' : a ≠ swapReg c := by
        intro h
        apply hne
        rw [h, swapReg_swapReg]
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim⟩

theorem swapUnit_apply (p q : Reg 2 × Fin 1) :
    (swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) p q =
      if p.1 = swapReg q.1 ∧ p.2 = q.2 then 1 else 0 := by
  rfl

/-- Two-copy response unitaries realizing `W^{01,10} = I_R ⊗ SW_A ⊗ SW_B` (Proposition
`prop:loop`). -/
def loopResponses : ResponseUnitaries 2 (Fin 1) (Fin 1) where
  alice x := if x = ![false, true] then swapUnit else 1
  bob x := if x = ![true, false] then swapUnit else 1

/-- **Proposition `prop:loop` (Tightness of the loop bound)**: There exist two-copy response
unitaries (on one-dimensional private registers) such that `‖M_{01,10}‖ = 1/2`. -/
theorem loop_bound_tight :
    ∃ resp : ResponseUnitaries 2 (Fin 1) (Fin 1),
      ‖blockGramEntry resp ![false, true] ![true, false]‖ = (2 : ℝ)⁻¹ := by
  refine ⟨loopResponses, ?_⟩
  let x : Challenge 2 := ![false, true]
  let y : Challenge 2 := ![true, false]
  let P : Matrix (ResidualIdx 2 (Fin 1) (Fin 1)) (ResidualIdx 2 (Fin 1) (Fin 1)) ℂ :=
    Matrix.of fun k k' => if k.1 = swapReg k'.1 ∧ k.2 = k'.2 then 1 else 0
  have hP_unit : P ∈ Matrix.unitaryGroup (ResidualIdx 2 (Fin 1) (Fin 1)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext ⟨q1, ea1, eb1⟩ ⟨q2, ea2, eb2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, P]
    fin_cases ea1; fin_cases eb1; fin_cases ea2; fin_cases eb2
    rw [Finset.sum_eq_single (swapReg q1)]
    · by_cases hq : q1 = q2
      · subst hq; simp [swapReg_swapReg]
      · have hne : (q1, (0 : Fin 1), (0 : Fin 1)) ≠ (q2, 0, 0) :=
          fun h => hq (by simpa using congrArg Prod.fst h)
        simp [swapReg_swapReg, hne, Ne.symm hq]
    · intro c _ hne
      have hne' : q1 ≠ swapReg c := by
        intro h; apply hne; rw [h, swapReg_swapReg]
      simp [hne']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hM : blockGramEntry loopResponses x y = (2 : ℂ)⁻¹ • P := by
    rw [blockGramEntry_eq_relResponseOp, relResponseOp_eq_kronecker]
    have hUx : (loopResponses.alice x : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) =
        (swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) := by
      simp [loopResponses, x]
    have hUy : (loopResponses.alice y : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) = 1 := by
      have hne : y ≠ ![false, true] := by decide
      simp [loopResponses, hne]
    have hVx : (loopResponses.bob x : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) = 1 := by
      have hne : x ≠ ![true, false] := by decide
      simp [loopResponses, hne]
    have hVy : (loopResponses.bob y : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) =
        (swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) := by
      simp [loopResponses, y]
    have hSW_herm : (swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ)ᴴ =
        (swapUnit : Matrix (Reg 2 × Fin 1) (Reg 2 × Fin 1) ℂ) := by
      ext ⟨a, ea⟩ ⟨b, eb⟩
      fin_cases ea; fin_cases eb
      simp only [Matrix.conjTranspose_apply, swapUnit, Matrix.of_apply]
      by_cases h : a = swapReg b
      · subst h; simp [swapReg_swapReg]
      · have h' : b ≠ swapReg a := fun hb => h (by rw [hb, swapReg_swapReg])
        simp [h, h']
    rw [hUx, hUy, hVx, hVy, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, hSW_herm]
    ext ⟨q1, ea1, eb1⟩ ⟨q2, ea2, eb2⟩
    fin_cases ea1; fin_cases eb1; fin_cases ea2; fin_cases eb2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Matrix.one_apply, bellContract_apply, swapUnit, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_one, P, x, y]
    have hsum :
        ∑ r1 : Reg 2, ∑ a1 : Reg 2, ∑ b1 : Reg 2,
          (∑ r2 : Reg 2, ∑ a2 : Reg 2, ∑ b2 : Reg 2,
            (∏ j : Fin 2,
              if (![false, true] : Challenge 2) j = false then
                star (Cslib.Quantum.bell.ofLp (r2 j, a2 j)) * (if q1 j = b2 j then 1 else 0)
              else
                star (Cslib.Quantum.bell.ofLp (r2 j, b2 j)) * (if q1 j = a2 j then 1 else 0)) *
            ((if r2 = r1 then (1 : ℂ) else 0) *
              ((if a2 = swapReg a1 then (1 : ℂ) else 0) *
                (if b2 = swapReg b1 then (1 : ℂ) else 0)))) *
          star (∏ j : Fin 2,
            if (![true, false] : Challenge 2) j = false then
              star (Cslib.Quantum.bell.ofLp (r1 j, a1 j)) * (if q2 j = b1 j then 1 else 0)
            else
              star (Cslib.Quantum.bell.ofLp (r1 j, b1 j)) * (if q2 j = a1 j then 1 else 0)) =
        ∑ r1 : Reg 2, ∑ a1 : Reg 2, ∑ b1 : Reg 2,
          (∏ j : Fin 2,
            if (![false, true] : Challenge 2) j = false then
              star (Cslib.Quantum.bell.ofLp (r1 j, (swapReg a1) j)) *
                (if q1 j = (swapReg b1) j then 1 else 0)
            else
              star (Cslib.Quantum.bell.ofLp (r1 j, (swapReg b1) j)) *
                (if q1 j = (swapReg a1) j then 1 else 0)) *
          star (∏ j : Fin 2,
            if (![true, false] : Challenge 2) j = false then
              star (Cslib.Quantum.bell.ofLp (r1 j, a1 j)) * (if q2 j = b1 j then 1 else 0)
            else
              star (Cslib.Quantum.bell.ofLp (r1 j, b1 j)) * (if q2 j = a1 j then 1 else 0)) := by
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun b1 _ => ?_
      congr 1
      rw [Finset.sum_eq_single r1]
      · rw [Finset.sum_eq_single (swapReg a1)]
        · rw [Finset.sum_eq_single (swapReg b1)]
          · simp
          · intro b2 _ hne; simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro a2 _ hne
          refine Finset.sum_eq_zero fun b2 _ => ?_
          simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro r2 _ hne
        refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun b2 _ => ?_
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [Fin.mk_zero, and_self, ↓reduceIte, and_true]
    rw [hsum]
    have hreg : ∀ (F : Reg 2 → ℂ),
        ∑ r : Reg 2, F r =
          F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
      intro F
      let e : (Bool × Bool) ≃ Reg 2 :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun r => (r 0, r 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun r => by ext i; fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool]
      change F ![true, true] + F ![true, false] + (F ![false, true] + F ![false, false]) = _
      ring
    have hq1 : q1 = ![q1 0, q1 1] := by ext i; fin_cases i <;> rfl
    have hq2 : q2 = ![q2 0, q2 1] := by ext i; fin_cases i <;> rfl
    rw [hq1, hq2]
    generalize q1 0 = u0, q1 1 = u1, q2 0 = v0, q2 1 = v1
    have hite : (if (![u0, u1] : Reg 2) = swapReg ![v0, v1] then (1 : ℂ) else 0) =
        if u0 = v1 ∧ u1 = v0 then 1 else 0 := by
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        exact ⟨by simpa [swapReg] using congrFun h 0, by simpa [swapReg] using congrFun h 1⟩
      · rintro ⟨rfl, rfl⟩
        ext i; fin_cases i <;> rfl
    rw [hite]
    have h4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = (4 : ℂ)⁻¹ := by
      have hsq := inv_sqrt_two_mul_self_complex
      calc ((Real.sqrt 2 : ℂ)⁻¹) ^ 4
        _ = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
        _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by rw [hsq]
        _ = (4 : ℂ)⁻¹ := by norm_num
    have hbell : ∀ b1 b2 : Bool,
        Cslib.Quantum.bell.ofLp (b1, b2) = if b1 = b2 then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
      intro b1 b2
      cases b1 <;> cases b2 <;> simp [Cslib.Quantum.bell_apply]
    have hstar_inv : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
      simp [RCLike.star_def, ← Complex.ofReal_inv]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      swapReg, ↓reduceIte, Bool.true_eq_false]
    simp_rw [hreg, hbell]
    cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, and_self, and_false, false_and, star_zero, hstar_inv,
        star_mul', mul_zero, zero_mul, mul_one, add_zero, zero_add]
    all_goals
      ring_nf
      rw [h4]
      norm_num
  rw [hM, norm_smul]
  have hPnorm : ‖P‖ = 1 := by
    have h := l2_opNorm_unitary_mul hP_unit
      (1 : Matrix (ResidualIdx 2 (Fin 1) (Fin 1)) (ResidualIdx 2 (Fin 1) (Fin 1)) ℂ)
    rw [Matrix.mul_one, l2_opNorm_one_eq] at h
    exact h
  rw [hPnorm, mul_one]
  norm_num

/-! ### Eq. `eq:cap-bound`: Cap matrix upper bound on `ω^*(QCG_2^{× n})` -/

theorem l2_opNorm_blockGramMatrix_le_capMatrix {n : ℕ} {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Fintype EB] [DecidableEq EB]
    (resp : ResponseUnitaries n EA EB) :
    ‖blockGramMatrix resp‖ ≤ ‖capMatrix n‖ := by
  refine l2_opNorm_block_le (blockGramMatrix resp) (capMatrix n) fun x y => ?_
  have hblk : Matrix.of (fun k k' : ResidualIdx n EA EB => blockGramMatrix resp (x, k) (y, k')) =
      blockGramEntry resp x y := by
    ext k k'
    exact blockGramMatrix_apply resp x y k k'
  rw [hblk]
  exact directional_overlap_bound resp x y

/-- **Eq. `eq:cap-bound`**: `ω^*(QCG_2^{× n}) ≤ 2^{-n} ‖N_n‖`. -/
theorem gameValue_le_capMatrix_norm (n : ℕ) :
    gameValue n ≤ ((2 : ℝ) ^ n)⁻¹ * ‖capMatrix n‖ := by
  rw [gameValue_eq_blockGram_sup]
  gcongr
  have hne : { v : ℝ | ∃ (dA dB : ℕ+) (resp : ResponseUnitaries n (Fin dA) (Fin dB)),
      ‖blockGramMatrix resp‖ = v }.Nonempty :=
    ⟨‖blockGramMatrix (trivialResponses n (Fin (1 : ℕ+)) (Fin (1 : ℕ+)))‖,
      1, 1, trivialResponses n (Fin (1 : ℕ+)) (Fin (1 : ℕ+)), rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨dA, dB, resp, rfl⟩
  exact l2_opNorm_blockGramMatrix_le_capMatrix resp

/-! ### Subsection `subsec:N2`: Explicit `N_2` entries and Eq. `eq:M1100` (`‖M_{11,00}‖ = 1/4`) -/

/-- Explicit entry values of the two-copy cap matrix `N_2` (Eq. `eq:N2-cap-matrix`). -/
theorem capMatrix_two_entries :
    capMatrix 2 ![false, false] ![false, false] = 1 ∧
    capMatrix 2 ![false, false] ![false, true] = 2⁻¹ ∧
    capMatrix 2 ![false, false] ![true, false] = 2⁻¹ ∧
    capMatrix 2 ![false, false] ![true, true] = 4⁻¹ ∧
    capMatrix 2 ![false, true] ![true, false] = 2⁻¹ ∧
    capMatrix 2 ![false, true] ![true, true] = 2⁻¹ ∧
    capMatrix 2 ![true, false] ![true, true] = 2⁻¹ := by
  have eval_max : ∀ x y : Challenge 2,
      max (tA x y) (tB x y) =
        max ((if x 0 = false ∧ y 0 = true then 1 else 0) +
              (if x 1 = false ∧ y 1 = true then 1 else 0))
            ((if x 0 = true ∧ y 0 = false then 1 else 0) +
              (if x 1 = true ∧ y 1 = false then 1 else 0)) := by
    intro x y
    rw [tA_eq_sum, tB_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [capMatrix_apply, eval_max, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Eq. `eq:M1100`**: For every choice of response unitaries and arbitrary finite-dimensional
private registers `E_A, E_B`, the two-copy chain block satisfies `‖M_{11,00}‖ = 1/4`. -/
theorem twoCopy_chain_norm_eq_quarter {EA EB : Type*}
    [Fintype EA] [DecidableEq EA] [Nonempty EA]
    [Fintype EB] [DecidableEq EB] [Nonempty EB]
    (resp : ResponseUnitaries 2 EA EB) :
    ‖blockGramEntry resp ![true, true] ![false, false]‖ = (4 : ℝ)⁻¹ := by
  let WA : Matrix (Reg 2 × EA) (Reg 2 × EA) ℂ :=
    (resp.alice ![true, true] : Matrix _ _ ℂ) * (resp.alice ![false, false] : Matrix _ _ ℂ)ᴴ
  let WB : Matrix (Reg 2 × EB) (Reg 2 × EB) ℂ :=
    (resp.bob ![true, true] : Matrix _ _ ℂ) * (resp.bob ![false, false] : Matrix _ _ ℂ)ᴴ
  have hWA_unit : WA ∈ Matrix.unitaryGroup (Reg 2 × EA) ℂ :=
    Submonoid.mul_mem _ (resp.alice ![true, true]).2
      (Unitary.star_mem (resp.alice ![false, false]).2)
  have hWB_unit : WB ∈ Matrix.unitaryGroup (Reg 2 × EB) ℂ :=
    Submonoid.mul_mem _ (resp.bob ![true, true]).2
      (Unitary.star_mem (resp.bob ![false, false]).2)
  let eA : ((Reg 2 × EA) × EB) ≃ ResidualIdx 2 EA EB :=
    { toFun := fun p => (p.1.1, p.1.2, p.2)
      invFun := fun k => ((k.1, k.2.1), k.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let eB : ((Reg 2 × EB) × EA) ≃ ResidualIdx 2 EA EB :=
    { toFun := fun p => (p.1.1, p.2, p.1.2)
      invFun := fun k => ((k.1, k.2.2), k.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let WA_ext : Matrix (ResidualIdx 2 EA EB) (ResidualIdx 2 EA EB) ℂ :=
    Matrix.reindex eA eA (WA ⊗ₖ (1 : Matrix EB EB ℂ))
  let WB_ext : Matrix (ResidualIdx 2 EA EB) (ResidualIdx 2 EA EB) ℂ :=
    Matrix.reindex eB eB (WB ⊗ₖ (1 : Matrix EA EA ℂ))
  have hWA_ext_unit : WA_ext ∈ Matrix.unitaryGroup (ResidualIdx 2 EA EB) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    have h1 : WA * WAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWA_unit
    simp only [WA_ext, Matrix.conjTranspose_reindex, reindex_mul_cb, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul,
      Matrix.one_kronecker_one]
    ext k1 k2
    simp [Matrix.reindex_apply, Matrix.one_apply]
  have hWB_ext_unit : WB_ext ∈ Matrix.unitaryGroup (ResidualIdx 2 EA EB) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
    have h1 : WB * WBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWB_unit
    simp only [WB_ext, Matrix.conjTranspose_reindex, reindex_mul_cb, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul,
      Matrix.one_kronecker_one]
    ext k1 k2
    simp [Matrix.reindex_apply, Matrix.one_apply]
  have hM : blockGramEntry resp ![true, true] ![false, false] =
      (4 : ℂ)⁻¹ • (WA_ext * WB_ext) := by
    rw [blockGramEntry_eq_relResponseOp, relResponseOp_eq_kronecker]
    change bellContract ![true, true] *
        ((1 : Matrix (Reg 2) (Reg 2) ℂ) ⊗ₖ (WA ⊗ₖ WB)) *
        (bellContract ![false, false])ᴴ = (4 : ℂ)⁻¹ • (WA_ext * WB_ext)
    ext ⟨a, ea, eb⟩ ⟨b, ea', eb'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Matrix.one_apply, bellContract_apply, Fintype.sum_prod_type]
    have hLHS :
        ∑ r2 : Reg 2, ∑ a2 : Reg 2, ∑ ea2 : EA, ∑ b2 : Reg 2, ∑ eb2 : EB,
          (∑ r1 : Reg 2, ∑ a1 : Reg 2, ∑ ea1 : EA, ∑ b1 : Reg 2, ∑ eb1 : EB,
            (if ea = ea1 ∧ eb = eb1 then
              ∏ j : Fin 2,
                if (![true, true] : Challenge 2) j = false then
                  star (Cslib.Quantum.bell.ofLp (r1 j, a1 j)) * (if a j = b1 j then 1 else 0)
                else
                  star (Cslib.Quantum.bell.ofLp (r1 j, b1 j)) * (if a j = a1 j then 1 else 0)
            else 0) *
            ((if r1 = r2 then (1 : ℂ) else 0) *
              (WA (a1, ea1) (a2, ea2) * WB (b1, eb1) (b2, eb2)))) *
          star (if ea' = ea2 ∧ eb' = eb2 then
            ∏ j : Fin 2,
              if (![false, false] : Challenge 2) j = false then
                star (Cslib.Quantum.bell.ofLp (r2 j, a2 j)) * (if b j = b2 j then 1 else 0)
              else
                star (Cslib.Quantum.bell.ofLp (r2 j, b2 j)) * (if b j = a2 j then 1 else 0)
          else 0) =
        (4 : ℂ)⁻¹ * ∑ r : Reg 2, WA (a, ea) (r, ea') * WB (r, eb) (b, eb') := by
      have hbell2 : ∀ r : Reg 2,
          (∏ j : Fin 2, star (Cslib.Quantum.bell.ofLp (r j, r j))) *
            star (∏ j : Fin 2, star (Cslib.Quantum.bell.ofLp (r j, r j))) = (4 : ℂ)⁻¹ := by
        intro r
        simp only [Fin.prod_univ_two, Cslib.Quantum.bell_apply, ↓reduceIte, Complex.ofReal_inv,
          star_mul, star_inv₀, RCLike.star_def, Complex.conj_ofReal]
        have hsq := inv_sqrt_two_mul_self_complex
        calc (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
              (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹))
          _ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ := by rw [hsq]
          _ = (4 : ℂ)⁻¹ := by norm_num
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single ea']
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single eb']
            · rw [Finset.sum_eq_single r]
              · rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single ea]
                  · rw [Finset.sum_eq_single r]
                    · rw [Finset.sum_eq_single eb]
                      · simp only [and_self, ↓reduceIte, one_mul, Fin.prod_univ_two,
                          Matrix.cons_val_zero, Matrix.cons_val_one,
                          Bool.true_eq_false, mul_one]
                        have hb := hbell2 r
                        simp only [Fin.prod_univ_two] at hb
                        linear_combination WA (a, ea) (r, ea') * WB (r, eb) (b, eb') * hb
                      · intro eb1 _ hne; simp [Ne.symm hne]
                      · intro hm; exact (hm (Finset.mem_univ _)).elim
                    · intro b1 _ hne
                      refine Finset.sum_eq_zero fun eb1 _ => ?_
                      have hex : ∃ j : Fin 2, r j ≠ b1 j := by
                        by_contra hall; push Not at hall; exact hne (funext hall).symm
                      obtain ⟨j, hj⟩ := hex
                      have hp0 : (∏ k : Fin 2,
                          if (![true, true] : Challenge 2) k = false then
                            star (Cslib.Quantum.bell.ofLp (r k, a k)) *
                              (if a k = b1 k then 1 else 0)
                          else
                            star (Cslib.Quantum.bell.ofLp (r k, b1 k)) *
                              (if a k = a k then 1 else 0)) =
                          0 := by
                        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                        fin_cases j
                        · change (if (![true, true] : Challenge 2) 0 = false then _ else _) = 0
                          simp [Cslib.Quantum.bell_apply, show r 0 ≠ b1 0 from hj]
                        · change (if (![true, true] : Challenge 2) 1 = false then _ else _) = 0
                          simp [Cslib.Quantum.bell_apply, show r 1 ≠ b1 1 from hj]
                      rw [hp0]; simp
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                  · intro ea1 _ hne
                    refine Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun eb1 _ => ?_
                    simp [Ne.symm hne]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro a1 _ hne
                  refine Finset.sum_eq_zero fun ea1 _ => Finset.sum_eq_zero fun b1 _ =>
                    Finset.sum_eq_zero fun eb1 _ => ?_
                  have hex : ∃ j : Fin 2, a j ≠ a1 j := by
                    by_contra hall; push Not at hall; exact hne (funext hall).symm
                  obtain ⟨j, hj⟩ := hex
                  have hp0 : (∏ k : Fin 2,
                      if (![true, true] : Challenge 2) k = false then
                        star (Cslib.Quantum.bell.ofLp (r k, a1 k)) * (if a k = b1 k then 1 else 0)
                      else
                        star (Cslib.Quantum.bell.ofLp (r k, b1 k)) *
                          (if a k = a1 k then 1 else 0)) =
                      0 := by
                    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
                    fin_cases j
                    · change (if (![true, true] : Challenge 2) 0 = false then _ else _) = 0
                      simp [show a 0 ≠ a1 0 from hj]
                    · change (if (![true, true] : Challenge 2) 1 = false then _ else _) = 0
                      simp [show a 1 ≠ a1 1 from hj]
                  rw [hp0]; simp
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro r1 _ hne
                refine Finset.sum_eq_zero fun a1 _ => Finset.sum_eq_zero fun ea1 _ =>
                  Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun eb1 _ => ?_
                simp [hne]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro eb2 _ hne; simp [Ne.symm hne]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro b2 _ hne
            refine Finset.sum_eq_zero fun eb2 _ => ?_
            have hex : ∃ j : Fin 2, b j ≠ b2 j := by
              by_contra hall; push Not at hall; exact hne (funext hall).symm
            obtain ⟨j, hj⟩ := hex
            have hp0 : (∏ k : Fin 2,
                if (![false, false] : Challenge 2) k = false then
                  star (Cslib.Quantum.bell.ofLp (r k, r k)) * (if b k = b2 k then 1 else 0)
                else
                  star (Cslib.Quantum.bell.ofLp (r k, b2 k)) * (if b k = r k then 1 else 0)) =
                0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              fin_cases j
              · change (if (![false, false] : Challenge 2) 0 = false then _ else _) = 0
                simp [show b 0 ≠ b2 0 from hj]
              · change (if (![false, false] : Challenge 2) 1 = false then _ else _) = 0
                simp [show b 1 ≠ b2 1 from hj]
            rw [hp0]; simp
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro ea2 _ hne
          refine Finset.sum_eq_zero fun b2 _ => Finset.sum_eq_zero fun eb2 _ => ?_
          simp [Ne.symm hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a2 _ hne
        refine Finset.sum_eq_zero fun ea2 _ => Finset.sum_eq_zero fun b2 _ =>
          Finset.sum_eq_zero fun eb2 _ => ?_
        have hex : ∃ j : Fin 2, r j ≠ a2 j := by
          by_contra hall; push Not at hall; exact hne (funext hall).symm
        obtain ⟨j, hj⟩ := hex
        have hp0 : (∏ k : Fin 2,
            if (![false, false] : Challenge 2) k = false then
              star (Cslib.Quantum.bell.ofLp (r k, a2 k)) * (if b k = b2 k then 1 else 0)
            else
              star (Cslib.Quantum.bell.ofLp (r k, b2 k)) * (if b k = a2 k then 1 else 0)) =
            0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          fin_cases j
          · change (if (![false, false] : Challenge 2) 0 = false then _ else _) = 0
            simp [Cslib.Quantum.bell_apply, show r 0 ≠ a2 0 from hj]
          · change (if (![false, false] : Challenge 2) 1 = false then _ else _) = 0
            simp [Cslib.Quantum.bell_apply, show r 1 ≠ a2 1 from hj]
        rw [hp0]; simp
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hRHS :
        ∑ q : Reg 2, ∑ ea1 : EA, ∑ eb1 : EB,
          WA_ext (a, ea, eb) (q, ea1, eb1) * WB_ext (q, ea1, eb1) (b, ea', eb') =
        ∑ r : Reg 2, WA (a, ea) (r, ea') * WB (r, eb) (b, eb') := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single ea']
      · rw [Finset.sum_eq_single eb]
        · simp [WA_ext, WB_ext, eA, eB, Matrix.reindex_apply, Matrix.kroneckerMap_apply]
        · intro eb1 _ hne
          simp [WA_ext, eA, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Ne.symm hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro ea1 _ hne
        refine Finset.sum_eq_zero fun eb1 _ => ?_
        simp [WB_ext, eB, Matrix.reindex_apply, Matrix.kroneckerMap_apply, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hLHS, hRHS]
  rw [hM, norm_smul]
  have hprod_unit : WA_ext * WB_ext ∈ Matrix.unitaryGroup (ResidualIdx 2 EA EB) ℂ :=
    Submonoid.mul_mem _ hWA_ext_unit hWB_ext_unit
  have hnorm1 : ‖WA_ext * WB_ext‖ = 1 := by
    have h := l2_opNorm_unitary_mul hprod_unit
      (1 : Matrix (ResidualIdx 2 EA EB) (ResidualIdx 2 EA EB) ℂ)
    rw [Matrix.mul_one, l2_opNorm_one_eq] at h
    exact h
  rw [hnorm1, mul_one]
  norm_num

/-! ### One-copy cap matrix norm (`‖N_1‖ = 3/2`) -/

/-- For `n = 1`, the cap matrix `N_1` has Euclidean operator norm `3/2`, giving
`2^{-1} ‖N_1‖ = 3/4` (Section 3). -/
theorem capMatrix_one_l2_opNorm : ‖capMatrix 1‖ = 3 / 2 := by
  let e : Bool ≃ Challenge 1 :=
    { toFun := fun b => ![b]
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => by ext i; fin_cases i; rfl }
  have h_eval : ∀ (v : Challenge 1 → ℝ),
      (capMatrix 1 *ᵥ v) ![false] = v ![false] + (2 : ℝ)⁻¹ * v ![true] ∧
      (capMatrix 1 *ᵥ v) ![true] = (2 : ℝ)⁻¹ * v ![false] + v ![true] := by
    intro v
    have hsum : ∀ x : Challenge 1,
        (capMatrix 1 *ᵥ v) x =
          capMatrix 1 x ![false] * v ![false] + capMatrix 1 x ![true] * v ![true] := by
      intro x
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e, Fintype.sum_bool]
      change capMatrix 1 x ![true] * v ![true] + capMatrix 1 x ![false] * v ![false] = _
      ring
    have h01 : max (tA ![false] ![true]) (tB ![false] ![true]) = 1 := by
      rw [tA_eq_sum, tB_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
      simp
    have h10 : max (tA ![true] ![false]) (tB ![true] ![false]) = 1 := by
      rw [tA_eq_sum, tB_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
      simp
    constructor
    · rw [hsum, capMatrix_diag, capMatrix_apply, h01]; ring
    · rw [hsum, capMatrix_diag, capMatrix_apply, h10]; ring
  have hnorm_sq : ∀ w : EuclideanSpace ℝ (Challenge 1),
      ‖w‖ ^ 2 = (w.ofLp ![false]) ^ 2 + (w.ofLp ![true]) ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e, Fintype.sum_bool]
    simp only [Real.norm_eq_abs, sq_abs]
    change (w.ofLp ![true]) ^ 2 + (w.ofLp ![false]) ^ 2 = _
    ring
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', hnorm_sq, hnorm_sq]
    have hev := h_eval v.ofLp
    have hof : ∀ x, ((Matrix.toEuclideanLin (capMatrix 1) v).ofLp x) =
        (capMatrix 1 *ᵥ v.ofLp) x := fun _ => rfl
    rw [hof, hof, hev.1, hev.2]
    nlinarith [sq_nonneg (v.ofLp ![false] - v.ofLp ![true])]
  · let u : EuclideanSpace ℝ (Challenge 1) := WithLp.toLp 2 (fun _ => (Real.sqrt 2)⁻¹)
    have hu : ‖u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [hnorm_sq]
      simp only [u, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hNu : (capMatrix 1).toEuclideanLin u = (3 / 2 : ℝ) • u := by
      apply WithLp.ofLp_injective 2
      ext x
      have hx : x = ![x 0] := by ext i; fin_cases i; rfl
      rw [hx]
      have hof : ((capMatrix 1).toEuclideanLin u).ofLp ![x 0] = (capMatrix 1 *ᵥ u.ofLp) ![x 0] :=
        rfl
      rw [hof]
      have hev := h_eval u.ofLp
      cases h0 : x 0
      · rw [hev.1]; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, u]; ring
      · rw [hev.2]; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, u]; ring
    have hle : ‖(capMatrix 1).toEuclideanLin u‖ ≤ ‖capMatrix 1‖ * ‖u‖ :=
      Matrix.l2_opNorm_mulVec (capMatrix 1) u
    rw [hNu, norm_smul, hu, mul_one, mul_one, Real.norm_of_nonneg (by norm_num)] at hle
    exact hle

theorem gameValue_one_le : gameValue 1 ≤ 3 / 4 := by
  calc gameValue 1
    _ ≤ ((2 : ℝ) ^ 1)⁻¹ * ‖capMatrix 1‖ := gameValue_le_capMatrix_norm 1
    _ = 3 / 4 := by rw [capMatrix_one_l2_opNorm]; norm_num

end Papers.arxiv_2608_00930
