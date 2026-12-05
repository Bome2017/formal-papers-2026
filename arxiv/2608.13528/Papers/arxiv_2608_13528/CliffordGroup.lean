module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.Majorana
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles

/-!
# The Clifford Group and Pauli Transitivity (Section 3.3 of `arXiv:2608.13528`)

This module defines the compact `n`-qubit Clifford subgroup `Cl_n ≤ U(2^n)`, constructs explicit
Clifford generators (`H`, `S`, `CNOT`, `SWAP`), and proves that `Cl_n` acts transitively on the
`4^n - 1` nonidentity Pauli classes (used in `Papers.arxiv_2608_13528.Clifford` for Eq. (26)
and Corollary 3).

## Main definitions

* `Papers.arxiv_2608_13528.cliffordGroup`: the compact `n`-qubit Clifford subgroup
  `Cl_n ≤ U(2^n)` normalizing the Pauli strings up to fourth-root-of-unity phases (`main.tex:993`).

## Main results

* `Papers.arxiv_2608_13528.isClosed_cliffordGroup`,
  `Papers.arxiv_2608_13528.compactSpace_cliffordGroup`: topological closedness and compactness
  of `Cl_n`.
* `Papers.arxiv_2608_13528.cliffordGroup_transitive_pauli`: explicit Clifford generators
  (`H`, `S`, `CNOT`, `SWAP`) act transitively on the `4^n - 1` nonidentity Pauli classes
  (`main.tex:1029`).
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix Cslib.Quantum Cslib.BitString Finset
open scoped Kronecker BigOperators

/-! ### Helper arithmetic for `I ^ k` and `pauliString` orthogonality -/

theorem I_pow_mod_four (m : ℕ) : (Complex.I : ℂ) ^ (m % 4) = Complex.I ^ m := by
  have hdiv : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private theorem I_pow_four_pow (k : ℕ) : ((Complex.I : ℂ) ^ k) ^ 4 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

theorem star_I_pow_mul_self (k : ℕ) :
    star ((Complex.I : ℂ) ^ k) * (Complex.I : ℂ) ^ k = 1 := by
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  simp

theorem signVal_pow_four (b : Bool) : ((signVal b : ℂ) ^ 4) = 1 := by
  cases b <;> norm_num [signVal_false, signVal_true]

theorem kroneckerPow_smul {ι : Type*} (c : ℂ) (A : Matrix ι ι ℂ) (k : ℕ) :
    kroneckerPow (c • A) k = (c ^ k) • kroneckerPow A k := by
  ext x y
  simp only [kroneckerPow_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem trace_pauliString_conjTranspose_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Bool) :
    ((pauliString a₁ b₁)ᴴ * pauliString a₂ b₂).trace =
      if a₁ = a₂ ∧ b₁ = b₂ then (2 ^ n : ℂ) else 0 := by
  rw [pauliString_conjTranspose, Matrix.smul_mul, trace_smul, pauliString_mul_pauliString,
    trace_smul, smul_eq_mul, smul_eq_mul, trace_pauliString]
  by_cases h : a₁ = a₂ ∧ b₁ = b₂
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Cslib.BitString.add_self, and_self, ↓reduceIte, Fintype.card_fin]
    have hs : (signVal (a₁ ⬝ᵥ b₁) : ℂ) * (signVal (a₁ ⬝ᵥ b₁) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (a₁ ⬝ᵥ b₁)
    rw [← mul_assoc, hs, one_mul]
  · have hsum : ¬ (a₁ + a₂ = 0 ∧ b₁ + b₂ = 0) := by
      rintro ⟨ha, hb⟩
      apply h
      refine ⟨?_, ?_⟩
      · ext k
        have hk := congr_fun ha k
        change (a₁ k ^^ a₂ k) = false at hk
        cases h1 : a₁ k <;> cases h2 : a₂ k <;> simp [h1, h2] at hk ⊢
      · ext k
        have hk := congr_fun hb k
        change (b₁ k ^^ b₂ k) = false at hk
        cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp [h1, h2] at hk ⊢
    simp [h, hsum]

theorem pauliString_mem_unitaryGroup {n : ℕ} (a b : Fin n → Bool) :
    pauliString a b ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [pauliString]
  exact (unitaryGroup _ ℂ).mul_mem (pauliXPow_mem_unitaryGroup a) (pauliZPow_mem_unitaryGroup b)

theorem pauliString_apply_eq {n : ℕ} (u v r t : Fin n → Bool) :
    pauliString u v r t = if r = t + u then (signVal (t ⬝ᵥ v) : ℂ) else 0 := by
  rw [pauliString, Matrix.mul_apply, Finset.sum_eq_single t
    (fun w _ hw ↦ by simp [pauliZPow_apply, hw])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [pauliXPow_apply, pauliZPow_apply, ↓reduceIte]
  have hsym : (t = r + u) ↔ (r = t + u) := by
    constructor <;> rintro rfl <;> simp
  by_cases h1 : t = r + u <;> by_cases h2 : r = t + u
  · simp only [eq_true h1, eq_true h2, ↓reduceIte, one_mul, dotProduct_comm]
  · exact (h2 (hsym.mp h1)).elim
  · exact (h1 (hsym.mpr h2)).elim
  · simp only [eq_false h1, eq_false h2, ↓reduceIte, zero_mul]

/-! ### The `n`-qubit Clifford group `Cl_n` and its compactness -/

/-- **The `n`-qubit Clifford subgroup `Cl_n ≤ U(2^n)`** (`main.tex:993`): unitaries whose adjoint
action maps every Pauli string `X^a Z^b` to `i^k X^{a'} Z^{b'}` for some `k ∈ {0, 1, 2, 3}`. -/
noncomputable def cliffordGroup (n : ℕ) : Subgroup (unitaryGroup (Fin n → Bool) ℂ) where
  carrier := {C | ∀ a b : Fin n → Bool, ∃ (a' b' : Fin n → Bool) (k : Fin 4),
    adMatrix (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliString a b) =
      (Complex.I ^ k.1) • pauliString a' b'}
  one_mem' := by
    intro a b
    exact ⟨a, b, 0, by simp [adMatrix_one]⟩
  mul_mem' {C₁ C₂} h₁ h₂ := by
    intro a b
    obtain ⟨a₂, b₂, k₂, hC₂⟩ := h₂ a b
    obtain ⟨a₁, b₁, k₁, hC₁⟩ := h₁ a₂ b₂
    refine ⟨a₁, b₁, ⟨(k₁.1 + k₂.1) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
    change adMatrix ((C₁ : Matrix _ _ ℂ) * (C₂ : Matrix _ _ ℂ)) (pauliString a b) = _
    rw [adMatrix_mul, hC₂, map_smul, hC₁, smul_smul, ← pow_add, add_comm k₂.1 k₁.1, I_pow_mod_four]
  inv_mem' {C} hC := by
    let Cm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := C
    have hCm_mem : Cm ∈ unitaryGroup (Fin n → Bool) ℂ := C.prop
    have hCC : Cmᴴ * Cm = 1 := (mem_unitaryGroup_iff').mp hCm_mem
    have hinv_coe : ((C⁻¹ : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = Cmᴴ := rfl
    let F : (Fin n → Bool) × (Fin n → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun p ↦
      ((hC p.1 p.2).choose, (hC p.1 p.2).choose_spec.choose)
    have hF_spec : ∀ p, ∃ k : Fin 4, adMatrix Cm (pauliString p.1 p.2) =
        (Complex.I ^ k.1) • pauliString (F p).1 (F p).2 := fun p ↦
      (hC p.1 p.2).choose_spec.choose_spec
    have hF_inj : Function.Injective F := by
      intro p q hpq
      obtain ⟨kp, hkp⟩ := hF_spec p
      obtain ⟨kq, hkq⟩ := hF_spec q
      have htr : ((adMatrix Cm (pauliString p.1 p.2))ᴴ * adMatrix Cm (pauliString q.1 q.2)).trace =
          ((pauliString p.1 p.2)ᴴ * pauliString q.1 q.2).trace := by
        simp only [adMatrix_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Cmᴴ Cm, hCC, Matrix.one_mul]
        calc
          (Cm * ((pauliString p.1 p.2)ᴴ * (pauliString q.1 q.2 * Cmᴴ))).trace
            = ((pauliString p.1 p.2)ᴴ * (pauliString q.1 q.2 * Cmᴴ) * Cm).trace :=
              trace_mul_comm _ _
          _ = ((pauliString p.1 p.2)ᴴ * (pauliString q.1 q.2 * (Cmᴴ * Cm))).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((pauliString p.1 p.2)ᴴ * pauliString q.1 q.2).trace := by rw [hCC, Matrix.mul_one]
      rw [hkp, hkq, hpq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        trace_smul, smul_eq_mul, smul_eq_mul, trace_pauliString_conjTranspose_mul,
        trace_pauliString_conjTranspose_mul] at htr
      simp only [and_self, ↓reduceIte] at htr
      by_contra hne
      have hnot : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      simp only [hnot, ↓reduceIte] at htr
      have hI1 : star ((Complex.I : ℂ) ^ kp.1) ≠ 0 := by
        intro hz
        have := star_I_pow_mul_self kp.1
        rw [hz, zero_mul] at this
        exact zero_ne_one this
      have hI2 : (Complex.I : ℂ) ^ kq.1 ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
      exact mul_ne_zero (mul_ne_zero hI1 hI2) h2 (by linear_combination htr)
    have hF_surj : Function.Surjective F := Finite.injective_iff_surjective.mp hF_inj
    intro a' b'
    obtain ⟨⟨a, b⟩, hab⟩ := hF_surj (a', b')
    obtain ⟨k, hk⟩ := hF_spec (a, b)
    rw [hab] at hk
    refine ⟨a, b, ⟨(4 - k.1) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [hinv_coe]
    have hback : adMatrix Cmᴴ (adMatrix Cm (pauliString a b)) = pauliString a b := by
      rw [← adMatrix_mul, hCC, adMatrix_one]
    rw [hk, map_smul] at hback
    have hinv_I : (Complex.I : ℂ) ^ ((4 - k.1) % 4) * (Complex.I : ℂ) ^ k.1 = 1 := by
      rw [I_pow_mod_four, ← pow_add, show (4 - k.1) + k.1 = 4 by omega, Complex.I_pow_four]
    calc
      adMatrix Cmᴴ (pauliString a' b')
        = ((Complex.I : ℂ) ^ ((4 - k.1) % 4) * (Complex.I : ℂ) ^ k.1) •
            adMatrix Cmᴴ (pauliString a' b') := by rw [hinv_I, one_smul]
      _ = (Complex.I : ℂ) ^ ((4 - k.1) % 4) •
            ((Complex.I : ℂ) ^ k.1 • adMatrix Cmᴴ (pauliString a' b')) := by rw [smul_smul]
      _ = (Complex.I : ℂ) ^ ((4 - k.1) % 4) • pauliString a b := by rw [hback]

theorem mem_cliffordGroup_iff {n : ℕ} {C : unitaryGroup (Fin n → Bool) ℂ} :
    C ∈ cliffordGroup n ↔ ∀ a b : Fin n → Bool, ∃ (a' b' : Fin n → Bool) (k : Fin 4),
      adMatrix (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliString a b) =
        (Complex.I ^ k.1) • pauliString a' b' :=
  Iff.rfl

theorem isClosed_cliffordGroup (n : ℕ) :
    IsClosed (cliffordGroup n : Set (unitaryGroup (Fin n → Bool) ℂ)) := by
  have hval : ∀ i j, Continuous fun C : unitaryGroup (Fin n → Bool) ℂ ↦
      (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j := fun i j ↦
    ((continuous_apply j).comp
      ((continuous_apply i : Continuous fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦ M i).comp
        continuous_subtype_val))
  have hAd_cont : ∀ (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j,
      Continuous fun C : unitaryGroup (Fin n → Bool) ℂ ↦
        adMatrix (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) M i j := by
    intro M i j
    simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
    refine continuous_finsetSum _ fun a _ ↦ ?_
    refine (continuous_finsetSum _ fun b _ ↦ ?_).mul ?_
    · exact (hval i b).mul continuous_const
    · exact continuous_star.comp (hval j a)
  have heq : (cliffordGroup n : Set (unitaryGroup (Fin n → Bool) ℂ)) =
      ⋂ a : Fin n → Bool, ⋂ b : Fin n → Bool,
        ⋃ a' : Fin n → Bool, ⋃ b' : Fin n → Bool, ⋃ k : Fin 4,
          ⋂ i : Fin n → Bool, ⋂ j : Fin n → Bool,
            {C : unitaryGroup (Fin n → Bool) ℂ |
              adMatrix (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliString a b) i j =
                ((Complex.I ^ k.1) • pauliString a' b') i j} := by
    ext C
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hC a b
      obtain ⟨a', b', k, hk⟩ := hC a b
      exact ⟨a', b', k, fun i j ↦ congr_fun (congr_fun hk i) j⟩
    · intro h a b
      obtain ⟨a', b', k, hk⟩ := h a b
      exact ⟨a', b', k, by ext i j; exact hk i j⟩
  rw [heq]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    isClosed_iUnion_of_finite fun a' ↦ isClosed_iUnion_of_finite fun b' ↦
    isClosed_iUnion_of_finite fun k ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hAd_cont _ i j) continuous_const

instance compactSpace_cliffordGroup (n : ℕ) : CompactSpace (cliffordGroup n) :=
  isCompact_iff_compactSpace.mp (isClosed_cliffordGroup n).isCompact

/-! ### Explicit Clifford generators (`H`, `S`, `CNOT`, `SWAP`) and Pauli transitivity -/

private noncomputable def cliffordHMat {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦
    if (∀ k, k ≠ j → x k = y k) then
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (signVal (x j && y j) : ℂ)
    else 0

private theorem cliffordHMat_conjTranspose {n : ℕ} (j : Fin n) :
    (cliffordHMat j)ᴴ = cliffordHMat j := by
  ext x y
  rw [conjTranspose_apply]
  simp only [cliffordHMat, Matrix.of_apply]
  have hiff : (∀ k, k ≠ j → y k = x k) ↔ (∀ k, k ≠ j → x k = y k) :=
    ⟨fun h k hk ↦ (h k hk).symm, fun h k hk ↦ (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ j → x k = y k
  · have h' : ∀ k, k ≠ j → y k = x k := hiff.mpr h
    simp only [eq_true h, eq_true h', ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal,
      Bool.and_comm]
  · have h' : ¬ ∀ k, k ≠ j → y k = x k := fun hy ↦ h (hiff.mp hy)
    simp only [eq_false h, eq_false h', ↓reduceIte, star_zero]

private theorem cliffordHMat_mem_unitaryGroup {n : ℕ} (j : Fin n) :
    cliffordHMat j ∈ unitaryGroup (Fin n → Bool) ℂ := by
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, cliffordHMat_conjTranspose]
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hother : ∀ k, k ≠ j → x k = y k
  · let z0 : Fin n → Bool := Function.update x j false
    let z1 : Fin n → Bool := Function.update x j true
    have hz01 : z0 ≠ z1 := fun h ↦ by have := congr_fun h j; simp [z0, z1] at this
    rw [Finset.sum_eq_add z0 z1 hz01
      (fun z _ hz ↦ by
        have hne : ¬ (∀ k, k ≠ j → x k = z k) := by
          intro hall
          cases hzj : z j
          · apply hz.1
            ext k; by_cases hk : k = j
            · subst hk; simp [z0, hzj]
            · simp [z0, hk, hall k hk]
          · apply hz.2
            ext k; by_cases hk : k = j
            · subst hk; simp [z1, hzj]
            · simp [z1, hk, hall k hk]
        simp only [cliffordHMat, Matrix.of_apply, eq_false hne, ↓reduceIte, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have h0x : ∀ k, k ≠ j → x k = z0 k := fun k hk ↦ by simp [z0, hk]
    have h1x : ∀ k, k ≠ j → x k = z1 k := fun k hk ↦ by simp [z1, hk]
    have h0y : ∀ k, k ≠ j → z0 k = y k := fun k hk ↦ by simp [z0, hk, hother k hk]
    have h1y : ∀ k, k ≠ j → z1 k = y k := fun k hk ↦ by simp [z1, hk, hother k hk]
    simp only [cliffordHMat, Matrix.of_apply, eq_true h0x, eq_true h1x, eq_true h0y, eq_true h1y,
      ↓reduceIte]
    have hz0j : z0 j = false := by simp [z0]
    have hz1j : z1 j = true := by simp [z1]
    rw [hz0j, hz1j]
    change (c * (signVal (x j && false) : ℂ)) * (c * (signVal (false && y j) : ℂ)) +
        (c * (signVal (x j && true) : ℂ)) * (c * (signVal (true && y j) : ℂ)) =
      if x = y then 1 else 0
    by_cases hxyj : x j = y j
    · have hxy : x = y := by
        ext k; by_cases hk : k = j
        · subst hk; exact hxyj
        · exact hother k hk
      simp only [eq_true hxy, ↓reduceIte, hxyj, Bool.and_false, Bool.false_and, Bool.and_true,
        Bool.true_and, signVal_false, Complex.ofReal_one]
      cases y j <;> simp only [signVal_false, signVal_true, Complex.ofReal_one,
        Complex.ofReal_neg] <;> linear_combination 2 * hc2
    · have hxy : x ≠ y := fun h ↦ hxyj (congr_fun h j)
      simp only [eq_false hxy, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.and_true,
        Bool.true_and, signVal_false, Complex.ofReal_one]
      cases hx : x j <;> cases hy : y j <;> simp [hx, hy] at hxyj
      · simp only [signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg]; ring
      · simp only [signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg]; ring
  · have hxy : x ≠ y := fun h ↦ hother (fun k _ ↦ congr_fun h k)
    rw [Finset.sum_eq_zero fun z _ ↦ by
      by_cases hxz : ∀ k, k ≠ j → x k = z k
      · have hzy : ¬ ∀ k, k ≠ j → z k = y k :=
          fun hy ↦ hother fun k hk ↦ (hxz k hk).trans (hy k hk)
        simp only [cliffordHMat, Matrix.of_apply, eq_false hzy, ↓reduceIte, mul_zero]
      · simp only [cliffordHMat, Matrix.of_apply, eq_false hxz, ↓reduceIte, zero_mul]]
    simp [hxy]

private theorem adMatrix_cliffordHMat_pauliString {n : ℕ} (j : Fin n) (a b : Fin n → Bool) :
    adMatrix (cliffordHMat j) (pauliString a b) =
      (signVal (a j && b j) : ℂ) •
        pauliString (Function.update a j (b j)) (Function.update b j (a j)) := by
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  have hc2 : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  let a' : Fin n → Bool := Function.update a j (b j)
  let b' : Fin n → Bool := Function.update b j (a j)
  ext x y
  rw [adMatrix_apply, cliffordHMat_conjTranspose, Matrix.smul_apply, smul_eq_mul,
    pauliString_apply_eq, Matrix.mul_apply]
  have hHPH : ∀ w, (cliffordHMat j * pauliString a b) x w =
      cliffordHMat j x (w + a) * (signVal (w ⬝ᵥ b) : ℂ) := fun w ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (w + a)
      (fun z _ hz ↦ by rw [pauliString_apply_eq]; simp [hz])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [pauliString_apply_eq]; simp
  simp_rw [hHPH]
  by_cases hother : ∀ k, k ≠ j → x k = (y + a') k
  · let w0 : Fin n → Bool := Function.update y j false
    let w1 : Fin n → Bool := Function.update y j true
    have hw01 : w0 ≠ w1 := fun h ↦ by have := congr_fun h j; simp [w0, w1] at this
    rw [Finset.sum_eq_add w0 w1 hw01
      (fun w _ hw ↦ by
        have hne : ¬ (∀ k, k ≠ j → w k = y k) := by
          intro hall
          cases hwj : w j
          · apply hw.1
            ext k; by_cases hk : k = j
            · subst hk; simp [w0, hwj]
            · simp [w0, hk, hall k hk]
          · apply hw.2
            ext k; by_cases hk : k = j
            · subst hk; simp [w1, hwj]
            · simp [w1, hk, hall k hk]
        simp only [cliffordHMat, Matrix.of_apply, eq_false hne, ↓reduceIte, mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have h0y : ∀ k, k ≠ j → w0 k = y k := fun k hk ↦ by simp [w0, hk]
    have h1y : ∀ k, k ≠ j → w1 k = y k := fun k hk ↦ by simp [w1, hk]
    have h0x : ∀ k, k ≠ j → x k = (w0 + a) k := fun k hk ↦ by
      have h1 := hother k hk
      simp only [Pi.add_apply, a', Function.update_of_ne hk] at h1
      simp [w0, hk, h1]
    have h1x : ∀ k, k ≠ j → x k = (w1 + a) k := fun k hk ↦ by
      have h1 := hother k hk
      simp only [Pi.add_apply, a', Function.update_of_ne hk] at h1
      simp [w1, hk, h1]
    simp only [cliffordHMat, Matrix.of_apply, eq_true h0x, eq_true h1x, eq_true h0y, eq_true h1y,
      ↓reduceIte]
    have hw0j : w0 j = false := by simp [w0]
    have hw1j : w1 j = true := by simp [w1]
    have hdot_split : ∀ (u v : Fin n → Bool),
        u ⬝ᵥ v = ((u j && v j) ^^ (∑ k ∈ Finset.univ.erase j, u k * v k)) := fun u v ↦ by
      simp only [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; rfl
    have hsum_w0 : ∑ k ∈ Finset.univ.erase j, w0 k * b k =
        ∑ k ∈ Finset.univ.erase j, y k * b' k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [w0, b', Finset.ne_of_mem_erase hk]
    have hsum_w1 : ∑ k ∈ Finset.univ.erase j, w1 k * b k =
        ∑ k ∈ Finset.univ.erase j, y k * b' k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [w1, b', Finset.ne_of_mem_erase hk]
    let rest : Bool := ∑ k ∈ Finset.univ.erase j, y k * b' k
    have hsign_xor : ∀ u v : Bool, (signVal (u ^^ v) : ℂ) = (signVal u : ℂ) * (signVal v : ℂ) := by
      intro u v; cases u <;> cases v <;> simp [signVal_false, signVal_true]
    have hd0 : (signVal (w0 ⬝ᵥ b) : ℂ) = (signVal rest : ℂ) := by
      rw [hdot_split, hw0j, Bool.false_and, Bool.false_xor, hsum_w0]
    have hd1 : (signVal (w1 ⬝ᵥ b) : ℂ) = (signVal (b j) : ℂ) * (signVal rest : ℂ) := by
      rw [hdot_split, hw1j, Bool.true_and, hsum_w1, hsign_xor]
    have hdy : (signVal (y ⬝ᵥ b') : ℂ) = (signVal (y j && a j) : ℂ) * (signVal rest : ℂ) := by
      rw [hdot_split, hsign_xor]; simp [b', rest]
    rw [hd0, hd1, hdy, Pi.add_apply, Pi.add_apply, hw0j, hw1j]
    have hx_iff : (x = y + a') ↔ (x j = (y j ^^ b j)) := by
      constructor
      · intro h
        have hj := congr_fun h j
        simp only [Pi.add_apply, a', Function.update_self] at hj
        exact hj
      · intro hj
        ext k; by_cases hk : k = j
        · subst hk
          simp only [Pi.add_apply, a', Function.update_self]
          exact hj
        · exact hother k hk
    change c * (signVal (x j && (false ^^ a j)) : ℂ) * (signVal rest : ℂ) *
          (c * (signVal (false && y j) : ℂ)) +
        c * (signVal (x j && (true ^^ a j)) : ℂ) *
          ((signVal (b j) : ℂ) * (signVal rest : ℂ)) *
          (c * (signVal (true && y j) : ℂ)) =
      (signVal (a j && b j) : ℂ) *
        if x = y + a' then (signVal (y j && a j) : ℂ) * (signVal rest : ℂ) else 0
    have hcc : c ^ 2 = (1 / 2 : ℂ) := by rw [sq, hc2]
    by_cases hxj_eq : x j = (y j ^^ b j)
    · have hxy : x = y + a' := hx_iff.mpr hxj_eq
      simp only [eq_true hxy, ↓reduceIte]
      revert hxj_eq
      cases x j <;> cases y j <;> cases a j <;> cases b j <;> intro hxj_eq <;>
        (try (exfalso; revert hxj_eq; decide))
      all_goals
        simp only [Bool.bne_false, Bool.bne_true, bne_self_eq_false, Bool.not_false,
          Bool.and_false, Bool.and_true, Bool.and_self, signVal_false, signVal_true,
          Complex.ofReal_one, Complex.ofReal_neg]
        ring_nf; rw [hcc]; ring
    · have hxy : x ≠ y + a' := fun h ↦ hxj_eq (hx_iff.mp h)
      simp only [eq_false hxy, ↓reduceIte, mul_zero]
      revert hxj_eq
      cases x j <;> cases y j <;> cases a j <;> cases b j <;> intro hxj_eq <;>
        (try exact (hxj_eq (by decide)).elim)
      all_goals
        simp only [Bool.bne_false, Bool.bne_true, bne_self_eq_false, Bool.not_false,
          Bool.and_false, Bool.and_true, Bool.and_self, signVal_false, signVal_true,
          Complex.ofReal_one, Complex.ofReal_neg]
        ring
  · have hxy : x ≠ y + Function.update a j (b j) := fun h ↦ hother (fun k _ ↦ congr_fun h k)
    rw [Finset.sum_eq_zero fun w _ ↦ by
      by_cases hwy : ∀ k, k ≠ j → w k = y k
      · have hxw : ¬ ∀ k, k ≠ j → x k = (w + a) k := by
          intro hx; apply hother; intro k hk
          have h1 := hx k hk
          simp only [Pi.add_apply, hwy k hk] at h1
          simpa [a', Function.update_of_ne hk] using h1
        simp only [cliffordHMat, Matrix.of_apply, eq_false hxw, ↓reduceIte, zero_mul]
      · simp only [cliffordHMat, Matrix.of_apply, eq_false hwy, ↓reduceIte, mul_zero]]
    simp only [eq_false hxy, ↓reduceIte, mul_zero]

private noncomputable def cliffordH {n : ℕ} (j : Fin n) : cliffordGroup n :=
  ⟨⟨cliffordHMat j, cliffordHMat_mem_unitaryGroup j⟩, fun a b ↦
    ⟨Function.update a j (b j), Function.update b j (a j),
      if a j && b j then 2 else 0, by
        rw [adMatrix_cliffordHMat_pauliString]
        cases a j && b j <;> simp [signVal_false, signVal_true]⟩⟩

private noncomputable def cliffordSMat {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x j then Complex.I else 1

private theorem adMatrix_cliffordSMat_pauliString {n : ℕ} (j : Fin n) (a b : Fin n → Bool) :
    adMatrix (cliffordSMat j) (pauliString a b) =
      (if a j then Complex.I else 1) •
        pauliString a (Function.update b j (b j ^^ a j)) := by
  let b' : Fin n → Bool := Function.update b j (b j ^^ a j)
  ext x y
  rw [adMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single y
    (fun w _ hw ↦ by
      simp only [conjTranspose_apply, cliffordSMat, Matrix.diagonal_apply]
      simp [Ne.symm hw])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Matrix.mul_apply, Finset.sum_eq_single x
    (fun w _ hw ↦ by simp [cliffordSMat, Ne.symm hw])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [cliffordSMat, conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte,
    Matrix.smul_apply, smul_eq_mul, pauliString_apply_eq]
  by_cases hxy : x = y + a
  · subst hxy
    simp only [↓reduceIte, Pi.add_apply]
    have hdot : ((y ⬝ᵥ b') : Bool) = ((y ⬝ᵥ b) ^^ (y j && a j)) := by
      simp only [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : ∑ k ∈ Finset.univ.erase j, y k * b' k =
          ∑ k ∈ Finset.univ.erase j, y k * b k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [b', Finset.ne_of_mem_erase hk]
      rw [hrest]
      simp only [b', Function.update_self]
      change ((y j && (b j ^^ a j)) ^^ ∑ k ∈ Finset.univ.erase j, y k * b k) =
        (((y j && b j) ^^ ∑ k ∈ Finset.univ.erase j, y k * b k) ^^ (y j && a j))
      generalize ∑ k ∈ Finset.univ.erase j, y k * b k = r
      cases y j <;> cases b j <;> cases a j <;> cases r <;> rfl
    have hsign_xor : ∀ u v : Bool, (signVal (u ^^ v) : ℂ) = (signVal u : ℂ) * (signVal v : ℂ) := by
      intro u v; cases u <;> cases v <;> simp [signVal_false, signVal_true]
    rw [hdot, hsign_xor]
    change (if (y j ^^ a j) = true then Complex.I else 1) * (signVal (y ⬝ᵥ b) : ℂ) *
        star (if y j = true then Complex.I else 1) =
      (if a j = true then Complex.I else 1) *
        ((signVal (y ⬝ᵥ b) : ℂ) * (signVal (y j && a j) : ℂ))
    cases y j <;> cases a j
    · simp [signVal_false]
    · simp [signVal_false]
    · simp [signVal_false]; linear_combination -(signVal (y ⬝ᵥ b) : ℂ) * Complex.I_sq
    · simp [signVal_true]; ring
  · simp [hxy]

private noncomputable def cliffordS {n : ℕ} (j : Fin n) : cliffordGroup n :=
  ⟨⟨cliffordSMat j, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single x
      (fun k _ hk ↦ by simp [cliffordSMat, Matrix.diagonal_apply, hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    by_cases hxy : x = y
    · subst hxy; simp only [cliffordSMat, conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
      cases x j <;> simp
    · simp [cliffordSMat, conjTranspose_apply, hxy]⟩,
  fun a b ↦ ⟨a, Function.update b j (b j ^^ a j), if a j then 1 else 0, by
    rw [adMatrix_cliffordSMat_pauliString]
    cases a j <;> simp⟩⟩

private def cnotMap {n : ℕ} (j k : Fin n) (y : Fin n → Bool) : Fin n → Bool :=
  Function.update y k (y k ^^ y j)

private def cliffordCNOTMat {n : ℕ} {j k : Fin n} (_ : j ≠ k) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x = cnotMap j k y then 1 else 0

private theorem cnotMap_inv {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (y : Fin n → Bool) :
    cnotMap j k (cnotMap j k y) = y := by
  ext m
  by_cases hm : m = k
  · subst hm; simp only [cnotMap, Function.update_self, Function.update_of_ne hjk]
    cases y m <;> cases y j <;> rfl
  · simp [cnotMap, hm]

private theorem cnotMap_add {n : ℕ} (j k : Fin n) (y z : Fin n → Bool) :
    cnotMap j k (y + z) = cnotMap j k y + cnotMap j k z := by
  ext m
  by_cases hm : m = k
  · subst hm
    simp only [cnotMap, Pi.add_apply, Function.update_self]
    change ((y m ^^ z m) ^^ (y j ^^ z j)) = ((y m ^^ y j) ^^ (z m ^^ z j))
    cases y m <;> cases z m <;> cases y j <;> cases z j <;> rfl
  · simp [cnotMap, hm]

private theorem adMatrix_cliffordCNOTMat_pauliString {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (a b : Fin n → Bool) :
    adMatrix (cliffordCNOTMat hjk) (pauliString a b) =
      pauliString (Function.update a k (a k ^^ a j)) (Function.update b j (b j ^^ b k)) := by
  ext x y
  rw [adMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (cnotMap j k y)
    (fun w _ hw ↦ by
      simp only [conjTranspose_apply, cliffordCNOTMat, Matrix.of_apply]
      have : y ≠ cnotMap j k w := fun h ↦ hw (by rw [h, cnotMap_inv hjk])
      simp [this])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Matrix.mul_apply, Finset.sum_eq_single (cnotMap j k x)
    (fun w _ hw ↦ by
      simp only [cliffordCNOTMat, Matrix.of_apply]
      have : x ≠ cnotMap j k w := fun h ↦ hw (by rw [h, cnotMap_inv hjk])
      simp [this])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [cliffordCNOTMat, conjTranspose_apply, Matrix.of_apply, cnotMap_inv hjk, ↓reduceIte,
    one_mul, star_one, mul_one, pauliString_apply_eq]
  have hiff : (cnotMap j k x = cnotMap j k y + a) ↔ (x = y + Function.update a k (a k ^^ a j)) := by
    have hφa : cnotMap j k a = Function.update a k (a k ^^ a j) := rfl
    constructor
    · intro h
      have h' := congrArg (cnotMap j k) h
      rw [cnotMap_inv hjk, cnotMap_add, cnotMap_inv hjk] at h'
      exact h'
    · intro h
      rw [h, cnotMap_add, ← hφa, cnotMap_inv hjk]
  have hdot : (cnotMap j k y) ⬝ᵥ b = y ⬝ᵥ Function.update b j (b j ^^ b k) := by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase k).erase j, cnotMap j k y m * b m =
        ∑ m ∈ (Finset.univ.erase k).erase j, y m * Function.update b j (b j ^^ b k) m :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hmj : m ≠ j := Finset.ne_of_mem_erase hm
        have hmk : m ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [cnotMap, hmk, hmj]
    rw [hrest]
    simp only [cnotMap, Function.update_self, Function.update_of_ne hjk,
      Function.update_of_ne hjk.symm]
    change (((y k ^^ y j) && b k) ^^ ((y j && b j) ^^
        ∑ m ∈ (Finset.univ.erase k).erase j, y m * Function.update b j (b j ^^ b k) m)) =
      ((y k && b k) ^^ ((y j && (b j ^^ b k)) ^^
        ∑ m ∈ (Finset.univ.erase k).erase j, y m * Function.update b j (b j ^^ b k) m))
    generalize ∑ m ∈ (Finset.univ.erase k).erase j, y m * Function.update b j (b j ^^ b k) m = r
    cases y k <;> cases y j <;> cases b k <;> cases b j <;> cases r <;> rfl
  rw [hdot]
  by_cases h1 : cnotMap j k x = cnotMap j k y + a <;>
    by_cases h2 : x = y + Function.update a k (a k ^^ a j)
  · simp only [eq_true h1, eq_true h2, ↓reduceIte]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · simp only [eq_false h1, eq_false h2, ↓reduceIte]

private noncomputable def cliffordCNOT {n : ℕ} {j k : Fin n} (hjk : j ≠ k) : cliffordGroup n :=
  ⟨⟨cliffordCNOTMat hjk, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (cnotMap j k x)
      (fun z _ hz ↦ by simp [conjTranspose_apply, cliffordCNOTMat, Matrix.of_apply, hz])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [conjTranspose_apply, cliffordCNOTMat, Matrix.of_apply, ↓reduceIte, star_one, one_mul]
    have hiff : (cnotMap j k x = cnotMap j k y) ↔ (x = y) :=
      ⟨fun h ↦ by rw [← cnotMap_inv hjk x, ← cnotMap_inv hjk y, h],
        fun h ↦ congrArg (cnotMap j k) h⟩
    by_cases h1 : cnotMap j k x = cnotMap j k y <;> by_cases h2 : x = y
    · simp only [eq_true h1, eq_true h2, ↓reduceIte]
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]⟩,
  fun a b ↦ ⟨Function.update a k (a k ^^ a j), Function.update b j (b j ^^ b k), 0, by
    rw [adMatrix_cliffordCNOTMat_pauliString]; simp⟩⟩

private def cliffordSWAPMat {n : ℕ} (j k : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if x = y ∘ Equiv.swap j k then 1 else 0

private theorem adMatrix_cliffordSWAPMat_pauliString {n : ℕ} (j k : Fin n) (a b : Fin n → Bool) :
    adMatrix (cliffordSWAPMat j k) (pauliString a b) =
      pauliString (a ∘ Equiv.swap j k) (b ∘ Equiv.swap j k) := by
  have hτ_inv : ∀ y : Fin n → Bool, (y ∘ Equiv.swap j k) ∘ Equiv.swap j k = y := fun y ↦ by
    ext m; simp
  ext x y
  rw [adMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (y ∘ Equiv.swap j k)
    (fun w _ hw ↦ by
      simp only [conjTranspose_apply, cliffordSWAPMat, Matrix.of_apply]
      have : y ≠ w ∘ Equiv.swap j k := fun h ↦ hw (by rw [h, hτ_inv])
      simp [this])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ Equiv.swap j k)
    (fun w _ hw ↦ by
      simp only [cliffordSWAPMat, Matrix.of_apply]
      have : x ≠ w ∘ Equiv.swap j k := fun h ↦ hw (by rw [h, hτ_inv])
      simp [this])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [cliffordSWAPMat, conjTranspose_apply, Matrix.of_apply, hτ_inv, ↓reduceIte, one_mul,
    star_one, mul_one, pauliString_apply_eq]
  have hiff : (x ∘ Equiv.swap j k = y ∘ Equiv.swap j k + a) ↔ (x = y + a ∘ Equiv.swap j k) := by
    constructor
    · intro h; ext m
      have hm := congr_fun h (Equiv.swap j k m)
      simpa using hm
    · intro h; ext m
      have hm := congr_fun h (Equiv.swap j k m)
      simpa using hm
  have hdot : (y ∘ Equiv.swap j k) ⬝ᵥ b = y ⬝ᵥ (b ∘ Equiv.swap j k) := by
    simp only [dotProduct]
    exact Fintype.sum_equiv (Equiv.swap j k) _ _ fun m ↦ by simp
  rw [hdot]
  by_cases h1 : x ∘ Equiv.swap j k = y ∘ Equiv.swap j k + a <;>
    by_cases h2 : x = y + a ∘ Equiv.swap j k
  · simp only [eq_true h1, eq_true h2, ↓reduceIte]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · simp only [eq_false h1, eq_false h2, ↓reduceIte]

private noncomputable def cliffordSWAP {n : ℕ} (j k : Fin n) : cliffordGroup n :=
  have hτ_inv : ∀ y : Fin n → Bool, (y ∘ Equiv.swap j k) ∘ Equiv.swap j k = y := fun y ↦ by
    ext m; simp
  ⟨⟨cliffordSWAPMat j k, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (x ∘ Equiv.swap j k)
      (fun z _ hz ↦ by simp [conjTranspose_apply, cliffordSWAPMat, Matrix.of_apply, hz])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [conjTranspose_apply, cliffordSWAPMat, Matrix.of_apply, ↓reduceIte, star_one, one_mul]
    have hiff : (x ∘ Equiv.swap j k = y ∘ Equiv.swap j k) ↔ (x = y) :=
      ⟨fun h ↦ by rw [← hτ_inv x, ← hτ_inv y, h], fun h ↦ by rw [h]⟩
    by_cases h1 : x ∘ Equiv.swap j k = y ∘ Equiv.swap j k <;> by_cases h2 : x = y
    · simp only [eq_true h1, eq_true h2, ↓reduceIte]
    · exact (h2 (hiff.mp h1)).elim
    · exact (h1 (hiff.mpr h2)).elim
    · simp only [eq_false h1, eq_false h2, ↓reduceIte]⟩,
  fun a b ↦ ⟨a ∘ Equiv.swap j k, b ∘ Equiv.swap j k, 0, by
    rw [adMatrix_cliffordSWAPMat_pauliString]; simp⟩⟩

/-- **Transitivity of `Cl_n` on nonidentity Pauli classes (`main.tex:1029`)**: for `n ≥ 1` and any
nonidentity `(a, b) ≠ (0, 0)`, there exists `C ∈ Cl_n` mapping `P_{a, b}` to `Z_1` up to a phase
`i^k`. -/
theorem cliffordGroup_transitive_pauli {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → Bool}
    (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ (C : cliffordGroup n) (k : Fin 4),
      adMatrix (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (pauliString a b) =
        (Complex.I ^ k.1) • pauliString 0 (Pi.single ⟨0, by omega⟩ true) := by
  -- Step 1: eliminate all X bits using H and S
  have hstepX : ∀ (w : ℕ) (a b : Fin n → Bool),
      (Finset.univ.filter fun j : Fin n ↦ a j = true).card = w → (a ≠ 0 ∨ b ≠ 0) →
      ∃ (C : cliffordGroup n) (b' : Fin n → Bool) (k : Fin 4), b' ≠ 0 ∧
        adMatrix (C : Matrix _ _ ℂ) (pauliString a b) = (Complex.I ^ k.1) • pauliString 0 b' := by
    intro w
    induction w with
    | zero =>
      intro a b hcard hne'
      have ha0 : a = 0 := by
        ext j
        by_contra hj
        have htrue : a j = true := by cases h : a j <;> simp [h] at hj ⊢
        have hm : j ∈ Finset.univ.filter fun j : Fin n ↦ a j = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩
        have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ a j = true).card :=
          Finset.card_pos.mpr ⟨j, hm⟩
        omega
      have hb0 : b ≠ 0 := hne'.resolve_left (not_not.mpr ha0)
      exact ⟨1, b, 0, hb0, by rw [ha0]; simp [adMatrix_one]⟩
    | succ w ih =>
      intro a b hcard _
      have hnonempty : (Finset.univ.filter fun j : Fin n ↦ a j = true).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hnonempty
      have haj : a j = true := (Finset.mem_filter.mp hj).2
      -- Apply S_j if b j = true so b₁ j = false, then H_j to swap (true, false) ↦ (false, true)
      let C₁ : cliffordGroup n := if b j then cliffordH j * cliffordS j else cliffordH j
      let a₁ : Fin n → Bool := Function.update a j false
      let b₁ : Fin n → Bool := Function.update b j true
      have hC₁ : ∃ k₁ : Fin 4, adMatrix (C₁ : Matrix _ _ ℂ) (pauliString a b) =
          (Complex.I ^ k₁.1) • pauliString a₁ b₁ := by
        by_cases hbj : b j = true
        · refine ⟨1, ?_⟩
          have hC1_eq : (C₁ : Matrix _ _ ℂ) = cliffordHMat j * cliffordSMat j := by
            simp [C₁, hbj, cliffordH, cliffordS]
          rw [hC1_eq, adMatrix_mul, adMatrix_cliffordSMat_pauliString, haj]
          simp only [↓reduceIte, map_smul, adMatrix_cliffordHMat_pauliString]
          have hup1 : Function.update b j (b j ^^ true) j = false := by
            simp [hbj]
          have hup2 : Function.update (Function.update b j (b j ^^ true)) j (a j) = b₁ := by
            ext m; by_cases hm : m = j
            · subst hm; simp [b₁, haj]
            · simp [b₁, hm]
          rw [hup1, Bool.and_false, signVal_false, Complex.ofReal_one, one_smul, hup2]
          simp [a₁]
        · have hbjf : b j = false := by cases h : b j <;> simp [h] at hbj ⊢
          refine ⟨0, ?_⟩
          have hC1_eq : (C₁ : Matrix _ _ ℂ) = cliffordHMat j := by
            simp [C₁, hbjf, cliffordH]
          rw [hC1_eq, adMatrix_cliffordHMat_pauliString, hbjf, haj, Bool.and_false, signVal_false,
            Complex.ofReal_one, one_smul]
          simp [a₁, b₁]
      have hcard₁ : (Finset.univ.filter fun m : Fin n ↦ a₁ m = true).card = w := by
        have hfilt : (Finset.univ.filter fun m : Fin n ↦ a₁ m = true) =
            (Finset.univ.filter fun m : Fin n ↦ a m = true).erase j := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, a₁]
          by_cases hm : m = j
          · subst hm; simp
          · simp [hm]
        rw [hfilt, Finset.card_erase_of_mem hj, hcard]; omega
      have hb₁_ne : b₁ ≠ 0 := fun h ↦ by
        have := congr_fun h j; simp [b₁] at this
      obtain ⟨k₁, hk₁⟩ := hC₁
      obtain ⟨C₂, b', k₂, hb'_ne, hC₂⟩ := ih a₁ b₁ hcard₁ (Or.inr hb₁_ne)
      refine ⟨C₂ * C₁, b', ⟨(k₂.1 + k₁.1) % 4, Nat.mod_lt _ (by omega)⟩, hb'_ne, ?_⟩
      have hmul_coe : (((C₂ * C₁ : cliffordGroup n) : unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          (C₂.1 : Matrix _ _ ℂ) * (C₁.1 : Matrix _ _ ℂ) := rfl
      rw [hmul_coe, adMatrix_mul, hk₁, map_smul, hC₂, smul_smul, ← pow_add, add_comm k₁.1 k₂.1,
        I_pow_mod_four]
  -- Step 2: reduce nonzero pure-Z string to single-qubit Z_{k₀} using CNOT
  have hstepZ : ∀ (w : ℕ) (b : Fin n → Bool),
      (Finset.univ.filter fun j : Fin n ↦ b j = true).card = w + 1 →
      ∃ (C : cliffordGroup n) (k₀ : Fin n),
        adMatrix (C : Matrix _ _ ℂ) (pauliString 0 b) =
          pauliString 0 (Pi.single k₀ true) := by
    intro w
    induction w with
    | zero =>
      intro b hcard
      obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard
      have hb : b = Pi.single k₀ true := by
        ext m
        by_cases hm : m = k₀
        · rw [hm]
          have : k₀ ∈ Finset.univ.filter fun j : Fin n ↦ b j = true := by rw [hk₀]; simp
          simp [(Finset.mem_filter.mp this).2]
        · have : m ∉ Finset.univ.filter fun j : Fin n ↦ b j = true := by rw [hk₀]; simp [hm]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          have hmf : b m = false := by cases h : b m <;> simp [h] at this ⊢
          rw [hmf, Pi.single_eq_of_ne hm]; rfl
      exact ⟨1, k₀, by rw [hb]; simp [adMatrix_one]⟩
    | succ w ih =>
      intro b hcard
      let S := Finset.univ.filter fun j : Fin n ↦ b j = true
      have hScard : S.card = w + 2 := hcard
      have h1 : 1 < S.card := by omega
      obtain ⟨j, hjS, k, hkS, hjk⟩ := Finset.one_lt_card.mp h1
      have hbj : b j = true := (Finset.mem_filter.mp hjS).2
      have hbk : b k = true := (Finset.mem_filter.mp hkS).2
      let b₁ : Fin n → Bool := Function.update b j false
      have hCNOT : adMatrix ((cliffordCNOT hjk : cliffordGroup n) : Matrix _ _ ℂ)
          (pauliString 0 b) = pauliString 0 b₁ := by
        change adMatrix (cliffordCNOTMat hjk) (pauliString 0 b) = pauliString 0 b₁
        rw [adMatrix_cliffordCNOTMat_pauliString]
        have h0 : Function.update (0 : Fin n → Bool) k
            ((0 : Fin n → Bool) k ^^ (0 : Fin n → Bool) j) = 0 := by
          ext m; by_cases hm : m = k <;> simp [hm]; rfl
        have hb1 : Function.update b j (b j ^^ b k) = b₁ := by
          simp [b₁, hbj, hbk]
        rw [h0, hb1]
      have hcard₁ : (Finset.univ.filter fun m : Fin n ↦ b₁ m = true).card = w + 1 := by
        have hfilt : (Finset.univ.filter fun m : Fin n ↦ b₁ m = true) = S.erase j := by
          ext m
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, b₁]
          by_cases hm : m = j
          · subst hm; simp
          · simp [hm]
        rw [hfilt, Finset.card_erase_of_mem hjS, hScard]; omega
      obtain ⟨C₂, k₀, hC₂⟩ := ih b₁ hcard₁
      refine ⟨C₂ * cliffordCNOT hjk, k₀, ?_⟩
      have hmul_coe : (((C₂ * cliffordCNOT hjk : cliffordGroup n) : unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          (C₂.1 : Matrix _ _ ℂ) * ((cliffordCNOT hjk).1 : Matrix _ _ ℂ) := rfl
      rw [hmul_coe, adMatrix_mul, hCNOT, hC₂]
  -- Combine Steps 1, 2, and SWAP to qubit 0
  obtain ⟨C₁, b₁, k₁, hb₁_ne, hC₁⟩ := hstepX _ a b rfl hne
  have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ b₁ j = true).card := by
    by_contra h0
    apply hb₁_ne
    ext j
    have : j ∉ Finset.univ.filter fun m : Fin n ↦ b₁ m = true := by
      have hemp : (Finset.univ.filter fun m : Fin n ↦ b₁ m = true) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      rw [hemp]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    cases h : b₁ j <;> simp [h] at this ⊢; rfl
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  obtain ⟨C₂, k₀, hC₂⟩ := hstepZ w b₁ hw
  let q0 : Fin n := ⟨0, by omega⟩
  have hSWAP : adMatrix ((cliffordSWAP k₀ q0 : cliffordGroup n) : Matrix _ _ ℂ)
      (pauliString 0 (Pi.single k₀ true)) = pauliString 0 (Pi.single q0 true) := by
    change adMatrix (cliffordSWAPMat k₀ q0) _ = _
    rw [adMatrix_cliffordSWAPMat_pauliString]
    congr 1
    ext m
    simp only [Function.comp_apply]
    by_cases hm : m = q0
    · subst hm; simp
    · have hne' : Equiv.swap k₀ q0 m ≠ k₀ := fun h ↦ by
        have := congrArg (Equiv.swap k₀ q0) h
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact hm this
      rw [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hm]
  refine ⟨cliffordSWAP k₀ q0 * (C₂ * C₁), k₁, ?_⟩
  have hmul1 : (((cliffordSWAP k₀ q0 * (C₂ * C₁) : cliffordGroup n) :
        unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      ((cliffordSWAP k₀ q0).1 : Matrix _ _ ℂ) *
        ((C₂.1 : Matrix _ _ ℂ) * (C₁.1 : Matrix _ _ ℂ)) := rfl
  rw [hmul1, adMatrix_mul, adMatrix_mul, hC₁, map_smul, hC₂, map_smul, hSWAP]

end Papers.arxiv_2608_13528
