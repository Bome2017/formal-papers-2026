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

public import Papers.arxiv_2608_13528.Circuits
public import Papers.arxiv_2608_13528.MainTheorems
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Jordan–Wigner Majoranas and the Matchgate Group (Section 3.1 of `arXiv:2608.13528`)

This module develops the Pauli-string algebra, the `2n` Jordan–Wigner Majorana operators
(Eq. (16), `eq:majos`), their ordered monomials `c_S`, the alternating Pauli intertwiner
`Ω = X_0 Y_1 X_2 Y_3 ⋯`, the compact matchgate subgroup `MG_n ≅ Spin(2n)` (`matchgateGroup n`),
its maximally entangled invariant state `|Ψ_MG⟩ = (I ⊗ Ω)|Φ⟩`, and the quadratic-Majorana Givens
rotations `G_{ab}(θ) = cos(θ/2) I + sin(θ/2) c_a c_b ∈ MG_n`.

## Main definitions

* `Papers.arxiv_2608_13528.jwX`, `Papers.arxiv_2608_13528.jwZ`,
  `Papers.arxiv_2608_13528.majorana`: the `2n` Jordan–Wigner Majorana operators on `n` qubits.
* `Papers.arxiv_2608_13528.majoranaProd`: ordered product `c_S` of Majoranas indexed by `S`.
* `Papers.arxiv_2608_13528.matchgateOmega`: the intertwiner `Ω = X_0 Y_1 X_2 Y_3 ⋯`.
* `Papers.arxiv_2608_13528.matchgateRot`: the `2n × 2n` real matrix `R(W)_{b,a}` of `Ad_W` on
  the Majorana subspace.
* `Papers.arxiv_2608_13528.matchgateGroup`: the compact matchgate subgroup `MG_n ≤ U(2^n)`.
* `Papers.arxiv_2608_13528.matchgateInvariantState`: the maximally entangled `MG_n`-invariant
  state `|Ψ_MG⟩ = (I ⊗ Ω)|Φ⟩`.
* `Papers.arxiv_2608_13528.matchgateGivens`: the Givens rotation `cos(θ/2) I + sin(θ/2) c_a c_b`.

## Main results

* `Papers.arxiv_2608_13528.majorana_mul_self`, `Papers.arxiv_2608_13528.majorana_anticommute`,
  `Papers.arxiv_2608_13528.trace_majoranaProd_conjTranspose_mul`: Clifford algebra relations and
  Hilbert–Schmidt orthogonality of all `4^n` Majorana monomials.
* `Papers.arxiv_2608_13528.isClosed_matchgateGroup`,
  `Papers.arxiv_2608_13528.matchgateInvariantState_invariant`,
  `Papers.arxiv_2608_13528.matchgateGivens_mem_matchgateGroup`: compactness, bipartite
  invariance, and Givens generation of `MG_n`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix Cslib.Quantum Cslib.BitString Finset
open scoped Kronecker BigOperators

/-! ### Pauli-string algebraic helpers -/

private theorem bool_false_eq_zero : (false : Bool) = 0 := rfl
private theorem bool_true_mul (b : Bool) : true * b = b := by cases b <;> rfl
private theorem bool_false_mul (b : Bool) : false * b = 0 := by cases b <;> rfl
private theorem bool_false_add (b : Bool) : false + b = b := by cases b <;> rfl
private theorem bool_true_add (b : Bool) : true + b = !b := by cases b <;> rfl
private theorem bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) := rfl

theorem pauliString_mul_pauliString {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ b₁ a₂ b₂ : ι → Bool) :
    pauliString a₁ b₁ * pauliString a₂ b₂ =
      (signVal (a₂ ⬝ᵥ b₁) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
  simp only [pauliString]
  calc
    pauliXPow a₁ * pauliZPow b₁ * (pauliXPow a₂ * pauliZPow b₂)
      = pauliXPow a₁ * (pauliZPow b₁ * pauliXPow a₂) * pauliZPow b₂ := by
        simp only [Matrix.mul_assoc]
    _ = pauliXPow a₁ * ((signVal (a₂ ⬝ᵥ b₁) : ℂ) • (pauliXPow a₂ * pauliZPow b₁)) *
          pauliZPow b₂ := by rw [pauliZPow_mul_pauliXPow]
    _ = (signVal (a₂ ⬝ᵥ b₁) : ℂ) • ((pauliXPow a₁ * pauliXPow a₂) *
          (pauliZPow b₁ * pauliZPow b₂)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (signVal (a₂ ⬝ᵥ b₁) : ℂ) • (pauliXPow (a₁ + a₂) * pauliZPow (b₁ + b₂)) := by
        rw [pauliXPow_mul, pauliZPow_mul]

theorem pauliString_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) :
    (pauliString a b)ᵀ = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b := by
  have hX : (pauliXPow a)ᵀ = pauliXPow a := by
    ext y z
    simp only [transpose_apply, pauliXPow_apply]
    have hiff : (y = z + a) ↔ (z = y + a) := by
      constructor <;> rintro rfl <;> simp
    exact if_congr hiff rfl rfl
  have hZ : (pauliZPow b)ᵀ = pauliZPow b := by
    ext y z
    simp only [transpose_apply, pauliZPow_apply]
    by_cases h : y = z
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [pauliString, transpose_mul, hX, hZ, pauliZPow_mul_pauliXPow]

theorem pauliString_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → Bool) :
    (pauliString a b)ᴴ = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b := by
  rw [pauliString, conjTranspose_mul, (pauliXPow_isHermitian a).eq,
    (pauliZPow_isHermitian b).eq, pauliZPow_mul_pauliXPow]

theorem pauliString_submatrix_split {m n : ℕ} (hm : m ≤ n) (a b : Fin n → Bool) :
    let e := splitQubitsEquiv m n hm
    let aL : Fin m → Bool := fun i ↦ a ⟨i.1, by omega⟩
    let aR : Fin (n - m) → Bool := fun j ↦ a ⟨m + j.1, by omega⟩
    let bL : Fin m → Bool := fun i ↦ b ⟨i.1, by omega⟩
    let bR : Fin (n - m) → Bool := fun j ↦ b ⟨m + j.1, by omega⟩
    (pauliString a b).submatrix e.symm e.symm = pauliString aL bL ⊗ₖ pauliString aR bR := by
  intro e aL aR bL bR
  ext ⟨yL, yR⟩ ⟨zL, zR⟩
  simp only [submatrix_apply, pauliString_apply, kroneckerMap_apply]
  have heq : (e.symm (zL, zR) = e.symm (yL, yR) + a) ↔
      (zL = yL + aL ∧ zR = yR + aR) := by
    constructor
    · intro h
      constructor
      · ext i
        have hi := congr_fun h ⟨i.1, by omega⟩
        simp only [Pi.add_apply] at hi
        rw [splitQubitsEquiv_symm_apply_lt hm (zL, zR) (k := ⟨i.1, by omega⟩) i.2,
          splitQubitsEquiv_symm_apply_lt hm (yL, yR) (k := ⟨i.1, by omega⟩) i.2] at hi
        exact hi
      · ext j
        have hj := congr_fun h ⟨m + j.1, by omega⟩
        have hge : m ≤ (⟨m + j.1, by omega⟩ : Fin n).1 := Nat.le_add_right m j.1
        simp only [Pi.add_apply, e, splitQubitsEquiv_symm_apply_ge hm _ hge] at hj
        have hidx : (⟨m + j.1 - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at hj
        exact hj
    · rintro ⟨hL, hR⟩
      ext k
      simp only [Pi.add_apply]
      by_cases hk : k.1 < m
      · simp only [e, splitQubitsEquiv_symm_apply_lt hm _ hk]
        exact congr_fun hL ⟨k.1, hk⟩
      · have hge : m ≤ k.1 := by omega
        simp only [e, splitQubitsEquiv_symm_apply_ge hm _ hge]
        have h := congr_fun hR ⟨k.1 - m, by omega⟩
        have hmk : (⟨m + (k.1 - m), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        simpa [aR, hmk] using h
  have hdot : b ⬝ᵥ e.symm (zL, zR) = ((bL ⬝ᵥ zL) ^^ (bR ⬝ᵥ zR)) := by
    let g : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨m + j.1, by omega⟩)
        invFun := fun k ↦ if hk : k.1 < m then Sum.inl ⟨k.1, hk⟩
          else Sum.inr ⟨k.1 - m, by omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl i => simp [i.2]
          | inr j =>
            have hnot : ¬ (m + j.1 < m) := by omega
            simp [hnot]
        right_inv := fun k ↦ by
          by_cases hk : k.1 < m
          · simp [hk]
          · simp only [hk, ↓reduceDIte, Sum.elim_inr]
            ext; dsimp; omega }
    have hsum : b ⬝ᵥ e.symm (zL, zR) =
        ∑ s : Fin m ⊕ Fin (n - m), b (g s) * e.symm (zL, zR) (g s) :=
      (Fintype.sum_equiv g _ _ fun _ ↦ rfl).symm
    rw [hsum, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin m, b (g (Sum.inl i)) * e.symm (zL, zR) (g (Sum.inl i)) = bL ⬝ᵥ zL := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change b ⟨i.1, by omega⟩ * (splitQubitsEquiv m n hm).symm (zL, zR) ⟨i.1, by omega⟩ =
        bL i * zL i
      rw [splitQubitsEquiv_symm_apply_lt hm _ i.2]
    have h2 : ∑ j : Fin (n - m), b (g (Sum.inr j)) * e.symm (zL, zR) (g (Sum.inr j)) =
        bR ⬝ᵥ zR := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change b ⟨m + j.1, by omega⟩ * (splitQubitsEquiv m n hm).symm (zL, zR) ⟨m + j.1, by omega⟩ =
        bR j * zR j
      have hge : m ≤ (⟨m + j.1, by omega⟩ : Fin n).1 := Nat.le_add_right m j.1
      rw [splitQubitsEquiv_symm_apply_ge hm _ hge]
      have hidx : (⟨m + j.1 - m, by omega⟩ : Fin (n - m)) = j := Fin.ext (by dsimp; omega)
      rw [hidx]
    rw [h1, h2, bool_add_eq_xor]
  by_cases h : zL = yL + aL ∧ zR = yR + aR
  · have h' : e.symm (zL, zR) = e.symm (yL, yR) + a := heq.mpr h
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc h').elim, ite_eq_left_iff.mpr fun hc ↦ (hc h.1).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h.2).elim, hdot, signVal_xor, Complex.ofReal_mul]
  · have h' : e.symm (zL, zR) ≠ e.symm (yL, yR) + a := fun hc ↦ h (heq.mp hc)
    simp only [h', ↓reduceIte]
    by_cases h1 : zL = yL + aL
    · have h2 : zR ≠ yR + aR := fun hc ↦ h ⟨h1, hc⟩
      simp [h1, h2]
    · simp [h1]

theorem trace_pauliString {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → Bool) :
    (pauliString a b).trace = if a = 0 ∧ b = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    have hsum : (pauliString (0 : ι → Bool) b).trace =
        ∑ z : ι → Bool, (signVal (b ⬝ᵥ z) : ℂ) := by
      simp [trace, Matrix.diag, pauliString_apply]
    rw [hsum]
    have hsign := sum_signVal_dotProduct_mul_signVal_dotProduct b 0
    have hs0 : signVal (0 : Bool) = 1 := signVal_false
    simp only [zero_dotProduct, hs0, mul_one] at hsign
    have hcast : ∑ z : ι → Bool, (signVal (b ⬝ᵥ z) : ℂ) =
        ((∑ z : ι → Bool, signVal (b ⬝ᵥ z) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hsign]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb]
  · simp only [ha, false_and, ↓reduceIte]
    simp only [trace, Matrix.diag, pauliString_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hne : z ≠ z + a := by
      intro h
      apply ha
      ext i
      have hi := congr_fun h i
      rw [Pi.add_apply, bool_add_eq_xor] at hi
      cases hzi : z i <;> cases hai : a i <;> rw [hzi, hai] at hi
      · exact bool_false_eq_zero.symm
      · cases hi
      · exact bool_false_eq_zero.symm
      · cases hi
    simp only [hne, ↓reduceIte]

theorem pauliOTOC_smul_pauliString_split {m n : ℕ} (hm : m ≤ n)
    {α : ℂ} (hα : star α * α = 1) (a b : Fin n → Bool) :
    let e := splitQubitsEquiv m n hm
    let aR : Fin (n - m) → Bool := fun j ↦ a ⟨m + j.1, by omega⟩
    let bR : Fin (n - m) → Bool := fun j ↦ b ⟨m + j.1, by omega⟩
    pauliOTOC ((α • pauliString a b).submatrix e.symm e.symm) =
      if aR = 0 ∧ bR = 0 then 1 else 0 := by
  intro e aR bR
  let aL : Fin m → Bool := fun i ↦ a ⟨i.1, by omega⟩
  let bL : Fin m → Bool := fun i ↦ b ⟨i.1, by omega⟩
  rw [pauliOTOC_eq_hsProjLeft]
  have hsub : (α • pauliString a b).submatrix e.symm e.symm =
      α • (pauliString aL bL ⊗ₖ pauliString aR bR) := by
    rw [← pauliString_submatrix_split hm a b]
    rfl
  rw [hsub]
  have hpt : partialTraceRight (pauliString aL bL ⊗ₖ pauliString aR bR) =
      (pauliString aR bR).trace • pauliString aL bL := by
    ext i j
    simp only [partialTraceRight_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      trace, Matrix.diag, ← Finset.mul_sum, mul_comm]
  by_cases h0 : aR = 0 ∧ bR = 0
  · rcases h0 with ⟨haR, hbR⟩
    rw [haR, hbR] at hpt
    simp only [haR, hbR, and_self, ↓reduceIte]
    have htr : (pauliString (0 : Fin (n - m) → Bool) 0).trace = (2 ^ (n - m) : ℂ) := by
      rw [trace_pauliString]
      simp
    have hunit : pauliString (0 : Fin (n - m) → Bool) 0 = 1 := by
      rw [pauliString, pauliXPow_zero, pauliZPow_zero, Matrix.mul_one]
    have hhs : hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
        (α • (pauliString aL bL ⊗ₖ pauliString (0 : Fin (n - m) → Bool) 0)) =
        α • (pauliString aL bL ⊗ₖ 1) := by
      rw [map_smul, hsProjLeft_apply, hpt, htr, smul_kronecker, smul_smul, smul_smul]
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      have hne : ((2 : ℂ) ^ (n - m)) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [hhs, hunit, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hα, one_smul]
    have hU : (pauliString aL bL ⊗ₖ (1 : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ))ᴴ *
        (pauliString aL bL ⊗ₖ 1) = 1 := by
      have hL : (pauliString aL bL)ᴴ * pauliString aL bL = 1 :=
        (mem_unitaryGroup_iff').mp (pauliString_mem_unitaryGroup aL bL)
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hL, Matrix.one_mul,
        one_kronecker_one]
    rw [hU, trace_one, Complex.natCast_re]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · simp only [h0, ↓reduceIte]
    have htr : (pauliString aR bR).trace = 0 := by
      rw [trace_pauliString, ite_eq_right_iff]
      intro h; exact (h0 h).elim
    rw [map_smul, hsProjLeft_apply, hpt, htr, zero_smul, zero_kronecker, smul_zero, smul_zero,
      Matrix.mul_zero, trace_zero, Complex.zero_re, mul_zero]

/-! ### Jordan–Wigner Majoranas (`eq:majos`) and ordered products -/

/-- The `X`-support bitstring of the `a`-th Jordan–Wigner Majorana operator on `n` qubits. -/
def jwX (n : ℕ) (a : Fin (2 * n)) : Fin n → Bool :=
  fun k ↦ decide (k.1 = a.1 / 2)

theorem jwX_apply (n : ℕ) (a : Fin (2 * n)) (k : Fin n) :
    jwX n a k = decide (k.1 = a.1 / 2) := by rfl

/-- The `Z`-support bitstring of the `a`-th Jordan–Wigner Majorana operator on `n` qubits. -/
def jwZ (n : ℕ) (a : Fin (2 * n)) : Fin n → Bool :=
  fun k ↦ if a.1 % 2 = 0 then decide (k.1 < a.1 / 2) else decide (k.1 ≤ a.1 / 2)

theorem jwZ_apply (n : ℕ) (a : Fin (2 * n)) (k : Fin n) :
    jwZ n a k = if a.1 % 2 = 0 then decide (k.1 < a.1 / 2) else decide (k.1 ≤ a.1 / 2) := by rfl

/-- **Eq. (16) (`eq:majos`)**: the `2n` Jordan–Wigner Majorana operators on `n` qubits:
`c_{2j} = Z_0 ⋯ Z_{j-1} X_j` and `c_{2j+1} = Z_0 ⋯ Z_{j-1} Y_j` (0-indexed). -/
noncomputable def majorana (n : ℕ) (a : Fin (2 * n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) • pauliString (jwX n a) (jwZ n a)

theorem majorana_eq (n : ℕ) (a : Fin (2 * n)) :
    majorana n a =
      (if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) • pauliString (jwX n a) (jwZ n a) := by rfl

theorem jwX_dotProduct {n : ℕ} (a : Fin (2 * n)) (v : Fin n → Bool) :
    jwX n a ⬝ᵥ v = v ⟨a.1 / 2, by omega⟩ := by
  classical
  simp only [dotProduct, jwX]
  rw [Finset.sum_eq_single (⟨a.1 / 2, by omega⟩ : Fin n)]
  · simp [bool_true_mul]
  · intro k _ hk
    have hne : k.1 ≠ a.1 / 2 := fun h ↦ hk (Fin.ext h)
    simp [hne, bool_false_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem jwX_dotProduct_jwZ (n : ℕ) (a : Fin (2 * n)) :
    jwX n a ⬝ᵥ jwZ n a = decide (a.1 % 2 ≠ 0) := by
  rw [jwX_dotProduct]
  dsimp only [jwZ]
  split_ifs with h <;> simp [h]

theorem isHermitian_majorana (n : ℕ) (a : Fin (2 * n)) : (majorana n a).IsHermitian := by
  rw [IsHermitian, majorana, conjTranspose_smul, pauliString_conjTranspose, smul_smul,
    jwX_dotProduct_jwZ]
  by_cases h : a.1 % 2 = 0
  · simp [h, signVal_false]
  · simp [h, signVal_true]

theorem majorana_mul_self (n : ℕ) (a : Fin (2 * n)) : majorana n a * majorana n a = 1 := by
  rw [majorana, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliString_mul_pauliString,
    smul_smul, jwX_dotProduct_jwZ, Cslib.BitString.add_self, Cslib.BitString.add_self, pauliString,
    pauliXPow_zero, pauliZPow_zero, Matrix.mul_one]
  by_cases h : a.1 % 2 = 0
  · simp [h, signVal_false]
  · simp [h, signVal_true]

theorem majorana_mem_unitaryGroup (n : ℕ) (a : Fin (2 * n)) :
    majorana n a ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (isHermitian_majorana n a).mem_unitaryGroup_of_mul_self (majorana_mul_self n a)

theorem majorana_anticommute {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) :
    majorana n a * majorana n b = -(majorana n b * majorana n a) := by
  have hxor : (jwX n b ⬝ᵥ jwZ n a) ^^ (jwX n a ⬝ᵥ jwZ n b) = true := by
    rw [jwX_dotProduct, jwX_dotProduct]
    dsimp only [jwZ]
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · have hmod : a.1 % 2 ≠ b.1 % 2 := by omega
      by_cases ha : a.1 % 2 = 0
      · have hb : b.1 % 2 ≠ 0 := by omega
        simp [ha, hb, hdiv]
      · have hb : b.1 % 2 = 0 := by omega
        simp [ha, hb, hdiv]
    · rcases lt_or_gt_of_ne hdiv with hlt | hgt
      · split_ifs <;> simp [hlt, hlt.le, not_lt.mpr hlt.le, not_le.mpr hlt]
      · split_ifs <;> simp [hgt, hgt.le, not_lt.mpr hgt.le, not_le.mpr hgt]
  have hsign : (signVal (jwX n b ⬝ᵥ jwZ n a) : ℂ) = -(signVal (jwX n a ⬝ᵥ jwZ n b) : ℂ) := by
    cases h1 : jwX n b ⬝ᵥ jwZ n a <;> cases h2 : jwX n a ⬝ᵥ jwZ n b <;>
      simp [h1, h2, signVal_false, signVal_true] at hxor ⊢
  simp only [majorana, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul_pauliString, smul_smul,
    add_comm (jwX n a), add_comm (jwZ n a)]
  rw [hsign, ← neg_smul]
  congr 1
  ring

theorem trace_majorana_mul (n : ℕ) (a b : Fin (2 * n)) :
    (majorana n a * majorana n b).trace = if a = b then (2 ^ n : ℂ) else 0 := by
  by_cases h : a = b
  · subst h
    simp [majorana_mul_self, trace_one]
  · simp only [h, ↓reduceIte]
    have htr : (majorana n a * majorana n b).trace = -(majorana n a * majorana n b).trace := by
      calc
        (majorana n a * majorana n b).trace
          = (-(majorana n b * majorana n a)).trace := by rw [majorana_anticommute h]
        _ = -(majorana n b * majorana n a).trace := trace_neg _
        _ = -(majorana n a * majorana n b).trace := by rw [trace_mul_comm]
    linear_combination (1 / 2 : ℂ) * htr

/-- The ordered product `c_S = ∏_{a ∈ S} c_a` of Majorana operators in ascending index order. -/
noncomputable def majoranaProd (n : ℕ) (S : Finset (Fin (2 * n))) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((S.sort (· ≤ ·)).map (majorana n)).prod

theorem majoranaProd_eq (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaProd n S = ((S.sort (· ≤ ·)).map (majorana n)).prod := by rfl

private theorem majoranaListProd_mem_unitaryGroup {n : ℕ} (l : List (Fin (2 * n))) :
    (l.map (majorana n)).prod ∈ unitaryGroup (Fin n → Bool) ℂ := by
  induction l with
  | nil => simp [one_mem]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (unitaryGroup _ ℂ).mul_mem (majorana_mem_unitaryGroup n a) ih

theorem majoranaProd_mem_unitaryGroup (n : ℕ) (S : Finset (Fin (2 * n))) :
    majoranaProd n S ∈ unitaryGroup (Fin n → Bool) ℂ :=
  majoranaListProd_mem_unitaryGroup _

private theorem majorana_mul_listProd_comm {n : ℕ} (x : Fin (2 * n)) (l : List (Fin (2 * n)))
    (hnd : l.Nodup) :
    majorana n x * (l.map (majorana n)).prod =
      ((-1 : ℂ) ^ (l.length - if x ∈ l then 1 else 0)) •
        ((l.map (majorana n)).prod * majorana n x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ha_not, hnd_l⟩ := hnd
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa
      have hx_not : x ∉ l := ha_not
      simp only [true_or, ↓reduceIte, hx_not, Nat.add_sub_cancel]
      rw [← Matrix.mul_assoc, majorana_mul_self, Matrix.one_mul]
      have hcomm := ih hnd_l
      simp only [hx_not, ↓reduceIte, Nat.sub_zero] at hcomm
      calc
        (l.map (majorana n)).prod
          = majorana n x * (majorana n x * (l.map (majorana n)).prod) := by
            rw [← Matrix.mul_assoc, majorana_mul_self, Matrix.one_mul]
        _ = majorana n x * (((-1 : ℂ) ^ l.length) • ((l.map (majorana n)).prod * majorana n x)) :=
            by rw [hcomm]
        _ = ((-1 : ℂ) ^ l.length) • (majorana n x * (l.map (majorana n)).prod * majorana n x) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
    · simp only [hxa, false_or]
      rw [← Matrix.mul_assoc, majorana_anticommute hxa, Matrix.neg_mul, Matrix.mul_assoc,
        ih hnd_l, Matrix.mul_smul, ← neg_smul, Matrix.mul_assoc]
      congr 1
      by_cases hxl : x ∈ l
      · have hpos : 1 ≤ l.length := List.length_pos_of_mem hxl
        have hexp : l.length + 1 - 1 = (l.length - 1) + 1 := by omega
        simp only [hxl, ↓reduceIte, hexp, pow_succ]
        ring
      · simp only [hxl, ↓reduceIte, Nat.sub_zero, pow_succ]
        ring

private theorem majorana_conj_majoranaProd {n : ℕ} (x : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
    majorana n x * majoranaProd n S * majorana n x =
      ((-1 : ℂ) ^ (S.card - if x ∈ S then 1 else 0)) • majoranaProd n S := by
  unfold majoranaProd
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup _
  have hlen : (S.sort (· ≤ ·)).length = S.card := S.length_sort _
  have hmem : (x ∈ S.sort (· ≤ ·)) ↔ x ∈ S := Finset.mem_sort _
  rw [majorana_mul_listProd_comm x _ hnd, Matrix.smul_mul, Matrix.mul_assoc, majorana_mul_self,
    Matrix.mul_one]
  simp only [hlen, hmem]

theorem trace_majoranaProd_conjTranspose_mul (n : ℕ) (S T : Finset (Fin (2 * n))) :
    ((majoranaProd n S)ᴴ * majoranaProd n T).trace = if S = T then (2 ^ n : ℂ) else 0 := by
  by_cases hST : S = T
  · subst hST
    have hU : (majoranaProd n S)ᴴ * majoranaProd n S = 1 :=
      (mem_unitaryGroup_iff').mp (majoranaProd_mem_unitaryGroup n S)
    simp [hU, trace_one]
  · simp only [hST, ↓reduceIte]
    have hconj : ∀ x : Fin (2 * n),
        majorana n x * ((majoranaProd n S)ᴴ * majoranaProd n T) * majorana n x =
          ((-1 : ℂ) ^ ((S.card - if x ∈ S then 1 else 0) + (T.card - if x ∈ T then 1 else 0))) •
            ((majoranaProd n S)ᴴ * majoranaProd n T) := by
      intro x
      have hS := congrArg Matrix.conjTranspose (majorana_conj_majoranaProd x S)
      simp only [conjTranspose_mul, (isHermitian_majorana n x).eq, conjTranspose_smul,
        star_pow, star_neg, star_one] at hS
      rw [← Matrix.mul_assoc] at hS
      calc
        majorana n x * ((majoranaProd n S)ᴴ * majoranaProd n T) * majorana n x
          = (majorana n x * (majoranaProd n S)ᴴ * majorana n x) *
              (majorana n x * majoranaProd n T * majorana n x) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (majorana n x) (majorana n x), majorana_mul_self, Matrix.one_mul]
        _ = (((-1 : ℂ) ^ (S.card - if x ∈ S then 1 else 0)) • (majoranaProd n S)ᴴ) *
              (((-1 : ℂ) ^ (T.card - if x ∈ T then 1 else 0)) • majoranaProd n T) := by
            rw [hS, majorana_conj_majoranaProd x T]
        _ = _ := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]
    have hexists : ∃ x : Fin (2 * n),
        Odd ((S.card - if x ∈ S then 1 else 0) + (T.card - if x ∈ T then 1 else 0)) := by
      let D := symmDiff S T
      have hDne : D.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        exact hST (symmDiff_eq_bot.mp h)
      have hpar : ∀ x : Fin (2 * n),
          ((S.card - if x ∈ S then 1 else 0) + (T.card - if x ∈ T then 1 else 0)) % 2 =
            (S.card + T.card + if x ∈ D then 1 else 0) % 2 := by
        intro x
        have hxS : (if x ∈ S then 1 else 0) ≤ S.card := by
          split_ifs with h
          · exact Finset.card_pos.mpr ⟨x, h⟩
          · exact Nat.zero_le _
        have hxT : (if x ∈ T then 1 else 0) ≤ T.card := by
          split_ifs with h
          · exact Finset.card_pos.mpr ⟨x, h⟩
          · exact Nat.zero_le _
        have hxD : x ∈ D ↔ (x ∈ S ∧ x ∉ T) ∨ (x ∈ T ∧ x ∉ S) := Finset.mem_symmDiff
        by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;>
          simp only [h1, h2, hxD, ↓reduceIte, not_true_eq_false, not_false_eq_true,
            or_false, or_true, and_false, and_true] at hxS hxT ⊢ <;> omega
      by_cases hSTpar : (S.card + T.card) % 2 = 0
      · obtain ⟨x, hxD⟩ := hDne
        refine ⟨x, Nat.odd_iff.mpr ?_⟩
        rw [hpar x]; simp only [hxD, ↓reduceIte]; omega
      · have hDcard_lt : D.card < 2 * n := by
          have hDeven : D.card % 2 = (S.card + T.card) % 2 := by
            have h1 : D.card + 2 * (S ∩ T).card = S.card + T.card := by
              have hdisj : Disjoint (S \ T) (T \ S) :=
                Finset.disjoint_left.mpr fun x h1 h2 ↦
                  (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
              have hD_eq : D = (S \ T) ∪ (T \ S) := rfl
              rw [hD_eq, Finset.card_union_of_disjoint hdisj]
              have hs := Finset.card_sdiff_add_card_inter S T
              have ht := Finset.card_sdiff_add_card_inter T S
              rw [Finset.inter_comm] at ht
              omega
            omega
          have hle : D.card ≤ 2 * n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ D
          omega
        have hnotuniv : D ≠ Finset.univ := by
          intro h
          rw [h, Finset.card_univ, Fintype.card_fin] at hDcard_lt
          omega
        obtain ⟨x, hxnot⟩ : ∃ x : Fin (2 * n), x ∉ D := by
          by_contra hall
          push Not at hall
          apply hnotuniv
          ext y; simp [hall y]
        refine ⟨x, Nat.odd_iff.mpr ?_⟩
        rw [hpar x]; simp only [hxnot, ↓reduceIte]; omega
    obtain ⟨x, hodd⟩ := hexists
    have hpow : (-1 : ℂ) ^ ((S.card - if x ∈ S then 1 else 0) + (T.card - if x ∈ T then 1 else 0)) =
        -1 := hodd.neg_one_pow
    have hcx := hconj x
    rw [hpow, neg_one_smul] at hcx
    have htr : ((majoranaProd n S)ᴴ * majoranaProd n T).trace =
        -((majoranaProd n S)ᴴ * majoranaProd n T).trace := by
      calc
        ((majoranaProd n S)ᴴ * majoranaProd n T).trace
          = (majorana n x * ((majoranaProd n S)ᴴ * majoranaProd n T) * majorana n x).trace := by
            rw [trace_mul_cycle, majorana_mul_self, Matrix.one_mul]
        _ = (-((majoranaProd n S)ᴴ * majoranaProd n T)).trace := by rw [hcx]
        _ = -((majoranaProd n S)ᴴ * majoranaProd n T).trace := trace_neg _
    linear_combination (1 / 2 : ℂ) * htr

/-- Every ordered Majorana product `c_S` is a unit-modulus scalar multiple of a single Pauli
string whose `X`- and `Z`-bitstrings are the mod-2 sums of `jwX` and `jwZ` over `S`. -/
private theorem majoranaListProd_eq_smul_pauliString {n : ℕ} (l : List (Fin (2 * n))) :
    ∃ α : ℂ, star α * α = 1 ∧
      (l.map (majorana n)).prod =
        α • pauliString ((l.map (jwX n)).sum) ((l.map (jwZ n)).sum) := by
  induction l with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    simp [pauliString, pauliXPow_zero, pauliZPow_zero]
  | cons a l ih =>
    obtain ⟨α, hα, hl⟩ := ih
    let β : ℂ := if a.1 % 2 = 0 then 1 else Complex.I
    have hβ : star β * β = 1 := by
      by_cases h : a.1 % 2 = 0 <;> simp [β, h]
    let γ : ℂ := (signVal ((l.map (jwX n)).sum ⬝ᵥ jwZ n a) : ℂ)
    have hγ : star γ * γ = 1 := by
      simp only [γ, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast signVal_mul_self _
    refine ⟨β * α * γ, ?_, ?_⟩
    · simp only [star_mul']
      calc
        star β * star α * star γ * (β * α * γ)
          = (star β * β) * (star α * α) * (star γ * γ) := by ring
        _ = 1 := by rw [hβ, hα, hγ, one_mul, one_mul]
    · simp only [List.map_cons, List.prod_cons, List.sum_cons, hl, majorana]
      rw [Matrix.smul_mul, Matrix.mul_smul, pauliString_mul_pauliString, smul_smul, smul_smul]

theorem majoranaProd_pauliOTOC_lastQubit {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin (2 * n))) :
    let e := splitQubitsEquiv (n - 1) n (by omega)
    pauliOTOC ((majoranaProd n S).submatrix e.symm e.symm) =
      if (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ∉ S ∧ (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ∉ S
      then 1 else 0 := by
  intro e
  unfold majoranaProd
  obtain ⟨α, hα, hprod⟩ := majoranaListProd_eq_smul_pauliString (S.sort (· ≤ ·))
  rw [hprod, pauliOTOC_smul_pauliString_split (by omega) hα]
  let a0 : Fin (2 * n) := ⟨2 * n - 2, by omega⟩
  let a1 : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlist_eval : ∀ (f : Fin (2 * n) → Fin n → Bool) (k : Fin n),
      ((S.sort (· ≤ ·)).map f).sum k = ∑ a ∈ S, f a k := by
    intro f k
    have h1 : ((S.sort (· ≤ ·)).map f).sum k = ((S.sort (· ≤ ·)).map (fun a ↦ f a k)).sum := by
      induction (S.sort (· ≤ ·)) with
      | nil => rfl
      | cons x xs ih => simp [ih]
    have h2 : ((S.sort (· ≤ ·)).map (fun a ↦ f a k)).sum =
        (Multiset.map (fun a ↦ f a k) (S.sort (· ≤ ·) : Multiset (Fin (2 * n)))).sum := rfl
    rw [h1, h2, Finset.sort_eq]
    rfl
  have hsum_single : ∀ (x : Fin (2 * n)),
      ∑ a ∈ S, (if a = x then (true : Bool) else false) = decide (x ∈ S) := by
    intro x
    by_cases hm : x ∈ S
    · rw [Finset.sum_eq_single x (fun b _ hb ↦ by simp only [hb, ↓reduceIte]; rfl)
        (fun h ↦ (h hm).elim)]
      simp [hm]
    · rw [Finset.sum_eq_zero (fun b hb ↦ by
        simp only [show b ≠ x from fun h ↦ hm (h ▸ hb), ↓reduceIte]; rfl)]
      simp only [hm, decide_false]
      rfl
  have hsumX : ((S.sort (· ≤ ·)).map (jwX n)).sum last =
      (decide (a0 ∈ S) ^^ decide (a1 ∈ S)) := by
    rw [hlist_eval]
    have hsub : ∀ a : Fin (2 * n), jwX n a last =
        (if a = a0 then (true : Bool) else false) + (if a = a1 then true else false) := by
      intro a
      have ha_lt : a.1 < 2 * n := a.2
      simp only [jwX, last, a0, a1]
      have ha01 : (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 1, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      by_cases h0 : a = ⟨2 * n - 2, by omega⟩
      · rw [h0]
        simp [ha01, bool_add_eq_xor]
        omega
      · by_cases h1 : a = ⟨2 * n - 1, by omega⟩
        · rw [h1]
          simp [ha01.symm, bool_add_eq_xor]
          omega
        · have hne : n - 1 ≠ a.1 / 2 := by
            intro h
            have : a.1 = 2 * n - 2 ∨ a.1 = 2 * n - 1 := by omega
            rcases this with heq | heq
            · exact h0 (Fin.ext heq)
            · exact h1 (Fin.ext heq)
          simp [h0, h1, hne, bool_add_eq_xor]
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, hsum_single a0, hsum_single a1, bool_add_eq_xor]
  have hsumZ : ((S.sort (· ≤ ·)).map (jwZ n)).sum last = decide (a1 ∈ S) := by
    rw [hlist_eval]
    have hsub : ∀ a : Fin (2 * n), jwZ n a last = if a = a1 then (true : Bool) else false := by
      intro a
      have ha_lt : a.1 < 2 * n := a.2
      simp only [jwZ, last, a1]
      by_cases h1 : a = ⟨2 * n - 1, by omega⟩
      · rw [h1]
        have hmod : (2 * n - 1) % 2 ≠ 0 := by omega
        have hdiv : n - 1 ≤ (2 * n - 1) / 2 := by omega
        simp [hmod, hdiv]
      · simp only [h1, ↓reduceIte]
        by_cases hmod : a.1 % 2 = 0
        · have hlt : ¬ (n - 1 < a.1 / 2) := by omega
          simp [hmod, hlt]
        · have hle : ¬ (n - 1 ≤ a.1 / 2) := by
            intro h
            apply h1
            exact Fin.ext (by dsimp; omega)
          simp [hmod, hle]
    simp_rw [hsub]
    exact hsum_single a1
  have hiff : ((fun j : Fin (n - (n - 1)) ↦
        ((S.sort (· ≤ ·)).map (jwX n)).sum ⟨n - 1 + j.1, by omega⟩) = 0 ∧
      (fun j : Fin (n - (n - 1)) ↦
        ((S.sort (· ≤ ·)).map (jwZ n)).sum ⟨n - 1 + j.1, by omega⟩) = 0) ↔
      (a0 ∉ S ∧ a1 ∉ S) := by
    have hj0 : ∀ j : Fin (n - (n - 1)), (⟨n - 1 + j.1, by omega⟩ : Fin n) = last := fun j ↦
      Fin.ext (by dsimp [last]; omega)
    constructor
    · rintro ⟨hX, hZ⟩
      have hX0 : ((S.sort (· ≤ ·)).map (jwX n)).sum last = false := by
        have h := congr_fun hX ⟨0, by omega⟩
        rw [hj0 ⟨0, by omega⟩] at h
        exact h
      have hZ0 : ((S.sort (· ≤ ·)).map (jwZ n)).sum last = false := by
        have h := congr_fun hZ ⟨0, by omega⟩
        rw [hj0 ⟨0, by omega⟩] at h
        exact h
      rw [hsumZ, decide_eq_false_iff_not] at hZ0
      rw [hsumX, decide_eq_false hZ0, Bool.xor_false, decide_eq_false_iff_not] at hX0
      exact ⟨hX0, hZ0⟩
    · rintro ⟨ha0, ha1⟩
      constructor
      · ext j
        rw [hj0 j, hsumX, decide_eq_false ha0, decide_eq_false ha1]
        rfl
      · ext j
        rw [hj0 j, hsumZ, decide_eq_false ha1]
        rfl
  exact if_congr hiff rfl rfl

/-! ### Alternating Pauli intertwiner `Ω` and the matchgate group `MG_n` -/

/-- The `X`-support of `Ω = X_0 Y_1 X_2 Y_3 ⋯` (all qubits). -/
def omegaX (n : ℕ) : Fin n → Bool := fun _ ↦ true

/-- The `Z`-support of `Ω = X_0 Y_1 X_2 Y_3 ⋯` (odd-indexed qubits). -/
def omegaZ (n : ℕ) : Fin n → Bool := fun k ↦ decide (k.1 % 2 = 1)

/-- The alternating Pauli intertwiner `Ω = X_0 Y_1 X_2 Y_3 ⋯` (`main.tex:922`). -/
noncomputable def matchgateOmega (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ (n / 2)) • pauliString (omegaX n) (omegaZ n)

theorem matchgateOmega_mem_unitaryGroup (n : ℕ) :
    matchgateOmega n ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, matchgateOmega, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hI : star (Complex.I ^ (n / 2)) * Complex.I ^ (n / 2) = 1 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
    simp
  have hP : (pauliString (omegaX n) (omegaZ n))ᴴ * pauliString (omegaX n) (omegaZ n) = 1 :=
    (mem_unitaryGroup_iff').mp (pauliString_mem_unitaryGroup _ _)
  rw [hI, one_smul, hP]

theorem matchgateOmega_conj_majorana_transpose (n : ℕ) (a : Fin (2 * n)) :
    matchgateOmega n * (majorana n a)ᵀ * (matchgateOmega n)ᴴ = majorana n a := by
  have hI : Complex.I ^ (n / 2) * star (Complex.I ^ (n / 2)) = 1 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
    simp
  have hP : pauliString (omegaX n) (omegaZ n) * (pauliString (omegaX n) (omegaZ n))ᴴ = 1 :=
    (mem_unitaryGroup_iff).mp (pauliString_mem_unitaryGroup _ _)
  have hdotZ : omegaX n ⬝ᵥ jwZ n a = decide ((a.1 / 2 + a.1 % 2) % 2 = 1) := by
    let S : Finset (Fin n) := Finset.univ.filter fun k ↦ jwZ n a k = true
    have hsum : omegaX n ⬝ᵥ jwZ n a = decide (S.card % 2 = 1) := by
      have h1 : omegaX n ⬝ᵥ jwZ n a = ∑ k : Fin n, jwZ n a k := by
        simp only [dotProduct, omegaX]
        exact Finset.sum_congr rfl fun k _ ↦ bool_true_mul _
      rw [h1]
      have hcard : ∀ (t : Finset (Fin n)) (f : Fin n → Bool),
          ∑ k ∈ t, f k = decide ((t.filter (fun k ↦ f k = true)).card % 2 = 1) := by
        intro t f
        induction t using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty, Finset.filter_empty, Finset.card_empty, Nat.zero_mod,
            zero_ne_one, decide_false]
          rfl
        | insert x s hxs ih =>
          rw [Finset.sum_insert hxs, ih, Finset.filter_insert]
          cases hfx : f x <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact bool_false_add _
          · rw [Finset.card_insert_of_notMem (by simp [hxs]), bool_true_add]
            cases hpar : (Finset.filter (fun k ↦ f k = true) s).card % 2 with
            | zero => simp [Nat.add_mod, hpar]
            | succ m =>
              have hm : m = 0 := by
                have := Nat.mod_lt (Finset.filter (fun k ↦ f k = true) s).card (by decide : 0 < 2)
                omega
              subst hm
              simp [Nat.add_mod, hpar]
      exact hcard Finset.univ (jwZ n a)
    rw [hsum]
    have hScard : S.card = a.1 / 2 + a.1 % 2 := by
      have ha_lt : a.1 < 2 * n := a.2
      have hbij : S = (Finset.univ.filter fun k : Fin n ↦ k.1 < a.1 / 2 + a.1 % 2) := by
        ext k
        simp only [S, jwZ, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Nat.mod_two_eq_zero_or_one a.1 with h | h <;> simp [h]
      rw [hbij]
      let f : Fin (a.1 / 2 + a.1 % 2) → Fin n := fun i ↦ ⟨i.1, by omega⟩
      have himg : Finset.image f Finset.univ =
          Finset.univ.filter fun k : Fin n ↦ k.1 < a.1 / 2 + a.1 % 2 := by
        ext k
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩; exact i.2
        · intro hk; exact ⟨⟨k.1, hk⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    rw [hScard]
  have hxor : ((jwX n a ⬝ᵥ jwZ n a) ^^
      ((jwX n a ⬝ᵥ omegaZ n) ^^ (omegaX n ⬝ᵥ jwZ n a))) = false := by
    rw [jwX_dotProduct_jwZ, jwX_dotProduct, hdotZ]
    dsimp only [omegaZ]
    rcases Nat.mod_two_eq_zero_or_one a.1 with h0 | h1
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, add_zero, Bool.xor_self]
    · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, decide_true, Bool.true_xor]
      cases h2 : (a.1 / 2) % 2 with
      | zero => simp [Nat.add_mod, h2]
      | succ m =>
        have hm : m = 0 := by
          have := Nat.mod_lt (a.1 / 2) (by decide : 0 < 2); omega
        subst hm
        simp [Nat.add_mod, h2]
  have hcomm : pauliString (omegaX n) (omegaZ n) * pauliString (jwX n a) (jwZ n a) =
      (signVal ((jwX n a ⬝ᵥ omegaZ n) ^^ (omegaX n ⬝ᵥ jwZ n a)) : ℂ) •
        (pauliString (jwX n a) (jwZ n a) * pauliString (omegaX n) (omegaZ n)) := by
    rw [pauliString_mul_pauliString, pauliString_mul_pauliString, add_comm (omegaX n),
      add_comm (omegaZ n), smul_smul, ← Complex.ofReal_mul, ← signVal_xor]
    have hself : (((jwX n a ⬝ᵥ omegaZ n) ^^ (omegaX n ⬝ᵥ jwZ n a)) ^^
        (omegaX n ⬝ᵥ jwZ n a)) = jwX n a ⬝ᵥ omegaZ n := by
      cases jwX n a ⬝ᵥ omegaZ n <;> cases omegaX n ⬝ᵥ jwZ n a <;> rfl
    rw [hself]
  simp only [matchgateOmega, majorana, transpose_smul, pauliString_transpose, conjTranspose_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [hcomm, Matrix.smul_mul, Matrix.mul_assoc, hP, Matrix.mul_one, smul_smul]
  congr 1
  have hsign : (signVal (jwX n a ⬝ᵥ jwZ n a) : ℂ) *
      (signVal ((jwX n a ⬝ᵥ omegaZ n) ^^ (omegaX n ⬝ᵥ jwZ n a)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← signVal_xor, hxor, signVal_false, Complex.ofReal_one]
  calc
    star (Complex.I ^ (n / 2)) *
        ((if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) *
          (signVal (jwX n a ⬝ᵥ jwZ n a) : ℂ) * Complex.I ^ (n / 2)) *
        (signVal ((jwX n a ⬝ᵥ omegaZ n) ^^ (omegaX n ⬝ᵥ jwZ n a)) : ℂ)
      = (Complex.I ^ (n / 2) * star (Complex.I ^ (n / 2))) *
          ((signVal (jwX n a ⬝ᵥ jwZ n a) : ℂ) *
            (signVal ((jwX n a ⬝ᵥ omegaZ n) ^^ (omegaX n ⬝ᵥ jwZ n a)) : ℂ)) *
          (if a.1 % 2 = 0 then (1 : ℂ) else Complex.I) := by ring
    _ = if a.1 % 2 = 0 then (1 : ℂ) else Complex.I := by rw [hI, hsign, one_mul, one_mul]

/-- The real `2n × 2n` adjoint-action matrix `R(W)_{b, a} = Re(2^{-n} Tr(c_b W c_a Wᴴ))` of a
unitary `W` on the Jordan–Wigner Majorana subspace. -/
noncomputable def matchgateRot (n : ℕ) (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun b a ↦ (((2 ^ n : ℝ)⁻¹) * (majorana n b * adMatrix W (majorana n a)).trace.re)

private theorem continuous_matchgateRot_entry (n : ℕ) (b a : Fin (2 * n)) :
    Continuous fun W : unitaryGroup (Fin n → Bool) ℂ ↦ matchgateRot n W b a := by
  have hval : Continuous fun W : unitaryGroup (Fin n → Bool) ℂ ↦
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    continuous_subtype_val
  unfold matchgateRot
  refine continuous_const.mul ?_
  simp only [trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  refine Complex.continuous_re.comp (continuous_const.mul ?_)
  simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
  refine continuous_finsetSum _ fun x _ ↦ ?_
  refine (continuous_finsetSum _ fun y _ ↦ ?_).mul ?_
  · exact (((continuous_apply y).comp
      ((continuous_apply j : Continuous fun M : Matrix _ _ ℂ ↦ M j).comp hval))).mul
      continuous_const
  · exact continuous_star.comp ((continuous_apply x).comp
      ((continuous_apply i : Continuous fun M : Matrix _ _ ℂ ↦ M i).comp hval))

private theorem matchgateRot_mul_of_pres {n : ℕ}
    {W₁ W₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h₁ : ∀ a, adMatrix W₁ (majorana n a) = ∑ b, (matchgateRot n W₁ b a : ℂ) • majorana n b)
    (h₂ : ∀ a, adMatrix W₂ (majorana n a) = ∑ b, (matchgateRot n W₂ b a : ℂ) • majorana n b) :
    matchgateRot n (W₁ * W₂) = matchgateRot n W₁ * matchgateRot n W₂ ∧
      ∀ a, adMatrix (W₁ * W₂) (majorana n a) =
        ∑ b, (matchgateRot n (W₁ * W₂) b a : ℂ) • majorana n b := by
  have hact : ∀ a, adMatrix (W₁ * W₂) (majorana n a) =
      ∑ b, ((matchgateRot n W₁ * matchgateRot n W₂) b a : ℂ) • majorana n b := by
    intro a
    rw [adMatrix_mul, h₂ a, map_sum]
    simp_rw [map_smul, h₁, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hrot : matchgateRot n (W₁ * W₂) = matchgateRot n W₁ * matchgateRot n W₂ := by
    ext b a
    change ((2 ^ n : ℝ)⁻¹) * (majorana n b * adMatrix (W₁ * W₂) (majorana n a)).trace.re =
      (matchgateRot n W₁ * matchgateRot n W₂) b a
    rw [hact a, Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_majorana_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hpos]
  exact ⟨hrot, fun a ↦ by rw [hrot]; exact hact a⟩

private theorem matchgateRot_conjTranspose_of_pres {n : ℕ}
    {W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hW : W ∈ unitaryGroup (Fin n → Bool) ℂ)
    (hpres : ∀ a, adMatrix W (majorana n a) = ∑ b, (matchgateRot n W b a : ℂ) • majorana n b) :
    matchgateRot n Wᴴ = (matchgateRot n W)ᵀ ∧
      ∀ a, adMatrix Wᴴ (majorana n a) = ∑ b, (matchgateRot n Wᴴ b a : ℂ) • majorana n b := by
  have hWW : Wᴴ * W = 1 := (mem_unitaryGroup_iff').mp hW
  have horth_left : (matchgateRot n W)ᵀ * matchgateRot n W = 1 := by
    ext a a'
    have htr : (adMatrix W (majorana n a) * adMatrix W (majorana n a')).trace =
        (majorana n a * majorana n a').trace := by
      calc
        (adMatrix W (majorana n a) * adMatrix W (majorana n a')).trace
          = (W * majorana n a * (Wᴴ * W) * majorana n a' * Wᴴ).trace := by
            simp only [adMatrix_apply, Matrix.mul_assoc]
        _ = (W * majorana n a * majorana n a' * Wᴴ).trace := by rw [hWW, Matrix.mul_one]
        _ = (Wᴴ * (W * majorana n a * majorana n a')).trace := trace_mul_comm _ _
        _ = ((Wᴴ * W) * (majorana n a * majorana n a')).trace := by simp only [Matrix.mul_assoc]
        _ = (majorana n a * majorana n a').trace := by rw [hWW, Matrix.one_mul]
    rw [hpres a, hpres a', Finset.sum_mul, trace_sum] at htr
    simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      trace_majorana_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at htr
    have hre := congrArg Complex.re htr
    have hLHS : (∑ b : Fin (2 * n), (matchgateRot n W b a' : ℂ) *
        ((matchgateRot n W b a : ℂ) * (2 ^ n : ℂ))).re =
        ((matchgateRot n W)ᵀ * matchgateRot n W) a a' * (2 ^ n : ℝ) := by
      simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h2 : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hLHS] at hre
    have hpos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    by_cases h : a = a'
    · subst h
      simp only [↓reduceIte, Matrix.one_apply_eq] at hre ⊢
      have h2 : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h2] at hre
      exact mul_right_cancel₀ hpos (by linarith)
    · simp only [h, ↓reduceIte, Complex.zero_re, Matrix.one_apply_ne h] at hre ⊢
      exact (mul_eq_zero.mp hre).resolve_right hpos
  have horth_right : matchgateRot n W * (matchgateRot n W)ᵀ = 1 :=
    mul_eq_one_comm.mp horth_left
  have hact : ∀ a, adMatrix Wᴴ (majorana n a) =
      ∑ b, ((matchgateRot n W)ᵀ b a : ℂ) • majorana n b := by
    intro a
    have hWact : adMatrix W (∑ b, ((matchgateRot n W)ᵀ b a : ℂ) • majorana n b) =
        majorana n a := by
      rw [map_sum]
      simp_rw [map_smul, hpres, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      calc
        ∑ c : Fin (2 * n), ∑ b : Fin (2 * n),
            (((matchgateRot n W)ᵀ b a : ℂ) * (matchgateRot n W c b : ℂ)) • majorana n c
          = ∑ c : Fin (2 * n), ((matchgateRot n W * (matchgateRot n W)ᵀ) c a : ℂ) •
              majorana n c := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← Finset.sum_smul]
            congr 1
            simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
            exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
        _ = majorana n a := by
            rw [horth_right]
            simp [Matrix.one_apply]
    calc
      adMatrix Wᴴ (majorana n a)
        = adMatrix Wᴴ (adMatrix W (∑ b, ((matchgateRot n W)ᵀ b a : ℂ) • majorana n b)) := by
          rw [hWact]
      _ = adMatrix (Wᴴ * W) (∑ b, ((matchgateRot n W)ᵀ b a : ℂ) • majorana n b) := by
          rw [← adMatrix_mul]
      _ = ∑ b, ((matchgateRot n W)ᵀ b a : ℂ) • majorana n b := by
          rw [hWW, adMatrix_one]
  have hrot : matchgateRot n Wᴴ = (matchgateRot n W)ᵀ := by
    ext b a
    change ((2 ^ n : ℝ)⁻¹) * (majorana n b * adMatrix Wᴴ (majorana n a)).trace.re =
      (matchgateRot n W)ᵀ b a
    rw [hact a, Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_majorana_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hpos]
  exact ⟨hrot, fun a ↦ by rw [hrot]; exact hact a⟩

/-- **The matchgate group `MG_n ≅ Spin(2n)`** (Section 3.1 of `arXiv:2608.13528`): unitaries
preserving the alternating intertwiner `W Ω Wᵀ = Ω` and acting on the `2n` Jordan–Wigner Majoranas
by a special orthogonal transformation `R(W) ∈ SO(2n)`. -/
noncomputable def matchgateGroup (n : ℕ) : Subgroup (unitaryGroup (Fin n → Bool) ℂ) where
  carrier := {W |
    (W : Matrix _ _ ℂ) * matchgateOmega n * (W : Matrix _ _ ℂ)ᵀ = matchgateOmega n ∧
    (∀ a, adMatrix (W : Matrix _ _ ℂ) (majorana n a) =
      ∑ b, (matchgateRot n (W : Matrix _ _ ℂ) b a : ℂ) • majorana n b) ∧
    (matchgateRot n (W : Matrix _ _ ℂ)).det = 1}
  one_mem' := by
    have hrot1 : matchgateRot n (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
      ext b a
      change ((2 ^ n : ℝ)⁻¹) * (majorana n b * adMatrix 1 (majorana n a)).trace.re =
        (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) b a
      rw [adMatrix_one, trace_majorana_mul]
      by_cases h : b = a
      · subst h
        simp only [↓reduceIte, Matrix.one_apply_eq]
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re,
          inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
      · simp [h, Matrix.one_apply_ne h]
    refine ⟨by simp, fun a ↦ ?_, by rw [OneMemClass.coe_one, hrot1, Matrix.det_one]⟩
    rw [OneMemClass.coe_one, hrot1, adMatrix_one]
    simp [Matrix.one_apply]
  mul_mem' {W₁ W₂} h₁ h₂ := by
    have hmul := matchgateRot_mul_of_pres h₁.2.1 h₂.2.1
    refine ⟨?_, hmul.2, ?_⟩
    · simp only [Submonoid.coe_mul, transpose_mul]
      calc
        (W₁ : Matrix _ _ ℂ) * (W₂ : Matrix _ _ ℂ) * matchgateOmega n *
            ((W₂ : Matrix _ _ ℂ)ᵀ * (W₁ : Matrix _ _ ℂ)ᵀ)
          = (W₁ : Matrix _ _ ℂ) * ((W₂ : Matrix _ _ ℂ) * matchgateOmega n *
              (W₂ : Matrix _ _ ℂ)ᵀ) * (W₁ : Matrix _ _ ℂ)ᵀ := by simp only [Matrix.mul_assoc]
        _ = (W₁ : Matrix _ _ ℂ) * matchgateOmega n * (W₁ : Matrix _ _ ℂ)ᵀ := by rw [h₂.1]
        _ = matchgateOmega n := h₁.1
    · rw [Submonoid.coe_mul, hmul.1, Matrix.det_mul, h₁.2.2, h₂.2.2, mul_one]
  inv_mem' {W} hW := by
    have hinv_coe : ((W⁻¹ : unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := rfl
    have hWW : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := (mem_unitaryGroup_iff').mp W.prop
    have hWT : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ *
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴᵀ = 1 := by
      rw [← transpose_mul, hWW, transpose_one]
    have hct := matchgateRot_conjTranspose_of_pres W.prop hW.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hinv_coe]
      calc
        (W : Matrix _ _ ℂ)ᴴ * matchgateOmega n * (W : Matrix _ _ ℂ)ᴴᵀ
          = (W : Matrix _ _ ℂ)ᴴ * ((W : Matrix _ _ ℂ) * matchgateOmega n *
              (W : Matrix _ _ ℂ)ᵀ) * (W : Matrix _ _ ℂ)ᴴᵀ := by rw [hW.1]
        _ = ((W : Matrix _ _ ℂ)ᴴ * (W : Matrix _ _ ℂ)) * matchgateOmega n *
              ((W : Matrix _ _ ℂ)ᵀ * (W : Matrix _ _ ℂ)ᴴᵀ) := by simp only [Matrix.mul_assoc]
        _ = matchgateOmega n := by rw [hWW, hWT, Matrix.one_mul, Matrix.mul_one]
    · rw [hinv_coe]; exact hct.2
    · rw [hinv_coe, hct.1, Matrix.det_transpose, hW.2.2]

theorem matchgateGroup_adMatrix_majorana {n : ℕ} (W : matchgateGroup n) (a : Fin (2 * n)) :
    adMatrix (W : Matrix _ _ ℂ) (majorana n a) =
      ∑ b, (matchgateRot n (W : Matrix _ _ ℂ) b a : ℂ) • majorana n b :=
  W.prop.2.1 a

theorem isClosed_matchgateGroup (n : ℕ) :
    IsClosed (matchgateGroup n : Set (unitaryGroup (Fin n → Bool) ℂ)) := by
  have hval : ∀ i j, Continuous fun W : unitaryGroup (Fin n → Bool) ℂ ↦
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) i j := fun i j ↦
    ((continuous_apply j).comp
      ((continuous_apply i : Continuous fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦ M i).comp
        continuous_subtype_val))
  have h1 : IsClosed {W : unitaryGroup (Fin n → Bool) ℂ |
      (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * matchgateOmega n *
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ = matchgateOmega n} := by
    have heq : {W : unitaryGroup (Fin n → Bool) ℂ |
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * matchgateOmega n *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ = matchgateOmega n} =
        ⋂ i, ⋂ j, {W : unitaryGroup (Fin n → Bool) ℂ |
          ((W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * matchgateOmega n *
            (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᵀ) i j =
            matchgateOmega n i j} := by
      ext W; simp [Matrix.ext_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    simp only [Matrix.mul_apply, transpose_apply]
    refine continuous_finsetSum _ fun a _ ↦ ?_
    exact (continuous_finsetSum _ fun b _ ↦ (hval i b).mul continuous_const).mul (hval j a)
  have h2 : IsClosed {W : unitaryGroup (Fin n → Bool) ℂ |
      ∀ a, adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (majorana n a) =
        ∑ b, (matchgateRot n (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) b a : ℂ) •
          majorana n b} := by
    have heq : {W : unitaryGroup (Fin n → Bool) ℂ |
        ∀ a, adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (majorana n a) =
          ∑ b, (matchgateRot n (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) b a : ℂ) •
            majorana n b} =
        ⋂ a, ⋂ i, ⋂ j, {W : unitaryGroup (Fin n → Bool) ℂ |
          adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (majorana n a) i j =
            (∑ b, (matchgateRot n (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) b a : ℂ) •
              majorana n b) i j} := by
      ext W
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h a i j ↦ congr_fun (congr_fun (h a) i) j, fun h a ↦ by ext i j; exact h a i j⟩
    rw [heq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ?_ ?_
    · simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
      refine continuous_finsetSum _ fun x _ ↦ ?_
      exact (continuous_finsetSum _ fun y _ ↦ (hval i y).mul continuous_const).mul
        (continuous_star.comp (hval j x))
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine continuous_finsetSum _ fun b _ ↦ ?_
      exact (Complex.continuous_ofReal.comp (continuous_matchgateRot_entry n b a)).mul
        continuous_const
  have h3 : IsClosed {W : unitaryGroup (Fin n → Bool) ℂ |
      (matchgateRot n (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).det = 1} := by
    refine isClosed_eq ?_ continuous_const
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine continuous_finsetSum _ fun σ _ ↦ ?_
    exact continuous_const.mul
      (continuous_finsetProd _ fun i _ ↦ continuous_matchgateRot_entry n (σ i) i)
  exact h1.inter (h2.inter h3)

instance compactSpace_matchgateGroup (n : ℕ) : CompactSpace (matchgateGroup n) :=
  isCompact_iff_compactSpace.mp (isClosed_matchgateGroup n).isCompact

/-- The maximally entangled matchgate-invariant state `|Ψ_MG⟩ = (I ⊗ Ω)|Φ⟩` (`main.tex:922`). -/
noncomputable def matchgateInvariantState (n : ℕ) :
    EuclideanSpace ℂ ((Fin n → Bool) × (Fin n → Bool)) :=
  WithLp.toLp 2 (((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ matchgateOmega n) *ᵥ
    (maxEntangled (Fin n → Bool)).ofLp)

theorem isMaximallyEntangled_matchgateInvariantState (n : ℕ) :
    IsMaximallyEntangled (matchgateInvariantState n) :=
  isMaximallyEntangled_one_kronecker_unitary (matchgateOmega_mem_unitaryGroup n)

theorem matchgateInvariantState_invariant (n : ℕ) (W : matchgateGroup n) :
    adMatrix ((W : Matrix _ _ ℂ) ⊗ₖ (W : Matrix _ _ ℂ)) (pureState (matchgateInvariantState n)) =
      pureState (matchgateInvariantState n) := by
  have hWT : (W : Matrix _ _ ℂ) * matchgateOmega n * (W : Matrix _ _ ℂ)ᵀ = matchgateOmega n :=
    W.prop.1
  have hΩT : (matchgateOmega n)ᵀ =
      (signVal (omegaX n ⬝ᵥ omegaZ n) : ℂ) • matchgateOmega n := by
    rw [matchgateOmega, transpose_smul, pauliString_transpose, smul_comm]
  have hvec : ((W : Matrix _ _ ℂ) ⊗ₖ (W : Matrix _ _ ℂ)) *ᵥ (matchgateInvariantState n).ofLp =
      (matchgateInvariantState n).ofLp := by
    let Wm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (W : Matrix _ _ ℂ)
    change (Wm ⊗ₖ Wm) *ᵥ
      (((1 : Matrix _ _ ℂ) ⊗ₖ matchgateOmega n) *ᵥ (maxEntangled (Fin n → Bool)).ofLp) =
      ((1 : Matrix _ _ ℂ) ⊗ₖ matchgateOmega n) *ᵥ (maxEntangled (Fin n → Bool)).ofLp
    calc
      (Wm ⊗ₖ Wm) *ᵥ (((1 : Matrix _ _ ℂ) ⊗ₖ matchgateOmega n) *ᵥ
          (maxEntangled (Fin n → Bool)).ofLp)
        = ((Wm * 1) ⊗ₖ (Wm * matchgateOmega n)) *ᵥ (maxEntangled (Fin n → Bool)).ofLp := by
          rw [Matrix.mulVec_mulVec, ← mul_kronecker_mul]
      _ = ((Wm * (Wm * matchgateOmega n)ᵀ) ⊗ₖ 1) *ᵥ (maxEntangled (Fin n → Bool)).ofLp := by
          rw [Matrix.mul_one, kronecker_mulVec_maxEntangled]
      _ = ((signVal (omegaX n ⬝ᵥ omegaZ n) : ℂ) • matchgateOmega n ⊗ₖ 1) *ᵥ
            (maxEntangled (Fin n → Bool)).ofLp := by
          rw [transpose_mul, ← Matrix.mul_assoc, hΩT, Matrix.mul_smul, Matrix.smul_mul, hWT,
            smul_kronecker]
      _ = ((1 * (matchgateOmega n)ᵀ) ⊗ₖ 1) *ᵥ (maxEntangled (Fin n → Bool)).ofLp := by
          rw [Matrix.one_mul, hΩT, smul_kronecker]
      _ = ((1 : Matrix _ _ ℂ) ⊗ₖ matchgateOmega n) *ᵥ (maxEntangled (Fin n → Bool)).ofLp :=
          (kronecker_mulVec_maxEntangled 1 (matchgateOmega n)).symm
  rw [adMatrix_apply, ← densityConj_apply, densityConj_pureState]
  congr 1
  ext p
  exact congr_fun hvec p

/-! ### Givens rotations `exp((θ/2) c_a c_b) ∈ MG_n` -/

/-- The quadratic-Majorana Givens rotation `G_{ab}(θ) = cos(θ/2) I + sin(θ/2) c_a c_b` for
`a ≠ b`. -/
noncomputable def matchgateGivens (n : ℕ) (a b : Fin (2 * n)) (θ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
    (Real.sin (θ / 2) : ℂ) • (majorana n a * majorana n b)

theorem matchgateGivens_mem_unitaryGroup {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) (θ : ℝ) :
    matchgateGivens n a b θ ∈ unitaryGroup (Fin n → Bool) ℂ := by
  have hcab_H : (majorana n a * majorana n b)ᴴ = -(majorana n a * majorana n b) := by
    rw [conjTranspose_mul, (isHermitian_majorana n a).eq, (isHermitian_majorana n b).eq,
      majorana_anticommute hab.symm]
  have hcab_sq : (majorana n a * majorana n b) * (majorana n a * majorana n b) = -1 := by
    calc
      (majorana n a * majorana n b) * (majorana n a * majorana n b)
        = majorana n a * (majorana n b * majorana n a) * majorana n b := by
          simp only [Matrix.mul_assoc]
      _ = majorana n a * (-(majorana n a * majorana n b)) * majorana n b := by
          rw [majorana_anticommute hab.symm]
      _ = -((majorana n a * majorana n a) * (majorana n b * majorana n b)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [majorana_mul_self, majorana_mul_self, Matrix.mul_one]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, matchgateGivens, conjTranspose_add,
    conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hcab_H,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, smul_neg]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.one_mul,
    Matrix.mul_one, hcab_sq, smul_neg, smul_smul, neg_neg]
  have htrig : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  calc
    ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • (1 : Matrix _ _ ℂ) +
        ((Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • (majorana n a * majorana n b) +
        (-(((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • (majorana n a * majorana n b)) +
          ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • (1 : Matrix _ _ ℂ))
      = ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
          (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • (1 : Matrix _ _ ℂ) := by
        rw [add_smul, mul_comm (Real.sin (θ / 2) : ℂ) (Real.cos (θ / 2) : ℂ)]
        abel
    _ = 1 := by rw [htrig, one_smul]

theorem adMatrix_matchgateGivens_majorana {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b)
    (θ : ℝ) (k : Fin (2 * n)) :
    adMatrix (matchgateGivens n a b θ) (majorana n k) =
      if k = a then (Real.cos θ : ℂ) • majorana n a - (Real.sin θ : ℂ) • majorana n b
      else if k = b then (Real.sin θ : ℂ) • majorana n a + (Real.cos θ : ℂ) • majorana n b
      else majorana n k := by
  have hcab_H : (majorana n a * majorana n b)ᴴ = -(majorana n a * majorana n b) := by
    rw [conjTranspose_mul, (isHermitian_majorana n a).eq, (isHermitian_majorana n b).eq,
      majorana_anticommute hab.symm]
  have hGH : (matchgateGivens n a b θ)ᴴ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Real.sin (θ / 2) : ℂ) • (majorana n a * majorana n b) := by
    rw [matchgateGivens, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_one, hcab_H, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      smul_neg, sub_eq_add_neg]
  have hcos_sq : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = (Real.cos θ : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← sq, ← sq]
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    exact_mod_cast (by linarith : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ)
  have hsin_dbl : (2 : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact_mod_cast h.symm
  have hcos_plus_sin : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  by_cases hka : k = a
  · subst hka
    simp only [↓reduceIte]
    rw [adMatrix_apply, hGH, matchgateGivens]
    have h1 : (majorana n k * majorana n b) * majorana n k = -majorana n b := by
      rw [Matrix.mul_assoc, majorana_anticommute hab.symm, Matrix.mul_neg, ← Matrix.mul_assoc,
        majorana_mul_self, Matrix.one_mul]
    have h2 : majorana n k * (majorana n k * majorana n b) = majorana n b := by
      rw [← Matrix.mul_assoc, majorana_mul_self, Matrix.one_mul]
    have h3 : majorana n b * (majorana n k * majorana n b) = -majorana n k := by
      rw [← Matrix.mul_assoc, majorana_anticommute hab.symm, Matrix.neg_mul, Matrix.mul_assoc,
        majorana_mul_self, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h1, h2,
      Matrix.neg_mul, h3, smul_neg, smul_smul, neg_neg]
    calc
      ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • majorana n k +
          -(((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • majorana n b) -
          (((Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • majorana n b +
            ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • majorana n k)
        = ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
            (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • majorana n k -
          ((2 : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • majorana n b := by
          rw [sub_smul, show (2 : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) =
            (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
            (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) by ring, add_smul]
          abel
      _ = (Real.cos θ : ℂ) • majorana n k - (Real.sin θ : ℂ) • majorana n b := by
          rw [hcos_sq, hsin_dbl]
  · by_cases hkb : k = b
    · subst hkb
      simp only [hka, ↓reduceIte]
      rw [adMatrix_apply, hGH, matchgateGivens]
      have h1 : (majorana n a * majorana n k) * majorana n k = majorana n a := by
        rw [Matrix.mul_assoc, majorana_mul_self, Matrix.mul_one]
      have h2 : majorana n k * (majorana n a * majorana n k) = -majorana n a := by
        rw [← Matrix.mul_assoc, majorana_anticommute hab.symm, Matrix.neg_mul, Matrix.mul_assoc,
          majorana_mul_self, Matrix.mul_one]
      have h3 : majorana n a * (majorana n a * majorana n k) = majorana n k := by
        rw [← Matrix.mul_assoc, majorana_mul_self, Matrix.one_mul]
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h1, h2, h3,
        smul_neg, smul_smul]
      calc
        ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • majorana n k +
            ((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • majorana n a -
            (-(((Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • majorana n a) +
              ((Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • majorana n k)
          = ((2 : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) • majorana n a +
            ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) -
              (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • majorana n k := by
            rw [sub_smul, show (2 : ℂ) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) =
              (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) +
              (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) by ring, add_smul]
            abel
        _ = (Real.sin θ : ℂ) • majorana n a + (Real.cos θ : ℂ) • majorana n k := by
            rw [hcos_sq, hsin_dbl]
    · simp only [hka, hkb, ↓reduceIte]
      rw [adMatrix_apply, hGH, matchgateGivens]
      have hcomm : (majorana n a * majorana n b) * majorana n k =
          majorana n k * (majorana n a * majorana n b) := by
        calc
          (majorana n a * majorana n b) * majorana n k
            = majorana n a * (majorana n b * majorana n k) := Matrix.mul_assoc _ _ _
          _ = majorana n a * (-(majorana n k * majorana n b)) := by
              rw [majorana_anticommute (Ne.symm hkb)]
          _ = -(majorana n a * majorana n k) * majorana n b := by
              rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.neg_mul]
          _ = -(-(majorana n k * majorana n a)) * majorana n b := by
              rw [majorana_anticommute (Ne.symm hka)]
          _ = majorana n k * (majorana n a * majorana n b) := by rw [neg_neg, Matrix.mul_assoc]
      have hGcomm : ((Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
          (Real.sin (θ / 2) : ℂ) • (majorana n a * majorana n b)) * majorana n k =
          majorana n k * ((Real.cos (θ / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
            (Real.sin (θ / 2) : ℂ) • (majorana n a * majorana n b)) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hcomm]
      have hGG' : matchgateGivens n a b θ * (matchgateGivens n a b θ)ᴴ = 1 :=
        (mem_unitaryGroup_iff).mp (matchgateGivens_mem_unitaryGroup hab θ)
      rw [hGcomm, Matrix.mul_assoc, ← matchgateGivens, ← hGH, hGG', Matrix.mul_one]

/-- Every quadratic-Majorana Givens rotation `G_{ab}(θ)` belongs to the matchgate group `MG_n`. -/
theorem matchgateGivens_mem_matchgateGroup {n : ℕ} {a b : Fin (2 * n)} (hab : a ≠ b) (θ : ℝ) :
    (⟨matchgateGivens n a b θ, matchgateGivens_mem_unitaryGroup hab θ⟩ :
      unitaryGroup (Fin n → Bool) ℂ) ∈ matchgateGroup n := by
  have hΩ_inv : (matchgateOmega n)ᴴ * matchgateOmega n = 1 :=
    (mem_unitaryGroup_iff').mp (matchgateOmega_mem_unitaryGroup n)
  have hΩ_c : ∀ k : Fin (2 * n),
      matchgateOmega n * (majorana n k)ᵀ = majorana n k * matchgateOmega n := fun k ↦ by
    have h := congrArg (· * matchgateOmega n) (matchgateOmega_conj_majorana_transpose n k)
    simpa only [Matrix.mul_assoc, hΩ_inv, Matrix.mul_one] using h
  have hΩT_cab : matchgateOmega n * (majorana n a * majorana n b)ᵀ =
      -(majorana n a * majorana n b) * matchgateOmega n := by
    calc
      matchgateOmega n * (majorana n a * majorana n b)ᵀ
        = (matchgateOmega n * (majorana n b)ᵀ) * (majorana n a)ᵀ := by
          rw [transpose_mul, Matrix.mul_assoc]
      _ = majorana n b * (matchgateOmega n * (majorana n a)ᵀ) := by
          rw [hΩ_c b, Matrix.mul_assoc]
      _ = (majorana n b * majorana n a) * matchgateOmega n := by
          rw [hΩ_c a, Matrix.mul_assoc]
      _ = -(majorana n a * majorana n b) * matchgateOmega n := by
          rw [majorana_anticommute hab.symm]
  have hΩ_pres : matchgateGivens n a b θ * matchgateOmega n * (matchgateGivens n a b θ)ᵀ =
      matchgateOmega n := by
    have hGT : matchgateOmega n * (matchgateGivens n a b θ)ᵀ =
        (matchgateGivens n a b θ)ᴴ * matchgateOmega n := by
      have hcab_H : (majorana n a * majorana n b)ᴴ = -(majorana n a * majorana n b) := by
        rw [conjTranspose_mul, (isHermitian_majorana n a).eq, (isHermitian_majorana n b).eq,
          majorana_anticommute hab.symm]
      rw [matchgateGivens, transpose_add, transpose_smul, transpose_smul, transpose_one,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hΩT_cab,
        conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hcab_H,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    have hGG' : matchgateGivens n a b θ * (matchgateGivens n a b θ)ᴴ = 1 :=
      (mem_unitaryGroup_iff).mp (matchgateGivens_mem_unitaryGroup hab θ)
    rw [Matrix.mul_assoc, hGT, ← Matrix.mul_assoc, hGG', Matrix.one_mul]
  have hrot : matchgateRot n (matchgateGivens n a b θ) = fun i j ↦
      if j = a then (if i = a then Real.cos θ else if i = b then -Real.sin θ else 0)
      else if j = b then (if i = a then Real.sin θ else if i = b then Real.cos θ else 0)
      else if i = j then 1 else 0 := by
    ext i j
    unfold matchgateRot
    rw [adMatrix_matchgateGivens_majorana hab θ j]
    have hpos : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    by_cases hja : j = a
    · subst hja
      simp only [↓reduceIte, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
        trace_majorana_mul]
      by_cases hia : i = j
      · subst hia
        simp only [↓reduceIte, hab, mul_zero, sub_zero, ← Complex.ofReal_ofNat,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        field_simp [hpos]
      · by_cases hib : i = b
        · subst hib
          simp only [hia, ↓reduceIte, mul_zero, zero_sub, Complex.neg_re, ← Complex.ofReal_ofNat,
            ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
          field_simp [hpos]
        · simp [hia, hib]
    · by_cases hjb : j = b
      · subst hjb
        simp only [hja, ↓reduceIte, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
          smul_eq_mul, trace_majorana_mul]
        by_cases hia : i = a
        · subst hia
          simp only [↓reduceIte, hab, mul_zero, add_zero, ← Complex.ofReal_ofNat,
            ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
          field_simp [hpos]
        · by_cases hib : i = j
          · subst hib
            simp only [hia, ↓reduceIte, mul_zero, zero_add, ← Complex.ofReal_ofNat,
              ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
            field_simp [hpos]
          · simp [hia, hib]
      · simp only [hja, hjb, ↓reduceIte, trace_majorana_mul]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
          exact inv_mul_cancel₀ hpos
        · simp [hij]
  have hpres : ∀ k, adMatrix (matchgateGivens n a b θ) (majorana n k) =
      ∑ i, (matchgateRot n (matchgateGivens n a b θ) i k : ℂ) • majorana n i := by
    intro k
    rw [adMatrix_matchgateGivens_majorana hab θ k, hrot]
    by_cases hka : k = a
    · subst hka
      simp only [↓reduceIte]
      rw [Finset.sum_eq_add k b hab (fun c _ hc ↦ by simp [hc.1, hc.2])
        (fun h ↦ (h (Finset.mem_univ k)).elim) (fun h ↦ (h (Finset.mem_univ b)).elim)]
      simp [hab.symm, sub_eq_add_neg]
    · by_cases hkb : k = b
      · subst hkb
        simp only [hka, ↓reduceIte]
        rw [Finset.sum_eq_add a k hab (fun c _ hc ↦ by simp [hc.1, hc.2])
          (fun h ↦ (h (Finset.mem_univ a)).elim) (fun h ↦ (h (Finset.mem_univ k)).elim)]
        simp [hab.symm]
      · simp only [hka, hkb, ↓reduceIte]
        rw [Finset.sum_eq_single k (fun c _ hc ↦ by simp [hc])
          (fun h ↦ (h (Finset.mem_univ k)).elim)]
        simp
  have hdet : (matchgateRot n (matchgateGivens n a b θ)).det = 1 := by
    let R := matchgateRot n (matchgateGivens n a b θ)
    rw [Matrix.det_apply]
    have hsupp : ∀ σ : Equiv.Perm (Fin (2 * n)),
        σ ≠ 1 → σ ≠ Equiv.swap a b →
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (2 * n), R (σ i) i = 0 := by
      intro σ h1 hswap
      have hzero : ∏ i : Fin (2 * n), R (σ i) i = 0 := by
        apply Finset.prod_eq_zero_iff.mpr
        by_cases hall : ∀ i : Fin (2 * n), i ≠ a → i ≠ b → σ i = i
        · have ha_mem : σ a = a ∨ σ a = b := by
            by_contra h
            push Not at h
            have hfix := hall (σ a) h.1 h.2
            exact h.1 (σ.injective hfix)
          rcases ha_mem with haa | hab'
          · have hbb : σ b = b := by
              by_contra hne
              have hne_a : σ b ≠ a := fun h ↦ hab.symm (σ.injective (h.trans haa.symm))
              have hfix := hall (σ b) hne_a hne
              exact hne (σ.injective hfix)
            exfalso
            apply h1
            apply Equiv.ext
            intro i
            by_cases hi1 : i = a
            · subst hi1; exact haa
            · by_cases hi2 : i = b
              · subst hi2; exact hbb
              · exact hall i hi1 hi2
          · have hba : σ b = a := by
              by_contra hne
              have hne_b : σ b ≠ b := fun h ↦ hab.symm (σ.injective (h.trans hab'.symm))
              have hfix := hall (σ b) hne hne_b
              exact hne_b (σ.injective hfix)
            exfalso
            apply hswap
            apply Equiv.ext
            intro i
            by_cases hi1 : i = a
            · subst hi1; simp [hab']
            · by_cases hi2 : i = b
              · subst hi2; simp [hba]
              · simp [hall i hi1 hi2, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        · push Not at hall
          obtain ⟨i, hia, hib, hne⟩ := hall
          refine ⟨i, Finset.mem_univ i, ?_⟩
          simp [R, hrot, hia, hib, hne]
      rw [hzero, smul_zero]
    have h1ne : (1 : Equiv.Perm (Fin (2 * n))) ≠ Equiv.swap a b := by
      intro h
      have := congr_fun (congrArg DFunLike.coe h) a
      simp [hab] at this
    change ∑ σ : Equiv.Perm (Fin (2 * n)),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (2 * n), R (σ i) i = 1
    rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin (2 * n))) (Equiv.swap a b) h1ne
      (fun σ _ hσ ↦ hsupp σ hσ.1 hσ.2) (fun h ↦ (h (Finset.mem_univ _)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hprod1 : ∏ i : Fin (2 * n), R ((1 : Equiv.Perm (Fin (2 * n))) i) i =
        Real.cos θ * Real.cos θ := by
      rw [Finset.prod_eq_mul a b hab (fun i _ hi ↦ by simp [R, hrot, hi.1, hi.2])
        (fun h ↦ (h (Finset.mem_univ a)).elim) (fun h ↦ (h (Finset.mem_univ b)).elim)]
      simp [R, hrot, hab.symm]
    have hprod2 : ∏ i : Fin (2 * n), R (Equiv.swap a b i) i = (-Real.sin θ) * Real.sin θ := by
      rw [Finset.prod_eq_mul a b hab (fun i _ hi ↦ by
        simp [R, hrot, hi.1, hi.2, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2])
        (fun h ↦ (h (Finset.mem_univ a)).elim) (fun h ↦ (h (Finset.mem_univ b)).elim)]
      simp [R, hrot, hab.symm]
    rw [hprod1, hprod2, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hab]
    simp only [Units.val_one, one_zsmul, Units.val_neg, neg_zsmul, one_zsmul, neg_mul, neg_neg]
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
  exact ⟨hΩ_pres, hpres, hdet⟩

end Papers.arxiv_2608_13528
