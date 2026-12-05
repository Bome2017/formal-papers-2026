module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunta Takahashi, Zhi Li, Beni Yoshida, "A
   No-Go Theorem for Order-Two Clifford Electric-Magnetic Duality", arXiv:2610.02097 (v2),
   https://arxiv.org/abs/2610.02097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02097.ExplicitExchange

/-!
# Order, Odd-`N` Realization, and Pauli Orbits of `explicitUem`

Establishes the exact quadratic conjugation law of `explicitUem ^ 2` (Fig. 7, L1216, L1607) and
proves:
- **Proposition 1** (`prop:order-2n`, L1203): `explicitUem` has projective order `2 * N`
  (`U_{em}^{2N} ∝ I` and `U_{em}^m ≁ I` for `0 < m < 2 * N` whenever `Lx, Ly, N ≥ 2`).
- **Odd-`N` order-two Clifford witness** (Sec. 3.2, L1249–1261, Eq. at L1251): when `Odd N`,
  `V := explicitUem ^ N` is a locality-preserving Clifford realization of the $\mathbb{Z}_N$
  $e$-$m$ exchange with `V^2 ∝ I` (and `V ≁ I` whenever `2 ≤ N`).
- **Proposition 3** (Appendix A, L1584, L1607): a local Pauli operator supported in a contractible
  box satisfies `U_{em}^2 P U_{em}^{-2} ∝ P` if and only if `P` is proportional to a product of
  toric code stabilizer generators, together with the `N = 2` period-four corollary (L1636–1638).
-/

public section

namespace Papers.arxiv_2610_02097

open Matrix WeylHeisenberg

section SquareAction

variable (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]

omit [NeZero N] in
/-- Exact composition `uemSympX ∘ uemSympZ`: acts as `I + G1 * G2ᵀ` on `X`-exponent vectors. -/
@[simp] theorem uemSympX_uemSympZ (x : Edge Lx Ly → ZMod N) :
    uemSympX Lx Ly N (uemSympZ Lx Ly N x) =
      x + G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x) := by
  ext e; rcases e with q | q
  · simp only [uemSympX_hEdge, uemSympZ_hEdge, uemSympZ_vEdge, Pi.add_apply, G1_mulVec_hEdge,
      G2_transpose_mulVec, sub_add_cancel, add_sub_cancel_right]
    ring
  · simp only [uemSympX_vEdge, uemSympZ_hEdge, uemSympZ_vEdge, Pi.add_apply, G1_mulVec_vEdge,
      G2_transpose_mulVec, sub_add_cancel, add_sub_cancel_right]
    ring

omit [NeZero N] in
/-- Exact composition `uemSympZ ∘ uemSympX`: acts as `I - G2 * G1ᵀ` on `Z`-exponent vectors. -/
@[simp] theorem uemSympZ_uemSympX (z : Edge Lx Ly → ZMod N) :
    uemSympZ Lx Ly N (uemSympX Lx Ly N z) =
      z - G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z) := by
  ext e; rcases e with q | q
  · simp only [uemSympZ_hEdge, uemSympX_hEdge, uemSympX_vEdge, Pi.sub_apply, G2_mulVec_hEdge,
      G1_transpose_mulVec, sub_add_cancel, add_sub_cancel_right]
    ring
  · simp only [uemSympZ_vEdge, uemSympX_hEdge, uemSympX_vEdge, Pi.sub_apply, G2_mulVec_vEdge,
      G1_transpose_mulVec, sub_add_cancel, add_sub_cancel_right]
    ring

private lemma uemSympX_dotProduct_uemSympZ (z x : Edge Lx Ly → ZMod N) :
    uemSympX Lx Ly N z ⬝ᵥ uemSympZ Lx Ly N x = -(x ⬝ᵥ z) := by
  have hsymp := (isClifford_explicitUem Lx Ly N).symplecticMap_preserves_symplecticForm
    (z, 0) (0, x)
  rw [explicitUem_symplecticMap, explicitUem_symplecticMap] at hsymp
  have hZ0 : uemSympZ Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
    ext e; rcases e with q | q <;> simp
  have hX0 : uemSympX Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
    ext e; rcases e with q | q <;> simp
  simp only [symplecticForm_def, hZ0, hX0, dotProduct_zero, sub_zero,
    zero_sub] at hsymp
  rw [dotProduct_comm z x] at hsymp
  exact neg_eq_iff_eq_neg.mp hsymp

/-- Exact conjugation action of `explicitUem ^ 2` on any `pauliZX z x` (exact phase `1`,
matching Fig. 7 at L1423, L1216, and L1607):
`U_{em}^2 Z(z) X(x) U_{em}^{-2} = Z(z - G2 G1ᵀ z) X(x + G1 G2ᵀ x)`. -/
theorem explicitUem_sq_conj_pauliZX (z x : Edge Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ 2) * pauliZX z x * ((explicitUem Lx Ly N).1 ^ 2)ᴴ =
      pauliZX (z - G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z))
        (x + G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x)) := by
  rw [sq, conjTranspose_mul]
  have hassoc :
      ((explicitUem Lx Ly N).1 * (explicitUem Lx Ly N).1) * pauliZX z x *
        ((explicitUem Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1ᴴ) =
      (explicitUem Lx Ly N).1 *
        ((explicitUem Lx Ly N).1 * pauliZX z x * (explicitUem Lx Ly N).1ᴴ) *
        (explicitUem Lx Ly N).1ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, explicitUem_conj_pauliZX_exact, mul_smul_comm, smul_mul_assoc,
    explicitUem_conj_pauliZX_exact, smul_smul, ← rootOfUnity_add,
    uemSympX_dotProduct_uemSympZ, add_neg_cancel, rootOfUnity_zero, one_smul,
    uemSympZ_uemSympX, uemSympX_uemSympZ]

/-- Exact conjugation action of `explicitUem ^ 2` on `quditX x`. -/
theorem explicitUem_sq_conj_quditX (x : Edge Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ 2) * quditX x * ((explicitUem Lx Ly N).1 ^ 2)ᴴ =
      quditX (x + G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x)) := by
  simpa [pauliZX_zero_left] using explicitUem_sq_conj_pauliZX Lx Ly N 0 x

/-- Exact conjugation action of `explicitUem ^ 2` on `quditZ z`. -/
theorem explicitUem_sq_conj_quditZ (z : Edge Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ 2) * quditZ z * ((explicitUem Lx Ly N).1 ^ 2)ᴴ =
      quditZ (z - G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z)) := by
  simpa [pauliZX_zero_right] using explicitUem_sq_conj_pauliZX Lx Ly N z 0

/-- Exact conjugation action of `explicitUem ^ (2 * k)` on any `pauliZX z x` (L1223). -/
theorem explicitUem_two_mul_pow_conj_pauliZX (k : ℕ) (z x : Edge Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ (2 * k)) * pauliZX z x * ((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ =
      pauliZX (z - (k : ZMod N) • (G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z)))
        (x + (k : ZMod N) • (G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, conjTranspose_mul]
    have hassoc :
        ((explicitUem Lx Ly N).1 ^ 2 * (explicitUem Lx Ly N).1 ^ (2 * k)) * pauliZX z x *
          (((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ * ((explicitUem Lx Ly N).1 ^ 2)ᴴ) =
        (explicitUem Lx Ly N).1 ^ 2 *
          ((explicitUem Lx Ly N).1 ^ (2 * k) * pauliZX z x * ((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ) *
          ((explicitUem Lx Ly N).1 ^ 2)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, ih, explicitUem_sq_conj_pauliZX]
    have h12 : (G1 Lx Ly N)ᵀ *ᵥ (G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z)) = 0 := by
      rw [Matrix.mulVec_mulVec, G1_transpose_mul_G2, Matrix.zero_mulVec]
    have h21 : (G2 Lx Ly N)ᵀ *ᵥ (G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x)) = 0 := by
      rw [Matrix.mulVec_mulVec, G2_transpose_mul_G1, Matrix.zero_mulVec]
    congr 1
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h12, smul_zero, sub_zero]
      ext e; simp [Nat.cast_add, add_smul]; ring
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, h21, smul_zero, add_zero]
      ext e; simp [Nat.cast_add, add_smul]; ring

/-- `explicitUem ^ (2 * k)` fixes every vertex stabilizer `starFamily a`. -/
theorem explicitUem_two_mul_pow_conj_starFamily (k : ℕ) (a : Coord Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ (2 * k)) * starFamily Lx Ly N a *
      ((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ = starFamily Lx Ly N a := by
  have h21 : (G2 Lx Ly N)ᵀ *ᵥ (G1 Lx Ly N *ᵥ a) = 0 := by
    rw [Matrix.mulVec_mulVec, G2_transpose_mul_G1, Matrix.zero_mulVec]
  rw [starFamily_def, explicitUem_two_mul_pow_conj_pauliZX, Matrix.mulVec_zero, Matrix.mulVec_zero,
    smul_zero, sub_zero, h21, Matrix.mulVec_zero, smul_zero, add_zero]

/-- `explicitUem ^ (2 * k)` fixes every plaquette stabilizer `plaqFamily b`. -/
theorem explicitUem_two_mul_pow_conj_plaqFamily (k : ℕ) (b : Coord Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ (2 * k)) * plaqFamily Lx Ly N b *
      ((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ = plaqFamily Lx Ly N b := by
  have h12 : (G1 Lx Ly N)ᵀ *ᵥ (-(G2 Lx Ly N *ᵥ b)) = 0 := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, G1_transpose_mul_G2, Matrix.zero_mulVec, neg_zero]
  rw [plaqFamily_def, explicitUem_two_mul_pow_conj_pauliZX, Matrix.mulVec_zero, Matrix.mulVec_zero,
    smul_zero, add_zero, h12, Matrix.mulVec_zero, smul_zero, sub_zero]

/-- `explicitUem ^ (2 * k + 1)` conjugates `starFamily a` to `plaqFamily a`. -/
theorem explicitUem_odd_pow_conj_starFamily (k : ℕ) (a : Coord Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ (2 * k + 1)) * starFamily Lx Ly N a *
      ((explicitUem Lx Ly N).1 ^ (2 * k + 1))ᴴ = plaqFamily Lx Ly N a := by
  rw [pow_succ', conjTranspose_mul]
  have hassoc :
      ((explicitUem Lx Ly N).1 * (explicitUem Lx Ly N).1 ^ (2 * k)) * starFamily Lx Ly N a *
        (((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ * (explicitUem Lx Ly N).1ᴴ) =
      (explicitUem Lx Ly N).1 *
        ((explicitUem Lx Ly N).1 ^ (2 * k) * starFamily Lx Ly N a *
          ((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ) *
        (explicitUem Lx Ly N).1ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, explicitUem_two_mul_pow_conj_starFamily, explicitUem_conj_starFamily]

/-- `explicitUem ^ (2 * k + 1)` conjugates `plaqFamily b` to `starFamily b`. -/
theorem explicitUem_odd_pow_conj_plaqFamily (k : ℕ) (b : Coord Lx Ly → ZMod N) :
    ((explicitUem Lx Ly N).1 ^ (2 * k + 1)) * plaqFamily Lx Ly N b *
      ((explicitUem Lx Ly N).1 ^ (2 * k + 1))ᴴ = starFamily Lx Ly N b := by
  rw [pow_succ', conjTranspose_mul]
  have hassoc :
      ((explicitUem Lx Ly N).1 * (explicitUem Lx Ly N).1 ^ (2 * k)) * plaqFamily Lx Ly N b *
        (((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ * (explicitUem Lx Ly N).1ᴴ) =
      (explicitUem Lx Ly N).1 *
        ((explicitUem Lx Ly N).1 ^ (2 * k) * plaqFamily Lx Ly N b *
          ((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ) *
        (explicitUem Lx Ly N).1ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, explicitUem_two_mul_pow_conj_plaqFamily, explicitUem_conj_plaqFamily]

/-- `explicitUem ^ (2 * N)` is proportional to the identity for all `Lx, Ly, N ≥ 1`. -/
theorem explicitUem_pow_two_mul_N_proportional :
    IsProportionalToId ((explicitUem Lx Ly N).1 ^ (2 * N)) := by
  have hcoe : ((explicitUem Lx Ly N ^ (2 * N)).1) = (explicitUem Lx Ly N).1 ^ (2 * N) := by simp
  rw [← hcoe, isProportionalToId_iff_conj_single]
  intro e
  rw [hcoe]
  constructor
  · rw [explicitUem_two_mul_pow_conj_pauliZX]; simp
  · rw [explicitUem_two_mul_pow_conj_pauliZX]; simp

/-- **Proposition 1** (`prop:order-2n`, L1203): the explicit Clifford exchange `explicitUem` has
projective order `2 * N` (`U_{em}^{2N} ∝ I`, and `U_{em}^m ≁ I` for `0 < m < 2 * N` on any torus
with `Lx ≥ 2`, `Ly ≥ 2`, `N ≥ 2`). -/
theorem proposition_1_order_2N (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hN : 2 ≤ N) :
    IsProportionalToId ((explicitUem Lx Ly N).1 ^ (2 * N)) ∧
      ∀ m : ℕ, 0 < m → m < 2 * N → ¬ IsProportionalToId ((explicitUem Lx Ly N).1 ^ m) := by
  refine ⟨explicitUem_pow_two_mul_N_proportional Lx Ly N, fun m hm0 hmN hprop ↦ ?_⟩
  have h1ne0 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have h1x : (1 : ZMod Lx) ≠ 0 := by
    have : Fact (1 < Lx) := ⟨by omega⟩
    exact one_ne_zero
  have h1y : (1 : ZMod Ly) ≠ 0 := by
    have : Fact (1 < Ly) := ⟨by omega⟩
    exact one_ne_zero
  have hcoe : ((explicitUem Lx Ly N ^ m).1) = (explicitUem Lx Ly N).1 ^ m := by simp
  rw [← hcoe, isProportionalToId_iff_conj_single] at hprop
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega] at hprop
    have hX := (hprop (hEdge (0, 0))).2
    have hcoe2 : ((explicitUem Lx Ly N ^ (2 * k)).1) = (explicitUem Lx Ly N).1 ^ (2 * k) := by simp
    rw [hcoe2, explicitUem_two_mul_pow_conj_pauliZX] at hX
    have hinj := pauliZX_injective_up_to_phase _ _ _ _
      ((one_smul ℂ _).trans (hX.trans (one_smul ℂ _).symm)) one_ne_zero
    have hcoord := congrFun hinj.2.2 (hEdge (0, 0))
    have hG2_00 : ((G2 Lx Ly N)ᵀ *ᵥ (Pi.single (hEdge (0, 0)) (1 : ZMod N))) (0, 0) = 1 := by
      simp [G2_transpose_mulVec, h1y]
    have hG2_10 : ((G2 Lx Ly N)ᵀ *ᵥ (Pi.single (hEdge (0, 0)) (1 : ZMod N))) (1, 0) = 0 := by
      simp [G2_transpose_mulVec, h1x]
    have hG1_00 : (G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ (Pi.single (hEdge (0, 0)) (1 : ZMod N))))
        (hEdge (0, 0)) = 1 := by
      rw [G1_mulVec_hEdge]; simp [hG2_00, hG2_10]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hG1_00, mul_one, add_eq_left] at hcoord
    have hk_val : ((k : ZMod N)).val = k := ZMod.val_natCast_of_lt (by omega)
    have : k = 0 := by rw [← hk_val, hcoord, ZMod.val_zero]
    omega
  · have hA : ((explicitUem Lx Ly N).1 ^ (2 * k + 1)) * starFamily Lx Ly N (Pi.single (0, 0) 1) *
        ((explicitUem Lx Ly N).1 ^ (2 * k + 1))ᴴ = starFamily Lx Ly N (Pi.single (0, 0) 1) := by
      obtain ⟨c, hc⟩ := (isProportionalToId_def ((explicitUem Lx Ly N).1 ^ (2 * k + 1))).mp (by
        rw [← hcoe, isProportionalToId_iff_conj_single]; exact hprop)
      have hU : (explicitUem Lx Ly N).1 ^ (2 * k + 1) *
          ((explicitUem Lx Ly N).1 ^ (2 * k + 1))ᴴ = 1 := by
        rw [← hcoe, ← star_eq_conjTranspose]
        exact mem_unitaryGroup_iff.mp (explicitUem Lx Ly N ^ (2 * k + 1)).2
      rw [hc] at hU ⊢
      have hcc : star c * c = 1 := by
        have h1 : (star c * c) • (1 : Matrix (Edge Lx Ly → ZMod N)
            (Edge Lx Ly → ZMod N) ℂ) = 1 := by
          simpa [conjTranspose_smul, smul_smul, mul_comm] using hU
        have := congrFun (congrFun h1 0) 0
        simpa using this
      calc (c • (1 : Matrix _ _ ℂ)) * starFamily Lx Ly N (Pi.single (0, 0) 1) *
              (c • (1 : Matrix _ _ ℂ))ᴴ
          = (star c * c) • starFamily Lx Ly N (Pi.single (0, 0) 1) := by
            simp [conjTranspose_smul, smul_smul]
        _ = starFamily Lx Ly N (Pi.single (0, 0) 1) := by rw [hcc, one_smul]
    rw [explicitUem_odd_pow_conj_starFamily, plaqFamily_def, starFamily_def] at hA
    have hinj := pauliZX_injective_up_to_phase _ _ _ _
      ((one_smul ℂ _).trans (hA.trans (one_smul ℂ _).symm)) one_ne_zero
    have hcoord := congrFun hinj.2.2 (hEdge (0, 0))
    simp [G1_mulVec_hEdge, h1x, h1ne0.symm] at hcoord

/-! ## Odd-`N` Order-Two Clifford Realization (Section 3.2, L1249–1261) -/

/-- For odd `N`, `V := explicitUem ^ N` is an order-two locality-preserving Clifford realization
of the $\mathbb{Z}_N$ $e$-$m$ exchange (Sec. 3.2, L1251). -/
noncomputable def oddNOrderTwoClifford : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  (explicitUem Lx Ly N) ^ N

/-- Definitional formula for `oddNOrderTwoClifford`. -/
theorem oddNOrderTwoClifford_def :
    oddNOrderTwoClifford Lx Ly N = (explicitUem Lx Ly N) ^ N := by rfl

/-- When `Odd N`, `V = explicitUem ^ N` is a diagonal and general $\mathbb{Z}_N$ $e$-$m$ exchange
Clifford unitary (range `N * 6`) satisfying `V^2 ∝ I` (Sec. 3.2, L1249–1261). -/
theorem odd_N_order_two_clifford_realization (hN : Odd N) :
    IsDiagonalZNEMExchange (N * 6) (oddNOrderTwoClifford Lx Ly N) ∧
      IsZNEMSymmetry (N * 6) (oddNOrderTwoClifford Lx Ly N) ∧
      IsProportionalToId ((oddNOrderTwoClifford Lx Ly N).1 ^ 2) := by
  obtain ⟨k, rfl⟩ := hN
  have hloc : IsLocalClifford ((2 * k + 1) * 6) (oddNOrderTwoClifford Lx Ly (2 * k + 1)) := by
    rw [oddNOrderTwoClifford_def]
    exact (isLocalClifford_explicitUem Lx Ly (2 * k + 1)).pow (2 * k + 1)
  have hA (a : Coord Lx Ly → ZMod (2 * k + 1)) :
      (oddNOrderTwoClifford Lx Ly (2 * k + 1)).1 * starFamily Lx Ly (2 * k + 1) a *
        (oddNOrderTwoClifford Lx Ly (2 * k + 1)).1ᴴ = plaqFamily Lx Ly (2 * k + 1) a := by
    rw [oddNOrderTwoClifford_def]
    simpa using explicitUem_odd_pow_conj_starFamily Lx Ly (2 * k + 1) k a
  have hB (b : Coord Lx Ly → ZMod (2 * k + 1)) :
      (oddNOrderTwoClifford Lx Ly (2 * k + 1)).1 * plaqFamily Lx Ly (2 * k + 1) b *
        (oddNOrderTwoClifford Lx Ly (2 * k + 1)).1ᴴ = starFamily Lx Ly (2 * k + 1) b := by
    rw [oddNOrderTwoClifford_def]
    simpa using explicitUem_odd_pow_conj_plaqFamily Lx Ly (2 * k + 1) k b
  refine ⟨⟨hloc, fun v ↦ by simpa [starFamily_single, plaqFamily_single] using hA (Pi.single v 1),
      fun v ↦ by simpa [starFamily_single, plaqFamily_single] using hB (Pi.single v 1)⟩, ?_, ?_⟩
  · rw [isZNEMSymmetry_def]
    refine ⟨hloc, 1, 1, 1, 1, one_mul 1, one_mul 1, one_mul 1, one_mul 1, ?_, ?_, ?_, ?_,
      by simp, by simp, fun a ↦ by simpa using hA a, fun b ↦ by simpa using hB b⟩ <;>
    · rw [isLocalOpMap_def]; intro p q hne
      have hpq : p = q := by by_contra hc; exact hne (Matrix.one_apply_ne hc)
      subst hpq; simp
  · rw [oddNOrderTwoClifford_def, SubmonoidClass.coe_pow, ← pow_mul,
      show (2 * k + 1) * 2 = 2 * (2 * k + 1) by omega]
    exact explicitUem_pow_two_mul_N_proportional Lx Ly (2 * k + 1)

/-- When `Odd N` and `2 ≤ N` (i.e. odd `N ≥ 3`), `oddNOrderTwoClifford` is nontrivial
(`V ≁ I`) on every `Lx × Ly` torus (`Lx, Ly ≥ 1`), so `V` has exact projective order `2`
(Sec. 3.2, L1260). -/
theorem oddNOrderTwoClifford_not_proportional (hN : Odd N) (hN2 : 2 ≤ N) :
    ¬ IsProportionalToId (oddNOrderTwoClifford Lx Ly N).1 := by
  intro hprop
  obtain ⟨k, hk⟩ := hN
  rw [oddNOrderTwoClifford_def, SubmonoidClass.coe_pow] at hprop
  have h1ne0 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have hX : ((explicitUem Lx Ly N).1 ^ N) * pauliZX 0 (Pi.single (hEdge (0, 0)) (1 : ZMod N)) *
      ((explicitUem Lx Ly N).1 ^ N)ᴴ = pauliZX 0 (Pi.single (hEdge (0, 0)) (1 : ZMod N)) := by
    have hcoe : ((explicitUem Lx Ly N ^ N).1) = (explicitUem Lx Ly N).1 ^ N := by simp
    rw [← hcoe] at hprop ⊢
    exact ((isProportionalToId_iff_conj_single (explicitUem Lx Ly N ^ N)).mp hprop
      (hEdge (0, 0))).2
  have hpow : (explicitUem Lx Ly N).1 ^ N =
      (explicitUem Lx Ly N).1 * (explicitUem Lx Ly N).1 ^ (2 * k) := by
    rw [← pow_succ']
    exact congrArg ((explicitUem Lx Ly N).1 ^ ·) hk
  rw [hpow, conjTranspose_mul] at hX
  have hassoc :
      ((explicitUem Lx Ly N).1 * (explicitUem Lx Ly N).1 ^ (2 * k)) *
          pauliZX 0 (Pi.single (hEdge (0, 0)) (1 : ZMod N)) *
          (((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ * (explicitUem Lx Ly N).1ᴴ) =
        (explicitUem Lx Ly N).1 *
          ((explicitUem Lx Ly N).1 ^ (2 * k) *
            pauliZX 0 (Pi.single (hEdge (0, 0)) (1 : ZMod N)) *
            ((explicitUem Lx Ly N).1 ^ (2 * k))ᴴ) *
          (explicitUem Lx Ly N).1ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, explicitUem_two_mul_pow_conj_pauliZX, Matrix.mulVec_zero, Matrix.mulVec_zero,
    smul_zero, sub_zero, explicitUem_conj_pauliZX_exact, dotProduct_zero, rootOfUnity_zero,
    one_smul] at hX
  have hX0 : uemSympX Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
    ext e; rcases e with q | q <;> simp
  rw [hX0] at hX
  have hinj := pauliZX_injective_up_to_phase _ _ _ _
    ((one_smul ℂ _).trans (hX.trans (one_smul ℂ _).symm)) one_ne_zero
  have hcoord := congrFun hinj.2.2 (hEdge (0, 0))
  simp only [Pi.zero_apply, Pi.single_eq_same] at hcoord
  exact h1ne0 hcoord.symm

/-! ## Proposition 3 (Appendix A, L1584): Local Pauli Operators Fixed by `explicitUem ^ 2` -/

omit [NeZero N] in
private lemma G1t_outside_box_zero (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    {z : Edge Lx Ly → ZMod N} (hsuppZ : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → z e = 0) :
    ((G1 Lx Ly N)ᵀ *ᵥ z) (↑(x₁ + 1), ↑(y₁ + 1)) = 0 := by
  have hx1 : ((↑(x₁ + 1) : ZMod Lx)).val = x₁ + 1 := ZMod.val_natCast_of_lt hxL
  have hx0 : ((↑(x₁ + 1) : ZMod Lx) - 1).val = x₁ := by
    have : (↑(x₁ + 1) : ZMod Lx) - 1 = (↑x₁ : ZMod Lx) := by push_cast; ring
    rw [this, ZMod.val_natCast_of_lt (by omega)]
  have h1 : z (hEdge (↑(x₁ + 1), ↑(y₁ + 1))) = 0 := hsuppZ _ fun h ↦ by
    rw [inEdgeBox_hEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  have h2 : z (vEdge (↑(x₁ + 1), ↑(y₁ + 1))) = 0 := hsuppZ _ fun h ↦ by
    rw [inEdgeBox_vEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  have h3 : z (hEdge ((↑(x₁ + 1) : ZMod Lx) - 1, ↑(y₁ + 1))) = 0 := hsuppZ _ fun h ↦ by
    rw [inEdgeBox_hEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  have h4 : z (vEdge (↑(x₁ + 1), (↑(y₁ + 1) : ZMod Ly) - 1)) = 0 := hsuppZ _ fun h ↦ by
    rw [inEdgeBox_vEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  rw [G1_transpose_mulVec, h1, h2, h3, h4]; ring

omit [NeZero N] in
private lemma G2t_outside_box_zero (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    {x : Edge Lx Ly → ZMod N} (hsuppX : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x e = 0) :
    ((G2 Lx Ly N)ᵀ *ᵥ x) (↑(x₁ + 1), ↑(y₁ + 1)) = 0 := by
  have hx1 : ((↑(x₁ + 1) : ZMod Lx)).val = x₁ + 1 := ZMod.val_natCast_of_lt hxL
  have hy1 : ((↑(y₁ + 1) : ZMod Ly)).val = y₁ + 1 := ZMod.val_natCast_of_lt hyL
  have h1 : x (hEdge (↑(x₁ + 1), ↑(y₁ + 1))) = 0 := hsuppX _ fun h ↦ by
    rw [inEdgeBox_hEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  have h2 : x (vEdge ((↑(x₁ + 1) : ZMod Lx) + 1, ↑(y₁ + 1))) = 0 := hsuppX _ fun h ↦ by
    rw [inEdgeBox_vEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  have h3 : x (hEdge (↑(x₁ + 1), (↑(y₁ + 1) : ZMod Ly) + 1)) = 0 := hsuppX _ fun h ↦ by
    rw [inEdgeBox_hEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  have h4 : x (vEdge (↑(x₁ + 1), ↑(y₁ + 1))) = 0 := hsuppX _ fun h ↦ by
    rw [inEdgeBox_vEdge_iff x₀ x₁ y₀ y₁ (by omega) (by omega)] at h; dsimp at h; omega
  rw [G2_transpose_mulVec, h1, h2, h3, h4]; ring

/-- **Proposition 3** (Appendix A, L1584, L1607): a local Pauli operator `pauliZX z x` supported
inside a contractible box `inEdgeBox x₀ x₁ y₀ y₁` (`x₁ + 1 < Lx`, `y₁ + 1 < Ly`) satisfies
`U_{em}^2 P U_{em}^{-2} ∝ P` if and only if `P` is proportional to a product of toric code
stabilizers `plaqFamilyPos s * starFamily r`. -/
theorem proposition_3_local_pauli_fixed_by_Uem_sq (x₀ x₁ y₀ y₁ : ℕ)
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    {z x : Edge Lx Ly → ZMod N}
    (hsuppZ : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → z e = 0)
    (hsuppX : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x e = 0) :
    UpToPhase (((explicitUem Lx Ly N).1 ^ 2) * pauliZX z x * ((explicitUem Lx Ly N).1 ^ 2)ᴴ)
        (pauliZX z x) ↔
      ∃ r s : Coord Lx Ly → ZMod N,
        UpToPhase (pauliZX z x) (plaqFamilyPos Lx Ly N s * starFamily Lx Ly N r) := by
  constructor
  · intro hfix
    rw [explicitUem_sq_conj_pauliZX, upToPhase_def] at hfix
    obtain ⟨c, _, hceq⟩ := hfix
    have hinj := pauliZX_injective_up_to_phase _ _ z x ((one_smul ℂ _).trans hceq) one_ne_zero
    have hkerZ : G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z) = 0 := sub_eq_self.mp hinj.2.1
    have hkerX : G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x) = 0 := add_eq_left.mp hinj.2.2
    have hG1t : (G1 Lx Ly N)ᵀ *ᵥ z = 0 :=
      eq_zero_of_G2_mulVec_eq_zero_of_exists_zero Lx Ly N hkerZ
        ⟨(↑(x₁ + 1), ↑(y₁ + 1)), G1t_outside_box_zero Lx Ly N x₀ x₁ y₀ y₁ hxL hyL hsuppZ⟩
    have hG2t : (G2 Lx Ly N)ᵀ *ᵥ x = 0 :=
      eq_zero_of_G1_mulVec_eq_zero_of_exists_zero Lx Ly N hkerX
        ⟨(↑(x₁ + 1), ↑(y₁ + 1)), G2t_outside_box_zero Lx Ly N x₀ x₁ y₀ y₁ hxL hyL hsuppX⟩
    have hcomm := (pauliZX_commute_stabilizers_iff z x).mpr ⟨hG1t, hG2t⟩
    obtain ⟨⟨r, s⟩, ⟨_, _, heq⟩, _⟩ :=
      local_stabilizer_decomposition_box x₀ x₁ y₀ y₁ hxL hyL hsuppZ hsuppX hcomm.1 hcomm.2
    exact ⟨r, s, heq ▸ UpToPhase.refl _⟩
  · rintro ⟨r, s, hstab⟩
    rw [upToPhase_def] at hstab
    obtain ⟨c, _, hceq⟩ := hstab
    rw [hceq, mul_smul_comm, smul_mul_assoc]
    have hfix_prod :
        ((explicitUem Lx Ly N).1 ^ 2) * (plaqFamilyPos Lx Ly N s * starFamily Lx Ly N r) *
          ((explicitUem Lx Ly N).1 ^ 2)ᴴ =
        plaqFamilyPos Lx Ly N s * starFamily Lx Ly N r := by
      have hU : ((explicitUem Lx Ly N).1 ^ 2)ᴴ * ((explicitUem Lx Ly N).1 ^ 2) = 1 := by
        have hcoe : ((explicitUem Lx Ly N ^ 2).1) = (explicitUem Lx Ly N).1 ^ 2 := by simp
        rw [← hcoe, ← star_eq_conjTranspose]
        exact mem_unitaryGroup_iff'.mp (explicitUem Lx Ly N ^ 2).2
      have hB : ((explicitUem Lx Ly N).1 ^ 2) * plaqFamilyPos Lx Ly N s *
          ((explicitUem Lx Ly N).1 ^ 2)ᴴ = plaqFamilyPos Lx Ly N s := by
        have h := explicitUem_two_mul_pow_conj_plaqFamily Lx Ly N 1 (-s)
        rwa [mul_one, plaqFamily_eq_plaqFamilyPos_neg, neg_neg] at h
      have hA : ((explicitUem Lx Ly N).1 ^ 2) * starFamily Lx Ly N r *
          ((explicitUem Lx Ly N).1 ^ 2)ᴴ = starFamily Lx Ly N r :=
        explicitUem_two_mul_pow_conj_starFamily Lx Ly N 1 r
      calc ((explicitUem Lx Ly N).1 ^ 2) * (plaqFamilyPos Lx Ly N s * starFamily Lx Ly N r) *
              ((explicitUem Lx Ly N).1 ^ 2)ᴴ
          = (((explicitUem Lx Ly N).1 ^ 2) * plaqFamilyPos Lx Ly N s *
              ((explicitUem Lx Ly N).1 ^ 2)ᴴ) *
            (((explicitUem Lx Ly N).1 ^ 2) * starFamily Lx Ly N r *
              ((explicitUem Lx Ly N).1 ^ 2)ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ((explicitUem Lx Ly N).1 ^ 2)ᴴ ((explicitUem Lx Ly N).1 ^ 2),
              hU, Matrix.one_mul]
        _ = plaqFamilyPos Lx Ly N s * starFamily Lx Ly N r := by rw [hB, hA]
    rw [hfix_prod]
    exact UpToPhase.refl _

/-- Appendix A (`N = 2` remark, L1636–1638): for `N = 2`, every local Pauli operator not
proportional to a stabilizer product has exact projective period `4` under conjugation by
`explicitUem`. -/
theorem appendix_A_Z2_local_pauli_period_four (x₀ x₁ y₀ y₁ : ℕ)
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    {z x : Edge Lx Ly → ZMod 2}
    (hsuppZ : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → z e = 0)
    (hsuppX : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x e = 0)
    (hnotStab : ¬ ∃ r s : Coord Lx Ly → ZMod 2,
      UpToPhase (pauliZX z x) (plaqFamilyPos Lx Ly 2 s * starFamily Lx Ly 2 r)) :
    UpToPhase (((explicitUem Lx Ly 2).1 ^ 4) * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ 4)ᴴ)
        (pauliZX z x) ∧
      ∀ k : ℕ, 0 < k → k < 4 →
        ¬ UpToPhase (((explicitUem Lx Ly 2).1 ^ k) * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ k)ᴴ)
          (pauliZX z x) := by
  have h4 : ((explicitUem Lx Ly 2).1 ^ 4) * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ 4)ᴴ =
      pauliZX z x := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, explicitUem_two_mul_pow_conj_pauliZX]
    simp [show (2 : ZMod 2) = 0 from rfl]
  refine ⟨by rw [h4]; exact UpToPhase.refl _, fun k hk0 hk4 hfix ↦ ?_⟩
  have h2_not : ¬ UpToPhase
      (((explicitUem Lx Ly 2).1 ^ 2) * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ 2)ᴴ)
      (pauliZX z x) :=
    fun h ↦ hnotStab ((proposition_3_local_pauli_fixed_by_Uem_sq Lx Ly 2 x₀ x₁ y₀ y₁ hxL hyL
      hsuppZ hsuppX).mp h)
  have hconj_twice (m : ℕ)
      (hm : UpToPhase (((explicitUem Lx Ly 2).1 ^ m) * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ m)ᴴ)
        (pauliZX z x)) :
      UpToPhase (((explicitUem Lx Ly 2).1 ^ (2 * m)) * pauliZX z x *
        ((explicitUem Lx Ly 2).1 ^ (2 * m))ᴴ) (pauliZX z x) := by
    rw [show 2 * m = m + m by omega, pow_add, conjTranspose_mul]
    have hassoc :
        ((explicitUem Lx Ly 2).1 ^ m * (explicitUem Lx Ly 2).1 ^ m) * pauliZX z x *
          (((explicitUem Lx Ly 2).1 ^ m)ᴴ * ((explicitUem Lx Ly 2).1 ^ m)ᴴ) =
        (explicitUem Lx Ly 2).1 ^ m *
          ((explicitUem Lx Ly 2).1 ^ m * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ m)ᴴ) *
          ((explicitUem Lx Ly 2).1 ^ m)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    exact (hm.conj _).trans hm
  interval_cases k
  · exact h2_not (hconj_twice 1 hfix)
  · exact h2_not hfix
  · have h6 := hconj_twice 3 hfix
    have h6_eq : ((explicitUem Lx Ly 2).1 ^ 6) * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ 6)ᴴ =
        ((explicitUem Lx Ly 2).1 ^ 2) * pauliZX z x * ((explicitUem Lx Ly 2).1 ^ 2)ᴴ := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, explicitUem_two_mul_pow_conj_pauliZX,
        explicitUem_sq_conj_pauliZX]
      simp [show (3 : ZMod 2) = 1 from rfl]
    exact h2_not (h6_eq ▸ h6)

end SquareAction

end Papers.arxiv_2610_02097
