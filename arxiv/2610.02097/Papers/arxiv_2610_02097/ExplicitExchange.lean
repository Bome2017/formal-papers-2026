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

public import Papers.arxiv_2610_02097.ToricCode

import Mathlib.Tactic.Ring

/-!
# Explicit Microscopic $e$-$m$ Exchange Circuit $U_{em}$

Constructive depth-3 local Clifford circuit `explicitUem` for the $\mathbb{Z}_N$ and $\mathbb{Z}_2$
toric codes (L258 and L1177 of arXiv:2610.02097v2), its exact stabilizer-exchange and
quadratic-conjugation laws (L1190, L1216, and L1607), Proposition 1 (projective order `2 * N`),
the odd-`N` order-2 Clifford realization, and Proposition 3 (Appendix A characterization of local
Pauli operators fixed up to phase by `explicitUem ^ 2`).
-/

public section

namespace Papers.arxiv_2610_02097

open Matrix WeylHeisenberg

/-! ## 1. Weight-2 Pauli generators `P1`, `P2`, `P3` and commuting layers -/

section Generators

variable (Lx Ly N : ℕ)

/-- `Z`-exponent vector of `P_1(p) = Z_{h_p}^{-1} X_{v_{p + (1, 0)}}` (L1167). -/
def p1VecZ (p : Coord Lx Ly) : Edge Lx Ly → ZMod N := -Pi.single (hEdge p) 1

/-- `X`-exponent vector of `P_1(p) = Z_{h_p}^{-1} X_{v_{p + (1, 0)}}` (L1167). -/
def p1VecX (p : Coord Lx Ly) : Edge Lx Ly → ZMod N := Pi.single (vEdge (p.1 + 1, p.2)) 1

/-- `Z`-exponent vector of `P_2(p) = (X Z^{-1})_{h_{p + (0, 1)}} (X Z)_{v_{p + (1, 0)}}`. -/
def p2VecZ (p : Coord Lx Ly) : Edge Lx Ly → ZMod N :=
  -Pi.single (hEdge (p.1, p.2 + 1)) 1 + Pi.single (vEdge (p.1 + 1, p.2)) 1

/-- `X`-exponent vector of `P_2(p) = (X Z^{-1})_{h_{p + (0, 1)}} (X Z)_{v_{p + (1, 0)}}`. -/
def p2VecX (p : Coord Lx Ly) : Edge Lx Ly → ZMod N :=
  Pi.single (hEdge (p.1, p.2 + 1)) 1 + Pi.single (vEdge (p.1 + 1, p.2)) 1

/-- `Z`-exponent vector of `P_3(p) = Z_{v_p} X_{h_{p + (0, 1)}}` (L1167). -/
def p3VecZ (p : Coord Lx Ly) : Edge Lx Ly → ZMod N := Pi.single (vEdge p) 1

/-- `X`-exponent vector of `P_3(p) = Z_{v_p} X_{h_{p + (0, 1)}}` (L1167). -/
def p3VecX (p : Coord Lx Ly) : Edge Lx Ly → ZMod N := Pi.single (hEdge (p.1, p.2 + 1)) 1

/-- Definitional formula for `p1VecZ`. -/
theorem p1VecZ_def (p : Coord Lx Ly) :
    p1VecZ Lx Ly N p = -Pi.single (hEdge p) 1 := by rfl

/-- Definitional formula for `p1VecX`. -/
theorem p1VecX_def (p : Coord Lx Ly) :
    p1VecX Lx Ly N p = Pi.single (vEdge (p.1 + 1, p.2)) 1 := by rfl

/-- Definitional formula for `p2VecZ`. -/
theorem p2VecZ_def (p : Coord Lx Ly) :
    p2VecZ Lx Ly N p =
      -Pi.single (hEdge (p.1, p.2 + 1)) 1 + Pi.single (vEdge (p.1 + 1, p.2)) 1 := by rfl

/-- Definitional formula for `p2VecX`. -/
theorem p2VecX_def (p : Coord Lx Ly) :
    p2VecX Lx Ly N p =
      Pi.single (hEdge (p.1, p.2 + 1)) 1 + Pi.single (vEdge (p.1 + 1, p.2)) 1 := by rfl

/-- Definitional formula for `p3VecZ`. -/
theorem p3VecZ_def (p : Coord Lx Ly) :
    p3VecZ Lx Ly N p = Pi.single (vEdge p) 1 := by rfl

/-- Definitional formula for `p3VecX`. -/
theorem p3VecX_def (p : Coord Lx Ly) :
    p3VecX Lx Ly N p = Pi.single (hEdge (p.1, p.2 + 1)) 1 := by rfl

@[simp] theorem p1VecZ_dotProduct_p1VecX [NeZero Lx] [NeZero Ly] (p q : Coord Lx Ly) :
    p1VecZ Lx Ly N p ⬝ᵥ p1VecX Lx Ly N q = 0 := by
  simp [p1VecZ_def, p1VecX_def]

@[simp] theorem p1VecX_dotProduct_p1VecZ [NeZero Lx] [NeZero Ly] (p q : Coord Lx Ly) :
    p1VecX Lx Ly N p ⬝ᵥ p1VecZ Lx Ly N q = 0 := by
  rw [dotProduct_comm, p1VecZ_dotProduct_p1VecX]

@[simp] theorem p2VecZ_dotProduct_p2VecX [NeZero Lx] [NeZero Ly] (p q : Coord Lx Ly) :
    p2VecZ Lx Ly N p ⬝ᵥ p2VecX Lx Ly N q = 0 := by
  rw [p2VecZ_def, p2VecX_def]
  by_cases hpq : p = q
  · subst hpq; simp
  · have h1 : (p.1, p.2 + 1) ≠ (q.1, q.2 + 1) := fun h ↦ hpq (Prod.ext
      (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2))
    have h2 : (p.1 + 1, p.2) ≠ (q.1 + 1, q.2) := fun h ↦ hpq (Prod.ext
      (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    simp [h1, h2]

@[simp] theorem p2VecX_dotProduct_p2VecZ [NeZero Lx] [NeZero Ly] (p q : Coord Lx Ly) :
    p2VecX Lx Ly N p ⬝ᵥ p2VecZ Lx Ly N q = 0 := by
  rw [dotProduct_comm, p2VecZ_dotProduct_p2VecX]

@[simp] theorem p3VecZ_dotProduct_p3VecX [NeZero Lx] [NeZero Ly] (p q : Coord Lx Ly) :
    p3VecZ Lx Ly N p ⬝ᵥ p3VecX Lx Ly N q = 0 := by
  simp [p3VecZ_def, p3VecX_def]

@[simp] theorem p3VecX_dotProduct_p3VecZ [NeZero Lx] [NeZero Ly] (p q : Coord Lx Ly) :
    p3VecX Lx Ly N p ⬝ᵥ p3VecZ Lx Ly N q = 0 := by
  rw [dotProduct_comm, p3VecZ_dotProduct_p3VecX]

variable [NeZero Lx] [NeZero Ly] [NeZero N]

/-- First weight-2 Pauli generator `P_1(p) = Z_{h_p}^{-1} X_{v_{p + (1, 0)}}` (L1167). -/
noncomputable def P1Op (p : Coord Lx Ly) : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  pauliZXUnitary (p1VecZ Lx Ly N p) (p1VecX Lx Ly N p)

/-- Second weight-2 Pauli generator
`P_2(p) = (X Z^{-1})_{h_{p + (0, 1)}} (X Z)_{v_{p + (1, 0)}}` (L1167). -/
noncomputable def P2Op (p : Coord Lx Ly) : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  pauliZXUnitary (p2VecZ Lx Ly N p) (p2VecX Lx Ly N p)

/-- Third weight-2 Pauli generator `P_3(p) = Z_{v_p} X_{h_{p + (0, 1)}}` (L1167). -/
noncomputable def P3Op (p : Coord Lx Ly) : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  pauliZXUnitary (p3VecZ Lx Ly N p) (p3VecX Lx Ly N p)

/-- Coercion of `P1Op` to a matrix. -/
@[simp] theorem P1Op_coe (p : Coord Lx Ly) :
    (P1Op Lx Ly N p).1 = pauliZX (p1VecZ Lx Ly N p) (p1VecX Lx Ly N p) :=
  pauliZXUnitary_coe _ _

/-- Coercion of `P2Op` to a matrix. -/
@[simp] theorem P2Op_coe (p : Coord Lx Ly) :
    (P2Op Lx Ly N p).1 = pauliZX (p2VecZ Lx Ly N p) (p2VecX Lx Ly N p) :=
  pauliZXUnitary_coe _ _

/-- Coercion of `P3Op` to a matrix. -/
@[simp] theorem P3Op_coe (p : Coord Lx Ly) :
    (P3Op Lx Ly N p).1 = pauliZX (p3VecZ Lx Ly N p) (p3VecX Lx Ly N p) :=
  pauliZXUnitary_coe _ _

/-- Product form `(X Z^{-1})_{h_{p+(0,1)}} * (X Z)_{v_{p+(1,0)}}` of `P2Op p` (L1167). -/
theorem P2Op_eq_mul (p : Coord Lx Ly) :
    (P2Op Lx Ly N p).1 =
      (pauliZX 0 (Pi.single (hEdge (p.1, p.2 + 1)) 1) *
        pauliZX (Pi.single (hEdge (p.1, p.2 + 1)) (-1)) 0) *
      (pauliZX 0 (Pi.single (vEdge (p.1 + 1, p.2)) 1) *
        pauliZX (Pi.single (vEdge (p.1 + 1, p.2)) 1) 0) := by
  rw [P2Op_coe, pauliZX_mul, pauliZX_mul, smul_mul_smul_comm, pauliZX_mul, smul_smul,
    ← rootOfUnity_add, ← rootOfUnity_add]
  simp only [add_zero, zero_add]
  have hexp :
      -(Pi.single (hEdge (p.1, p.2 + 1)) (1 : ZMod N) ⬝ᵥ
          Pi.single (hEdge (p.1, p.2 + 1)) (-1)) +
        -(Pi.single (vEdge (p.1 + 1, p.2)) (1 : ZMod N) ⬝ᵥ
          Pi.single (vEdge (p.1 + 1, p.2)) 1) +
        -(Pi.single (hEdge (p.1, p.2 + 1)) (1 : ZMod N) ⬝ᵥ
          Pi.single (vEdge (p.1 + 1, p.2)) 1) = 0 := by
    simp
  rw [hexp, rootOfUnity_zero, one_smul]
  congr 1
  ext e; simp [p2VecZ_def, Pi.single_neg]

/-- At `N = 2`, `P2Op p` equals the product of local `X Z = -i Y` operators on the top horizontal
and right vertical edges (matching `- Y ⊗ Y` in L258). -/
theorem P2Op_two_eq (p : Coord Lx Ly) :
    (P2Op Lx Ly 2 p).1 =
      Matrix.pauliOp (Pi.single (hEdge (p.1, p.2 + 1)) 1)
          (Pi.single (hEdge (p.1, p.2 + 1)) 1) *
        Matrix.pauliOp (Pi.single (vEdge (p.1 + 1, p.2)) 1)
          (Pi.single (vEdge (p.1 + 1, p.2)) 1) := by
  have h1 : pauliZX (Pi.single (hEdge (p.1, p.2 + 1)) (1 : ZMod 2))
      (Pi.single (hEdge (p.1, p.2 + 1)) 1) =
      (-1 : ℂ) • Matrix.pauliOp (Pi.single (hEdge (p.1, p.2 + 1)) 1)
        (Pi.single (hEdge (p.1, p.2 + 1)) 1) :=
    pauliZX_two_single_ZX _
  have h2 : pauliZX (Pi.single (vEdge (p.1 + 1, p.2)) (1 : ZMod 2))
      (Pi.single (vEdge (p.1 + 1, p.2)) 1) =
      (-1 : ℂ) • Matrix.pauliOp (Pi.single (vEdge (p.1 + 1, p.2)) 1)
        (Pi.single (vEdge (p.1 + 1, p.2)) 1) :=
    pauliZX_two_single_ZX _
  have hprod : (P2Op Lx Ly 2 p).1 =
      pauliZX (Pi.single (hEdge (p.1, p.2 + 1)) (1 : ZMod 2))
        (Pi.single (hEdge (p.1, p.2 + 1)) 1) *
      pauliZX (Pi.single (vEdge (p.1 + 1, p.2)) (1 : ZMod 2))
        (Pi.single (vEdge (p.1 + 1, p.2)) 1) := by
    rw [P2Op_coe, pauliZX_mul]
    have hdot : Pi.single (hEdge (p.1, p.2 + 1)) (1 : ZMod 2) ⬝ᵥ
        Pi.single (vEdge (p.1 + 1, p.2)) 1 = 0 := by simp
    rw [hdot, neg_zero, rootOfUnity_zero, one_smul]
    congr 1
    ext e; simp [p2VecZ_def, CharTwo.neg_eq]
  rw [hprod, h1, h2, smul_mul_smul_comm, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_smul]

/-- Every `P1Op p` has `N`-th power equal to `1`. -/
theorem P1Op_pow_N (p : Coord Lx Ly) : (P1Op Lx Ly N p).1 ^ N = 1 := by
  rw [P1Op_coe, pauliZX_pow_N_phase, p1VecZ_dotProduct_p1VecX, mul_zero, rootOfUnity_zero, one_smul]

/-- Every `P2Op p` has `N`-th power equal to `1`. -/
theorem P2Op_pow_N (p : Coord Lx Ly) : (P2Op Lx Ly N p).1 ^ N = 1 := by
  rw [P2Op_coe, pauliZX_pow_N_phase, p2VecZ_dotProduct_p2VecX, mul_zero, rootOfUnity_zero, one_smul]

/-- Every `P3Op p` has `N`-th power equal to `1`. -/
theorem P3Op_pow_N (p : Coord Lx Ly) : (P3Op Lx Ly N p).1 ^ N = 1 := by
  rw [P3Op_coe, pauliZX_pow_N_phase, p3VecZ_dotProduct_p3VecX, mul_zero, rootOfUnity_zero, one_smul]

omit [NeZero N] in
private lemma commute_bowtieMat_of_commute {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Matrix α α ℂ} (hPQ : Commute P Q) :
    Commute (bowtieMat N P) (bowtieMat N Q) := by
  have h1 : Commute (bowtieMat N P) Q := by
    rw [bowtieMat_def]
    exact (Commute.sum_left _ _ _ fun r _ ↦ (hPQ.pow_left r).smul_left _).smul_left _
  change bowtieMat N P * bowtieMat N Q = bowtieMat N Q * bowtieMat N P
  rw [bowtieMat_def N Q, smul_mul_assoc, mul_smul_comm]; congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm]; congr 1
  exact (h1.pow_right r).eq

/-- `bowtieUnitary` gates on `P1Op` pairwise commute across all plaquettes. -/
theorem commute_bowtieUnitary_P1Op (p q : Coord Lx Ly) :
    Commute (bowtieUnitary (P1Op Lx Ly N p) (P1Op_pow_N Lx Ly N p))
      (bowtieUnitary (P1Op Lx Ly N q) (P1Op_pow_N Lx Ly N q)) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, bowtieUnitary_coe, bowtieUnitary_coe]
  exact commute_bowtieMat_of_commute N <| by
    change (P1Op Lx Ly N p).1 * (P1Op Lx Ly N q).1 = (P1Op Lx Ly N q).1 * (P1Op Lx Ly N p).1
    rw [P1Op_coe, P1Op_coe, pauliZX_mul_comm]
    simp [symplecticForm_def]

/-- `bowtieUnitary` gates on `P2Op` pairwise commute across all plaquettes. -/
theorem commute_bowtieUnitary_P2Op (p q : Coord Lx Ly) :
    Commute (bowtieUnitary (P2Op Lx Ly N p) (P2Op_pow_N Lx Ly N p))
      (bowtieUnitary (P2Op Lx Ly N q) (P2Op_pow_N Lx Ly N q)) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, bowtieUnitary_coe, bowtieUnitary_coe]
  exact commute_bowtieMat_of_commute N <| by
    change (P2Op Lx Ly N p).1 * (P2Op Lx Ly N q).1 = (P2Op Lx Ly N q).1 * (P2Op Lx Ly N p).1
    rw [P2Op_coe, P2Op_coe, pauliZX_mul_comm]
    simp [symplecticForm_def]

/-- `bowtieUnitary` gates on `P3Op` pairwise commute across all plaquettes. -/
theorem commute_bowtieUnitary_P3Op (p q : Coord Lx Ly) :
    Commute (bowtieUnitary (P3Op Lx Ly N p) (P3Op_pow_N Lx Ly N p))
      (bowtieUnitary (P3Op Lx Ly N q) (P3Op_pow_N Lx Ly N q)) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, bowtieUnitary_coe, bowtieUnitary_coe]
  exact commute_bowtieMat_of_commute N <| by
    change (P3Op Lx Ly N p).1 * (P3Op Lx Ly N q).1 = (P3Op Lx Ly N q).1 * (P3Op Lx Ly N p).1
    rw [P3Op_coe, P3Op_coe, pauliZX_mul_comm]
    simp [symplecticForm_def]

/-- First commuting layer `\prod_r U_{\bowtie}(P_1(r))` of `explicitUem` (L1177). -/
noncomputable def uemLayer1 : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  Finset.univ.noncommProd
    (fun p ↦ bowtieUnitary (P1Op Lx Ly N p) (P1Op_pow_N Lx Ly N p))
    fun p _ q _ _ ↦ commute_bowtieUnitary_P1Op Lx Ly N p q

/-- Second commuting layer `\prod_q U_{\bowtie}(P_2(q))` of `explicitUem` (L1177). -/
noncomputable def uemLayer2 : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  Finset.univ.noncommProd
    (fun p ↦ bowtieUnitary (P2Op Lx Ly N p) (P2Op_pow_N Lx Ly N p))
    fun p _ q _ _ ↦ commute_bowtieUnitary_P2Op Lx Ly N p q

/-- Third commuting layer `\prod_p U_{\bowtie}(P_3(p))` of `explicitUem` (L1177). -/
noncomputable def uemLayer3 : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  Finset.univ.noncommProd
    (fun p ↦ bowtieUnitary (P3Op Lx Ly N p) (P3Op_pow_N Lx Ly N p))
    fun p _ q _ _ ↦ commute_bowtieUnitary_P3Op Lx Ly N p q

/-- Explicit depth-3 microscopic Clifford $e$-$m$ exchange unitary `U_{em}` (L258, L1177). -/
noncomputable def explicitUem : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  uemLayer3 Lx Ly N * uemLayer2 Lx Ly N * uemLayer1 Lx Ly N

/-- Definitional formula for `uemLayer1`. -/
theorem uemLayer1_def : uemLayer1 Lx Ly N = Finset.univ.noncommProd
    (fun p ↦ bowtieUnitary (P1Op Lx Ly N p) (P1Op_pow_N Lx Ly N p))
    fun p _ q _ _ ↦ commute_bowtieUnitary_P1Op Lx Ly N p q := by rfl

/-- Definitional formula for `uemLayer2`. -/
theorem uemLayer2_def : uemLayer2 Lx Ly N = Finset.univ.noncommProd
    (fun p ↦ bowtieUnitary (P2Op Lx Ly N p) (P2Op_pow_N Lx Ly N p))
    fun p _ q _ _ ↦ commute_bowtieUnitary_P2Op Lx Ly N p q := by rfl

/-- Definitional formula for `uemLayer3`. -/
theorem uemLayer3_def : uemLayer3 Lx Ly N = Finset.univ.noncommProd
    (fun p ↦ bowtieUnitary (P3Op Lx Ly N p) (P3Op_pow_N Lx Ly N p))
    fun p _ q _ _ ↦ commute_bowtieUnitary_P3Op Lx Ly N p q := by rfl

/-- Definitional formula for `explicitUem`. -/
theorem explicitUem_def :
    explicitUem Lx Ly N = uemLayer3 Lx Ly N * uemLayer2 Lx Ly N * uemLayer1 Lx Ly N := by rfl

end Generators

/-! ## 2. Exact conjugation action, locality, and stabilizer exchange -/

section ExactConjugation

private noncomputable def bowtiePhase (N : ℕ) (m : ZMod N) : ℂ :=
  if N % 2 = 1 then WeylHeisenberg.rootOfUnity (-((m.val * (m.val + 1) / 2 : ℕ) : ZMod N))
  else star (Matrix.quditHalfPhase N ^ (m.val ^ 2))

private lemma bowtieUnitary_pauliZX_conj_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} [NeZero N] (zP xP : ι → ZMod N) (hdiag : zP ⬝ᵥ xP = 0)
    (hPN : (pauliZXUnitary zP xP).1 ^ N = 1) (zQ xQ : ι → ZMod N) :
    let m := symplecticForm zP xP zQ xQ
    (bowtieUnitary (pauliZXUnitary zP xP) hPN).1 * pauliZX zQ xQ *
      (bowtieUnitary (pauliZXUnitary zP xP) hPN).1ᴴ =
    (bowtiePhase N m * rootOfUnity (m * (xQ ⬝ᵥ zP))) • pauliZX (zQ - m • zP) (xQ - m • xP) := by
  intro m
  have hcomm : (pauliZXUnitary zP xP).1 * pauliZX zQ xQ =
      rootOfUnity m • (pauliZX zQ xQ * (pauliZXUnitary zP xP).1) := by
    rw [pauliZXUnitary_coe, pauliZX_mul_comm]
  have hPu : (pauliZXUnitary zP xP).1ᴴ * (pauliZXUnitary zP xP).1 = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (pauliZXUnitary zP xP).2
  rw [bowtieUnitary_coe, bowtieMat_conj_of_commute hcomm hPN hPu, pauliZXUnitary_coe]
  change bowtiePhase N m • (pauliZX zQ xQ * (pauliZX zP xP) ^ (-m).val) = _
  rw [pauliZX_pow_eq_smul, hdiag, mul_zero, rootOfUnity_zero, one_smul,
    ZMod.natCast_zmod_val, pauliZX_mul, smul_smul, neg_smul, neg_smul,
    ← sub_eq_add_neg zQ, ← sub_eq_add_neg xQ]
  congr 2
  simp only [dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_neg, mul_comm m]

private lemma noncommProd_bowtie_conj {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]
    (zP xP : Coord Lx Ly → Edge Lx Ly → ZMod N)
    (hdiag : ∀ p, zP p ⬝ᵥ xP p = 0)
    (hdisj : ∀ p q, zP p ⬝ᵥ xP q = 0 ∧ xP p ⬝ᵥ zP q = 0)
    (hPN : ∀ p, (pauliZXUnitary (zP p) (xP p)).1 ^ N = 1)
    (hcomm : ∀ p q, Commute (bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p))
      (bowtieUnitary (pauliZXUnitary (zP q) (xP q)) (hPN q)))
    (S : Finset (Coord Lx Ly)) (zQ xQ : Edge Lx Ly → ZMod N) :
    let m := fun p ↦ symplecticForm (zP p) (xP p) zQ xQ
    (S.noncommProd (fun p ↦ bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p))
        fun p _ q _ _ ↦ hcomm p q).1 *
      pauliZX zQ xQ *
      (S.noncommProd (fun p ↦ bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p))
        fun p _ q _ _ ↦ hcomm p q).1ᴴ =
    (∏ p ∈ S, bowtiePhase N (m p) * rootOfUnity (m p * (xQ ⬝ᵥ zP p))) •
      pauliZX (zQ - ∑ p ∈ S, m p • zP p) (xQ - ∑ p ∈ S, m p • xP p) := by
  classical
  intro m
  induction S using Finset.induction_on with
  | empty =>
    have hemp : (∅ : Finset (Coord Lx Ly)).noncommProd
        (fun p ↦ bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p))
        (fun p _ q _ _ ↦ hcomm p q) = 1 :=
      Finset.noncommProd_empty _ _
    rw [hemp]
    simp
  | insert p S hp ih =>
    have hsub : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        Commute (bowtieUnitary (pauliZXUnitary (zP a) (xP a)) (hPN a))
          (bowtieUnitary (pauliZXUnitary (zP b) (xP b)) (hPN b)) :=
      fun a _ b _ _ ↦ hcomm a b
    rw [Finset.noncommProd_insert_of_notMem S p _ (fun a _ b _ _ ↦ hcomm a b) hp,
      Submonoid.coe_mul, conjTranspose_mul]
    have hassoc :
        ((bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p)).1 *
          (S.noncommProd (fun q ↦ bowtieUnitary (pauliZXUnitary (zP q) (xP q)) (hPN q)) hsub).1) *
          pauliZX zQ xQ *
          ((S.noncommProd (fun q ↦ bowtieUnitary (pauliZXUnitary (zP q) (xP q)) (hPN q)) hsub).1ᴴ *
            (bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p)).1ᴴ) =
        (bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p)).1 *
          ((S.noncommProd (fun q ↦ bowtieUnitary (pauliZXUnitary (zP q) (xP q)) (hPN q)) hsub).1 *
            pauliZX zQ xQ *
            (S.noncommProd (fun q ↦ bowtieUnitary (pauliZXUnitary (zP q) (xP q)) (hPN q))
              hsub).1ᴴ) *
          (bowtieUnitary (pauliZXUnitary (zP p) (xP p)) (hPN p)).1ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, ih, mul_smul_comm, smul_mul_assoc,
      bowtieUnitary_pauliZX_conj_exact (zP p) (xP p) (hdiag p) (hPN p)]
    have hm_eq : symplecticForm (zP p) (xP p) (zQ - ∑ q ∈ S, m q • zP q)
        (xQ - ∑ q ∈ S, m q • xP q) = m p := by
      simp only [symplecticForm_def, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, (hdisj p _).1, (hdisj p _).2, mul_zero,
        Finset.sum_const_zero, sub_zero, m]
    have hdot_eq : (xQ - ∑ q ∈ S, m q • xP q) ⬝ᵥ zP p = xQ ⬝ᵥ zP p := by
      simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, (hdisj _ p).2,
        mul_zero, Finset.sum_const_zero, sub_zero]
    rw [hm_eq, hdot_eq, smul_smul, Finset.prod_insert hp, mul_comm (bowtiePhase N (m p) * _),
      Finset.sum_insert hp, Finset.sum_insert hp, add_comm (m p • zP p),
      add_comm (m p • xP p), ← sub_sub, ← sub_sub]

/-- Symplectic `Z`-component map induced by `explicitUem` on `(0, x)`. -/
def uemSympZ (Lx Ly N : ℕ) (x : Edge Lx Ly → ZMod N) : Edge Lx Ly → ZMod N
  | Sum.inl q => -x (hEdge q) + x (hEdge (q.1, q.2 - 1)) + x (vEdge (q.1 + 1, q.2 - 1))
  | Sum.inr q => x (hEdge q) - x (hEdge (q.1 - 1, q.2)) - x (vEdge q) +
      x (vEdge (q.1 + 1, q.2)) - x (hEdge (q.1, q.2 + 1))

/-- Symplectic `X`-component map induced by `explicitUem` on `(z, 0)`. -/
def uemSympX (Lx Ly N : ℕ) (z : Edge Lx Ly → ZMod N) : Edge Lx Ly → ZMod N
  | Sum.inl q => z (hEdge q) - z (hEdge (q.1 - 1, q.2)) + z (vEdge q) -
      z (vEdge (q.1, q.2 - 1)) - z (vEdge (q.1 + 1, q.2))
  | Sum.inr q => z (vEdge q) + z (hEdge (q.1 - 1, q.2 + 1)) - z (vEdge (q.1, q.2 + 1))

/-- Evaluation of `uemSympZ` on a horizontal edge. -/
@[simp] theorem uemSympZ_hEdge (Lx Ly N : ℕ) (x : Edge Lx Ly → ZMod N) (q : Coord Lx Ly) :
    uemSympZ Lx Ly N x (hEdge q) =
      -x (hEdge q) + x (hEdge (q.1, q.2 - 1)) + x (vEdge (q.1 + 1, q.2 - 1)) := by rfl

/-- Evaluation of `uemSympZ` on a vertical edge. -/
@[simp] theorem uemSympZ_vEdge (Lx Ly N : ℕ) (x : Edge Lx Ly → ZMod N) (q : Coord Lx Ly) :
    uemSympZ Lx Ly N x (vEdge q) = x (hEdge q) - x (hEdge (q.1 - 1, q.2)) - x (vEdge q) +
      x (vEdge (q.1 + 1, q.2)) - x (hEdge (q.1, q.2 + 1)) := by rfl

/-- Evaluation of `uemSympX` on a horizontal edge. -/
@[simp] theorem uemSympX_hEdge (Lx Ly N : ℕ) (z : Edge Lx Ly → ZMod N) (q : Coord Lx Ly) :
    uemSympX Lx Ly N z (hEdge q) = z (hEdge q) - z (hEdge (q.1 - 1, q.2)) + z (vEdge q) -
      z (vEdge (q.1, q.2 - 1)) - z (vEdge (q.1 + 1, q.2)) := by rfl

/-- Evaluation of `uemSympX` on a vertical edge. -/
@[simp] theorem uemSympX_vEdge (Lx Ly N : ℕ) (z : Edge Lx Ly → ZMod N) (q : Coord Lx Ly) :
    uemSympX Lx Ly N z (vEdge q) =
      z (vEdge q) + z (hEdge (q.1 - 1, q.2 + 1)) - z (vEdge (q.1, q.2 + 1)) := by rfl

private lemma sum_shift_x {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {R : Type*} [AddCommGroup R]
    (f : Coord Lx Ly → R) :
    ∑ p : Coord Lx Ly, (f (p.1 + 1, p.2) - f p) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight (1 : ZMod Lx)) (Equiv.refl (ZMod Ly)))
    _ _ fun _ ↦ rfl

private lemma sum_shift_y {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {R : Type*} [AddCommGroup R]
    (f : Coord Lx Ly → R) :
    ∑ p : Coord Lx Ly, (f (p.1, p.2 + 1) - f p) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (ZMod Lx)) (Equiv.addRight (1 : ZMod Ly)))
    _ _ fun _ ↦ rfl

private lemma sum_single_coord_hEdge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (f : Coord Lx Ly → ZMod N) (e₀ : Coord Lx Ly) (c : ZMod N) :
    (∑ p : Coord Lx Ly, f p • (Pi.single (hEdge p) c : Edge Lx Ly → ZMod N)) (hEdge e₀) =
      f e₀ * c := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Sum.inl.injEq, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_single_coord_vEdge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (f : Coord Lx Ly → ZMod N) (e₀ : Coord Lx Ly) (c : ZMod N) :
    (∑ p : Coord Lx Ly, f p • (Pi.single (vEdge p) c : Edge Lx Ly → ZMod N)) (vEdge e₀) =
      f e₀ * c := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Sum.inr.injEq, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_single_shift_x_vEdge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (f : Coord Lx Ly → ZMod N) (e₀ : Coord Lx Ly) (c : ZMod N) :
    (∑ p : Coord Lx Ly, f p • (Pi.single (vEdge (p.1 + 1, p.2)) c : Edge Lx Ly → ZMod N))
        (vEdge e₀) = f (e₀.1 - 1, e₀.2) * c := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Sum.inr.injEq, smul_eq_mul]
  rw [Finset.sum_eq_single (e₀.1 - 1, e₀.2)]
  · simp
  · intro p _ hp
    have hne : e₀ ≠ (p.1 + 1, p.2) := fun h ↦ hp <| Prod.ext
      (eq_sub_of_add_eq (Prod.mk.inj h.symm).1) (Prod.mk.inj h.symm).2
    simp [hne]
  · simp

private lemma sum_single_shift_y_hEdge {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly]
    (f : Coord Lx Ly → ZMod N) (e₀ : Coord Lx Ly) (c : ZMod N) :
    (∑ p : Coord Lx Ly, f p • (Pi.single (hEdge (p.1, p.2 + 1)) c : Edge Lx Ly → ZMod N))
        (hEdge e₀) = f (e₀.1, e₀.2 - 1) * c := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Sum.inl.injEq, smul_eq_mul]
  rw [Finset.sum_eq_single (e₀.1, e₀.2 - 1)]
  · simp
  · intro p _ hp
    have hne : e₀ ≠ (p.1, p.2 + 1) := fun h ↦ hp <| Prod.ext
      (Prod.mk.inj h.symm).1 (eq_sub_of_add_eq (Prod.mk.inj h.symm).2)
    simp [hne]
  · simp

private lemma odd_tri_zmod {N : ℕ} [NeZero N] (hN : Odd N) (m : ZMod N) :
    ((m.val * (m.val + 1) / 2 : ℕ) : ZMod N) = m * (m + 1) * (2 : ZMod N)⁻¹ := by
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hN.coprime_two_left
  apply hu.mul_left_cancel
  rw [← mul_assoc, mul_comm (2 : ZMod N) (m * (m + 1)), mul_assoc, ZMod.mul_inv_of_unit _ hu,
    mul_one, ← Nat.cast_ofNat (R := ZMod N), ← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.even_mul_succ_self m.val)))]
  simp

private noncomputable def halfPhaseZ (N : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (n : ℂ) / (N : ℂ))

private lemma halfPhaseZ_add (N : ℕ) (n₁ n₂ : ℤ) :
    halfPhaseZ N (n₁ + n₂) = halfPhaseZ N n₁ * halfPhaseZ N n₂ := by
  rw [halfPhaseZ, halfPhaseZ, halfPhaseZ, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma halfPhaseZ_two_mul_int {N : ℕ} [NeZero N] (k : ℤ) :
    halfPhaseZ N (2 * k) = rootOfUnity (k : ZMod N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : ((k : ZMod N).val : ℤ) = k % (N : ℤ) := ZMod.val_intCast k
  have hk : k = ((k : ZMod N).val : ℤ) + (N : ℤ) * (k / (N : ℤ)) := by
    rw [hval, Int.emod_add_mul_ediv]
  rw [halfPhaseZ, rootOfUnity_def]
  conv_lhs => rw [hk]
  rw [show Real.pi * Complex.I * ((2 * (((k : ZMod N).val : ℤ) +
    (N : ℤ) * (k / (N : ℤ))) : ℤ) : ℂ) /
      (N : ℂ) = 2 * Real.pi * Complex.I * ((k : ZMod N).val : ℂ) / (N : ℂ) +
      ((k / (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN],
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma halfPhaseZ_pow (N k : ℕ) :
    Matrix.quditHalfPhase N ^ k = halfPhaseZ N k := by
  rw [Matrix.quditHalfPhase_def, halfPhaseZ, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma star_halfPhaseZ (N : ℕ) (n : ℤ) :
    star (halfPhaseZ N n) = halfPhaseZ N (-n) := by
  rw [halfPhaseZ, halfPhaseZ, RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp

private lemma even_bowtiePhase_int {N : ℕ} [NeZero N] (hN : Even N) (a : ℤ) :
    bowtiePhase N (a : ZMod N) = halfPhaseZ N (-a ^ 2) := by
  obtain ⟨s, rfl⟩ := hN
  simp only [bowtiePhase, show ¬ (s + s) % 2 = 1 by omega, ↓reduceIte, halfPhaseZ_pow,
    star_halfPhaseZ]
  set r : ℤ := ((a : ZMod (s + s)).val : ℤ)
  have hr : r = a % ((s + s : ℕ) : ℤ) := ZMod.val_intCast a
  have ha : a = r + ((s + s : ℕ) : ℤ) * (a / ((s + s : ℕ) : ℤ)) := by
    rw [hr, Int.emod_add_mul_ediv]
  set q : ℤ := a / ((s + s : ℕ) : ℤ)
  have hsq : (-a ^ 2 : ℤ) =
      -r ^ 2 + 2 * (-(q * r + (s : ℤ) * q ^ 2) * ((s + s : ℕ) : ℤ)) := by
    rw [ha]; push_cast; ring
  have hzero : ((-(q * r + (s : ℤ) * q ^ 2) * ((s + s : ℕ) : ℤ) : ℤ) : ZMod (s + s)) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
  rw [show -((a : ZMod (s + s)).val ^ 2 : ℕ) = (-r ^ 2 : ℤ) by push_cast; rfl, hsq,
    halfPhaseZ_add, halfPhaseZ_two_mul_int, hzero, rootOfUnity_zero, mul_one]

variable (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]

private lemma uemLayer1_conj_pauliZX (z x : Edge Lx Ly → ZMod N) :
    let m1 : Coord Lx Ly → ZMod N := fun p ↦ -x (hEdge p) - z (vEdge (p.1 + 1, p.2))
    let z1 : Edge Lx Ly → ZMod N := fun e ↦ match e with
      | Sum.inl q => z (hEdge q) - x (hEdge q) - z (vEdge (q.1 + 1, q.2))
      | Sum.inr q => z (vEdge q)
    let x1 : Edge Lx Ly → ZMod N := fun e ↦ match e with
      | Sum.inl q => x (hEdge q)
      | Sum.inr q => x (vEdge q) + x (hEdge (q.1 - 1, q.2)) + z (vEdge q)
    (uemLayer1 Lx Ly N).1 * pauliZX z x * (uemLayer1 Lx Ly N).1ᴴ =
      (∏ p : Coord Lx Ly, bowtiePhase N (m1 p) * rootOfUnity (m1 p * (-x (hEdge p)))) •
        pauliZX z1 x1 := by
  intro m1 z1 x1
  rw [uemLayer1_def]
  have h := noncommProd_bowtie_conj (p1VecZ Lx Ly N) (p1VecX Lx Ly N)
    (fun p ↦ p1VecZ_dotProduct_p1VecX Lx Ly N p p)
    (fun p q ↦ ⟨p1VecZ_dotProduct_p1VecX Lx Ly N p q, p1VecX_dotProduct_p1VecZ Lx Ly N p q⟩)
    (P1Op_pow_N Lx Ly N) (commute_bowtieUnitary_P1Op Lx Ly N) Finset.univ z x
  have hm_eq (p : Coord Lx Ly) :
      symplecticForm (p1VecZ Lx Ly N p) (p1VecX Lx Ly N p) z x = m1 p := by
    simp [symplecticForm_def, p1VecZ_def, p1VecX_def, m1, sub_eq_add_neg]
  have hdot_eq (p : Coord Lx Ly) : x ⬝ᵥ p1VecZ Lx Ly N p = -x (hEdge p) := by
    simp [p1VecZ_def]
  have hz_eq : z - ∑ p : Coord Lx Ly, m1 p • p1VecZ Lx Ly N p = z1 := by
    ext e; rcases e with q | q
    · change z (hEdge q) - (∑ p : Coord Lx Ly, m1 p • p1VecZ Lx Ly N p) (hEdge q) = _
      simp only [p1VecZ_def, smul_neg, Finset.sum_neg_distrib, Pi.neg_apply,
        sum_single_coord_hEdge, mul_one, z1, m1]
      ring
    · simp [z1, p1VecZ_def, Finset.sum_apply]
  have hx_eq : x - ∑ p : Coord Lx Ly, m1 p • p1VecX Lx Ly N p = x1 := by
    ext e; rcases e with q | q
    · simp [x1, p1VecX_def, Finset.sum_apply]
    · change x (vEdge q) - (∑ p : Coord Lx Ly, m1 p • p1VecX Lx Ly N p) (vEdge q) = _
      simp only [p1VecX_def, sum_single_shift_x_vEdge, mul_one, x1, m1, sub_add_cancel]
      ring
  simp only [hm_eq, hdot_eq, hz_eq, hx_eq] at h
  exact h

private lemma uemLayer2_conj_pauliZX (z x : Edge Lx Ly → ZMod N) :
    let m2 : Coord Lx Ly → ZMod N := fun p ↦ -x (hEdge (p.1, p.2 + 1)) + x (vEdge (p.1 + 1, p.2)) -
      (z (hEdge (p.1, p.2 + 1)) + z (vEdge (p.1 + 1, p.2)))
    let dot2 : Coord Lx Ly → ZMod N := fun p ↦ -x (hEdge (p.1, p.2 + 1)) + x (vEdge (p.1 + 1, p.2))
    let z2 : Edge Lx Ly → ZMod N := fun e ↦ match e with
      | Sum.inl q => z (hEdge q) + m2 (q.1, q.2 - 1)
      | Sum.inr q => z (vEdge q) - m2 (q.1 - 1, q.2)
    let x2 : Edge Lx Ly → ZMod N := fun e ↦ match e with
      | Sum.inl q => x (hEdge q) - m2 (q.1, q.2 - 1)
      | Sum.inr q => x (vEdge q) - m2 (q.1 - 1, q.2)
    (uemLayer2 Lx Ly N).1 * pauliZX z x * (uemLayer2 Lx Ly N).1ᴴ =
      (∏ p : Coord Lx Ly, bowtiePhase N (m2 p) * rootOfUnity (m2 p * dot2 p)) •
        pauliZX z2 x2 := by
  intro m2 dot2 z2 x2
  rw [uemLayer2_def]
  have h := noncommProd_bowtie_conj (p2VecZ Lx Ly N) (p2VecX Lx Ly N)
    (fun p ↦ p2VecZ_dotProduct_p2VecX Lx Ly N p p)
    (fun p q ↦ ⟨p2VecZ_dotProduct_p2VecX Lx Ly N p q, p2VecX_dotProduct_p2VecZ Lx Ly N p q⟩)
    (P2Op_pow_N Lx Ly N) (commute_bowtieUnitary_P2Op Lx Ly N) Finset.univ z x
  have hm_eq (p : Coord Lx Ly) :
      symplecticForm (p2VecZ Lx Ly N p) (p2VecX Lx Ly N p) z x = m2 p := by
    simp [symplecticForm_def, p2VecZ_def, p2VecX_def, m2]
  have hdot_eq (p : Coord Lx Ly) : x ⬝ᵥ p2VecZ Lx Ly N p = dot2 p := by
    simp [p2VecZ_def, dot2]
  have hz_eq : z - ∑ p : Coord Lx Ly, m2 p • p2VecZ Lx Ly N p = z2 := by
    ext e; rcases e with q | q
    · change z (hEdge q) - (∑ p : Coord Lx Ly, m2 p • p2VecZ Lx Ly N p) (hEdge q) = _
      simp only [p2VecZ_def, smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Pi.add_apply, Pi.neg_apply, sum_single_shift_y_hEdge, mul_one, z2]
      have h0 : (∑ p : Coord Lx Ly, m2 p • (Pi.single (vEdge (p.1 + 1, p.2)) (1 : ZMod N) :
          Edge Lx Ly → ZMod N)) (hEdge q) = 0 := by simp [Finset.sum_apply]
      rw [h0]; ring
    · change z (vEdge q) - (∑ p : Coord Lx Ly, m2 p • p2VecZ Lx Ly N p) (vEdge q) = _
      simp only [p2VecZ_def, smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Pi.add_apply, Pi.neg_apply, sum_single_shift_x_vEdge, mul_one, z2]
      have h0 : (∑ p : Coord Lx Ly, m2 p • (Pi.single (hEdge (p.1, p.2 + 1)) (1 : ZMod N) :
          Edge Lx Ly → ZMod N)) (vEdge q) = 0 := by simp [Finset.sum_apply]
      rw [h0]; ring
  have hx_eq : x - ∑ p : Coord Lx Ly, m2 p • p2VecX Lx Ly N p = x2 := by
    ext e; rcases e with q | q
    · change x (hEdge q) - (∑ p : Coord Lx Ly, m2 p • p2VecX Lx Ly N p) (hEdge q) = _
      simp only [p2VecX_def, smul_add, Finset.sum_add_distrib, Pi.add_apply,
        sum_single_shift_y_hEdge, mul_one, x2]
      have h0 : (∑ p : Coord Lx Ly, m2 p • (Pi.single (vEdge (p.1 + 1, p.2)) (1 : ZMod N) :
          Edge Lx Ly → ZMod N)) (hEdge q) = 0 := by simp [Finset.sum_apply]
      rw [h0]; ring
    · change x (vEdge q) - (∑ p : Coord Lx Ly, m2 p • p2VecX Lx Ly N p) (vEdge q) = _
      simp only [p2VecX_def, smul_add, Finset.sum_add_distrib, Pi.add_apply,
        sum_single_shift_x_vEdge, mul_one, x2]
      have h0 : (∑ p : Coord Lx Ly, m2 p • (Pi.single (hEdge (p.1, p.2 + 1)) (1 : ZMod N) :
          Edge Lx Ly → ZMod N)) (vEdge q) = 0 := by simp [Finset.sum_apply]
      rw [h0]; ring
  simp only [hm_eq, hdot_eq, hz_eq, hx_eq] at h
  exact h

private lemma uemLayer3_conj_pauliZX (z x : Edge Lx Ly → ZMod N) :
    let m3 : Coord Lx Ly → ZMod N := fun p ↦ x (vEdge p) - z (hEdge (p.1, p.2 + 1))
    let z3 : Edge Lx Ly → ZMod N := fun e ↦ match e with
      | Sum.inl q => z (hEdge q)
      | Sum.inr q => z (vEdge q) - m3 q
    let x3 : Edge Lx Ly → ZMod N := fun e ↦ match e with
      | Sum.inl q => x (hEdge q) - m3 (q.1, q.2 - 1)
      | Sum.inr q => x (vEdge q)
    (uemLayer3 Lx Ly N).1 * pauliZX z x * (uemLayer3 Lx Ly N).1ᴴ =
      (∏ p : Coord Lx Ly, bowtiePhase N (m3 p) * rootOfUnity (m3 p * x (vEdge p))) •
        pauliZX z3 x3 := by
  intro m3 z3 x3
  rw [uemLayer3_def]
  have h := noncommProd_bowtie_conj (p3VecZ Lx Ly N) (p3VecX Lx Ly N)
    (fun p ↦ p3VecZ_dotProduct_p3VecX Lx Ly N p p)
    (fun p q ↦ ⟨p3VecZ_dotProduct_p3VecX Lx Ly N p q, p3VecX_dotProduct_p3VecZ Lx Ly N p q⟩)
    (P3Op_pow_N Lx Ly N) (commute_bowtieUnitary_P3Op Lx Ly N) Finset.univ z x
  have hm_eq (p : Coord Lx Ly) :
      symplecticForm (p3VecZ Lx Ly N p) (p3VecX Lx Ly N p) z x = m3 p := by
    simp [symplecticForm_def, p3VecZ_def, p3VecX_def, m3]
  have hdot_eq (p : Coord Lx Ly) : x ⬝ᵥ p3VecZ Lx Ly N p = x (vEdge p) := by
    simp [p3VecZ_def]
  have hz_eq : z - ∑ p : Coord Lx Ly, m3 p • p3VecZ Lx Ly N p = z3 := by
    ext e; rcases e with q | q
    · simp [z3, p3VecZ_def, Finset.sum_apply]
    · change z (vEdge q) - (∑ p : Coord Lx Ly, m3 p • p3VecZ Lx Ly N p) (vEdge q) = _
      simp only [z3, p3VecZ_def, sum_single_coord_vEdge, mul_one]
  have hx_eq : x - ∑ p : Coord Lx Ly, m3 p • p3VecX Lx Ly N p = x3 := by
    ext e; rcases e with q | q
    · change x (hEdge q) - (∑ p : Coord Lx Ly, m3 p • p3VecX Lx Ly N p) (hEdge q) = _
      simp only [x3, p3VecX_def, sum_single_shift_y_hEdge, mul_one]
    · simp [x3, p3VecX_def, Finset.sum_apply]
  simp only [hm_eq, hdot_eq, hz_eq, hx_eq] at h
  exact h

/-- Exact conjugation action of `explicitUem` on any `pauliZX z x` operator (including exact
`rootOfUnity (x ⬝ᵥ z)` phase). -/
theorem explicitUem_conj_pauliZX_exact (z x : Edge Lx Ly → ZMod N) :
    (explicitUem Lx Ly N).1 * pauliZX z x * (explicitUem Lx Ly N).1ᴴ =
      rootOfUnity (x ⬝ᵥ z) • pauliZX (uemSympZ Lx Ly N x) (uemSympX Lx Ly N z) := by
  rw [explicitUem_def, Submonoid.coe_mul, Submonoid.coe_mul, conjTranspose_mul, conjTranspose_mul]
  have hassoc :
      ((uemLayer3 Lx Ly N).1 * (uemLayer2 Lx Ly N).1 * (uemLayer1 Lx Ly N).1) * pauliZX z x *
        ((uemLayer1 Lx Ly N).1ᴴ * ((uemLayer2 Lx Ly N).1ᴴ * (uemLayer3 Lx Ly N).1ᴴ)) =
      (uemLayer3 Lx Ly N).1 * ((uemLayer2 Lx Ly N).1 *
        ((uemLayer1 Lx Ly N).1 * pauliZX z x * (uemLayer1 Lx Ly N).1ᴴ) *
        (uemLayer2 Lx Ly N).1ᴴ) * (uemLayer3 Lx Ly N).1ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, uemLayer1_conj_pauliZX, mul_smul_comm, smul_mul_assoc, uemLayer2_conj_pauliZX,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, uemLayer3_conj_pauliZX,
    smul_smul, smul_smul]
  dsimp only
  set z1 : Edge Lx Ly → ZMod N := fun e ↦ match e with
    | Sum.inl q => z (hEdge q) - x (hEdge q) - z (vEdge (q.1 + 1, q.2))
    | Sum.inr q => z (vEdge q)
  set x1 : Edge Lx Ly → ZMod N := fun e ↦ match e with
    | Sum.inl q => x (hEdge q)
    | Sum.inr q => x (vEdge q) + x (hEdge (q.1 - 1, q.2)) + z (vEdge q)
  set m1 : Coord Lx Ly → ZMod N := fun p ↦ -x (hEdge p) - z (vEdge (p.1 + 1, p.2))
  set m2 : Coord Lx Ly → ZMod N := fun p ↦ -x1 (hEdge (p.1, p.2 + 1)) + x1 (vEdge (p.1 + 1, p.2)) -
    (z1 (hEdge (p.1, p.2 + 1)) + z1 (vEdge (p.1 + 1, p.2)))
  set dot2 : Coord Lx Ly → ZMod N := fun p ↦
    -x1 (hEdge (p.1, p.2 + 1)) + x1 (vEdge (p.1 + 1, p.2))
  set z2 : Edge Lx Ly → ZMod N := fun e ↦ match e with
    | Sum.inl q => z1 (hEdge q) + m2 (q.1, q.2 - 1)
    | Sum.inr q => z1 (vEdge q) - m2 (q.1 - 1, q.2)
  set x2 : Edge Lx Ly → ZMod N := fun e ↦ match e with
    | Sum.inl q => x1 (hEdge q) - m2 (q.1, q.2 - 1)
    | Sum.inr q => x1 (vEdge q) - m2 (q.1 - 1, q.2)
  set m3 : Coord Lx Ly → ZMod N := fun p ↦ x2 (vEdge p) - z2 (hEdge (p.1, p.2 + 1))
  have hm2_eq (p : Coord Lx Ly) : m2 p =
      x (hEdge p) + x (vEdge (p.1 + 1, p.2)) - z (hEdge (p.1, p.2 + 1)) +
        z (vEdge (p.1 + 1, p.2 + 1)) := by
    simp only [m2, z1, x1, add_sub_cancel_right]; ring
  have hdot2_eq (p : Coord Lx Ly) : dot2 p =
      x (hEdge p) + x (vEdge (p.1 + 1, p.2)) - x (hEdge (p.1, p.2 + 1)) +
        z (vEdge (p.1 + 1, p.2)) := by
    simp only [dot2, x1, add_sub_cancel_right]; ring
  have hx2v_eq (q : Coord Lx Ly) : x2 (vEdge q) =
      z (vEdge q) + z (hEdge (q.1 - 1, q.2 + 1)) - z (vEdge (q.1, q.2 + 1)) := by
    simp only [x2, x1, hm2_eq, sub_add_cancel]; ring
  have hz2h_eq (q : Coord Lx Ly) : z2 (hEdge q) =
      -x (hEdge q) + x (hEdge (q.1, q.2 - 1)) + x (vEdge (q.1 + 1, q.2 - 1)) := by
    simp only [z2, z1, hm2_eq, sub_add_cancel]; ring
  have hm3_eq (p : Coord Lx Ly) : m3 p =
      z (vEdge p) + z (hEdge (p.1 - 1, p.2 + 1)) - z (vEdge (p.1, p.2 + 1)) +
        x (hEdge (p.1, p.2 + 1)) - x (hEdge p) - x (vEdge (p.1 + 1, p.2)) := by
    simp only [m3, hx2v_eq, hz2h_eq, add_sub_cancel_right]; ring
  have hpauli_eq :
      pauliZX (fun e ↦ match e with | Sum.inl q => z2 (hEdge q) | Sum.inr q => z2 (vEdge q) - m3 q)
        (fun e ↦ match e with
          | Sum.inl q => x2 (hEdge q) - m3 (q.1, q.2 - 1)
          | Sum.inr q => x2 (vEdge q)) =
      pauliZX (uemSympZ Lx Ly N x) (uemSympX Lx Ly N z) := by
    congr 1 <;> ext e <;> rcases e with q | q
    · simp [hz2h_eq]
    · simp [z2, z1, hm2_eq, hm3_eq, sub_add_cancel]; ring
    · simp [x2, x1, hm2_eq, hm3_eq, sub_add_cancel]; ring
    · simp [hx2v_eq]
  rw [hpauli_eq]; congr 1
  have hdot_sum : x ⬝ᵥ z =
      ∑ p : Coord Lx Ly, (x (hEdge p) * z (hEdge p) + x (vEdge p) * z (vEdge p)) := by
    simp [dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rcases Nat.even_or_odd N with hN | hN
  · let Z : Edge Lx Ly → ℤ := fun e ↦ ((z e).val : ℤ)
    let X : Edge Lx Ly → ℤ := fun e ↦ ((x e).val : ℤ)
    have hZc (e : Edge Lx Ly) : ((Z e : ℤ) : ZMod N) = z e := by simp [Z]
    have hXc (e : Edge Lx Ly) : ((X e : ℤ) : ZMod N) = x e := by simp [X]
    let M1 : Coord Lx Ly → ℤ := fun p ↦ -X (hEdge p) - Z (vEdge (p.1 + 1, p.2))
    let D1 : Coord Lx Ly → ℤ := fun p ↦ -X (hEdge p)
    let M2 : Coord Lx Ly → ℤ := fun p ↦
      X (hEdge p) + X (vEdge (p.1 + 1, p.2)) - Z (hEdge (p.1, p.2 + 1)) +
        Z (vEdge (p.1 + 1, p.2 + 1))
    let D2 : Coord Lx Ly → ℤ := fun p ↦
      X (hEdge p) + X (vEdge (p.1 + 1, p.2)) - X (hEdge (p.1, p.2 + 1)) +
        Z (vEdge (p.1 + 1, p.2))
    let M3 : Coord Lx Ly → ℤ := fun p ↦
      Z (vEdge p) + Z (hEdge (p.1 - 1, p.2 + 1)) - Z (vEdge (p.1, p.2 + 1)) +
        X (hEdge (p.1, p.2 + 1)) - X (hEdge p) - X (vEdge (p.1 + 1, p.2))
    let D3 : Coord Lx Ly → ℤ := fun p ↦
      Z (vEdge p) + Z (hEdge (p.1 - 1, p.2 + 1)) - Z (vEdge (p.1, p.2 + 1))
    have hm1c (p : Coord Lx Ly) : ((M1 p : ℤ) : ZMod N) = m1 p := by
      simp [M1, m1, hZc, hXc]
    have hd1c (p : Coord Lx Ly) : ((D1 p : ℤ) : ZMod N) = -x (hEdge p) := by
      simp [D1, hXc]
    have hm2c (p : Coord Lx Ly) : ((M2 p : ℤ) : ZMod N) = m2 p := by
      rw [hm2_eq]; simp [M2, hZc, hXc]
    have hd2c (p : Coord Lx Ly) : ((D2 p : ℤ) : ZMod N) = dot2 p := by
      rw [hdot2_eq]; simp [D2, hZc, hXc]
    have hm3c (p : Coord Lx Ly) : ((M3 p : ℤ) : ZMod N) = m3 p := by
      rw [hm3_eq]; simp [M3, hZc, hXc]
    have hd3c (p : Coord Lx Ly) : ((D3 p : ℤ) : ZMod N) = x2 (vEdge p) := by
      rw [hx2v_eq]; simp [D3, hZc]
    have hterm (M D : Coord Lx Ly → ℤ) (m d : Coord Lx Ly → ZMod N)
        (hmc : ∀ p, ((M p : ℤ) : ZMod N) = m p) (hdc : ∀ p, ((D p : ℤ) : ZMod N) = d p) :
        ∏ p : Coord Lx Ly, bowtiePhase N (m p) * rootOfUnity (m p * d p) =
          halfPhaseZ N (∑ p : Coord Lx Ly, (-M p ^ 2 + 2 * M p * D p)) := by
      have h1 (p : Coord Lx Ly) : bowtiePhase N (m p) * rootOfUnity (m p * d p) =
          halfPhaseZ N (-M p ^ 2 + 2 * M p * D p) := by
        rw [← hmc p, ← hdc p, even_bowtiePhase_int hN (M p), ← Int.cast_mul,
          ← halfPhaseZ_two_mul_int (M p * D p), ← halfPhaseZ_add, mul_assoc]
      simp_rw [h1]
      induction (Finset.univ : Finset (Coord Lx Ly)) using Finset.induction_on with
      | empty => simp [halfPhaseZ]
      | insert p S hp ih =>
        rw [Finset.prod_insert hp, ih, ← halfPhaseZ_add, Finset.sum_insert hp]
    rw [hterm M1 D1 m1 _ hm1c hd1c, hterm M2 D2 m2 dot2 hm2c hd2c,
      hterm M3 D3 m3 (fun p ↦ x2 (vEdge p)) hm3c hd3c, ← halfPhaseZ_add, ← halfPhaseZ_add]
    let Az : Coord Lx Ly → ℤ := fun q ↦
      Z (vEdge q) + Z (hEdge (q.1 - 1, q.2 + 1)) - Z (vEdge (q.1, q.2 + 1))
    let Gx : Coord Lx Ly → ℤ := fun q ↦ 2 * X (vEdge q) * Z (vEdge q) - Az q ^ 2
    let Gy : Coord Lx Ly → ℤ := fun q ↦
      -X (hEdge q) ^ 2 - 2 * X (hEdge q) * Z (vEdge (q.1 + 1, q.2)) +
        2 * Z (hEdge q) * X (hEdge q)
    have hpt (p : Coord Lx Ly) :
        (-M1 p ^ 2 + 2 * M1 p * D1 p) + (-M2 p ^ 2 + 2 * M2 p * D2 p) +
          (-M3 p ^ 2 + 2 * M3 p * D3 p) =
        2 * (X (hEdge p) * Z (hEdge p) + X (vEdge p) * Z (vEdge p)) +
          (Gx (p.1 + 1, p.2) - Gx p) + (Gy (p.1, p.2 + 1) - Gy p) := by
      simp only [M1, D1, M2, D2, M3, D3, Gx, Gy, Az, add_sub_cancel_right]
      ring
    have hsum :
        (∑ p : Coord Lx Ly, (-M1 p ^ 2 + 2 * M1 p * D1 p)) +
          (∑ p : Coord Lx Ly, (-M2 p ^ 2 + 2 * M2 p * D2 p)) +
          (∑ p : Coord Lx Ly, (-M3 p ^ 2 + 2 * M3 p * D3 p)) =
        2 * ∑ p : Coord Lx Ly, (X (hEdge p) * Z (hEdge p) + X (vEdge p) * Z (vEdge p)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun p _ ↦ hpt p, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_shift_x Gx, sum_shift_y Gy, add_zero, add_zero, Finset.mul_sum]
    rw [hsum, halfPhaseZ_two_mul_int, hdot_sum]
    push_cast; simp_rw [hXc, hZc]
  · have hN2 : N % 2 = 1 := Nat.odd_iff.mp hN
    have h2inv : (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit 2 ((ZMod.isUnit_iff_coprime 2 N).mpr hN.coprime_two_left)
    have hterm (m d : Coord Lx Ly → ZMod N) :
        ∏ p : Coord Lx Ly, bowtiePhase N (m p) * rootOfUnity (m p * d p) =
          rootOfUnity (∑ p : Coord Lx Ly,
            (m p * d p - m p * (m p + 1) * (2 : ZMod N)⁻¹)) := by
      have h1 (p : Coord Lx Ly) : bowtiePhase N (m p) * rootOfUnity (m p * d p) =
          rootOfUnity (m p * d p - m p * (m p + 1) * (2 : ZMod N)⁻¹) := by
        simp only [bowtiePhase, hN2, ↓reduceIte, odd_tri_zmod hN, ← rootOfUnity_add]
        congr 1; ring
      simp_rw [h1]
      induction (Finset.univ : Finset (Coord Lx Ly)) using Finset.induction_on with
      | empty => simp
      | insert p S hp ih =>
        rw [Finset.prod_insert hp, ih, ← rootOfUnity_add, Finset.sum_insert hp]
    rw [hterm m1 _, hterm m2 dot2, hterm m3 (fun p ↦ x2 (vEdge p)),
      ← rootOfUnity_add, ← rootOfUnity_add, hdot_sum]
    congr 1
    let Az : Coord Lx Ly → ZMod N := fun q ↦
      z (vEdge q) + z (hEdge (q.1 - 1, q.2 + 1)) - z (vEdge (q.1, q.2 + 1))
    let Fx : Coord Lx Ly → ZMod N := fun q ↦
      (2 * x (vEdge q) * z (vEdge q) - Az q ^ 2 + Az q) * (2 : ZMod N)⁻¹
    let Fy : Coord Lx Ly → ZMod N := fun q ↦
      (-x (hEdge q) ^ 2 - 2 * x (hEdge q) * z (vEdge (q.1 + 1, q.2)) +
        2 * z (hEdge q) * x (hEdge q) - x (hEdge q)) * (2 : ZMod N)⁻¹
    have hpt (p : Coord Lx Ly) :
        (m1 p * (-x (hEdge p)) - m1 p * (m1 p + 1) * (2 : ZMod N)⁻¹) +
          (m2 p * dot2 p - m2 p * (m2 p + 1) * (2 : ZMod N)⁻¹) +
          (m3 p * x2 (vEdge p) - m3 p * (m3 p + 1) * (2 : ZMod N)⁻¹) =
        (x (hEdge p) * z (hEdge p) + x (vEdge p) * z (vEdge p)) +
          (Fx (p.1 + 1, p.2) - Fx p) + (Fy (p.1, p.2 + 1) - Fy p) := by
      have h2cancel : ∀ a b : ZMod N, 2 * a = 2 * b → a = b := fun a b h ↦ by
        calc a = (2 : ZMod N)⁻¹ * (2 * a) := by
              rw [← mul_assoc, mul_comm (2 : ZMod N)⁻¹, h2inv, one_mul]
          _ = (2 : ZMod N)⁻¹ * (2 * b) := by rw [h]
          _ = b := by rw [← mul_assoc, mul_comm (2 : ZMod N)⁻¹, h2inv, one_mul]
      apply h2cancel
      have hmul2 : ∀ a : ZMod N, 2 * (a * (2 : ZMod N)⁻¹) = a := fun a ↦ by
        rw [← mul_assoc, mul_comm (2 : ZMod N) a, mul_assoc, h2inv, mul_one]
      simp only [mul_add, mul_sub, hmul2, Fx, Fy]
      rw [hm2_eq, hdot2_eq, hm3_eq, hx2v_eq]
      simp only [m1, Az, add_sub_cancel_right]
      ring
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [hpt, Finset.sum_add_distrib, sum_shift_x Fx, sum_shift_y Fy, add_zero]

/-- `explicitUem` is a Clifford unitary for all `Lx, Ly, N ≥ 1`. -/
theorem isClifford_explicitUem : IsClifford (explicitUem Lx Ly N) := by
  rw [isClifford_def]
  intro e
  exact ⟨⟨1, uemSympZ Lx Ly N 0, uemSympX Lx Ly N (Pi.single e 1), norm_one,
      by rw [explicitUem_conj_pauliZX_exact]; simp⟩,
   ⟨1, uemSympZ Lx Ly N (Pi.single e 1), uemSympX Lx Ly N 0, norm_one,
      by rw [explicitUem_conj_pauliZX_exact]; simp⟩⟩

/-- Closed-form symplectic map of `explicitUem` on arbitrary `(z, x)`. -/
theorem explicitUem_symplecticMap (z x : Edge Lx Ly → ZMod N) :
    (isClifford_explicitUem Lx Ly N).symplecticMap (z, x) =
      (uemSympZ Lx Ly N x, uemSympX Lx Ly N z) :=
  ((isClifford_explicitUem Lx Ly N).symplecticMap_eq_iff z x _ _).mpr
    ⟨rootOfUnity (x ⬝ᵥ z), by
      rw [rootOfUnity_def, show 2 * Real.pi * Complex.I * ((x ⬝ᵥ z).val : ℂ) / (N : ℂ) =
        ((2 * Real.pi * ((x ⬝ᵥ z).val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I],
      explicitUem_conj_pauliZX_exact Lx Ly N z x⟩

/-- `explicitUem` is range-`6` locality-preserving (in fact range-`4`). -/
theorem isLocalClifford_explicitUem : IsLocalClifford 6 (explicitUem Lx Ly N) := by
  rw [isLocalClifford_def]
  refine ⟨isClifford_explicitUem Lx Ly N, fun e e' hne ↦ ?_⟩
  rw [explicitUem_symplecticMap, explicitUem_symplecticMap] at hne
  have hzero (f : Edge Lx Ly → ZMod N) (hf : f = 0) (u : Edge Lx Ly) : f u = 0 := by rw [hf]; rfl
  have hZX : uemSympZ Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
    ext u; rcases u with q | q <;> simp
  have hXZ : uemSympX Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
    ext u; rcases u with q | q <;> simp
  rcases hne with h | h | h | h
  · exact absurd (hzero _ hZX e') h
  · rcases e with v | v <;> rcases e' with q | q
    · simp only [uemSympX_hEdge, Pi.single_apply, Sum.inl.injEq, reduceCtorEq] at h
      have hv : q = v ∨ (q.1 - 1, q.2) = v := by
        by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2])
      rcases hv with rfl | hv
      · simp
      · rw [← hv]; refine (siteDist_triangle _ (Site.vertex q) _).trans ?_
        rw [siteDist_comm (Site.edge (hEdge q)) (Site.vertex q), siteDist_vertex_hEdge,
          siteDist_vertex_hEdge_left]; omega
    · simp only [uemSympX_vEdge, Pi.single_apply, reduceCtorEq, Sum.inl.injEq] at h
      have hv : (q.1 - 1, q.2 + 1) = v := by by_contra hc; exact h (by simp [hc])
      rw [← hv]
      have h1 : siteDist (Site.edge (vEdge q)) (Site.plaq (q.1 - 1, q.2)) = 1 := by
        rw [siteDist_comm]
        have h' := siteDist_plaq_vEdge_right (q.1 - 1, q.2)
        dsimp only at h'
        rwa [sub_add_cancel] at h'
      have h2 : siteDist (Site.plaq (q.1 - 1, q.2)) (Site.edge (hEdge (q.1 - 1, q.2 + 1))) = 1 :=
        siteDist_plaq_hEdge_top (q.1 - 1, q.2)
      exact (siteDist_triangle (Site.edge (vEdge q)) (Site.plaq (q.1 - 1, q.2))
        (Site.edge (hEdge (q.1 - 1, q.2 + 1)))).trans (by omega)
    · simp only [uemSympX_hEdge, Pi.single_apply, reduceCtorEq, Sum.inr.injEq, sub_self,
        zero_add] at h
      have hv : q = v ∨ (q.1, q.2 - 1) = v ∨ (q.1 + 1, q.2) = v := by
        by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2.1, hc.2.2])
      rcases hv with rfl | rfl | hv
      · have h1 := siteDist_vertex_hEdge q
        have h2 := siteDist_vertex_vEdge q
        rw [siteDist_comm] at h1
        exact (siteDist_triangle (Site.edge (hEdge q)) (Site.vertex q)
          (Site.edge (vEdge q))).trans (by omega)
      · have h1 := siteDist_vertex_hEdge q
        have h2 := siteDist_vertex_vEdge_down q
        rw [siteDist_comm] at h1
        exact (siteDist_triangle (Site.edge (hEdge q)) (Site.vertex q)
          (Site.edge (vEdge (q.1, q.2 - 1)))).trans (by omega)
      · rw [← hv]
        have h1 := siteDist_plaq_hEdge q
        have h2 := siteDist_plaq_vEdge_right q
        rw [siteDist_comm] at h1
        exact (siteDist_triangle (Site.edge (hEdge q)) (Site.plaq q)
          (Site.edge (vEdge (q.1 + 1, q.2)))).trans (by omega)
    · simp only [uemSympX_vEdge, Pi.single_apply, Sum.inr.injEq, reduceCtorEq] at h
      have hv : q = v ∨ (q.1, q.2 + 1) = v := by
        by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2])
      rcases hv with rfl | rfl
      · simp
      · have h1 : siteDist (Site.edge (vEdge q)) (Site.vertex (q.1, q.2 + 1)) = 1 := by
          rw [siteDist_comm]
          have h' := siteDist_vertex_vEdge_down (q.1, q.2 + 1)
          dsimp only at h'
          rwa [add_sub_cancel_right] at h'
        have h2 := siteDist_vertex_vEdge (q.1, q.2 + 1)
        exact (siteDist_triangle (Site.edge (vEdge q)) (Site.vertex (q.1, q.2 + 1))
          (Site.edge (vEdge (q.1, q.2 + 1)))).trans (by omega)
  · rcases e with v | v <;> rcases e' with q | q
    · simp only [uemSympZ_hEdge, Pi.single_apply, Sum.inl.injEq, reduceCtorEq] at h
      have hv : q = v ∨ (q.1, q.2 - 1) = v := by
        by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2])
      rcases hv with rfl | rfl
      · simp
      · have h1 := siteDist_plaq_hEdge (q.1, q.2 - 1)
        have h2 : siteDist (Site.edge (hEdge q)) (Site.plaq (q.1, q.2 - 1)) = 1 := by
          rw [siteDist_comm]
          have h' := siteDist_plaq_hEdge_top (q.1, q.2 - 1)
          dsimp only at h'
          rwa [sub_add_cancel] at h'
        exact (siteDist_triangle (Site.edge (hEdge q)) (Site.plaq (q.1, q.2 - 1))
          (Site.edge (hEdge (q.1, q.2 - 1)))).trans (by omega)
    · simp only [uemSympZ_vEdge, Pi.single_apply, Sum.inl.injEq, reduceCtorEq] at h
      have hv : q = v ∨ (q.1 - 1, q.2) = v ∨ (q.1, q.2 + 1) = v := by
        by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2.1, hc.2.2])
      rcases hv with rfl | hv | rfl
      · have h1 := siteDist_vertex_vEdge q
        have h2 := siteDist_vertex_hEdge q
        rw [siteDist_comm] at h1
        exact (siteDist_triangle (Site.edge (vEdge q)) (Site.vertex q)
          (Site.edge (hEdge q))).trans (by omega)
      · rw [← hv]
        have h1 := siteDist_vertex_vEdge q
        have h2 := siteDist_vertex_hEdge_left q
        rw [siteDist_comm] at h1
        exact (siteDist_triangle (Site.edge (vEdge q)) (Site.vertex q)
          (Site.edge (hEdge (q.1 - 1, q.2)))).trans (by omega)
      · have h1 := siteDist_plaq_vEdge q
        have h2 := siteDist_plaq_hEdge_top q
        rw [siteDist_comm] at h1
        exact (siteDist_triangle (Site.edge (vEdge q)) (Site.plaq q)
          (Site.edge (hEdge (q.1, q.2 + 1)))).trans (by omega)
    · simp only [uemSympZ_hEdge, Pi.single_apply, reduceCtorEq, Sum.inr.injEq] at h
      have hv : (q.1 + 1, q.2 - 1) = v := by by_contra hc; exact h (by simp [hc])
      rw [← hv]
      have h1 : siteDist (Site.edge (hEdge q)) (Site.vertex (q.1 + 1, q.2)) = 1 := by
        rw [siteDist_comm]
        have h' := siteDist_vertex_hEdge_left (q.1 + 1, q.2)
        dsimp only at h'
        rwa [add_sub_cancel_right] at h'
      have h2 : siteDist (Site.vertex (q.1 + 1, q.2))
          (Site.edge (vEdge (q.1 + 1, q.2 - 1))) = 1 :=
        siteDist_vertex_vEdge_down (q.1 + 1, q.2)
      exact (siteDist_triangle (Site.edge (hEdge q)) (Site.vertex (q.1 + 1, q.2))
        (Site.edge (vEdge (q.1 + 1, q.2 - 1)))).trans (by omega)
    · simp only [uemSympZ_vEdge, Pi.single_apply, reduceCtorEq, Sum.inr.injEq] at h
      have hv : q = v ∨ (q.1 + 1, q.2) = v := by
        by_contra hc; push Not at hc; exact h (by simp [hc.1, hc.2])
      rcases hv with rfl | hv
      · simp
      · rw [← hv]
        have h1 := siteDist_plaq_vEdge q
        have h2 := siteDist_plaq_vEdge_right q
        rw [siteDist_comm] at h1
        exact (siteDist_triangle (Site.edge (vEdge q)) (Site.plaq q)
          (Site.edge (vEdge (q.1 + 1, q.2)))).trans (by omega)
  · exact absurd (hzero _ hXZ e') h

omit [NeZero N] in
/-- Exact action of `uemSympZ` on `G1 *ᵥ a`: maps `G1 *ᵥ a` to `-(G2 *ᵥ a)`. -/
@[simp] theorem uemSympZ_G1_mulVec (a : Coord Lx Ly → ZMod N) :
    uemSympZ Lx Ly N (G1 Lx Ly N *ᵥ a) = -(G2 Lx Ly N *ᵥ a) := by
  ext e; rcases e with q | q
  · simp only [uemSympZ_hEdge, G1_mulVec_hEdge, G1_mulVec_vEdge, Pi.neg_apply, G2_mulVec_hEdge,
      sub_add_cancel]
    ring
  · simp only [uemSympZ_vEdge, G1_mulVec_hEdge, G1_mulVec_vEdge, Pi.neg_apply, G2_mulVec_vEdge,
      sub_add_cancel]
    ring

omit [NeZero N] in
/-- Exact action of `uemSympX` on `-(G2 *ᵥ b)`: maps `-(G2 *ᵥ b)` to `G1 *ᵥ b`. -/
@[simp] theorem uemSympX_neg_G2_mulVec (b : Coord Lx Ly → ZMod N) :
    uemSympX Lx Ly N (-(G2 Lx Ly N *ᵥ b)) = G1 Lx Ly N *ᵥ b := by
  ext e; rcases e with q | q
  · simp only [uemSympX_hEdge, Pi.neg_apply, G2_mulVec_hEdge, G2_mulVec_vEdge, G1_mulVec_hEdge,
      add_sub_cancel_right]
    ring
  · simp only [uemSympX_vEdge, Pi.neg_apply, G2_mulVec_hEdge, G2_mulVec_vEdge, G1_mulVec_vEdge,
      add_sub_cancel_right]
    ring

omit [NeZero N] in
/-- Exact stabilizer action of `uemSympZ` on `starVec v`: maps `a_v` to `-b_{p(v)}`. -/
@[simp] theorem uemSympZ_starVec (v : Coord Lx Ly) :
    uemSympZ Lx Ly N (starVec Lx Ly N v) = -plaqVec Lx Ly N v := by
  rw [← G1_mulVec_single, ← G2_mulVec_single, uemSympZ_G1_mulVec]

omit [NeZero N] in
/-- Exact stabilizer action of `uemSympX` on `-plaqVec v`: maps `-b_{p(v)}` to `a_v`. -/
@[simp] theorem uemSympX_neg_plaqVec (v : Coord Lx Ly) :
    uemSympX Lx Ly N (-plaqVec Lx Ly N v) = starVec Lx Ly N v := by
  rw [← G1_mulVec_single, ← G2_mulVec_single, uemSympX_neg_G2_mulVec]

/-- Exact conjugation of `starFamily a` by `explicitUem` (L1190):
`U_{em} \mathsf{A}(a) U_{em}^\dagger = \mathsf{B}(a)`. -/
theorem explicitUem_conj_starFamily (a : Coord Lx Ly → ZMod N) :
    (explicitUem Lx Ly N).1 * starFamily Lx Ly N a * (explicitUem Lx Ly N).1ᴴ =
      plaqFamily Lx Ly N a := by
  rw [starFamily_def, plaqFamily_def, explicitUem_conj_pauliZX_exact, dotProduct_zero,
    rootOfUnity_zero, one_smul, uemSympZ_G1_mulVec]
  congr 1; ext e; rcases e with q | q <;> simp

/-- Exact conjugation of `plaqFamily b` by `explicitUem` (L1190):
`U_{em} \mathsf{B}(b) U_{em}^\dagger = \mathsf{A}(b)`. -/
theorem explicitUem_conj_plaqFamily (b : Coord Lx Ly → ZMod N) :
    (explicitUem Lx Ly N).1 * plaqFamily Lx Ly N b * (explicitUem Lx Ly N).1ᴴ =
      starFamily Lx Ly N b := by
  rw [plaqFamily_def, starFamily_def, explicitUem_conj_pauliZX_exact, zero_dotProduct,
    rootOfUnity_zero, one_smul, uemSympX_neg_G2_mulVec]
  congr 1; ext e; rcases e with q | q <;> simp

/-- Exact conjugation of `starOp v 1` by `explicitUem` (L1190):
`U_{em} A_v^{(1)} U_{em}^\dagger = B_{p(v)}^{(-1)}`. -/
@[simp] theorem explicitUem_conj_starOp (v : Coord Lx Ly) :
    (explicitUem Lx Ly N).1 * starOp Lx Ly N v 1 * (explicitUem Lx Ly N).1ᴴ =
      plaqOp Lx Ly N v (-1) := by
  rw [← starFamily_single, explicitUem_conj_starFamily, plaqFamily_single]

/-- Exact conjugation of `plaqOp v (-1)` by `explicitUem` (L1190):
`U_{em} B_{p(v)}^{(-1)} U_{em}^\dagger = A_v^{(1)}`. -/
@[simp] theorem explicitUem_conj_plaqOp (v : Coord Lx Ly) :
    (explicitUem Lx Ly N).1 * plaqOp Lx Ly N v (-1) * (explicitUem Lx Ly N).1ᴴ =
      starOp Lx Ly N v 1 := by
  rw [← plaqFamily_single, explicitUem_conj_plaqFamily, starFamily_single]

/-- `explicitUem` is a diagonal $\mathbb{Z}_N$ $e$-$m$ exchange unitary. -/
theorem explicitUem_isDiagonalZNEMExchange :
    IsDiagonalZNEMExchange 6 (explicitUem Lx Ly N) :=
  ⟨isLocalClifford_explicitUem Lx Ly N,
   explicitUem_conj_starOp Lx Ly N,
   explicitUem_conj_plaqOp Lx Ly N⟩

/-- `explicitUem` is a general $\mathbb{Z}_N$ $e$-$m$ exchanging symmetry (Definition 2). -/
theorem explicitUem_isZNEMSymmetry :
    IsZNEMSymmetry 6 (explicitUem Lx Ly N) := by
  rw [isZNEMSymmetry_def]
  refine ⟨isLocalClifford_explicitUem Lx Ly N, 1, 1, 1, 1,
    one_mul 1, one_mul 1, one_mul 1, one_mul 1, ?_, ?_, ?_, ?_,
    by simp, by simp,
    fun a ↦ by simp [explicitUem_conj_starFamily],
    fun b ↦ by simp [explicitUem_conj_plaqFamily]⟩ <;>
  · rw [isLocalOpMap_def]; intro p q hne
    have hpq : p = q := by by_contra hc; exact hne (Matrix.one_apply_ne hc)
    subst hpq; simp

/-- `explicitUem` at `N = 2` is a diagonal $\mathbb{Z}_2$ $e$-$m$ exchange unitary. -/
theorem explicitUem_isDiagonalZ2EMExchange :
    IsDiagonalZ2EMExchange 6 (explicitUem Lx Ly 2) :=
  ⟨isLocalClifford_explicitUem Lx Ly 2,
   fun v ↦ by rw [explicitUem_conj_starOp, show (-1 : ZMod 2) = 1 from rfl],
   fun v ↦ by
     conv_lhs => rw [show (1 : ZMod 2) = -1 from rfl]
     exact explicitUem_conj_plaqOp Lx Ly 2 v⟩

/-- `explicitUem` at `N = 2` is a general $\mathbb{Z}_2$ $e$-$m$ exchanging symmetry
(Definition 1). -/
theorem explicitUem_isZ2EMSymmetry :
    IsZ2EMSymmetry 6 (explicitUem Lx Ly 2) := by
  rw [isZ2EMSymmetry_def]
  refine ⟨isLocalClifford_explicitUem Lx Ly 2, fun v ↦ {v}, fun p ↦ {p}, ?_, ?_, ?_, ?_⟩
  · intro v q hq; rw [Finset.mem_singleton.mp hq, siteDist_comm, siteDist_vertex_plaq]; omega
  · intro p w hw; rw [Finset.mem_singleton.mp hw, siteDist_vertex_plaq]; omega
  · intro v; rw [Finset.noncommProd_singleton, explicitUem_conj_starOp,
      show (-1 : ZMod 2) = 1 from rfl]
  · intro p; rw [Finset.noncommProd_singleton]
    conv_lhs => rw [show (1 : ZMod 2) = -1 from rfl]
    exact explicitUem_conj_plaqOp Lx Ly 2 p

end ExactConjugation

end Papers.arxiv_2610_02097

