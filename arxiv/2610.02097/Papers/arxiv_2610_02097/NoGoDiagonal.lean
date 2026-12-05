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

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Diagonal No-Go Theorem for Order-Two Clifford $e$-$m$ Exchange

Formalization of the L-shaped string obstruction (Sections 2.2 and 3.2 of arXiv:2610.02097v2):
any locality-preserving Clifford unitary on a sufficiently large periodic square lattice that
exchanges vertex and plaquette stabilizers diagonally (`A_v^{(1)} ↔ B_{p(v)}^{(-1)}`) over an even
modulus `N` satisfies `U ^ 2 ⊄ ℂ · I` (`no_go_diagonal_even_N`). Specializing to `N = 2` gives
Theorem 2 (`theorem_2_clifford_em_not_z2_diagonal`).
-/

public section

namespace Papers.arxiv_2610_02097

open Matrix WeylHeisenberg

/-! ## 1. Metric neighborhood bounds for edge boxes -/

section BoxNeighborhood

private lemma zmod_natCast_sub_val {M a b : ℕ} (ha : a < M) (hb : b < M) :
    ((a : ZMod M) - (b : ZMod M)).val = if b ≤ a then a - b else M + a - b := by
  by_cases h : b ≤ a
  · simp only [h, ↓reduceIte]
    rw [← Nat.cast_sub h, ZMod.val_natCast_of_lt (by omega)]
  · simp only [h, ↓reduceIte]
    have heq : (a : ZMod M) - (b : ZMod M) = ((M + a - b : ℕ) : ZMod M) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [heq, ZMod.val_natCast_of_lt (by omega)]

private lemma cycDist_natCast_bounds {M R x y : ℕ} (hx : x < M) (hy : y < M)
    (hR1 : R < y) (hR2 : y + R < M)
    (hd : cycDist M (x : ZMod M) (y : ZMod M) ≤ R) :
    y - R ≤ x ∧ x ≤ y + R := by
  rw [cycDist_def, zmod_natCast_sub_val hx hy, zmod_natCast_sub_val hy hx] at hd
  split_ifs at hd <;> omega

private lemma inEdgeBox_iff_siteFine {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ < Lx) (hyL : y₁ < Ly) (e : Edge Lx Ly) :
    inEdgeBox x₀ x₁ y₀ y₁ e ↔
      2 * x₀ ≤ (siteFine (Site.edge e)).1.val ∧ (siteFine (Site.edge e)).1.val ≤ 2 * x₁ ∧
      2 * y₀ ≤ (siteFine (Site.edge e)).2.val ∧ (siteFine (Site.edge e)).2.val ≤ 2 * y₁ := by
  rcases e with v | v
  · have hv1 := ZMod.val_lt v.1
    have hv2 := ZMod.val_lt v.2
    rw [inEdgeBox_hEdge_iff x₀ x₁ y₀ y₁ hxL hyL, siteFine_hEdge]
    simp only [ZMod.val_natCast_of_lt (by omega : 2 * v.1.val + 1 < 2 * Lx),
      ZMod.val_natCast_of_lt (by omega : 2 * v.2.val < 2 * Ly)]
    omega
  · have hv1 := ZMod.val_lt v.1
    have hv2 := ZMod.val_lt v.2
    rw [inEdgeBox_vEdge_iff x₀ x₁ y₀ y₁ hxL hyL, siteFine_vEdge]
    simp only [ZMod.val_natCast_of_lt (by omega : 2 * v.1.val < 2 * Lx),
      ZMod.val_natCast_of_lt (by omega : 2 * v.2.val + 1 < 2 * Ly)]
    omega

/-- An edge within `siteDist ≤ R` of an edge in `inEdgeBox x₀ x₁ y₀ y₁` lies in the padded box
`inEdgeBox (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m)` whenever `R < 2 * m` and the padded box fits inside
the torus. -/
theorem inEdgeBox_of_siteDist_le {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {x₀ x₁ y₀ y₁ R m : ℕ} (hRm : R < 2 * m)
    (hx0 : m ≤ x₀) (hx1 : x₁ + m < Lx) (hy0 : m ≤ y₀) (hy1 : y₁ + m < Ly)
    {e e' : Edge Lx Ly} (he : inEdgeBox x₀ x₁ y₀ y₁ e)
    (hd : siteDist (Site.edge e') (Site.edge e) ≤ R) :
    inEdgeBox (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m) e' := by
  have heF := (inEdgeBox_iff_siteFine x₀ x₁ y₀ y₁ (by omega) (by omega) e).mp he
  rw [inEdgeBox_iff_siteFine (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m) hx1 hy1 e']
  rw [siteDist_def] at hd
  have hdx : cycDist (2 * Lx) ((siteFine (Site.edge e')).1.val : ZMod (2 * Lx))
      ((siteFine (Site.edge e)).1.val : ZMod (2 * Lx)) ≤ R := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; omega
  have hdy : cycDist (2 * Ly) ((siteFine (Site.edge e')).2.val : ZMod (2 * Ly))
      ((siteFine (Site.edge e)).2.val : ZMod (2 * Ly)) ≤ R := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; omega
  have hbx := cycDist_natCast_bounds (ZMod.val_lt _) (ZMod.val_lt _) (by omega) (by omega) hdx
  have hby := cycDist_natCast_bounds (ZMod.val_lt _) (ZMod.val_lt _) (by omega) (by omega) hdy
  omega

end BoxNeighborhood

/-! ## 2. Clifford involution and diagonal stabilizer action on symplectic space -/

section SymplecticHelpers

variable {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]

/-- If `U ^ 2` is proportional to the identity matrix, then `hC.symplecticMap` is an involution. -/
theorem IsClifford.symplecticMap_involutive_of_sq_prop_id
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ} (hC : IsClifford U)
    (hsq : IsProportionalToId (U.1 ^ 2)) (u : (Edge Lx Ly → ZMod N) × (Edge Lx Ly → ZMod N)) :
    hC.symplecticMap (hC.symplecticMap u) = u := by
  have hUU_coe : (U * U).1 = U.1 ^ 2 := by rw [Submonoid.coe_mul, sq]
  have hU2_prop : IsProportionalToId (U * U).1 := by rwa [hUU_coe]
  obtain ⟨c, hc_norm, hc_eq⟩ :=
    (upToPhase_def _ _).mp ((upToPhase_one_iff_isProportionalToId (U * U)).mpr hU2_prop)
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; norm_num
  have hfix : (hC.mul hC).symplecticMap u = u := by
    rcases u with ⟨z, x⟩
    rw [(hC.mul hC).symplecticMap_eq_iff]
    refine ⟨1, norm_one, ?_⟩
    rw [hc_eq, conjTranspose_smul, conjTranspose_one, smul_mul_assoc, Matrix.one_mul,
      mul_smul_comm, Matrix.mul_one, smul_smul, mul_comm (star c) c, hcc]
  rw [IsClifford.symplecticMap_mul hC hC] at hfix
  exact hfix

/-- Diagonal `e`-`m` exchange acts on `(0, G1 *ᵥ a)` as `(-(G2 *ᵥ a), 0)`. -/
theorem IsDiagonalZNEMExchange.symplecticMap_G1 {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ} (hU : IsDiagonalZNEMExchange R U)
    (a : Coord Lx Ly → ZMod N) :
    hU.localClifford.isClifford.symplecticMap (0, G1 Lx Ly N *ᵥ a) = (-(G2 Lx Ly N *ᵥ a), 0) := by
  have hstar (v : Coord Lx Ly) :
      hU.localClifford.isClifford.symplecticMap (0, starVec Lx Ly N v) =
        (-plaqVec Lx Ly N v, 0) :=
    (hU.localClifford.isClifford.symplecticMap_eq_iff _ _ _ _).mpr ⟨1, norm_one, by
      simpa [starOp_def, plaqOp_def, one_smul, neg_smul] using hU.conj_star v⟩
  have hG1 : (0, G1 Lx Ly N *ᵥ a) =
      ∑ v : Coord Lx Ly, a v • ((0 : Edge Lx Ly → ZMod N), starVec Lx Ly N v) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun e ↦ ?_)
    simp [Prod.snd_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, starVec_def, mul_comm]
  have hG2 : (-(G2 Lx Ly N *ᵥ a), (0 : Edge Lx Ly → ZMod N)) =
      ∑ v : Coord Lx Ly, a v • (-plaqVec Lx Ly N v, (0 : Edge Lx Ly → ZMod N)) := by
    refine Prod.ext (funext fun e ↦ ?_) (by simp [Prod.snd_sum])
    simp [Prod.fst_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, plaqVec_def, mul_comm]
  rw [hG1, map_sum, hG2]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, hstar v]

/-- Diagonal `e`-`m` exchange acts on `(G2 *ᵥ b, 0)` as `(0, -(G1 *ᵥ b))`. -/
theorem IsDiagonalZNEMExchange.symplecticMap_G2 {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ} (hU : IsDiagonalZNEMExchange R U)
    (b : Coord Lx Ly → ZMod N) :
    hU.localClifford.isClifford.symplecticMap (G2 Lx Ly N *ᵥ b, 0) = (0, -(G1 Lx Ly N *ᵥ b)) := by
  have hplaq (p : Coord Lx Ly) :
      hU.localClifford.isClifford.symplecticMap (plaqVec Lx Ly N p, 0) =
        (0, -starVec Lx Ly N p) := by
    have hneg : hU.localClifford.isClifford.symplecticMap (-plaqVec Lx Ly N p, 0) =
        (0, starVec Lx Ly N p) :=
      (hU.localClifford.isClifford.symplecticMap_eq_iff _ _ _ _).mpr ⟨1, norm_one, by
        simpa [starOp_def, plaqOp_def, one_smul, neg_smul] using hU.conj_plaq p⟩
    have h := congrArg Neg.neg hneg
    simpa [← map_neg] using h
  have hG2 : (G2 Lx Ly N *ᵥ b, (0 : Edge Lx Ly → ZMod N)) =
      ∑ p : Coord Lx Ly, b p • (plaqVec Lx Ly N p, (0 : Edge Lx Ly → ZMod N)) := by
    refine Prod.ext (funext fun e ↦ ?_) (by simp [Prod.snd_sum])
    simp [Prod.fst_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, plaqVec_def, mul_comm]
  have hG1 : ((0 : Edge Lx Ly → ZMod N), -(G1 Lx Ly N *ᵥ b)) =
      ∑ p : Coord Lx Ly, b p • ((0 : Edge Lx Ly → ZMod N), -starVec Lx Ly N p) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun e ↦ ?_)
    simp [Prod.snd_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, starVec_def, mul_comm]
  rw [hG2, map_sum, hG1]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, hplaq p]

private lemma norm_rootOfUnity_eq_one {M : ℕ} (a : ZMod M) : ‖rootOfUnity a‖ = 1 := by
  rw [rootOfUnity_def, show 2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ) =
    ((2 * Real.pi * (a.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma symplecticMap_of_upToPhase_dressing {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ} (hU : IsDiagonalZNEMExchange R U)
    {z_e x_m : Edge Lx Ly → ZMod N} {r s : Coord Lx Ly → ZMod N}
    (hup : UpToPhase (U.1 * pauliZX z_e 0 * U.1ᴴ)
      (pauliZX 0 x_m * starFamily Lx Ly N r * plaqFamilyPos Lx Ly N s)) :
    hU.localClifford.isClifford.symplecticMap (z_e, 0) =
      (G2 Lx Ly N *ᵥ s, x_m + G1 Lx Ly N *ᵥ r) := by
  rw [hU.localClifford.isClifford.symplecticMap_eq_iff]
  rcases (upToPhase_def _ _).mp hup with ⟨c, hc, hce⟩
  refine ⟨c * rootOfUnity (-((x_m + G1 Lx Ly N *ᵥ r) ⬝ᵥ (G2 Lx Ly N *ᵥ s))),
    by rw [norm_mul, hc, norm_rootOfUnity_eq_one, one_mul], ?_⟩
  rw [hce, starFamily_def, plaqFamilyPos_def, pauliZX_mul, dotProduct_zero, neg_zero,
    rootOfUnity_zero, one_smul, add_zero, pauliZX_mul, zero_add, add_zero, smul_smul]

omit [NeZero N] in
private lemma G1_mulVec_dotProduct_G2_mulVec (a b : Coord Lx Ly → ZMod N) :
    (G1 Lx Ly N *ᵥ a) ⬝ᵥ (G2 Lx Ly N *ᵥ b) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    G2_transpose_mul_G1, Matrix.zero_mulVec, zero_dotProduct]

omit [NeZero N] in
private lemma G2_mulVec_dotProduct_G1_mulVec (a b : Coord Lx Ly → ZMod N) :
    (G2 Lx Ly N *ᵥ a) ⬝ᵥ (G1 Lx Ly N *ᵥ b) = 0 := by
  rw [dotProduct_comm, G1_mulVec_dotProduct_G2_mulVec]

end SymplecticHelpers

/-! ## 3. Straight-segment electric and magnetic string operators -/

section StringOperators

variable (Lx Ly N : ℕ)

/-- Horizontal direct-lattice electric `Z`-string from `(x₀, y)` to `(x₁, y)`. -/
def hStringZ (x₀ x₁ y : ℕ) : Edge Lx Ly → ZMod N
  | Sum.inl u => if x₀ ≤ u.1.val ∧ u.1.val < x₁ ∧ u.2.val = y then 1 else 0
  | Sum.inr _ => 0

/-- Horizontal dual-lattice magnetic `X`-string from `(x₀, y)` to `(x₁, y)`. -/
def hStringX (x₀ x₁ y : ℕ) : Edge Lx Ly → ZMod N
  | Sum.inl _ => 0
  | Sum.inr u => if x₀ < u.1.val ∧ u.1.val ≤ x₁ ∧ u.2.val = y then 1 else 0

/-- Vertical direct-lattice electric `Z`-string from `(x, y₀)` to `(x, y₁)`. -/
def vStringZ (x y₀ y₁ : ℕ) : Edge Lx Ly → ZMod N
  | Sum.inl _ => 0
  | Sum.inr u => if u.1.val = x ∧ y₀ ≤ u.2.val ∧ u.2.val < y₁ then 1 else 0

/-- Vertical dual-lattice magnetic `X`-string from `(x, y₀)` to `(x, y₁)`. -/
def vStringX (x y₀ y₁ : ℕ) : Edge Lx Ly → ZMod N
  | Sum.inl u => if u.1.val = x ∧ y₀ < u.2.val ∧ u.2.val ≤ y₁ then -1 else 0
  | Sum.inr _ => 0

/-- Definitional formula for `hStringZ`. -/
theorem hStringZ_def (x₀ x₁ y : ℕ) :
    hStringZ Lx Ly N x₀ x₁ y = fun e ↦ match e with
      | Sum.inl u => if x₀ ≤ u.1.val ∧ u.1.val < x₁ ∧ u.2.val = y then 1 else 0
      | Sum.inr _ => 0 := by funext e; cases e <;> rfl

/-- Definitional formula for `hStringX`. -/
theorem hStringX_def (x₀ x₁ y : ℕ) :
    hStringX Lx Ly N x₀ x₁ y = fun e ↦ match e with
      | Sum.inl _ => 0
      | Sum.inr u => if x₀ < u.1.val ∧ u.1.val ≤ x₁ ∧ u.2.val = y then 1 else 0 := by
  funext e; cases e <;> rfl

/-- Definitional formula for `vStringZ`. -/
theorem vStringZ_def (x y₀ y₁ : ℕ) :
    vStringZ Lx Ly N x y₀ y₁ = fun e ↦ match e with
      | Sum.inl _ => 0
      | Sum.inr u => if u.1.val = x ∧ y₀ ≤ u.2.val ∧ u.2.val < y₁ then 1 else 0 := by
  funext e; cases e <;> rfl

/-- Definitional formula for `vStringX`. -/
theorem vStringX_def (x y₀ y₁ : ℕ) :
    vStringX Lx Ly N x y₀ y₁ = fun e ↦ match e with
      | Sum.inl u => if u.1.val = x ∧ y₀ < u.2.val ∧ u.2.val ≤ y₁ then -1 else 0
      | Sum.inr _ => 0 := by funext e; cases e <;> rfl

/-- Evaluation of `hStringZ` on a horizontal edge. -/
@[simp] theorem hStringZ_hEdge (x₀ x₁ y : ℕ) (u : Coord Lx Ly) :
    hStringZ Lx Ly N x₀ x₁ y (hEdge u) =
      if x₀ ≤ u.1.val ∧ u.1.val < x₁ ∧ u.2.val = y then 1 else 0 := by rfl

/-- Evaluation of `hStringZ` on a vertical edge. -/
@[simp] theorem hStringZ_vEdge (x₀ x₁ y : ℕ) (u : Coord Lx Ly) :
    hStringZ Lx Ly N x₀ x₁ y (vEdge u) = 0 := by rfl

/-- Evaluation of `hStringX` on a horizontal edge. -/
@[simp] theorem hStringX_hEdge (x₀ x₁ y : ℕ) (u : Coord Lx Ly) :
    hStringX Lx Ly N x₀ x₁ y (hEdge u) = 0 := by rfl

/-- Evaluation of `hStringX` on a vertical edge. -/
@[simp] theorem hStringX_vEdge (x₀ x₁ y : ℕ) (u : Coord Lx Ly) :
    hStringX Lx Ly N x₀ x₁ y (vEdge u) =
      if x₀ < u.1.val ∧ u.1.val ≤ x₁ ∧ u.2.val = y then 1 else 0 := by rfl

/-- Evaluation of `vStringZ` on a horizontal edge. -/
@[simp] theorem vStringZ_hEdge (x y₀ y₁ : ℕ) (u : Coord Lx Ly) :
    vStringZ Lx Ly N x y₀ y₁ (hEdge u) = 0 := by rfl

/-- Evaluation of `vStringZ` on a vertical edge. -/
@[simp] theorem vStringZ_vEdge (x y₀ y₁ : ℕ) (u : Coord Lx Ly) :
    vStringZ Lx Ly N x y₀ y₁ (vEdge u) =
      if u.1.val = x ∧ y₀ ≤ u.2.val ∧ u.2.val < y₁ then 1 else 0 := by rfl

/-- Evaluation of `vStringX` on a horizontal edge. -/
@[simp] theorem vStringX_hEdge (x y₀ y₁ : ℕ) (u : Coord Lx Ly) :
    vStringX Lx Ly N x y₀ y₁ (hEdge u) =
      if u.1.val = x ∧ y₀ < u.2.val ∧ u.2.val ≤ y₁ then -1 else 0 := by rfl

/-- Evaluation of `vStringX` on a vertical edge. -/
@[simp] theorem vStringX_vEdge (x y₀ y₁ : ℕ) (u : Coord Lx Ly) :
    vStringX Lx Ly N x y₀ y₁ (vEdge u) = 0 := by rfl

private lemma zmod_pred_val {L : ℕ} [NeZero L] (a : ZMod L) :
    (a - 1).val = if a.val = 0 then L - 1 else a.val - 1 := by
  have ha := ZMod.val_lt a
  by_cases h0 : a.val = 0
  · simp only [h0, ↓reduceIte]
    have ha0 : a = 0 := (ZMod.val_eq_zero a).mp h0
    rw [ha0, zero_sub, show (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) by
      rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one, ZMod.natCast_self, zero_sub],
      ZMod.val_natCast_of_lt (by omega)]
  · simp only [h0, ↓reduceIte]
    rw [show a - 1 = ((a.val - 1 : ℕ) : ZMod L) by
      rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_succ_val {L : ℕ} [NeZero L] (a : ZMod L) :
    (a + 1).val = if a.val + 1 = L then 0 else a.val + 1 := by
  have ha := ZMod.val_lt a
  by_cases htop : a.val + 1 = L
  · simp only [htop, ↓reduceIte]
    rw [show a + 1 = ((a.val + 1 : ℕ) : ZMod L) by push_cast; rw [ZMod.natCast_zmod_val],
      htop, ZMod.natCast_self, ZMod.val_zero]
  · simp only [htop, ↓reduceIte]
    rw [show a + 1 = ((a.val + 1 : ℕ) : ZMod L) by push_cast; rw [ZMod.natCast_zmod_val],
      ZMod.val_natCast_of_lt (by omega)]

private lemma coord_eq_natCast_iff {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {a b : ℕ} (ha : a < Lx) (hb : b < Ly) (v : Coord Lx Ly) :
    v = ((a : ZMod Lx), (b : ZMod Ly)) ↔ v.1.val = a ∧ v.2.val = b := by
  constructor
  · rintro rfl
    exact ⟨ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (by rw [← h1, ZMod.natCast_zmod_val]) (by rw [← h2, ZMod.natCast_zmod_val])

/-- Syndrome of the horizontal electric string `hStringZ x₀ x₁ y`. -/
theorem G1_transpose_mulVec_hStringZ [NeZero Lx] [NeZero Ly] {x₀ x₁ y : ℕ}
    (hx0 : 0 < x₀) (hx01 : x₀ < x₁) (hx1 : x₁ + 1 < Lx) (hy : y < Ly) :
    (G1 Lx Ly N)ᵀ *ᵥ hStringZ Lx Ly N x₀ x₁ y =
      Pi.single ((x₀ : ZMod Lx), (y : ZMod Ly)) 1 -
        Pi.single ((x₁ : ZMod Lx), (y : ZMod Ly)) 1 := by
  ext v
  have hv1 := ZMod.val_lt v.1
  rw [G1_transpose_mulVec, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [hStringZ_hEdge, hStringZ_vEdge, sub_self, add_zero, zmod_pred_val,
    coord_eq_natCast_iff (by omega : x₀ < Lx) hy, coord_eq_natCast_iff (by omega : x₁ < Lx) hy]
  split_ifs <;> first | (ring; done) | omega

/-- Syndrome of the horizontal magnetic string `hStringX x₀ x₁ y`. -/
theorem G2_transpose_mulVec_hStringX [NeZero Lx] [NeZero Ly] {x₀ x₁ y : ℕ}
    (hx01 : x₀ < x₁) (hx1 : x₁ + 1 < Lx) (hy : y < Ly) :
    (G2 Lx Ly N)ᵀ *ᵥ hStringX Lx Ly N x₀ x₁ y =
      Pi.single ((x₀ : ZMod Lx), (y : ZMod Ly)) 1 -
        Pi.single ((x₁ : ZMod Lx), (y : ZMod Ly)) 1 := by
  ext p
  have hp1 := ZMod.val_lt p.1
  rw [G2_transpose_mulVec, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [hStringX_hEdge, hStringX_vEdge, sub_self, zero_add, zmod_succ_val,
    coord_eq_natCast_iff (by omega : x₀ < Lx) hy, coord_eq_natCast_iff (by omega : x₁ < Lx) hy]
  split_ifs <;> first | (ring; done) | omega

/-- Syndrome of the vertical electric string `vStringZ x y₀ y₁`. -/
theorem G1_transpose_mulVec_vStringZ [NeZero Lx] [NeZero Ly] {x y₀ y₁ : ℕ}
    (hx : x < Lx) (hy0 : 0 < y₀) (hy01 : y₀ < y₁) (hy1 : y₁ + 1 < Ly) :
    (G1 Lx Ly N)ᵀ *ᵥ vStringZ Lx Ly N x y₀ y₁ =
      Pi.single ((x : ZMod Lx), (y₀ : ZMod Ly)) 1 -
        Pi.single ((x : ZMod Lx), (y₁ : ZMod Ly)) 1 := by
  ext v
  have hv2 := ZMod.val_lt v.2
  rw [G1_transpose_mulVec, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [vStringZ_hEdge, vStringZ_vEdge, sub_self, zero_add, zmod_pred_val,
    coord_eq_natCast_iff hx (by omega : y₀ < Ly), coord_eq_natCast_iff hx (by omega : y₁ < Ly)]
  split_ifs <;> first | (ring; done) | omega

/-- Syndrome of the vertical magnetic string `vStringX x y₀ y₁`. -/
theorem G2_transpose_mulVec_vStringX [NeZero Lx] [NeZero Ly] {x y₀ y₁ : ℕ}
    (hx : x < Lx) (hy01 : y₀ < y₁) (hy1 : y₁ + 1 < Ly) :
    (G2 Lx Ly N)ᵀ *ᵥ vStringX Lx Ly N x y₀ y₁ =
      Pi.single ((x : ZMod Lx), (y₀ : ZMod Ly)) 1 -
        Pi.single ((x : ZMod Lx), (y₁ : ZMod Ly)) 1 := by
  ext p
  have hp2 := ZMod.val_lt p.2
  rw [G2_transpose_mulVec, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [vStringX_hEdge, vStringX_vEdge, sub_self, add_zero, zmod_succ_val,
    coord_eq_natCast_iff hx (by omega : y₀ < Ly), coord_eq_natCast_iff hx (by omega : y₁ < Ly)]
  split_ifs <;> first | (ring; done) | omega

private lemma hString_box_support {x₀ x₁ y : ℕ}
    (hx1 : x₁ < Lx) (hy : y + 1 < Ly) :
    (∀ e, hStringZ Lx Ly N x₀ x₁ y e ≠ 0 → inEdgeBox x₀ x₁ y (y + 1) e) ∧
    (∀ e, hStringX Lx Ly N x₀ x₁ y e ≠ 0 → inEdgeBox x₀ x₁ y (y + 1) e) := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases e with u | u
    · simp only [hStringZ_hEdge, ne_eq, ite_eq_right_iff, not_forall] at he
      rcases he with ⟨h, _⟩
      rw [inEdgeBox_hEdge_iff x₀ x₁ y (y + 1) hx1 hy]
      omega
    · simp at he
  · rcases e with u | u
    · simp at he
    · simp only [hStringX_vEdge, ne_eq, ite_eq_right_iff, not_forall] at he
      rcases he with ⟨h, _⟩
      rw [inEdgeBox_vEdge_iff x₀ x₁ y (y + 1) hx1 hy]
      omega

private lemma vString_box_support {x y₀ y₁ : ℕ}
    (hx : x + 1 < Lx) (hy1 : y₁ < Ly) :
    (∀ e, vStringZ Lx Ly N x y₀ y₁ e ≠ 0 → inEdgeBox x (x + 1) y₀ y₁ e) ∧
    (∀ e, vStringX Lx Ly N x y₀ y₁ e ≠ 0 → inEdgeBox x (x + 1) y₀ y₁ e) := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases e with u | u
    · simp at he
    · simp only [vStringZ_vEdge, ne_eq, ite_eq_right_iff, not_forall] at he
      rcases he with ⟨h, _⟩
      rw [inEdgeBox_vEdge_iff x (x + 1) y₀ y₁ hx hy1]
      omega
  · rcases e with u | u
    · simp only [vStringX_hEdge, ne_eq, ite_eq_right_iff, not_forall] at he
      rcases he with ⟨h, _⟩
      rw [inEdgeBox_hEdge_iff x (x + 1) y₀ y₁ hx hy1]
      omega
    · simp at he

/-- Crossing identity: `hStringX x₁ x₂ y₁` and `vStringZ x₂ y₁ y₂` intersect once at
`vEdge (x₂, y₁)`, giving symplectic pairing `-1`. -/
theorem symplecticForm_hStringX_vStringZ [NeZero Lx] [NeZero Ly] {x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ < x₂) (hxL : x₂ < Lx) (hy : y₁ < y₂) (hyL : y₂ < Ly) :
    symplecticForm 0 (hStringX Lx Ly N x₁ x₂ y₁) (vStringZ Lx Ly N x₂ y₁ y₂) 0 = -1 := by
  rw [symplecticForm_def, zero_dotProduct, zero_sub]
  congr 1
  simp only [dotProduct, Fintype.sum_sum_type, hStringX_hEdge, vStringZ_hEdge, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single ((x₂ : ZMod Lx), (y₁ : ZMod Ly))]
  · simp [ZMod.val_natCast_of_lt hxL, ZMod.val_natCast_of_lt (by omega : y₁ < Ly), hx, hy]
  · intro u _ hu
    simp only [hStringX_vEdge, vStringZ_vEdge]
    split_ifs with h1 h2
    · exfalso; exact hu ((coord_eq_natCast_iff hxL (by omega : y₁ < Ly) u).mpr ⟨h2.1, h1.2.2⟩)
    · simp
    · simp
    · simp
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Disjointness identity: `hStringZ x₁ x₂ y₁` and `vStringX x₂ y₁ y₂` have disjoint supports,
giving symplectic pairing `0`. -/
theorem symplecticForm_hStringZ_vStringX [NeZero Lx] [NeZero Ly] {x₁ x₂ y₁ y₂ : ℕ} :
    symplecticForm (hStringZ Lx Ly N x₁ x₂ y₁) 0 0 (vStringX Lx Ly N x₂ y₁ y₂) = 0 := by
  rw [symplecticForm_def, zero_dotProduct, sub_zero]
  simp only [dotProduct, Fintype.sum_sum_type, hStringZ_vEdge, vStringX_vEdge, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  simp only [hStringZ_hEdge, vStringX_hEdge]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

/-- Electric rectangle loop identity: the oriented boundary of `[x₁, x₂] × [y₁, y₂]` equals
`G2 *ᵥ rectM` where `rectM` is the indicator of `[x₁, x₂) × [y₁, y₂)`. -/
theorem electric_loop_eq_G2_mulVec [NeZero Lx] [NeZero Ly] {x₁ x₂ y₁ y₂ : ℕ}
    (hx0 : 0 < x₁) (hx : x₁ < x₂) (hxL : x₂ + 1 < Lx)
    (hy0 : 0 < y₁) (hy : y₁ < y₂) (hyL : y₂ + 1 < Ly) :
    hStringZ Lx Ly N x₁ x₂ y₁ + vStringZ Lx Ly N x₂ y₁ y₂ -
      hStringZ Lx Ly N x₁ x₂ y₂ - vStringZ Lx Ly N x₁ y₁ y₂ =
    G2 Lx Ly N *ᵥ (fun p : Coord Lx Ly ↦
      if x₁ ≤ p.1.val ∧ p.1.val < x₂ ∧ y₁ ≤ p.2.val ∧ p.2.val < y₂ then 1 else 0) := by
  ext e
  rcases e with u | u
  · have hu2 := ZMod.val_lt u.2
    simp only [Pi.sub_apply, Pi.add_apply, hStringZ_hEdge, vStringZ_hEdge, G2_mulVec_hEdge,
      zmod_pred_val]
    split_ifs <;> first | (ring; done) | omega
  · have hu1 := ZMod.val_lt u.1
    simp only [Pi.sub_apply, Pi.add_apply, hStringZ_vEdge, vStringZ_vEdge, G2_mulVec_vEdge,
      zmod_pred_val]
    split_ifs <;> first | (ring; done) | omega

/-- Magnetic rectangle loop identity: the oriented dual boundary of `[x₁, x₂] × [y₁, y₂]` equals
`-(G1 *ᵥ rectN)` where `rectN` is the indicator of `(x₁, x₂] × (y₁, y₂]`. -/
theorem magnetic_loop_eq_neg_G1_mulVec [NeZero Lx] [NeZero Ly] {x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ < x₂) (hxL : x₂ + 1 < Lx) (hy : y₁ < y₂) (hyL : y₂ + 1 < Ly) :
    hStringX Lx Ly N x₁ x₂ y₁ + vStringX Lx Ly N x₂ y₁ y₂ -
      hStringX Lx Ly N x₁ x₂ y₂ - vStringX Lx Ly N x₁ y₁ y₂ =
    -(G1 Lx Ly N *ᵥ (fun v : Coord Lx Ly ↦
      if x₁ < v.1.val ∧ v.1.val ≤ x₂ ∧ y₁ < v.2.val ∧ v.2.val ≤ y₂ then 1 else 0)) := by
  ext e
  rcases e with u | u
  · have hu1 := ZMod.val_lt u.1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, hStringX_hEdge, vStringX_hEdge,
      G1_mulVec_hEdge, zmod_succ_val]
    split_ifs <;> first | (ring; done) | omega
  · have hu2 := ZMod.val_lt u.2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, hStringX_vEdge, vStringX_vEdge,
      G1_mulVec_vEdge, zmod_succ_val]
    split_ifs <;> first | (ring; done) | omega

end StringOperators

/-! ## 4. Diagonal no-go theorem over even `N` and Theorem 2 -/

section DiagonalNoGo

private lemma local_string_dressing {Lx Ly N R : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ} (hU : IsDiagonalZNEMExchange R U)
    {x₀ x₁ y₀ y₁ m : ℕ} (hRm : R < 2 * m)
    (hx0 : m ≤ x₀) (hx1 : x₁ + m + 1 < Lx)
    (hy0 : m ≤ y₀) (hy1 : y₁ + m + 1 < Ly)
    {z_e x_m : Edge Lx Ly → ZMod N}
    (hsyn : (G1 Lx Ly N)ᵀ *ᵥ z_e = (G2 Lx Ly N)ᵀ *ᵥ x_m)
    (hz_box : ∀ e, z_e e ≠ 0 → inEdgeBox x₀ x₁ y₀ y₁ e)
    (hx_box : ∀ e, x_m e ≠ 0 → inEdgeBox x₀ x₁ y₀ y₁ e) :
    ∃ r s : Coord Lx Ly → ZMod N,
      (∀ v, ¬ inInteriorBox (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m) v → r v = 0) ∧
      hU.localClifford.isClifford.symplecticMap (z_e, 0) =
        (G2 Lx Ly N *ᵥ s, x_m + G1 Lx Ly N *ᵥ r) := by
  have hbox_sub : ∀ e : Edge Lx Ly, inEdgeBox x₀ x₁ y₀ y₁ e →
      inEdgeBox (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m) e := fun e he ↦
    inEdgeBox_of_siteDist_le (R := R) hRm hx0 (by omega) hy0 (by omega) he
      (by simp)
  have hsupp_m : ∀ e, ¬ inEdgeBox (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m) e → x_m e = 0 :=
    fun e he ↦ by_contra fun hne ↦ he (hbox_sub e (hx_box e hne))
  have hsupp_U : ∀ e, ¬ inEdgeBox (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m) e →
      (hU.localClifford.isClifford.symplecticMap (z_e, 0)).1 e = 0 ∧
      (hU.localClifford.isClifford.symplecticMap (z_e, 0)).2 e = 0 := by
    intro e he
    by_contra hnot
    have hne : (hU.localClifford.isClifford.symplecticMap (z_e, 0)).1 e ≠ 0 ∨
        (hU.localClifford.isClifford.symplecticMap (z_e, 0)).2 e ≠ 0 := by
      tauto
    obtain ⟨e₀, he₀, hd⟩ := hU.localClifford.support_bound z_e 0 e hne
    have hz0 : z_e e₀ ≠ 0 := he₀.resolve_right (by simp)
    exact he (inEdgeBox_of_siteDist_le hRm hx0 (by omega) hy0 (by omega) (hz_box e₀ hz0) hd)
  obtain ⟨⟨r, s⟩, ⟨hr_supp, _, hup⟩, _⟩ :=
    lemma_1_local_stabilizer_decomposition_ZN hU (x₀ - m) (x₁ + m) (y₀ - m) (y₁ + m)
      (by omega) (by omega) z_e x_m (fun v ↦ congr_fun hsyn v) hsupp_m hsupp_U
  exact ⟨r, s, hr_supp, symplecticMap_of_upToPhase_dressing hU hup⟩

/-- Core diagonal no-go theorem over any even modulus `N` (Sections 2.2 and 3.2): if a range-`R`
locality-preserving Clifford unitary `U` induces the diagonal stabilizer exchange
`A_v^{(1)} ↔ B_{p(v)}^{(-1)}` on a torus with `2 * R + 10 < Lx` and `2 * R + 10 < Ly`, then
`U ^ 2` is not proportional to the identity. -/
theorem no_go_diagonal_even_N {Lx Ly N R : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]
    (hN : Even N) (hLx : 2 * R + 10 < Lx) (hLy : 2 * R + 10 < Ly)
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsDiagonalZNEMExchange R U) :
    ¬ IsProportionalToId (U.1 ^ 2) := by
  intro hsq
  let hC := hU.localClifford.isClifford
  let S := hC.symplecticMap
  have hS2 : ∀ u, S (S u) = u := hC.symplecticMap_involutive_of_sq_prop_id hsq
  let m : ℕ := R / 2 + 1
  let d : ℕ := m + 2
  let x₁ : ℕ := d
  let x₂ : ℕ := 2 * d
  let y₁ : ℕ := d
  let y₂ : ℕ := 2 * d
  have hRm : R < 2 * m := by dsimp [m]; omega
  have hbox_big_x : x₂ + 1 + m + 1 < Lx := by dsimp [x₂, d, m]; omega
  have hbox_big_y : y₂ + 1 + m + 1 < Ly := by dsimp [y₂, d, m]; omega
  let v₁ : Coord Lx Ly := ((x₁ : ZMod Lx), (y₁ : ZMod Ly))
  let v₂ : Coord Lx Ly := ((x₂ : ZMod Lx), (y₁ : ZMod Ly))
  let v₃ : Coord Lx Ly := ((x₂ : ZMod Lx), (y₂ : ZMod Ly))
  let z_α := hStringZ Lx Ly N x₁ x₂ y₁
  let x_α := hStringX Lx Ly N x₁ x₂ y₁
  let z_β := vStringZ Lx Ly N x₂ y₁ y₂
  let x_β := vStringX Lx Ly N x₂ y₁ y₂
  let z_t := hStringZ Lx Ly N x₁ x₂ y₂
  let x_t := hStringX Lx Ly N x₁ x₂ y₂
  let z_l := vStringZ Lx Ly N x₁ y₁ y₂
  let x_l := vStringX Lx Ly N x₁ y₁ y₂
  have hsyn_α : (G1 Lx Ly N)ᵀ *ᵥ z_α = (G2 Lx Ly N)ᵀ *ᵥ x_α := by
    rw [G1_transpose_mulVec_hStringZ Lx Ly N (by omega) (by omega) (by omega) (by omega),
      G2_transpose_mulVec_hStringX Lx Ly N (by omega) (by omega) (by omega)]
  have hsyn_β : (G1 Lx Ly N)ᵀ *ᵥ z_β = (G2 Lx Ly N)ᵀ *ᵥ x_β := by
    rw [G1_transpose_mulVec_vStringZ Lx Ly N (by omega) (by omega) (by omega) (by omega),
      G2_transpose_mulVec_vStringX Lx Ly N (by omega) (by omega) (by omega)]
  have hsyn_t : (G1 Lx Ly N)ᵀ *ᵥ z_t = (G2 Lx Ly N)ᵀ *ᵥ x_t := by
    rw [G1_transpose_mulVec_hStringZ Lx Ly N (by omega) (by omega) (by omega) (by omega),
      G2_transpose_mulVec_hStringX Lx Ly N (by omega) (by omega) (by omega)]
  have hsyn_l : (G1 Lx Ly N)ᵀ *ᵥ z_l = (G2 Lx Ly N)ᵀ *ᵥ x_l := by
    rw [G1_transpose_mulVec_vStringZ Lx Ly N (by omega) (by omega) (by omega) (by omega),
      G2_transpose_mulVec_vStringX Lx Ly N (by omega) (by omega) (by omega)]
  obtain ⟨r_α, s_α, hr_α_supp, hS_α⟩ := local_string_dressing hU hRm
    (by omega) (by omega) (by omega) (by omega) hsyn_α
    (hString_box_support Lx Ly N (by omega) (by omega)).1
    (hString_box_support Lx Ly N (by omega) (by omega)).2
  obtain ⟨r_β, s_β, hr_β_supp, hS_β⟩ := local_string_dressing hU hRm
    (by omega) (by omega) (by omega) (by omega) hsyn_β
    (vString_box_support Lx Ly N (by omega) (by omega)).1
    (vString_box_support Lx Ly N (by omega) (by omega)).2
  obtain ⟨r_t, s_t, hr_t_supp, hS_t⟩ := local_string_dressing hU hRm
    (by omega) (by omega) (by omega) (by omega) hsyn_t
    (hString_box_support Lx Ly N (by omega) (by omega)).1
    (hString_box_support Lx Ly N (by omega) (by omega)).2
  obtain ⟨r_l, s_l, hr_l_supp, hS_l⟩ := local_string_dressing hU hRm
    (by omega) (by omega) (by omega) (by omega) hsyn_l
    (vString_box_support Lx Ly N (by omega) (by omega)).1
    (vString_box_support Lx Ly N (by omega) (by omega)).2
  have hS_αm : S (0, x_α) = (z_α + G2 Lx Ly N *ᵥ r_α, G1 Lx Ly N *ᵥ s_α) := by
    have h1 := congrArg S hS_α
    rw [hS2] at h1
    have hsplit : (G2 Lx Ly N *ᵥ s_α, x_α + G1 Lx Ly N *ᵥ r_α) =
        (G2 Lx Ly N *ᵥ s_α, 0) + (0, x_α) + (0, G1 Lx Ly N *ᵥ r_α) := by
      ext e <;> simp
    rw [hsplit, map_add, map_add, hU.symplecticMap_G2, hU.symplecticMap_G1] at h1
    refine Prod.ext ?_ ?_
    · have h1z := congrArg Prod.fst h1
      simp only [Prod.fst_add, zero_add] at h1z
      linear_combination -h1z
    · have h1x := congrArg Prod.snd h1
      simp only [Prod.snd_add, add_zero] at h1x
      linear_combination -h1x
  have hr_α_v3 : r_α v₃ = 0 := hr_α_supp v₃ <| by
    rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)]
    simp only [v₃, ZMod.val_natCast_of_lt (by omega : x₂ < Lx),
      ZMod.val_natCast_of_lt (by omega : y₂ < Ly)]
    dsimp [x₁, x₂, y₁, y₂, d, m]; omega
  have hr_β_v1 : r_β v₁ = 0 := hr_β_supp v₁ <| by
    rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)]
    simp only [v₁, ZMod.val_natCast_of_lt (by omega : x₁ < Lx),
      ZMod.val_natCast_of_lt (by omega : y₁ < Ly)]
    dsimp [x₁, x₂, y₁, y₂, d, m]; omega
  have hr_t_v2 : r_t v₂ = 0 := hr_t_supp v₂ <| by
    rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)]
    simp only [v₂, ZMod.val_natCast_of_lt (by omega : x₂ < Lx),
      ZMod.val_natCast_of_lt (by omega : y₁ < Ly)]
    dsimp [x₁, x₂, y₁, y₂, d, m]; omega
  have hr_l_v2 : r_l v₂ = 0 := hr_l_supp v₂ <| by
    rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)]
    simp only [v₂, ZMod.val_natCast_of_lt (by omega : x₂ < Lx),
      ZMod.val_natCast_of_lt (by omega : y₁ < Ly)]
    dsimp [x₁, x₂, y₁, y₂, d, m]; omega
  have hcross : r_α v₂ - r_β v₂ = -1 := by
    have hpres := hC.symplecticMap_preserves_symplecticForm (0, x_α) (z_β, 0)
    change symplecticForm (S (0, x_α)).1 (S (0, x_α)).2 (S (z_β, 0)).1 (S (z_β, 0)).2 =
      symplecticForm 0 x_α z_β 0 at hpres
    rw [hS_αm, hS_β, symplecticForm_hStringX_vStringZ Lx Ly N
      (by omega) (by omega) (by omega) (by omega)] at hpres
    have hdisj : z_α ⬝ᵥ x_β = 0 := by
      simpa [symplecticForm_def] using
        symplecticForm_hStringZ_vStringX Lx Ly N (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
    have hterm1 : z_α ⬝ᵥ (G1 Lx Ly N *ᵥ r_β) = -r_β v₂ := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        G1_transpose_mulVec_hStringZ Lx Ly N (by omega) (by omega) (by omega) (by omega),
        sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
      change r_β v₁ - r_β v₂ = -r_β v₂
      rw [hr_β_v1, zero_sub]
    have hterm2 : (G2 Lx Ly N *ᵥ r_α) ⬝ᵥ x_β = r_α v₂ := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        G2_transpose_mulVec_vStringX Lx Ly N (by omega) (by omega) (by omega),
        sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
      change r_α v₂ - r_α v₃ = r_α v₂
      rw [hr_α_v3, sub_zero]
    rw [symplecticForm_def, add_dotProduct, dotProduct_add, dotProduct_add, hdisj, hterm1, hterm2,
      G2_mulVec_dotProduct_G1_mulVec, G1_mulVec_dotProduct_G2_mulVec] at hpres
    linear_combination hpres
  let rectM : Coord Lx Ly → ZMod N := fun p ↦
    if x₁ ≤ p.1.val ∧ p.1.val < x₂ ∧ y₁ ≤ p.2.val ∧ p.2.val < y₂ then 1 else 0
  let rectN : Coord Lx Ly → ZMod N := fun v ↦
    if x₁ < v.1.val ∧ v.1.val ≤ x₂ ∧ y₁ < v.2.val ∧ v.2.val ≤ y₂ then 1 else 0
  have hloop_eq : r_α v₂ + r_β v₂ = 0 := by
    have hZloop : z_α + z_β - z_t - z_l = G2 Lx Ly N *ᵥ rectM :=
      electric_loop_eq_G2_mulVec Lx Ly N (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
    have hXloop : x_α + x_β - x_t - x_l = -(G1 Lx Ly N *ᵥ rectN) :=
      magnetic_loop_eq_neg_G1_mulVec Lx Ly N (by omega) (by omega) (by omega) (by omega)
    have hS_loop : S (z_α + z_β - z_t - z_l, 0) = (0, -(G1 Lx Ly N *ᵥ rectM)) := by
      rw [hZloop, hU.symplecticMap_G2]
    have hS_sum : S (z_α + z_β - z_t - z_l, 0) =
        S (z_α, 0) + S (z_β, 0) - S (z_t, 0) - S (z_l, 0) := by
      have hdecomp : (z_α + z_β - z_t - z_l, (0 : Edge Lx Ly → ZMod N)) =
          (z_α, 0) + (z_β, 0) - (z_t, 0) - (z_l, 0) := by
        ext e <;> simp
      rw [hdecomp, map_sub, map_sub, map_add]
    have hsnd := congrArg Prod.snd (hS_loop.symm.trans hS_sum)
    rw [hS_α, hS_β, hS_t, hS_l] at hsnd
    simp only [Prod.snd_sub, Prod.snd_add] at hsnd
    have hker : G1 Lx Ly N *ᵥ (rectM - rectN + r_α + r_β - r_t - r_l) = 0 := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add]
      have hsub : (x_α + G1 Lx Ly N *ᵥ r_α) + (x_β + G1 Lx Ly N *ᵥ r_β) -
          (x_t + G1 Lx Ly N *ᵥ r_t) - (x_l + G1 Lx Ly N *ᵥ r_l) =
          (x_α + x_β - x_t - x_l) + (G1 Lx Ly N *ᵥ r_α + G1 Lx Ly N *ᵥ r_β -
            G1 Lx Ly N *ᵥ r_t - G1 Lx Ly N *ᵥ r_l) := by abel
      rw [hsub, hXloop] at hsnd
      linear_combination -hsnd
    have hsupp_big : ∀ v, ¬ inInteriorBox 0 (x₂ + 1 + m) 0 (y₂ + 1 + m) v →
        (rectM - rectN + r_α + r_β - r_t - r_l) v = 0 := by
      intro v hv
      rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)] at hv
      have hM0 : rectM v = 0 := by
        dsimp [rectM]; rw [ite_eq_right_iff]; intro h; exfalso; apply hv; dsimp [x₁, x₂, y₁, y₂, d,
          m]
        omega
      have hN0 : rectN v = 0 := by
        dsimp [rectN]; rw [ite_eq_right_iff]; intro h; exfalso; apply hv; dsimp [x₁, x₂, y₁, y₂, d,
          m]
        omega
      have hα0 : r_α v = 0 := hr_α_supp v fun h ↦ hv <| by
        rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)] at h
        dsimp [x₁, x₂, y₁, y₂, d, m] at h ⊢; omega
      have hβ0 : r_β v = 0 := hr_β_supp v fun h ↦ hv <| by
        rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)] at h
        dsimp [x₁, x₂, y₁, y₂, d, m] at h ⊢; omega
      have ht0 : r_t v = 0 := hr_t_supp v fun h ↦ hv <| by
        rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)] at h
        dsimp [x₁, x₂, y₁, y₂, d, m] at h ⊢; omega
      have hl0 : r_l v = 0 := hr_l_supp v fun h ↦ hv <| by
        rw [inInteriorBox_iff _ _ _ _ (by omega) (by omega)] at h
        dsimp [x₁, x₂, y₁, y₂, d, m] at h ⊢; omega
      simp [hM0, hN0, hα0, hβ0, ht0, hl0]
    have hzero := eq_zero_of_G1_mulVec_eq_zero_in_box Lx Ly N 0 (x₂ + 1 + m) 0 (y₂ + 1 + m)
      hbox_big_x hbox_big_y hsupp_big hker
    have hv2 := congr_fun hzero v₂
    have hM2 : rectM v₂ = 0 := by
      dsimp [rectM, v₂]
      simp [ZMod.val_natCast_of_lt (by omega : x₂ < Lx)]
    have hN2 : rectN v₂ = 0 := by
      dsimp [rectN, v₂]
      simp [ZMod.val_natCast_of_lt (by omega : y₁ < Ly)]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, hM2, hN2, hr_t_v2, hr_l_v2,
      sub_zero, zero_add] at hv2
    exact hv2
  have htwo : (2 : ZMod N) * r_α v₂ = -1 := by linear_combination hcross + hloop_eq
  have hmod2 := congrArg (ZMod.castHom (even_iff_two_dvd.mp hN) (ZMod 2)) htwo
  simp only [map_mul, map_ofNat, map_neg, map_one] at hmod2
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hm1 : (-1 : ZMod 2) = 1 := by decide
  rw [h2z, zero_mul, hm1] at hmod2
  exact zero_ne_one hmod2

/-- Theorem 2 (`thm:clifford-em-not-z2-diagonal`): on a sufficiently large periodic square lattice,
no locality-preserving Clifford unitary inducing diagonal `e`-`m` exchange (`U A_v U^\dagger =
B_{p(v)}` and `U B_{p(v)} U^\dagger = A_v`) on the `\mathbb{Z}_2` toric code satisfies
`U ^ 2 ∝ I`. -/
theorem theorem_2_clifford_em_not_z2_diagonal {Lx Ly R : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 * R + 10 < Lx) (hLy : 2 * R + 10 < Ly)
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ}
    (hU : IsDiagonalZ2EMExchange R U) :
    ¬ IsProportionalToId (U.1 ^ 2) :=
  no_go_diagonal_even_N even_two hLx hLy hU.toZN

end DiagonalNoGo

end Papers.arxiv_2610_02097
