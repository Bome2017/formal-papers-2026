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

public import Papers.arxiv_2610_02097.Lattice
public import Papers.arxiv_2610_02097.PauliSymplectic

import Mathlib.Tactic.Ring

/-!
# Toric Code Stabilizers, Locality, $e$-$m$ Symmetries, and Lemma 1

Toric-code stabilizer generators (`starOp`, `plaqOp`), stabilizer families (`starFamily`,
`plaqFamily`, `plaqFamilyPos`), spectral projectors (`starProj`, `plaqProj`), locality predicates
(`IsLocalOpMap`, `IsLocalEdgeMap`, `IsLocalClifford`), microscopic $e$-$m$ exchange definitions
(Definitions 1 and 2 of arXiv:2610.02097v2), and the local stabilizer decomposition (Lemma 1).
-/

public section

namespace Papers.arxiv_2610_02097

open Matrix WeylHeisenberg

/-! ## 1. Toric-code stabilizer operators, families, and spectral projectors -/

section StabilizerVecs

variable (Lx Ly N : ℕ)

/-- Edge-exponent vector `a_v = G1 *ᵥ e_v` of the oriented vertex stabilizer `A_v^{(1)}`. -/
def starVec (v : Coord Lx Ly) : Edge Lx Ly → ZMod N := fun e ↦ G1 Lx Ly N e v

/-- Edge-exponent vector `b_p = G2 *ᵥ e_p` of the oriented plaquette stabilizer `B_p^{(1)}`. -/
def plaqVec (p : Coord Lx Ly) : Edge Lx Ly → ZMod N := fun e ↦ G2 Lx Ly N e p

/-- Definitional formula for `starVec`. -/
theorem starVec_def (v : Coord Lx Ly) : starVec Lx Ly N v = fun e ↦ G1 Lx Ly N e v := by rfl

/-- Definitional formula for `plaqVec`. -/
theorem plaqVec_def (p : Coord Lx Ly) : plaqVec Lx Ly N p = fun e ↦ G2 Lx Ly N e p := by rfl

/-- `starVec v` equals `G1 *ᵥ Pi.single v 1`. -/
theorem G1_mulVec_single [NeZero Lx] [NeZero Ly] (v : Coord Lx Ly) :
    G1 Lx Ly N *ᵥ Pi.single v 1 = starVec Lx Ly N v := by
  ext e; simp [starVec, Matrix.mulVec, dotProduct_single]

/-- `plaqVec p` equals `G2 *ᵥ Pi.single p 1`. -/
theorem G2_mulVec_single [NeZero Lx] [NeZero Ly] (p : Coord Lx Ly) :
    G2 Lx Ly N *ᵥ Pi.single p 1 = plaqVec Lx Ly N p := by
  ext e; simp [plaqVec, Matrix.mulVec, dotProduct_single]

/-- Orthogonality `b_p ⬝ᵥ a_v = 0` of every plaquette and vertex stabilizer vector. -/
@[simp] theorem plaqVec_dotProduct_starVec [NeZero Lx] [NeZero Ly] (p v : Coord Lx Ly) :
    plaqVec Lx Ly N p ⬝ᵥ starVec Lx Ly N v = 0 := by
  have h := congr_fun₂ (G2_transpose_mul_G1 Lx Ly N) p v
  simpa [Matrix.mul_apply, dotProduct, plaqVec, starVec] using h

/-- Orthogonality `a_v ⬝ᵥ b_p = 0` of every vertex and plaquette stabilizer vector. -/
@[simp] theorem starVec_dotProduct_plaqVec [NeZero Lx] [NeZero Ly] (v p : Coord Lx Ly) :
    starVec Lx Ly N v ⬝ᵥ plaqVec Lx Ly N p = 0 := by
  rw [dotProduct_comm, plaqVec_dotProduct_starVec]

end StabilizerVecs

section Stabilizers

variable (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]

/-- Oriented vertex stabilizer `A_v^{(k)} = X(k • a_v)` (L1078). -/
noncomputable def starOp (v : Coord Lx Ly) (k : ZMod N) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  pauliZX 0 (k • starVec Lx Ly N v)

/-- Oriented plaquette stabilizer `B_p^{(k)} = Z(k • b_p)` (L1078). -/
noncomputable def plaqOp (p : Coord Lx Ly) (k : ZMod N) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  pauliZX (k • plaqVec Lx Ly N p) 0

/-- Definitional formula for `starOp`. -/
theorem starOp_def (v : Coord Lx Ly) (k : ZMod N) :
    starOp Lx Ly N v k = pauliZX 0 (k • starVec Lx Ly N v) := by rfl

/-- Definitional formula for `plaqOp`. -/
theorem plaqOp_def (p : Coord Lx Ly) (k : ZMod N) :
    plaqOp Lx Ly N p k = pauliZX (k • plaqVec Lx Ly N p) 0 := by rfl

/-- `A_v^{(0)} = 1`. -/
@[simp] theorem starOp_zero (v : Coord Lx Ly) : starOp Lx Ly N v 0 = 1 := by
  simp [starOp]

/-- `B_p^{(0)} = 1`. -/
@[simp] theorem plaqOp_zero (p : Coord Lx Ly) : plaqOp Lx Ly N p 0 = 1 := by
  simp [plaqOp]

/-- Additive multiplication law `A_v^{(k₁)} * A_v^{(k₂)} = A_v^{(k₁ + k₂)}`. -/
theorem starOp_mul (v : Coord Lx Ly) (k₁ k₂ : ZMod N) :
    starOp Lx Ly N v k₁ * starOp Lx Ly N v k₂ = starOp Lx Ly N v (k₁ + k₂) := by
  rw [starOp_def, starOp_def, starOp_def, pauliZX_mul, dotProduct_zero, neg_zero,
    rootOfUnity_zero, one_smul, add_zero, ← add_smul]

/-- Additive multiplication law `B_p^{(k₁)} * B_p^{(k₂)} = B_p^{(k₁ + k₂)}`. -/
theorem plaqOp_mul (p : Coord Lx Ly) (k₁ k₂ : ZMod N) :
    plaqOp Lx Ly N p k₁ * plaqOp Lx Ly N p k₂ = plaqOp Lx Ly N p (k₁ + k₂) := by
  rw [plaqOp_def, plaqOp_def, plaqOp_def, pauliZX_mul, zero_dotProduct, neg_zero,
    rootOfUnity_zero, one_smul, add_zero, ← add_smul]

/-- Natural power law `(A_v^{(1)})^r = A_v^{(r)}`. -/
theorem starOp_pow (v : Coord Lx Ly) (r : ℕ) :
    starOp Lx Ly N v 1 ^ r = starOp Lx Ly N v (r : ZMod N) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ih, starOp_mul, Nat.cast_add, Nat.cast_one]

/-- Natural power law `(B_p^{(1)})^r = B_p^{(r)}`. -/
theorem plaqOp_pow (p : Coord Lx Ly) (r : ℕ) :
    plaqOp Lx Ly N p 1 ^ r = plaqOp Lx Ly N p (r : ZMod N) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ih, plaqOp_mul, Nat.cast_add, Nat.cast_one]

/-- Conjugate transpose of `A_v^{(k)}` is `A_v^{(-k)}`. -/
@[simp] theorem starOp_conjTranspose (v : Coord Lx Ly) (k : ZMod N) :
    (starOp Lx Ly N v k)ᴴ = starOp Lx Ly N v (-k) := by
  rw [starOp_def, starOp_def, pauliZX_conjTranspose, zero_dotProduct, neg_zero,
    rootOfUnity_zero, one_smul, neg_zero, neg_smul]

/-- Conjugate transpose of `B_p^{(k)}` is `B_p^{(-k)}`. -/
@[simp] theorem plaqOp_conjTranspose (p : Coord Lx Ly) (k : ZMod N) :
    (plaqOp Lx Ly N p k)ᴴ = plaqOp Lx Ly N p (-k) := by
  rw [plaqOp_def, plaqOp_def, pauliZX_conjTranspose, dotProduct_zero, neg_zero,
    rootOfUnity_zero, one_smul, neg_zero, neg_smul]

/-- Vertex stabilizers pairwise commute. -/
theorem commute_starOp_starOp (v₁ v₂ : Coord Lx Ly) (k₁ k₂ : ZMod N) :
    Commute (starOp Lx Ly N v₁ k₁) (starOp Lx Ly N v₂ k₂) := by
  rw [Commute, SemiconjBy, starOp_def, starOp_def, pauliZX_mul_comm]
  simp [symplecticForm_def]

/-- Plaquette stabilizers pairwise commute. -/
theorem commute_plaqOp_plaqOp (p₁ p₂ : Coord Lx Ly) (k₁ k₂ : ZMod N) :
    Commute (plaqOp Lx Ly N p₁ k₁) (plaqOp Lx Ly N p₂ k₂) := by
  rw [Commute, SemiconjBy, plaqOp_def, plaqOp_def, pauliZX_mul_comm]
  simp [symplecticForm_def]

/-- Every vertex stabilizer commutes with every plaquette stabilizer. -/
theorem commute_starOp_plaqOp (v p : Coord Lx Ly) (k₁ k₂ : ZMod N) :
    Commute (starOp Lx Ly N v k₁) (plaqOp Lx Ly N p k₂) := by
  rw [Commute, SemiconjBy, starOp_def, plaqOp_def, pauliZX_mul_comm]
  simp [symplecticForm_def, smul_dotProduct, dotProduct_smul]

/-- Product of vertex stabilizers `\mathsf{A}(a) = \prod_v A_v^{(a_v)} = X(G_1 a)`. -/
noncomputable def starFamily (a : Coord Lx Ly → ZMod N) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  pauliZX 0 (G1 Lx Ly N *ᵥ a)

/-- Positively oriented product of plaquette stabilizers `\prod_p B_p^{(b_p)} = Z(G_2 b)`. -/
noncomputable def plaqFamilyPos (b : Coord Lx Ly → ZMod N) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  pauliZX (G2 Lx Ly N *ᵥ b) 0

/-- Negatively oriented product of plaquette stabilizers `\mathsf{B}(b) = \prod_p B_p^{(-b_p)}`
(Definition 2, L1286). -/
noncomputable def plaqFamily (b : Coord Lx Ly → ZMod N) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  pauliZX (-(G2 Lx Ly N *ᵥ b)) 0

/-- Definitional formula for `starFamily`. -/
theorem starFamily_def (a : Coord Lx Ly → ZMod N) :
    starFamily Lx Ly N a = pauliZX 0 (G1 Lx Ly N *ᵥ a) := by rfl

/-- Definitional formula for `plaqFamilyPos`. -/
theorem plaqFamilyPos_def (b : Coord Lx Ly → ZMod N) :
    plaqFamilyPos Lx Ly N b = pauliZX (G2 Lx Ly N *ᵥ b) 0 := by rfl

/-- Definitional formula for `plaqFamily`. -/
theorem plaqFamily_def (b : Coord Lx Ly → ZMod N) :
    plaqFamily Lx Ly N b = pauliZX (-(G2 Lx Ly N *ᵥ b)) 0 := by rfl

/-- Relation `plaqFamily b = plaqFamilyPos (-b)`. -/
theorem plaqFamily_eq_plaqFamilyPos_neg (b : Coord Lx Ly → ZMod N) :
    plaqFamily Lx Ly N b = plaqFamilyPos Lx Ly N (-b) := by
  rw [plaqFamily_def, plaqFamilyPos_def, Matrix.mulVec_neg]

/-- At `N = 2`, `plaqFamily` and `plaqFamilyPos` coincide. -/
theorem plaqFamily_two_eq_plaqFamilyPos (b : Coord Lx Ly → ZMod 2) :
    plaqFamily Lx Ly 2 b = plaqFamilyPos Lx Ly 2 b := by
  rw [plaqFamily_def, plaqFamilyPos_def]
  congr 1; ext e; exact CharTwo.neg_eq _

/-- `starFamily 0 = 1`. -/
@[simp] theorem starFamily_zero : starFamily Lx Ly N 0 = 1 := by
  simp [starFamily]

/-- `plaqFamilyPos 0 = 1`. -/
@[simp] theorem plaqFamilyPos_zero : plaqFamilyPos Lx Ly N 0 = 1 := by
  simp [plaqFamilyPos]

/-- `plaqFamily 0 = 1`. -/
@[simp] theorem plaqFamily_zero : plaqFamily Lx Ly N 0 = 1 := by
  simp [plaqFamily]

/-- Multiplication law for `starFamily`. -/
theorem starFamily_mul (a₁ a₂ : Coord Lx Ly → ZMod N) :
    starFamily Lx Ly N a₁ * starFamily Lx Ly N a₂ = starFamily Lx Ly N (a₁ + a₂) := by
  rw [starFamily_def, starFamily_def, starFamily_def, pauliZX_mul, dotProduct_zero, neg_zero,
    rootOfUnity_zero, one_smul, add_zero, Matrix.mulVec_add]

/-- Multiplication law for `plaqFamilyPos`. -/
theorem plaqFamilyPos_mul (b₁ b₂ : Coord Lx Ly → ZMod N) :
    plaqFamilyPos Lx Ly N b₁ * plaqFamilyPos Lx Ly N b₂ = plaqFamilyPos Lx Ly N (b₁ + b₂) := by
  rw [plaqFamilyPos_def, plaqFamilyPos_def, plaqFamilyPos_def, pauliZX_mul, zero_dotProduct,
    neg_zero, rootOfUnity_zero, one_smul, add_zero, Matrix.mulVec_add]

/-- Multiplication law for `plaqFamily`. -/
theorem plaqFamily_mul (b₁ b₂ : Coord Lx Ly → ZMod N) :
    plaqFamily Lx Ly N b₁ * plaqFamily Lx Ly N b₂ = plaqFamily Lx Ly N (b₁ + b₂) := by
  rw [plaqFamily_eq_plaqFamilyPos_neg, plaqFamily_eq_plaqFamilyPos_neg,
    plaqFamily_eq_plaqFamilyPos_neg, plaqFamilyPos_mul, neg_add]

/-- Single-vertex evaluation `starFamily (Pi.single v k) = starOp v k`. -/
@[simp] theorem starFamily_single (v : Coord Lx Ly) (k : ZMod N) :
    starFamily Lx Ly N (Pi.single v k) = starOp Lx Ly N v k := by
  rw [starFamily_def, starOp_def, show Pi.single v k = k • Pi.single v (1 : ZMod N) from by
    ext w; by_cases h : w = v <;> simp [h], Matrix.mulVec_smul, G1_mulVec_single]

/-- Single-plaquette evaluation `plaqFamilyPos (Pi.single p k) = plaqOp p k`. -/
@[simp] theorem plaqFamilyPos_single (p : Coord Lx Ly) (k : ZMod N) :
    plaqFamilyPos Lx Ly N (Pi.single p k) = plaqOp Lx Ly N p k := by
  rw [plaqFamilyPos_def, plaqOp_def, show Pi.single p k = k • Pi.single p (1 : ZMod N) from by
    ext q; by_cases h : q = p <;> simp [h], Matrix.mulVec_smul, G2_mulVec_single]

/-- Single-plaquette evaluation `plaqFamily (Pi.single p k) = plaqOp p (-k)`. -/
@[simp] theorem plaqFamily_single (p : Coord Lx Ly) (k : ZMod N) :
    plaqFamily Lx Ly N (Pi.single p k) = plaqOp Lx Ly N p (-k) := by
  rw [plaqFamily_eq_plaqFamilyPos_neg]
  have hneg : -(Pi.single p k : Coord Lx Ly → ZMod N) = Pi.single p (-k) := by
    ext q; by_cases h : q = p <;> simp [h]
  rw [hneg, plaqFamilyPos_single]

/-- Global vertex stabilizer redundancy `\mathsf{A}(\mathbf{1}) = I`. -/
@[simp] theorem starFamily_const (c : ZMod N) : starFamily Lx Ly N (fun _ ↦ c) = 1 := by
  simp [starFamily, G1_mulVec_const]

/-- Global plaquette stabilizer redundancy `\mathsf{B}(\mathbf{1}) = I`. -/
@[simp] theorem plaqFamily_const (c : ZMod N) : plaqFamily Lx Ly N (fun _ ↦ c) = 1 := by
  simp [plaqFamily, G2_mulVec_const]

/-- Global plaquette stabilizer redundancy (positive orientation). -/
@[simp] theorem plaqFamilyPos_const (c : ZMod N) : plaqFamilyPos Lx Ly N (fun _ ↦ c) = 1 := by
  simp [plaqFamilyPos, G2_mulVec_const]

/-- Every `starFamily` commutes with every `plaqFamilyPos`. -/
theorem commute_starFamily_plaqFamilyPos (a b : Coord Lx Ly → ZMod N) :
    Commute (starFamily Lx Ly N a) (plaqFamilyPos Lx Ly N b) := by
  rw [Commute, SemiconjBy, starFamily_def, plaqFamilyPos_def, pauliZX_mul_comm]
  have hdot : (G1 Lx Ly N *ᵥ a) ⬝ᵥ (G2 Lx Ly N *ᵥ b) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      G2_transpose_mul_G1, Matrix.zero_mulVec, zero_dotProduct]
  simp [symplecticForm_def, hdot]

/-- Finite product of `starOp` over a `Finset` equals `starFamily` of the masked vector. -/
theorem finset_prod_starOp (S : Finset (Coord Lx Ly)) (a : Coord Lx Ly → ZMod N)
    (hcomm : (S : Set (Coord Lx Ly)).Pairwise
      (Function.onFun Commute fun v ↦ starOp Lx Ly N v (a v))) :
    S.noncommProd (fun v ↦ starOp Lx Ly N v (a v)) hcomm =
      starFamily Lx Ly N (fun v ↦ if v ∈ S then a v else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp
  | insert v S hv ih =>
    rw [Finset.noncommProd_insert_of_notMem S v (fun w ↦ starOp Lx Ly N w (a w)) hcomm hv,
      ih (hcomm.mono (Finset.subset_insert v S)), ← starFamily_single, starFamily_mul]
    congr 1; ext w; by_cases hw : w = v
    · subst hw; simp [hv]
    · simp [hw]

/-- Finite product of `plaqOp` over a `Finset` equals `plaqFamilyPos` of the masked vector. -/
theorem finset_prod_plaqOp (S : Finset (Coord Lx Ly)) (b : Coord Lx Ly → ZMod N)
    (hcomm : (S : Set (Coord Lx Ly)).Pairwise
      (Function.onFun Commute fun p ↦ plaqOp Lx Ly N p (b p))) :
    S.noncommProd (fun p ↦ plaqOp Lx Ly N p (b p)) hcomm =
      plaqFamilyPos Lx Ly N (fun p ↦ if p ∈ S then b p else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp
  | insert p S hp ih =>
    rw [Finset.noncommProd_insert_of_notMem S p (fun q ↦ plaqOp Lx Ly N q (b q)) hcomm hp,
      ih (hcomm.mono (Finset.subset_insert p S)), ← plaqFamilyPos_single, plaqFamilyPos_mul]
    congr 1; ext q; by_cases hq : q = p
    · subst hq; simp [hp]
    · simp [hq]

/-- Spectral projector `\Pi_v(a) = \frac{1}{N} \sum_{r \in \mathbb{Z}_N} \omega^{-ar} A_v^{(r)}`
onto the `\omega^a`-eigenspace of `A_v^{(1)}` (L1444). -/
noncomputable def starProj (v : Coord Lx Ly) (a : ZMod N) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  (N : ℂ)⁻¹ • ∑ r : ZMod N, rootOfUnity (-a * r) • starOp Lx Ly N v r

/-- Spectral projector `\Pi_p(b) = \frac{1}{N} \sum_{s \in \mathbb{Z}_N} \omega^{-bs} B_p^{(s)}`
onto the `\omega^b`-eigenspace of `B_p^{(1)}` (L1447). -/
noncomputable def plaqProj (p : Coord Lx Ly) (b : ZMod N) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  (N : ℂ)⁻¹ • ∑ s : ZMod N, rootOfUnity (-b * s) • plaqOp Lx Ly N p s

/-- Definitional formula for `starProj`. -/
theorem starProj_def (v : Coord Lx Ly) (a : ZMod N) :
    starProj Lx Ly N v a =
      (N : ℂ)⁻¹ • ∑ r : ZMod N, rootOfUnity (-a * r) • starOp Lx Ly N v r := by rfl

/-- Definitional formula for `plaqProj`. -/
theorem plaqProj_def (p : Coord Lx Ly) (b : ZMod N) :
    plaqProj Lx Ly N p b =
      (N : ℂ)⁻¹ • ∑ s : ZMod N, rootOfUnity (-b * s) • plaqOp Lx Ly N p s := by rfl

private lemma sum_rootOfUnity_zmod (a : ZMod N) :
    ∑ r : ZMod N, rootOfUnity (a * r) = if a = 0 then (N : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hshift : rootOfUnity a * ∑ r : ZMod N, rootOfUnity (a * r) =
        ∑ r : ZMod N, rootOfUnity (a * r) := by
      calc rootOfUnity a * ∑ r : ZMod N, rootOfUnity (a * r)
          = ∑ r : ZMod N, rootOfUnity (a * (r + 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
              rw [← rootOfUnity_add]; congr 1; ring
        _ = ∑ r : ZMod N, rootOfUnity (a * r) :=
            Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    exact (mul_eq_zero.mp (by linear_combination hshift : (rootOfUnity a - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr (mt (rootOfUnity_eq_one_iff a).mp ha))

/-- Range-indexed form of `starProj` matching L1444. -/
theorem starProj_eq_sum_range (v : Coord Lx Ly) (a : ZMod N) :
    starProj Lx Ly N v a =
      (N : ℂ)⁻¹ • ∑ r ∈ Finset.range N,
        rootOfUnity (-a * (r : ZMod N)) • starOp Lx Ly N v (r : ZMod N) := by
  rw [starProj_def]; congr 1
  exact Finset.sum_bij (fun (r : ZMod N) _ ↦ r.val)
    (fun r _ ↦ Finset.mem_range.mpr (ZMod.val_lt r))
    (fun _ _ _ _ h ↦ ZMod.val_injective _ h)
    (fun n hn ↦ ⟨(n : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
    fun r _ ↦ by simp

/-- Range-indexed form of `plaqProj` matching L1447. -/
theorem plaqProj_eq_sum_range (p : Coord Lx Ly) (b : ZMod N) :
    plaqProj Lx Ly N p b =
      (N : ℂ)⁻¹ • ∑ s ∈ Finset.range N,
        rootOfUnity (-b * (s : ZMod N)) • plaqOp Lx Ly N p (s : ZMod N) := by
  rw [plaqProj_def]; congr 1
  exact Finset.sum_bij (fun (s : ZMod N) _ ↦ s.val)
    (fun s _ ↦ Finset.mem_range.mpr (ZMod.val_lt s))
    (fun _ _ _ _ h ↦ ZMod.val_injective _ h)
    (fun n hn ↦ ⟨(n : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩)
    fun s _ ↦ by simp

/-- `starProj v a` is Hermitian. -/
@[simp] theorem starProj_conjTranspose (v : Coord Lx Ly) (a : ZMod N) :
    (starProj Lx Ly N v a)ᴴ = starProj Lx Ly N v a := by
  rw [starProj_def, conjTranspose_smul, conjTranspose_sum]
  have hN : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by simp
  rw [hN]; congr 1
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun r ↦ ?_).symm
  simp only [Equiv.neg_apply, conjTranspose_smul, starOp_conjTranspose, rootOfUnity_star, neg_neg]
  congr 1; congr 1; ring

/-- `plaqProj p b` is Hermitian. -/
@[simp] theorem plaqProj_conjTranspose (p : Coord Lx Ly) (b : ZMod N) :
    (plaqProj Lx Ly N p b)ᴴ = plaqProj Lx Ly N p b := by
  rw [plaqProj_def, conjTranspose_smul, conjTranspose_sum]
  have hN : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by simp
  rw [hN]; congr 1
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun s ↦ ?_).symm
  simp only [Equiv.neg_apply, conjTranspose_smul, plaqOp_conjTranspose, rootOfUnity_star, neg_neg]
  congr 1; congr 1; ring

/-- Orthogonality and idempotence of `starProj`. -/
theorem starProj_mul_starProj (v : Coord Lx Ly) (a₁ a₂ : ZMod N) :
    starProj Lx Ly N v a₁ * starProj Lx Ly N v a₂ =
      if a₁ = a₂ then starProj Lx Ly N v a₁ else 0 := by
  rw [starProj_def, starProj_def, smul_mul_smul_comm, Finset.sum_mul]
  have hsum :
      ∑ r : ZMod N, (rootOfUnity (-a₁ * r) • starOp Lx Ly N v r) *
        ∑ s : ZMod N, rootOfUnity (-a₂ * s) • starOp Lx Ly N v s =
      (if a₂ - a₁ = 0 then (N : ℂ) else 0) •
        ∑ t : ZMod N, rootOfUnity (-a₂ * t) • starOp Lx Ly N v t := by
    calc _ = ∑ r : ZMod N, ∑ s : ZMod N,
          rootOfUnity (-a₁ * r + -a₂ * s) • starOp Lx Ly N v (r + s) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_mul_smul_comm, ← rootOfUnity_add, starOp_mul]
      _ = ∑ r : ZMod N, ∑ t : ZMod N,
          rootOfUnity ((a₂ - a₁) * r) • (rootOfUnity (-a₂ * t) • starOp Lx Ly N v t) :=
        Finset.sum_congr rfl fun r _ ↦
          Fintype.sum_equiv (Equiv.addLeft r) _ _ fun s ↦ by
            change rootOfUnity (-a₁ * r + -a₂ * s) • starOp Lx Ly N v (r + s) =
              rootOfUnity ((a₂ - a₁) * r) • (rootOfUnity (-a₂ * (r + s)) • starOp Lx Ly N v (r + s))
            rw [smul_smul, ← rootOfUnity_add]; congr 2; ring
      _ = ∑ t : ZMod N, (∑ r : ZMod N, rootOfUnity ((a₂ - a₁) * r)) •
            (rootOfUnity (-a₂ * t) • starOp Lx Ly N v t) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_smul.symm
      _ = _ := by rw [← Finset.smul_sum, sum_rootOfUnity_zmod]
  rw [hsum, smul_smul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases h : a₁ = a₂
  · subst h; simp only [sub_self, ↓reduceIte]; congr 1; field_simp [hN]
  · have hsub : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-- Orthogonality and idempotence of `plaqProj`. -/
theorem plaqProj_mul_plaqProj (p : Coord Lx Ly) (b₁ b₂ : ZMod N) :
    plaqProj Lx Ly N p b₁ * plaqProj Lx Ly N p b₂ =
      if b₁ = b₂ then plaqProj Lx Ly N p b₁ else 0 := by
  rw [plaqProj_def, plaqProj_def, smul_mul_smul_comm, Finset.sum_mul]
  have hsum :
      ∑ r : ZMod N, (rootOfUnity (-b₁ * r) • plaqOp Lx Ly N p r) *
        ∑ s : ZMod N, rootOfUnity (-b₂ * s) • plaqOp Lx Ly N p s =
      (if b₂ - b₁ = 0 then (N : ℂ) else 0) •
        ∑ t : ZMod N, rootOfUnity (-b₂ * t) • plaqOp Lx Ly N p t := by
    calc _ = ∑ r : ZMod N, ∑ s : ZMod N,
          rootOfUnity (-b₁ * r + -b₂ * s) • plaqOp Lx Ly N p (r + s) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [smul_mul_smul_comm, ← rootOfUnity_add, plaqOp_mul]
      _ = ∑ r : ZMod N, ∑ t : ZMod N,
          rootOfUnity ((b₂ - b₁) * r) • (rootOfUnity (-b₂ * t) • plaqOp Lx Ly N p t) :=
        Finset.sum_congr rfl fun r _ ↦
          Fintype.sum_equiv (Equiv.addLeft r) _ _ fun s ↦ by
            change rootOfUnity (-b₁ * r + -b₂ * s) • plaqOp Lx Ly N p (r + s) =
              rootOfUnity ((b₂ - b₁) * r) • (rootOfUnity (-b₂ * (r + s)) • plaqOp Lx Ly N p (r + s))
            rw [smul_smul, ← rootOfUnity_add]; congr 2; ring
      _ = ∑ t : ZMod N, (∑ r : ZMod N, rootOfUnity ((b₂ - b₁) * r)) •
            (rootOfUnity (-b₂ * t) • plaqOp Lx Ly N p t) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_smul.symm
      _ = _ := by rw [← Finset.smul_sum, sum_rootOfUnity_zmod]
  rw [hsum, smul_smul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases h : b₁ = b₂
  · subst h; simp only [sub_self, ↓reduceIte]; congr 1; field_simp [hN]
  · have hsub : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hsub]

/-- Completeness `\sum_a \Pi_v(a) = I`. -/
theorem sum_starProj_eq_one (v : Coord Lx Ly) :
    ∑ a : ZMod N, starProj Lx Ly N v a = 1 := by
  simp_rw [starProj_def, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (r : ZMod N) :
      ∑ a : ZMod N, rootOfUnity (-a * r) • starOp Lx Ly N v r =
        (if -r = 0 then (N : ℂ) else 0) • starOp Lx Ly N v r := by
    rw [← Finset.sum_smul, show (∑ a : ZMod N, rootOfUnity (-a * r)) =
      ∑ a : ZMod N, rootOfUnity (-r * a) from Finset.sum_congr rfl fun a _ ↦ by
        congr 1; ring, sum_rootOfUnity_zmod]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (0 : ZMod N) (fun r _ hr ↦ by simp [neg_eq_zero.not.mpr hr]) (by simp)]
  simp only [neg_zero, ↓reduceIte, starOp_zero, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_smul]

/-- Completeness `\sum_b \Pi_p(b) = I`. -/
theorem sum_plaqProj_eq_one (p : Coord Lx Ly) :
    ∑ b : ZMod N, plaqProj Lx Ly N p b = 1 := by
  simp_rw [plaqProj_def, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (s : ZMod N) :
      ∑ b : ZMod N, rootOfUnity (-b * s) • plaqOp Lx Ly N p s =
        (if -s = 0 then (N : ℂ) else 0) • plaqOp Lx Ly N p s := by
    rw [← Finset.sum_smul, show (∑ b : ZMod N, rootOfUnity (-b * s)) =
      ∑ b : ZMod N, rootOfUnity (-s * b) from Finset.sum_congr rfl fun b _ ↦ by
        congr 1; ring, sum_rootOfUnity_zmod]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (0 : ZMod N) (fun s _ hs ↦ by simp [neg_eq_zero.not.mpr hs]) (by simp)]
  simp only [neg_zero, ↓reduceIte, plaqOp_zero, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_smul]

/-- All `starProj` operators pairwise commute. -/
theorem commute_starProj_starProj (v₁ v₂ : Coord Lx Ly) (a₁ a₂ : ZMod N) :
    Commute (starProj Lx Ly N v₁ a₁) (starProj Lx Ly N v₂ a₂) := by
  rw [starProj_def, starProj_def]
  exact ((Commute.sum_left _ _ _ fun r _ ↦ Commute.sum_right _ _ _ fun s _ ↦
    ((commute_starOp_starOp Lx Ly N v₁ v₂ r s).smul_left _).smul_right _).smul_left _).smul_right _

/-- All `plaqProj` operators pairwise commute. -/
theorem commute_plaqProj_plaqProj (p₁ p₂ : Coord Lx Ly) (b₁ b₂ : ZMod N) :
    Commute (plaqProj Lx Ly N p₁ b₁) (plaqProj Lx Ly N p₂ b₂) := by
  rw [plaqProj_def, plaqProj_def]
  exact ((Commute.sum_left _ _ _ fun r _ ↦ Commute.sum_right _ _ _ fun s _ ↦
    ((commute_plaqOp_plaqOp Lx Ly N p₁ p₂ r s).smul_left _).smul_right _).smul_left _).smul_right _

/-- Every `starProj` commutes with every `plaqProj`. -/
theorem commute_starProj_plaqProj (v p : Coord Lx Ly) (a b : ZMod N) :
    Commute (starProj Lx Ly N v a) (plaqProj Lx Ly N p b) := by
  rw [starProj_def, plaqProj_def]
  exact ((Commute.sum_left _ _ _ fun r _ ↦ Commute.sum_right _ _ _ fun s _ ↦
    ((commute_starOp_plaqOp Lx Ly N v p r s).smul_left _).smul_right _).smul_left _).smul_right _

/-- Spectral reconstruction `\sum_a \omega^{k a} \Pi_v(a) = A_v^{(k)}`. -/
theorem sum_rootOfUnity_smul_starProj (v : Coord Lx Ly) (k : ZMod N) :
    ∑ a : ZMod N, rootOfUnity (k * a) • starProj Lx Ly N v a = starOp Lx Ly N v k := by
  have hstep :
      ∑ a : ZMod N, rootOfUnity (k * a) • starProj Lx Ly N v a =
        (N : ℂ)⁻¹ • ∑ r : ZMod N,
          (∑ a : ZMod N, rootOfUnity ((k - r) * a)) • starOp Lx Ly N v r := by
    calc ∑ a : ZMod N, rootOfUnity (k * a) • starProj Lx Ly N v a
        = ∑ a : ZMod N, (N : ℂ)⁻¹ • ∑ r : ZMod N,
            rootOfUnity ((k - r) * a) • starOp Lx Ly N v r :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [starProj_def, smul_comm, Finset.smul_sum]
            congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
              rw [smul_smul, ← rootOfUnity_add]; congr 2; ring
      _ = (N : ℂ)⁻¹ • ∑ a : ZMod N, ∑ r : ZMod N,
            rootOfUnity ((k - r) * a) • starOp Lx Ly N v r := (Finset.smul_sum ..).symm
      _ = (N : ℂ)⁻¹ • ∑ r : ZMod N, ∑ a : ZMod N,
            rootOfUnity ((k - r) * a) • starOp Lx Ly N v r := by rw [Finset.sum_comm]
      _ = _ := by
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_smul.symm
  rw [hstep]
  simp_rw [sum_rootOfUnity_zmod]
  rw [Finset.sum_eq_single k
    (fun r _ hr ↦ by simp only [sub_ne_zero.mpr (Ne.symm hr), ↓reduceIte, zero_smul])
    (fun h ↦ (h (Finset.mem_univ k)).elim)]
  simp only [sub_self, ↓reduceIte, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_smul]

/-- Entrywise evaluation of `plaqProj` in the computational basis: diagonal with syndrome test. -/
theorem plaqProj_apply (p : Coord Lx Ly) (b : ZMod N) (q' q : Edge Lx Ly → ZMod N) :
    plaqProj Lx Ly N p b q' q =
      if q' = q ∧ ((G2 Lx Ly N)ᵀ *ᵥ q) p = b then 1 else 0 := by
  rw [plaqProj_def, Matrix.smul_apply, Matrix.sum_apply]
  have hterm (s : ZMod N) :
      (rootOfUnity (-b * s) • plaqOp Lx Ly N p s) q' q =
        if q' = q then rootOfUnity ((((G2 Lx Ly N)ᵀ *ᵥ q) p - b) * s) else 0 := by
    rw [Matrix.smul_apply, plaqOp_def, pauliZX_zero_right, quditZ_apply, smul_eq_mul]
    split_ifs with hq
    · rw [← rootOfUnity_add]; congr 1
      have hdot : ∑ e : Edge Lx Ly, (s • plaqVec Lx Ly N p) e * q e =
          s * ((G2 Lx Ly N)ᵀ *ᵥ q) p := by
        simp only [Pi.smul_apply, smul_eq_mul, plaqVec_def, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
      rw [hdot]; ring
    · simp
  simp_rw [hterm]
  by_cases hq : q' = q
  · simp only [hq, ↓reduceIte, true_and, sum_rootOfUnity_zmod, smul_eq_mul]
    by_cases hb : ((G2 Lx Ly N)ᵀ *ᵥ q) p = b
    · simp only [hb, sub_self, ↓reduceIte]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
    · simp only [hb, sub_ne_zero.mpr hb, ↓reduceIte, mul_zero]
  · simp [hq]

end Stabilizers

/-! ## 2. Locality predicates and $e$-$m$ exchanging symmetry definitions (Definitions 1 and 2) -/

section LocalityMaps

variable {Lx Ly N : ℕ}

/-- Locality of a plaquette/vertex linear map `M` with range `R` in `siteDist`. -/
def IsLocalOpMap (R : ℕ) (M : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) : Prop :=
  ∀ p q : Coord Lx Ly, M p q ≠ 0 → siteDist (Site.plaq p) (Site.plaq q) ≤ R

/-- Definitional expansion of `IsLocalOpMap`. -/
theorem isLocalOpMap_def (R : ℕ) (M : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) :
    IsLocalOpMap R M ↔ ∀ p q : Coord Lx Ly, M p q ≠ 0 → siteDist (Site.plaq p) (Site.plaq q) ≤ R :=
  by rfl

/-- Locality of an edge linear map `T` with range `R` in `siteDist`. -/
def IsLocalEdgeMap (R : ℕ) (T : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N)) : Prop :=
  ∀ e₁ e₂ : Edge Lx Ly, T e₁ e₂ ≠ 0 → siteDist (Site.edge e₁) (Site.edge e₂) ≤ R

/-- Definitional expansion of `IsLocalEdgeMap`. -/
theorem isLocalEdgeMap_def (R : ℕ) (T : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N)) :
    IsLocalEdgeMap R T ↔ ∀ e₁ e₂ : Edge Lx Ly, T e₁ e₂ ≠ 0 →
      siteDist (Site.edge e₁) (Site.edge e₂) ≤ R := by rfl

/-- Composition bound for `IsLocalOpMap`. -/
theorem IsLocalOpMap.mul [NeZero Lx] [NeZero Ly] {R₁ R₂ : ℕ}
    {A B : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)}
    (hA : IsLocalOpMap R₁ A) (hB : IsLocalOpMap R₂ B) : IsLocalOpMap (R₁ + R₂) (A * B) := by
  intro p q hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h1 := hA p r (left_ne_zero_of_mul hr)
  have h2 := hB r q (right_ne_zero_of_mul hr)
  exact (siteDist_triangle (Site.plaq p) (Site.plaq r) (Site.plaq q)).trans (Nat.add_le_add h1 h2)

end LocalityMaps

section LocalityAndSymmetry

variable {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]

/-- Locality-preserving Clifford unitary with locality range `R` in `siteDist`. -/
def IsLocalClifford (R : ℕ) (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ) : Prop :=
  ∃ hU : IsClifford U, ∀ e e' : Edge Lx Ly,
    ((hU.symplecticMap (Pi.single e 1, 0)).1 e' ≠ 0 ∨
     (hU.symplecticMap (Pi.single e 1, 0)).2 e' ≠ 0 ∨
     (hU.symplecticMap (0, Pi.single e 1)).1 e' ≠ 0 ∨
     (hU.symplecticMap (0, Pi.single e 1)).2 e' ≠ 0) →
    siteDist (Site.edge e') (Site.edge e) ≤ R

/-- Definitional expansion of `IsLocalClifford`. -/
theorem isLocalClifford_def (R : ℕ) (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ) :
    IsLocalClifford R U ↔ ∃ hU : IsClifford U, ∀ e e' : Edge Lx Ly,
      ((hU.symplecticMap (Pi.single e 1, 0)).1 e' ≠ 0 ∨
       (hU.symplecticMap (Pi.single e 1, 0)).2 e' ≠ 0 ∨
       (hU.symplecticMap (0, Pi.single e 1)).1 e' ≠ 0 ∨
       (hU.symplecticMap (0, Pi.single e 1)).2 e' ≠ 0) →
      siteDist (Site.edge e') (Site.edge e) ≤ R := by rfl

/-- Underlying `IsClifford` witness of a locality-preserving Clifford unitary. -/
theorem IsLocalClifford.isClifford {R : ℕ} {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (h : IsLocalClifford R U) : IsClifford U := h.1

/-- Monotonicity of `IsLocalClifford` in the locality range `R`. -/
theorem IsLocalClifford.mono {R₁ R₂ : ℕ} {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (h : IsLocalClifford R₁ U) (hR : R₁ ≤ R₂) : IsLocalClifford R₂ U :=
  ⟨h.1, fun e e' hne ↦ (h.2 e e' hne).trans hR⟩

/-- Support expansion bound for `IsLocalClifford`: if `(z, x)` is supported in `S`, then
`hU.symplecticMap (z, x)` is supported in the `R`-neighborhood of `S`. -/
theorem IsLocalClifford.support_bound {R : ℕ} {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsLocalClifford R U) (z x : Edge Lx Ly → ZMod N) (e' : Edge Lx Ly)
    (hne : (hU.isClifford.symplecticMap (z, x)).1 e' ≠ 0 ∨
           (hU.isClifford.symplecticMap (z, x)).2 e' ≠ 0) :
    ∃ e : Edge Lx Ly, (z e ≠ 0 ∨ x e ≠ 0) ∧ siteDist (Site.edge e') (Site.edge e) ≤ R := by
  rcases hU with ⟨hC, hloc⟩
  have hdecomp : (z, x) =
      ∑ e : Edge Lx Ly, (z e • (Pi.single e 1, (0 : Edge Lx Ly → ZMod N)) +
        x e • ((0 : Edge Lx Ly → ZMod N), Pi.single e 1)) := by
    refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
    · simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_add, Prod.smul_fst,
        Pi.smul_apply, smul_eq_mul, smul_zero, add_zero, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_add, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, smul_zero, zero_add, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdecomp, map_sum] at hne
  simp only [map_add, map_smul, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.fst_add,
    Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at hne
  rcases hne with h1 | h2
  · obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    by_cases h1a : z e * (hC.symplecticMap (Pi.single e 1, 0)).1 e' ≠ 0
    · exact ⟨e, Or.inl (left_ne_zero_of_mul h1a), hloc e e' (Or.inl (right_ne_zero_of_mul h1a))⟩
    · have h1b : x e * (hC.symplecticMap (0, Pi.single e 1)).1 e' ≠ 0 := by
        intro h0; exact he (by rw [not_ne_iff.mp h1a, h0, add_zero])
      exact ⟨e, Or.inr (left_ne_zero_of_mul h1b),
        hloc e e' (Or.inr (Or.inr (Or.inl (right_ne_zero_of_mul h1b))))⟩
  · obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    by_cases h2a : z e * (hC.symplecticMap (Pi.single e 1, 0)).2 e' ≠ 0
    · exact ⟨e, Or.inl (left_ne_zero_of_mul h2a),
        hloc e e' (Or.inr (Or.inl (right_ne_zero_of_mul h2a)))⟩
    · have h2b : x e * (hC.symplecticMap (0, Pi.single e 1)).2 e' ≠ 0 := by
        intro h0; exact he (by rw [not_ne_iff.mp h2a, h0, add_zero])
      exact ⟨e, Or.inr (left_ne_zero_of_mul h2b),
        hloc e e' (Or.inr (Or.inr (Or.inr (right_ne_zero_of_mul h2b))))⟩

/-- Product of two locality-preserving Clifford unitaries is locality-preserving. -/
theorem IsLocalClifford.mul {R₁ R₂ : ℕ} {U V : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsLocalClifford R₁ U) (hV : IsLocalClifford R₂ V) :
    IsLocalClifford (R₁ + R₂) (U * V) := by
  refine ⟨hU.isClifford.mul hV.isClifford, fun e e' hne ↦ ?_⟩
  rw [IsClifford.symplecticMap_mul hU.isClifford hV.isClifford] at hne
  rcases hne with h | h | h | h
  · obtain ⟨e₁, he₁, hd₁⟩ := hU.support_bound _ _ e' (Or.inl h)
    obtain ⟨e₀, he₀, hd₂⟩ := hV.support_bound (Pi.single e 1) 0 e₁ he₁
    have he0 : e₀ = e := by
      rcases he₀ with h0 | h0
      · by_contra hne'; exact h0 (Pi.single_eq_of_ne hne' _)
      · simp at h0
    subst he0
    exact (siteDist_triangle (Site.edge e') (Site.edge e₁) (Site.edge e₀)).trans
      (Nat.add_le_add hd₁ hd₂)
  · obtain ⟨e₁, he₁, hd₁⟩ := hU.support_bound _ _ e' (Or.inr h)
    obtain ⟨e₀, he₀, hd₂⟩ := hV.support_bound (Pi.single e 1) 0 e₁ he₁
    have he0 : e₀ = e := by
      rcases he₀ with h0 | h0
      · by_contra hne'; exact h0 (Pi.single_eq_of_ne hne' _)
      · simp at h0
    subst he0
    exact (siteDist_triangle (Site.edge e') (Site.edge e₁) (Site.edge e₀)).trans
      (Nat.add_le_add hd₁ hd₂)
  · obtain ⟨e₁, he₁, hd₁⟩ := hU.support_bound _ _ e' (Or.inl h)
    obtain ⟨e₀, he₀, hd₂⟩ := hV.support_bound 0 (Pi.single e 1) e₁ he₁
    have he0 : e₀ = e := by
      rcases he₀ with h0 | h0
      · simp at h0
      · by_contra hne'; exact h0 (Pi.single_eq_of_ne hne' _)
    subst he0
    exact (siteDist_triangle (Site.edge e') (Site.edge e₁) (Site.edge e₀)).trans
      (Nat.add_le_add hd₁ hd₂)
  · obtain ⟨e₁, he₁, hd₁⟩ := hU.support_bound _ _ e' (Or.inr h)
    obtain ⟨e₀, he₀, hd₂⟩ := hV.support_bound 0 (Pi.single e 1) e₁ he₁
    have he0 : e₀ = e := by
      rcases he₀ with h0 | h0
      · simp at h0
      · by_contra hne'; exact h0 (Pi.single_eq_of_ne hne' _)
    subst he0
    exact (siteDist_triangle (Site.edge e') (Site.edge e₁) (Site.edge e₀)).trans
      (Nat.add_le_add hd₁ hd₂)

/-- The inverse of a range-`R` locality-preserving Clifford unitary is automatically range-`R`
locality-preserving (by symplecticity `S⁻¹ = -J Sᵀ J`). -/
theorem IsLocalClifford.inv {R : ℕ} {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsLocalClifford R U) : IsLocalClifford R U⁻¹ := by
  refine ⟨hU.isClifford.inv, fun e e' hne ↦ ?_⟩
  rw [IsClifford.symplecticMap_inv hU.isClifford] at hne
  have hsymp (u v : (Edge Lx Ly → ZMod N) × (Edge Lx Ly → ZMod N)) :
      symplecticForm (hU.isClifford.symplecticMap.symm u).1
        (hU.isClifford.symplecticMap.symm u).2 v.1 v.2 =
      symplecticForm u.1 u.2 (hU.isClifford.symplecticMap v).1
        (hU.isClifford.symplecticMap v).2 := by
    have h := hU.isClifford.symplecticMap_preserves_symplecticForm
      (hU.isClifford.symplecticMap.symm u) v
    simpa only [LinearEquiv.apply_symm_apply] using h.symm
  have hdist : siteDist (Site.edge e) (Site.edge e') ≤ R := by
    rcases hne with h | h | h | h
    · have h' := hsymp (Pi.single e 1, 0) (0, Pi.single e' 1)
      simp only [symplecticForm_def, dotProduct_single, single_dotProduct, mul_one, one_mul,
        zero_dotProduct, dotProduct_zero, sub_zero] at h'
      exact hU.2 e' e (Or.inr (Or.inr (Or.inr (by rw [← h']; exact h))))
    · have h' := hsymp (Pi.single e 1, 0) (Pi.single e' 1, 0)
      simp only [symplecticForm_def, dotProduct_single, single_dotProduct, mul_one, one_mul,
        zero_dotProduct, dotProduct_zero, zero_sub, sub_zero] at h'
      exact hU.2 e' e (Or.inr (Or.inl (by rw [← h']; exact neg_ne_zero.mpr h)))
    · have h' := hsymp (0, Pi.single e 1) (0, Pi.single e' 1)
      simp only [symplecticForm_def, dotProduct_single, single_dotProduct, mul_one, one_mul,
        zero_dotProduct, dotProduct_zero, sub_zero, zero_sub] at h'
      exact hU.2 e' e (Or.inr (Or.inr (Or.inl (by
        intro h0; exact h (by rw [h', h0, neg_zero])))))
    · have h' := hsymp (0, Pi.single e 1) (Pi.single e' 1, 0)
      simp only [symplecticForm_def, dotProduct_single, single_dotProduct, mul_one, one_mul,
        zero_dotProduct, dotProduct_zero, zero_sub] at h'
      exact hU.2 e' e (Or.inl (by intro h0; exact h (neg_inj.mp (by rw [h', h0, neg_zero]))))
  rwa [siteDist_comm]

/-- Natural-number power of a locality-preserving Clifford unitary is locality-preserving. -/
theorem IsLocalClifford.pow {R : ℕ} {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsLocalClifford R U) (k : ℕ) : IsLocalClifford (k * R) (U ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨isClifford_one, fun e e' hne ↦ ?_⟩
    simp only [IsClifford.symplecticMap_one, LinearEquiv.refl_apply, Pi.zero_apply, ne_eq,
      not_true_eq_false, false_or] at hne
    rcases hne with h | h <;>
      · have he : e' = e := by by_contra hc; exact h (Pi.single_eq_of_ne hc _)
        subst he; simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hU

/-- A CSS permutation unitary `cssPermUnitary T Tinv` is range-`R` locality-preserving whenever
both `T` and `Tinv` are range-`R` local edge maps. -/
theorem isLocalClifford_cssPermUnitary {R : ℕ}
    (T Tinv : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N))
    (h1 : T * Tinv = 1) (h2 : Tinv * T = 1)
    (hT : IsLocalEdgeMap R T) (hTinv : IsLocalEdgeMap R Tinv) :
    IsLocalClifford R (cssPermUnitary T Tinv h1 h2) := by
  refine ⟨isClifford_cssPermUnitary T Tinv h1 h2, fun e e' hne ↦ ?_⟩
  have hZ : (isClifford_cssPermUnitary T Tinv h1 h2).symplecticMap (Pi.single e 1, 0) =
      (T *ᵥ Pi.single e 1, 0) :=
    ((isClifford_cssPermUnitary T Tinv h1 h2).symplecticMap_eq_iff _ _ _ _).mpr
      ⟨1, norm_one, by rw [cssPermUnitary_conj_pauliZX, mulVec_zero, one_smul]⟩
  have hX : (isClifford_cssPermUnitary T Tinv h1 h2).symplecticMap (0, Pi.single e 1) =
      (0, Tinvᵀ *ᵥ Pi.single e 1) :=
    ((isClifford_cssPermUnitary T Tinv h1 h2).symplecticMap_eq_iff _ _ _ _).mpr
      ⟨1, norm_one, by rw [cssPermUnitary_conj_pauliZX, mulVec_zero, one_smul]⟩
  rw [hZ, hX] at hne
  simp only [Pi.zero_apply, ne_eq, not_true_eq_false, false_or] at hne
  rcases hne with h | h
  · exact hT e' e (by simpa [Matrix.mulVec, dotProduct_single] using h)
  · rw [siteDist_comm]; exact hTinv e e' (by simpa [Matrix.mulVec, dotProduct_single] using h)

end LocalityAndSymmetry

section EMSymmetryDefs

/-- Diagonal $e$-$m$ exchange on the $\mathbb{Z}_2$ toric code (Theorem 2). -/
structure IsDiagonalZ2EMExchange {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (R : ℕ)
    (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ) : Prop where
  /-- `U` is a range-`R` locality-preserving Clifford unitary. -/
  localClifford : IsLocalClifford R U
  /-- `U A_v U^\dagger = B_{p(v)}` for every vertex `v`. -/
  conj_star : ∀ v : Coord Lx Ly,
    U.1 * starOp Lx Ly 2 v 1 * U.1ᴴ = plaqOp Lx Ly 2 v 1
  /-- `U B_{p(v)} U^\dagger = A_v` for every vertex `v`. -/
  conj_plaq : ∀ v : Coord Lx Ly,
    U.1 * plaqOp Lx Ly 2 v 1 * U.1ᴴ = starOp Lx Ly 2 v 1

/-- Diagonal $e$-$m$ exchange on the $\mathbb{Z}_N$ toric code (L1190 / L1330). -/
structure IsDiagonalZNEMExchange {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N] (R : ℕ)
    (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ) : Prop where
  /-- `U` is a range-`R` locality-preserving Clifford unitary. -/
  localClifford : IsLocalClifford R U
  /-- `U A_v^{(1)} U^\dagger = B_{p(v)}^{(-1)}` for every vertex `v`. -/
  conj_star : ∀ v : Coord Lx Ly,
    U.1 * starOp Lx Ly N v 1 * U.1ᴴ = plaqOp Lx Ly N v (-1)
  /-- `U B_{p(v)}^{(-1)} U^\dagger = A_v^{(1)}` for every vertex `v`. -/
  conj_plaq : ∀ v : Coord Lx Ly,
    U.1 * plaqOp Lx Ly N v (-1) * U.1ᴴ = starOp Lx Ly N v 1

/-- Every `IsDiagonalZ2EMExchange` is an `IsDiagonalZNEMExchange` at `N = 2`. -/
theorem IsDiagonalZ2EMExchange.toZN {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ} (h : IsDiagonalZ2EMExchange R U) :
    IsDiagonalZNEMExchange R U :=
  ⟨h.localClifford,
   fun v ↦ by simpa [show (-1 : ZMod 2) = 1 from rfl] using h.conj_star v,
   fun v ↦ by simpa [show (-1 : ZMod 2) = 1 from rfl] using h.conj_plaq v⟩

/-- General $e$-$m$ exchanging symmetry on the $\mathbb{Z}_2$ toric code
(Definition 1, `def:z2-em-exchanging-symmetry`, L727–743). -/
def IsZ2EMSymmetry {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (R : ℕ)
    (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ) : Prop :=
  IsLocalClifford R U ∧
  ∃ (PSet VSet : Coord Lx Ly → Finset (Coord Lx Ly)),
    (∀ v q : Coord Lx Ly, q ∈ PSet v → siteDist (Site.plaq q) (Site.vertex v) ≤ R) ∧
    (∀ p w : Coord Lx Ly, w ∈ VSet p → siteDist (Site.vertex w) (Site.plaq p) ≤ R) ∧
    (∀ v : Coord Lx Ly,
      U.1 * starOp Lx Ly 2 v 1 * U.1ᴴ =
        (PSet v).noncommProd (fun q ↦ plaqOp Lx Ly 2 q 1)
          (fun _ _ _ _ _ ↦ commute_plaqOp_plaqOp ..)) ∧
    (∀ p : Coord Lx Ly,
      U.1 * plaqOp Lx Ly 2 p 1 * U.1ᴴ =
        (VSet p).noncommProd (fun w ↦ starOp Lx Ly 2 w 1)
          (fun _ _ _ _ _ ↦ commute_starOp_starOp ..))

/-- Definitional expansion of `IsZ2EMSymmetry`. -/
theorem isZ2EMSymmetry_def {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (R : ℕ)
    (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ) :
    IsZ2EMSymmetry R U ↔
      IsLocalClifford R U ∧
      ∃ (PSet VSet : Coord Lx Ly → Finset (Coord Lx Ly)),
        (∀ v q : Coord Lx Ly, q ∈ PSet v → siteDist (Site.plaq q) (Site.vertex v) ≤ R) ∧
        (∀ p w : Coord Lx Ly, w ∈ VSet p → siteDist (Site.vertex w) (Site.plaq p) ≤ R) ∧
        (∀ v : Coord Lx Ly,
          U.1 * starOp Lx Ly 2 v 1 * U.1ᴴ =
            (PSet v).noncommProd (fun q ↦ plaqOp Lx Ly 2 q 1)
              (fun _ _ _ _ _ ↦ commute_plaqOp_plaqOp ..)) ∧
        (∀ p : Coord Lx Ly,
          U.1 * plaqOp Lx Ly 2 p 1 * U.1ᴴ =
            (VSet p).noncommProd (fun w ↦ starOp Lx Ly 2 w 1)
              (fun _ _ _ _ _ ↦ commute_starOp_starOp ..)) := by rfl

/-- General $e$-$m$ exchanging symmetry on the $\mathbb{Z}_N$ toric code
(Definition 2, `def:ZN-em-exchanging-symmetry`, L1281–1298). -/
def IsZNEMSymmetry {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N] (R : ℕ)
    (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ) : Prop :=
  IsLocalClifford R U ∧
  ∃ (F Finv G Ginv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)),
    F * Finv = 1 ∧ Finv * F = 1 ∧ G * Ginv = 1 ∧ Ginv * G = 1 ∧
    IsLocalOpMap R F ∧ IsLocalOpMap R Finv ∧ IsLocalOpMap R G ∧ IsLocalOpMap R Ginv ∧
    F *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧ G *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
    (∀ a : Coord Lx Ly → ZMod N,
      U.1 * starFamily Lx Ly N a * U.1ᴴ = plaqFamily Lx Ly N (F *ᵥ a)) ∧
    (∀ b : Coord Lx Ly → ZMod N,
      U.1 * plaqFamily Lx Ly N b * U.1ᴴ = starFamily Lx Ly N (G *ᵥ b))

/-- Definitional expansion of `IsZNEMSymmetry`. -/
theorem isZNEMSymmetry_def {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N] (R : ℕ)
    (U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ) :
    IsZNEMSymmetry R U ↔
      IsLocalClifford R U ∧
      ∃ (F Finv G Ginv : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)),
        F * Finv = 1 ∧ Finv * F = 1 ∧ G * Ginv = 1 ∧ Ginv * G = 1 ∧
        IsLocalOpMap R F ∧ IsLocalOpMap R Finv ∧ IsLocalOpMap R G ∧ IsLocalOpMap R Ginv ∧
        F *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧ G *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        (∀ a : Coord Lx Ly → ZMod N,
          U.1 * starFamily Lx Ly N a * U.1ᴴ = plaqFamily Lx Ly N (F *ᵥ a)) ∧
        (∀ b : Coord Lx Ly → ZMod N,
          U.1 * plaqFamily Lx Ly N b * U.1ᴴ = starFamily Lx Ly N (G *ᵥ b)) := by rfl

end EMSymmetryDefs

/-! ## 3. Lemma 1: Local stabilizer decomposition -/

section LocalStabilizerDecomposition

variable {Lx Ly N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero N]

/-- Commutation of `pauliZX z x` with every stabilizer `A_v^{(1)}` and `B_p^{(1)}` is equivalent
to `(G1ᵀ *ᵥ z = 0) ∧ (G2ᵀ *ᵥ x = 0)`. -/
theorem pauliZX_commute_stabilizers_iff (z x : Edge Lx Ly → ZMod N) :
    (∀ v : Coord Lx Ly, Commute (pauliZX z x) (starOp Lx Ly N v 1)) ∧
    (∀ p : Coord Lx Ly, Commute (pauliZX z x) (plaqOp Lx Ly N p 1)) ↔
      (G1 Lx Ly N)ᵀ *ᵥ z = 0 ∧ (G2 Lx Ly N)ᵀ *ᵥ x = 0 := by
  have hS (v : Coord Lx Ly) :
      Commute (pauliZX z x) (starOp Lx Ly N v 1) ↔ ((G1 Lx Ly N)ᵀ *ᵥ z) v = 0 := by
    rw [Commute, SemiconjBy, starOp_def, one_smul, pauliZX_mul_comm]
    have hform : symplecticForm z x 0 (starVec Lx Ly N v) = ((G1 Lx Ly N)ᵀ *ᵥ z) v := by
      simp [symplecticForm_def, starVec_def, Matrix.mulVec, dotProduct, mul_comm]
    rw [hform]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, rootOfUnity_zero, one_smul]⟩
    have hmul := pauliZX_mul (0 : Edge Lx Ly → ZMod N) (starVec Lx Ly N v) z x
    rw [hmul, smul_smul] at h
    have hne : rootOfUnity (-(starVec Lx Ly N v ⬝ᵥ z)) ≠ 0 :=
      rootOfUnity_def _ ▸ Complex.exp_ne_zero _
    have hinj := (pauliZX_injective_up_to_phase _ _ _ _ h.symm hne).1
    have h1 : rootOfUnity (((G1 Lx Ly N)ᵀ *ᵥ z) v) = 1 :=
      mul_right_cancel₀ hne (by simpa only [one_mul] using hinj.symm)
    exact (rootOfUnity_eq_one_iff _).mp h1
  have hP (p : Coord Lx Ly) :
      Commute (pauliZX z x) (plaqOp Lx Ly N p 1) ↔ ((G2 Lx Ly N)ᵀ *ᵥ x) p = 0 := by
    rw [Commute, SemiconjBy, plaqOp_def, one_smul, pauliZX_mul_comm]
    have hform : symplecticForm z x (plaqVec Lx Ly N p) 0 = -((G2 Lx Ly N)ᵀ *ᵥ x) p := by
      simp [symplecticForm_def, plaqVec_def, Matrix.mulVec, dotProduct, mul_comm]
    rw [hform]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero, rootOfUnity_zero, one_smul]⟩
    have hmul := pauliZX_mul (plaqVec Lx Ly N p) 0 z x
    rw [hmul, smul_smul] at h
    have hne : rootOfUnity (-((0 : Edge Lx Ly → ZMod N) ⬝ᵥ z)) ≠ 0 :=
      rootOfUnity_def _ ▸ Complex.exp_ne_zero _
    have hinj := (pauliZX_injective_up_to_phase _ _ _ _ h.symm hne).1
    have h1 : rootOfUnity (-((G2 Lx Ly N)ᵀ *ᵥ x) p) = 1 :=
      mul_right_cancel₀ hne (by simpa only [one_mul] using hinj.symm)
    exact neg_eq_zero.mp ((rootOfUnity_eq_one_iff _).mp h1)
  simp only [hS, hP, funext_iff, Pi.zero_apply]

/-- Box local stabilizer decomposition: any Pauli operator `pauliZX z x` supported inside
`inEdgeBox x₀ x₁ y₀ y₁` (`x₁ + 1 < Lx`, `y₁ + 1 < Ly`) that commutes with
all vertex and plaquette stabilizers decomposes uniquely as `plaqFamilyPos s * starFamily r`
with `r` supported in `inInteriorBox x₀ x₁ y₀ y₁` and `s` supported in `inPlaqBox x₀ x₁ y₀ y₁`. -/
theorem local_stabilizer_decomposition_box (x₀ x₁ y₀ y₁ : ℕ)
    (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    {z x : Edge Lx Ly → ZMod N}
    (hsuppZ : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → z e = 0)
    (hsuppX : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x e = 0)
    (hcommA : ∀ v : Coord Lx Ly, Commute (pauliZX z x) (starOp Lx Ly N v 1))
    (hcommB : ∀ p : Coord Lx Ly, Commute (pauliZX z x) (plaqOp Lx Ly N p 1)) :
    ∃! rs : (Coord Lx Ly → ZMod N) × (Coord Lx Ly → ZMod N),
      (∀ v, ¬ inInteriorBox x₀ x₁ y₀ y₁ v → rs.1 v = 0) ∧
      (∀ p, ¬ inPlaqBox x₀ x₁ y₀ y₁ p → rs.2 p = 0) ∧
      pauliZX z x = plaqFamilyPos Lx Ly N rs.2 * starFamily Lx Ly N rs.1 := by
  have ⟨hz, hx0⟩ := (pauliZX_commute_stabilizers_iff z x).mp ⟨hcommA, hcommB⟩
  obtain ⟨r, hr_supp, hr_eq⟩ :=
    exists_G1_of_G2t_eq_zero_in_box Lx Ly N x₀ x₁ y₀ y₁ hxL hyL hsuppX hx0
  obtain ⟨s, hs_supp, hs_eq⟩ :=
    exists_G2_of_G1t_eq_zero_in_box Lx Ly N x₀ x₁ y₀ y₁ hxL hyL hsuppZ hz
  refine ⟨(r, s), ⟨hr_supp, hs_supp, ?_⟩, ?_⟩
  · rw [plaqFamilyPos_def, starFamily_def, pauliZX_mul, zero_dotProduct, neg_zero,
      rootOfUnity_zero, one_smul, add_zero, zero_add, hr_eq, hs_eq]
  · rintro ⟨r', s'⟩ ⟨hr'_supp, hs'_supp, heq⟩
    dsimp only at hr'_supp hs'_supp heq
    rw [plaqFamilyPos_def, starFamily_def, pauliZX_mul, zero_dotProduct, neg_zero,
      rootOfUnity_zero, one_smul, add_zero, zero_add] at heq
    have hzx := pauliZX_injective_up_to_phase z x (G2 Lx Ly N *ᵥ s') (G1 Lx Ly N *ᵥ r')
      ((one_smul ℂ _).trans (heq.trans (one_smul ℂ _).symm)) one_ne_zero
    have hr_diff : r' - r = 0 :=
      eq_zero_of_G1_mulVec_eq_zero_in_box Lx Ly N x₀ x₁ y₀ y₁ hxL hyL
        (fun v hv ↦ by simp [hr'_supp v hv, hr_supp v hv])
        (by rw [Matrix.mulVec_sub, ← hzx.2.2, hr_eq, sub_self])
    have hs_diff : s' - s = 0 :=
      eq_zero_of_G2_mulVec_eq_zero_in_box Lx Ly N x₀ x₁ y₀ y₁ hxL hyL
        (fun p hp ↦ by simp [hs'_supp p hp, hs_supp p hp])
        (by rw [Matrix.mulVec_sub, ← hzx.2.1, hs_eq, sub_self])
    exact Prod.ext (sub_eq_zero.mp hr_diff) (sub_eq_zero.mp hs_diff)

private lemma norm_rootOfUnity_local {M : ℕ} (a : ZMod M) : ‖rootOfUnity a‖ = 1 := by
  rw [rootOfUnity_def, show 2 * Real.pi * Complex.I * (a.val : ℂ) / (M : ℂ) =
    ((2 * Real.pi * (a.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Lemma 1 (Local stabilizer decomposition over `\mathbb{Z}_N`,
`lem:diagonal-exchange-string-dressing`): if `U` satisfies the diagonal `\mathbb{Z}_N` exchange
relations, `α_e = Z(z_e)` and `α_m = X(x_m)` have matching exchanged syndromes, and both `α_m` and
`U α_e U^\dagger` are supported inside the box `inEdgeBox x₀ x₁ y₀ y₁`, then `U α_e U^\dagger`
is proportional to `α_m * A(r) * B_+(s)` for unique `r` in `inInteriorBox` and `s` in
`inPlaqBox`. -/
theorem lemma_1_local_stabilizer_decomposition_ZN {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsDiagonalZNEMExchange R U)
    (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    (z_e x_m : Edge Lx Ly → ZMod N)
    (hsyn : ∀ v : Coord Lx Ly,
      ((G1 Lx Ly N)ᵀ *ᵥ z_e) v = ((G2 Lx Ly N)ᵀ *ᵥ x_m) v)
    (hsupp_m : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x_m e = 0)
    (hsupp_U : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e →
      (hU.localClifford.isClifford.symplecticMap (z_e, 0)).1 e = 0 ∧
      (hU.localClifford.isClifford.symplecticMap (z_e, 0)).2 e = 0) :
    ∃! rs : (Coord Lx Ly → ZMod N) × (Coord Lx Ly → ZMod N),
      (∀ v, ¬ inInteriorBox x₀ x₁ y₀ y₁ v → rs.1 v = 0) ∧
      (∀ p, ¬ inPlaqBox x₀ x₁ y₀ y₁ p → rs.2 p = 0) ∧
      UpToPhase (U.1 * pauliZX z_e 0 * U.1ᴴ)
        (pauliZX 0 x_m * starFamily Lx Ly N rs.1 * plaqFamilyPos Lx Ly N rs.2) := by
  let hC := hU.localClifford.isClifford
  let z' := (hC.symplecticMap (z_e, 0)).1
  let x' := (hC.symplecticMap (z_e, 0)).2
  obtain ⟨cU, hcU, hUeq⟩ := hC.symplecticMap_spec z_e 0
  have hstar_map (v : Coord Lx Ly) :
      hC.symplecticMap (0, starVec Lx Ly N v) = (-plaqVec Lx Ly N v, 0) :=
    (hC.symplecticMap_eq_iff _ _ _ _).mpr ⟨1, norm_one, by
      simpa [starOp_def, plaqOp_def, one_smul, neg_smul] using hU.conj_star v⟩
  have hplaq_map (p : Coord Lx Ly) :
      hC.symplecticMap (-plaqVec Lx Ly N p, 0) = (0, starVec Lx Ly N p) :=
    (hC.symplecticMap_eq_iff _ _ _ _).mpr ⟨1, norm_one, by
      simpa [starOp_def, plaqOp_def, one_smul, neg_smul] using hU.conj_plaq p⟩
  have hG1z' : (G1 Lx Ly N)ᵀ *ᵥ z' = 0 := by
    ext v
    have h1 := hC.symplecticMap_preserves_symplecticForm (z_e, 0) (-plaqVec Lx Ly N v, 0)
    rw [hplaq_map v] at h1
    change symplecticForm z' x' 0 (starVec Lx Ly N v) = _ at h1
    simpa [symplecticForm_def, starVec_def, Matrix.mulVec, dotProduct, mul_comm] using h1
  have hG2x' : (G2 Lx Ly N)ᵀ *ᵥ (x' - x_m) = 0 := by
    ext v
    have h1 := hC.symplecticMap_preserves_symplecticForm (z_e, 0) (0, starVec Lx Ly N v)
    rw [hstar_map v] at h1
    change symplecticForm z' x' (-plaqVec Lx Ly N v) 0 =
      symplecticForm z_e 0 0 (starVec Lx Ly N v) at h1
    have hL : symplecticForm z' x' (-plaqVec Lx Ly N v) 0 = ((G2 Lx Ly N)ᵀ *ᵥ x') v := by
      simp [symplecticForm_def, plaqVec_def, Matrix.mulVec, dotProduct, mul_comm]
    have hR : symplecticForm z_e 0 0 (starVec Lx Ly N v) = ((G1 Lx Ly N)ᵀ *ᵥ z_e) v := by
      simp [symplecticForm_def, starVec_def, Matrix.mulVec, dotProduct, mul_comm]
    rw [hL, hR] at h1
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, h1, hsyn v, sub_self]
  have hcomm := (pauliZX_commute_stabilizers_iff z' (x' - x_m)).mpr ⟨hG1z', hG2x'⟩
  have hdecomp := local_stabilizer_decomposition_box x₀ x₁ y₀ y₁ hxL hyL
    (fun e he ↦ (hsupp_U e he).1)
    (fun e he ↦ by rw [Pi.sub_apply, show x' e = 0 from (hsupp_U e he).2, hsupp_m e he, sub_self])
    hcomm.1 hcomm.2
  obtain ⟨⟨r, s⟩, ⟨hr_s, hs_s, heq⟩, huniq⟩ := hdecomp
  dsimp only at hr_s hs_s heq
  have hprod_eq (r' s' : Coord Lx Ly → ZMod N) :
      UpToPhase (U.1 * pauliZX z_e 0 * U.1ᴴ)
        (pauliZX 0 x_m * starFamily Lx Ly N r' * plaqFamilyPos Lx Ly N s') ↔
      z' = G2 Lx Ly N *ᵥ s' ∧ x' - x_m = G1 Lx Ly N *ᵥ r' := by
    have hRHS :
        pauliZX 0 x_m * starFamily Lx Ly N r' * plaqFamilyPos Lx Ly N s' =
          rootOfUnity (-((x_m + G1 Lx Ly N *ᵥ r') ⬝ᵥ (G2 Lx Ly N *ᵥ s'))) •
            pauliZX (G2 Lx Ly N *ᵥ s') (x_m + G1 Lx Ly N *ᵥ r') := by
      rw [starFamily_def, plaqFamilyPos_def, pauliZX_mul, dotProduct_zero, neg_zero,
        rootOfUnity_zero, one_smul, add_zero, pauliZX_mul, zero_add, add_zero]
    rw [hUeq, hRHS, upToPhase_def]
    constructor
    · rintro ⟨c, hc, hce⟩
      rw [smul_smul] at hce
      have hinj := pauliZX_injective_up_to_phase z' x' (G2 Lx Ly N *ᵥ s')
        (x_m + G1 Lx Ly N *ᵥ r') hce (norm_ne_zero_iff.mp (by rw [hcU]; exact one_ne_zero))
      exact ⟨hinj.2.1, sub_eq_iff_eq_add'.mpr hinj.2.2⟩
    · rintro ⟨hz', hx'⟩
      refine ⟨cU * rootOfUnity ((x_m + G1 Lx Ly N *ᵥ r') ⬝ᵥ (G2 Lx Ly N *ᵥ s')), ?_, ?_⟩
      · rw [norm_mul, hcU, norm_rootOfUnity_local, one_mul]
      · rw [smul_smul, mul_assoc, ← rootOfUnity_add, add_neg_cancel, rootOfUnity_zero, mul_one,
          ← hz', show x_m + G1 Lx Ly N *ᵥ r' = x' by linear_combination -hx']
  refine ⟨(r, s), ⟨hr_s, hs_s, (hprod_eq r s).mpr ?_⟩, ?_⟩
  · rw [plaqFamilyPos_def, starFamily_def, pauliZX_mul, zero_dotProduct, neg_zero,
      rootOfUnity_zero, one_smul, add_zero, zero_add] at heq
    have hinj := pauliZX_injective_up_to_phase z' (x' - x_m) (G2 Lx Ly N *ᵥ s) (G1 Lx Ly N *ᵥ r)
      ((one_smul ℂ _).trans (heq.trans (one_smul ℂ _).symm)) one_ne_zero
    exact ⟨hinj.2.1, hinj.2.2⟩
  · rintro ⟨r', s'⟩ ⟨hr', hs', hup⟩
    have ⟨hz', hx'⟩ := (hprod_eq r' s').mp hup
    exact huniq (r', s') ⟨hr', hs', by
      rw [plaqFamilyPos_def, starFamily_def, pauliZX_mul, zero_dotProduct, neg_zero,
        rootOfUnity_zero, one_smul, add_zero, zero_add, ← hz', ← hx']⟩

/-- Lemma 1 (Local stabilizer decomposition over `\mathbb{Z}_2`,
`lem:diagonal-exchange-string-dressing`): exact `\mathbb{Z}_2` specialization of
`lemma_1_local_stabilizer_decomposition_ZN`. -/
theorem lemma_1_local_stabilizer_decomposition_Z2 {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ}
    (hU : IsDiagonalZ2EMExchange R U)
    (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    (z_e x_m : Edge Lx Ly → ZMod 2)
    (hsyn : ∀ v : Coord Lx Ly,
      ((G1 Lx Ly 2)ᵀ *ᵥ z_e) v = ((G2 Lx Ly 2)ᵀ *ᵥ x_m) v)
    (hsupp_m : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → x_m e = 0)
    (hsupp_U : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e →
      (hU.localClifford.isClifford.symplecticMap (z_e, 0)).1 e = 0 ∧
      (hU.localClifford.isClifford.symplecticMap (z_e, 0)).2 e = 0) :
    ∃! rs : (Coord Lx Ly → ZMod 2) × (Coord Lx Ly → ZMod 2),
      (∀ v, ¬ inInteriorBox x₀ x₁ y₀ y₁ v → rs.1 v = 0) ∧
      (∀ p, ¬ inPlaqBox x₀ x₁ y₀ y₁ p → rs.2 p = 0) ∧
      UpToPhase (U.1 * pauliZX z_e 0 * U.1ᴴ)
        (pauliZX 0 x_m * starFamily Lx Ly 2 rs.1 * plaqFamily Lx Ly 2 rs.2) := by
  simpa only [plaqFamily_two_eq_plaqFamilyPos] using
    lemma_1_local_stabilizer_decomposition_ZN hU.toZN x₀ x₁ y₀ y₁ hxL hyL
      z_e x_m hsyn hsupp_m hsupp_U

/-- Lemma 1, magnetic-to-electric analogue (L415, `lem:diagonal-exchange-string-dressing`): if
`U` satisfies the diagonal `\mathbb{Z}_N` exchange relations, `α_e = Z(z_e)` and `α_m = X(x_m)`
have matching exchanged syndromes, and both `α_e` and `U α_m U^\dagger` are supported inside the
box `inEdgeBox x₀ x₁ y₀ y₁`, then `U α_m U^\dagger` is proportional to `α_e * A(r) * B_+(s)` for
unique `r` in `inInteriorBox` and `s` in `inPlaqBox`. -/
theorem lemma_1_local_stabilizer_decomposition_ZN_magnetic {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ}
    (hU : IsDiagonalZNEMExchange R U)
    (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    (z_e x_m : Edge Lx Ly → ZMod N)
    (hsyn : ∀ v : Coord Lx Ly,
      ((G1 Lx Ly N)ᵀ *ᵥ z_e) v = ((G2 Lx Ly N)ᵀ *ᵥ x_m) v)
    (hsupp_e : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → z_e e = 0)
    (hsupp_U : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e →
      (hU.localClifford.isClifford.symplecticMap (0, x_m)).1 e = 0 ∧
      (hU.localClifford.isClifford.symplecticMap (0, x_m)).2 e = 0) :
    ∃! rs : (Coord Lx Ly → ZMod N) × (Coord Lx Ly → ZMod N),
      (∀ v, ¬ inInteriorBox x₀ x₁ y₀ y₁ v → rs.1 v = 0) ∧
      (∀ p, ¬ inPlaqBox x₀ x₁ y₀ y₁ p → rs.2 p = 0) ∧
      UpToPhase (U.1 * pauliZX 0 x_m * U.1ᴴ)
        (pauliZX z_e 0 * starFamily Lx Ly N rs.1 * plaqFamilyPos Lx Ly N rs.2) := by
  let hC := hU.localClifford.isClifford
  let z' := (hC.symplecticMap (0, x_m)).1
  let x' := (hC.symplecticMap (0, x_m)).2
  obtain ⟨cU, hcU, hUeq⟩ := hC.symplecticMap_spec 0 x_m
  have hstar_map (v : Coord Lx Ly) :
      hC.symplecticMap (0, starVec Lx Ly N v) = (-plaqVec Lx Ly N v, 0) :=
    (hC.symplecticMap_eq_iff _ _ _ _).mpr ⟨1, norm_one, by
      simpa [starOp_def, plaqOp_def, one_smul, neg_smul] using hU.conj_star v⟩
  have hplaq_map (p : Coord Lx Ly) :
      hC.symplecticMap (-plaqVec Lx Ly N p, 0) = (0, starVec Lx Ly N p) :=
    (hC.symplecticMap_eq_iff _ _ _ _).mpr ⟨1, norm_one, by
      simpa [starOp_def, plaqOp_def, one_smul, neg_smul] using hU.conj_plaq p⟩
  have hG1z' : (G1 Lx Ly N)ᵀ *ᵥ (z' - z_e) = 0 := by
    ext v
    have h1 := hC.symplecticMap_preserves_symplecticForm (0, x_m) (-plaqVec Lx Ly N v, 0)
    rw [hplaq_map v] at h1
    change symplecticForm z' x' 0 (starVec Lx Ly N v) =
      symplecticForm 0 x_m (-plaqVec Lx Ly N v) 0 at h1
    have hL : symplecticForm z' x' 0 (starVec Lx Ly N v) = ((G1 Lx Ly N)ᵀ *ᵥ z') v := by
      simp [symplecticForm_def, starVec_def, Matrix.mulVec, dotProduct, mul_comm]
    have hR : symplecticForm 0 x_m (-plaqVec Lx Ly N v) 0 = ((G2 Lx Ly N)ᵀ *ᵥ x_m) v := by
      simp [symplecticForm_def, plaqVec_def, Matrix.mulVec, dotProduct, mul_comm]
    rw [hL, hR] at h1
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, h1, hsyn v, sub_self]
  have hG2x' : (G2 Lx Ly N)ᵀ *ᵥ x' = 0 := by
    ext p
    have h1 := hC.symplecticMap_preserves_symplecticForm (0, x_m) (0, starVec Lx Ly N p)
    rw [hstar_map p] at h1
    change symplecticForm z' x' (-plaqVec Lx Ly N p) 0 = _ at h1
    simpa [symplecticForm_def, plaqVec_def, Matrix.mulVec, dotProduct, mul_comm] using h1
  have hcomm := (pauliZX_commute_stabilizers_iff (z' - z_e) x').mpr ⟨hG1z', hG2x'⟩
  have hdecomp := local_stabilizer_decomposition_box x₀ x₁ y₀ y₁ hxL hyL
    (fun e he ↦ by rw [Pi.sub_apply, show z' e = 0 from (hsupp_U e he).1, hsupp_e e he, sub_self])
    (fun e he ↦ (hsupp_U e he).2)
    hcomm.1 hcomm.2
  obtain ⟨⟨r, s⟩, ⟨hr_s, hs_s, heq⟩, huniq⟩ := hdecomp
  dsimp only at hr_s hs_s heq
  have hprod_eq (r' s' : Coord Lx Ly → ZMod N) :
      UpToPhase (U.1 * pauliZX 0 x_m * U.1ᴴ)
        (pauliZX z_e 0 * starFamily Lx Ly N r' * plaqFamilyPos Lx Ly N s') ↔
      z' - z_e = G2 Lx Ly N *ᵥ s' ∧ x' = G1 Lx Ly N *ᵥ r' := by
    have hRHS :
        pauliZX z_e 0 * starFamily Lx Ly N r' * plaqFamilyPos Lx Ly N s' =
          rootOfUnity (-((G1 Lx Ly N *ᵥ r') ⬝ᵥ (G2 Lx Ly N *ᵥ s'))) •
            pauliZX (z_e + G2 Lx Ly N *ᵥ s') (G1 Lx Ly N *ᵥ r') := by
      rw [starFamily_def, plaqFamilyPos_def, pauliZX_mul, dotProduct_zero, neg_zero,
        rootOfUnity_zero, one_smul, add_zero, zero_add, pauliZX_mul, add_zero]
    rw [hUeq, hRHS, upToPhase_def]
    constructor
    · rintro ⟨c, _, hce⟩
      rw [smul_smul] at hce
      have hinj := pauliZX_injective_up_to_phase z' x' (z_e + G2 Lx Ly N *ᵥ s')
        (G1 Lx Ly N *ᵥ r') hce (norm_ne_zero_iff.mp (by rw [hcU]; exact one_ne_zero))
      exact ⟨sub_eq_iff_eq_add'.mpr hinj.2.1, hinj.2.2⟩
    · rintro ⟨hz', hx'⟩
      refine ⟨cU * rootOfUnity ((G1 Lx Ly N *ᵥ r') ⬝ᵥ (G2 Lx Ly N *ᵥ s')), ?_, ?_⟩
      · rw [norm_mul, hcU, norm_rootOfUnity_local, one_mul]
      · rw [smul_smul, mul_assoc, ← rootOfUnity_add, add_neg_cancel, rootOfUnity_zero, mul_one,
          ← hx', show z_e + G2 Lx Ly N *ᵥ s' = z' by linear_combination -hz']
  refine ⟨(r, s), ⟨hr_s, hs_s, (hprod_eq r s).mpr ?_⟩, ?_⟩
  · rw [plaqFamilyPos_def, starFamily_def, pauliZX_mul, zero_dotProduct, neg_zero,
      rootOfUnity_zero, one_smul, add_zero, zero_add] at heq
    have hinj := pauliZX_injective_up_to_phase (z' - z_e) x' (G2 Lx Ly N *ᵥ s) (G1 Lx Ly N *ᵥ r)
      ((one_smul ℂ _).trans (heq.trans (one_smul ℂ _).symm)) one_ne_zero
    exact ⟨hinj.2.1, hinj.2.2⟩
  · rintro ⟨r', s'⟩ ⟨hr', hs', hup⟩
    have ⟨hz', hx'⟩ := (hprod_eq r' s').mp hup
    exact huniq (r', s') ⟨hr', hs', by
      rw [plaqFamilyPos_def, starFamily_def, pauliZX_mul, zero_dotProduct, neg_zero,
        rootOfUnity_zero, one_smul, add_zero, zero_add, ← hz', ← hx']⟩

/-- Lemma 1, magnetic-to-electric analogue over `\mathbb{Z}_2` (L415,
`lem:diagonal-exchange-string-dressing`): exact `\mathbb{Z}_2` specialization of
`lemma_1_local_stabilizer_decomposition_ZN_magnetic`. -/
theorem lemma_1_local_stabilizer_decomposition_Z2_magnetic {R : ℕ}
    {U : Matrix.unitaryGroup (Edge Lx Ly → ZMod 2) ℂ}
    (hU : IsDiagonalZ2EMExchange R U)
    (x₀ x₁ y₀ y₁ : ℕ) (hxL : x₁ + 1 < Lx) (hyL : y₁ + 1 < Ly)
    (z_e x_m : Edge Lx Ly → ZMod 2)
    (hsyn : ∀ v : Coord Lx Ly,
      ((G1 Lx Ly 2)ᵀ *ᵥ z_e) v = ((G2 Lx Ly 2)ᵀ *ᵥ x_m) v)
    (hsupp_e : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e → z_e e = 0)
    (hsupp_U : ∀ e, ¬ inEdgeBox x₀ x₁ y₀ y₁ e →
      (hU.localClifford.isClifford.symplecticMap (0, x_m)).1 e = 0 ∧
      (hU.localClifford.isClifford.symplecticMap (0, x_m)).2 e = 0) :
    ∃! rs : (Coord Lx Ly → ZMod 2) × (Coord Lx Ly → ZMod 2),
      (∀ v, ¬ inInteriorBox x₀ x₁ y₀ y₁ v → rs.1 v = 0) ∧
      (∀ p, ¬ inPlaqBox x₀ x₁ y₀ y₁ p → rs.2 p = 0) ∧
      UpToPhase (U.1 * pauliZX 0 x_m * U.1ᴴ)
        (pauliZX z_e 0 * starFamily Lx Ly 2 rs.1 * plaqFamily Lx Ly 2 rs.2) := by
  simpa only [plaqFamily_two_eq_plaqFamilyPos] using
    lemma_1_local_stabilizer_decomposition_ZN_magnetic hU.toZN x₀ x₁ y₀ y₁ hxL hyL
      z_e x_m hsyn hsupp_e hsupp_U

end LocalStabilizerDecomposition

end Papers.arxiv_2610_02097
