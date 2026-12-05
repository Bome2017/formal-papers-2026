module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14846.Stage2
public import Papers.arxiv_2605_14846.Stage3AndSimplex

/-!
# Convex-Concave Procedure Subproblems for Transformer Encoder MPC (Algorithm 1)

Formalizes Algorithm 1 from Chen and Cannon: the true nonconvex TFE-MPC
tracking cost, the finite-difference control penalty `ΔU` and its coercivity modulus, the convex
subproblem decision space `(U, α₁, β₁, α₂, β₂, α₃, β₃)` linearized at `Uᵏ`, uncertainty-simplex
containment propagation `P ∈ C(α₁, β₁) ⇒ R ∈ C(α₂, β₂) ⇒ S ∈ C(α₃, β₃)`, convexity and
`U`-strong convexity of the subproblem, finite-vertex equivalence, and recursive feasibility via
singleton simplices at `Uᵏ`.

## Main declarations

- `Papers.arxiv_2605_14846.deltaU`, `Papers.arxiv_2605_14846.deltaU_coercive_sq`,
  `Papers.arxiv_2605_14846.mpcCost`: finite-difference input increment and true TFE-MPC cost.
- `Papers.arxiv_2605_14846.CcpVars`, `Papers.arxiv_2605_14846.IsCcpFeasible`,
  `Papers.arxiv_2605_14846.ccpSubCost`: Algorithm 1 subproblem feasible set and worst-case
  simplex tracking objective.
- `Papers.arxiv_2605_14846.IsCcpFeasible.containments`,
  `Papers.arxiv_2605_14846.IsCcpFeasible.mpcCost_le_ccpSubCost`: recursive uncertainty
  propagation and global upper-bound property `F(U) ≤ J_k(d)`.
- `Papers.arxiv_2605_14846.convex_isCcpFeasible`,
  `Papers.arxiv_2605_14846.ccpSubCost_convex_strong`: convexity of the feasible set and
  strong convexity in `ΔU` of the subproblem cost.
- `Papers.arxiv_2605_14846.singletonIterate`,
  `Papers.arxiv_2605_14846.singletonIterate_feasible`,
  `Papers.arxiv_2605_14846.ccpSubCost_singletonIterate`: feasibility and exact objective match
  at the linearization point `Uᵏ`.

## Source correspondence

- Algorithm 1 (`\label{alg:MCCPA}`, `root.tex` lines 688–763; `ΔU`: lines 732–736): `deltaU`,
  `mpcCost`, `CcpVars`, `IsCcpFeasible`, `ccpSubCost`, `IsCcpFeasible.containments`,
  `convex_isCcpFeasible`, `singletonIterate`.

## Formalization Notes

In `arXiv:2605.14846v2`, Section 5.2 (`root.tex` lines 470–471) specifies `R = softmax(P / √d_k)`
with `Pₙ` denoting the `n`-th row of `P / √d_k`, and Algorithm 1 (`root.tex` line 716) retains
minor leftover transpose slips `W_{L1}ᵀ` and `b_{L2}ᵀ` relative to eq. `\label{fun:Y}`
(lines 269–272), which are read as the column vectors `W_{L1}` and `b_{L2}` of lines 269–272.
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Matrix

/-! ### Finite-difference control penalty `ΔU` and true TFE-MPC cost -/

section ControlCost

variable {w p d_k : ℕ}

/-- Linear finite-difference operator `(ΔU)₀ = u₀`, `(ΔU)ⱼ = uⱼ - uⱼ₋₁` (`j > 0`). -/
def deltaULinear (p : ℕ) : Vec p →ₗ[ℝ] Vec p where
  toFun u := WithLp.toLp 2 fun j : Fin p ↦
    if _ : j.val = 0 then u j else u j - u ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
  map_add' u v := by
    ext j
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Control increment vector `ΔU` from Algorithm 1 (`root.tex` lines 732–736):
`ΔU₀ = u₀ - uPrev` and `ΔUⱼ = uⱼ - uⱼ₋₁` for `j > 0`. -/
def deltaU (uPrev : ℝ) (u : Vec p) : Vec p :=
  WithLp.toLp 2 fun j : Fin p ↦
    if _ : j.val = 0 then u j - uPrev
    else u j - u ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- Definitional unfolding of `deltaU`. -/
theorem deltaU_def (uPrev : ℝ) (u : Vec p) :
    deltaU uPrev u =
      WithLp.toLp 2 fun j : Fin p ↦
        if _ : j.val = 0 then u j - uPrev
        else u j - u ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ :=
  rfl

/-- Affine map `u ↦ deltaU uPrev u` on `Vec p`. -/
def deltaUAffine (uPrev : ℝ) : Vec p →ᵃ[ℝ] Vec p where
  toFun := deltaU uPrev
  linear := deltaULinear p
  map_vadd' u v := by
    ext j
    simp only [vadd_eq_add, deltaU, deltaULinear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
    split_ifs <;> ring

@[simp]
lemma deltaUAffine_apply (uPrev : ℝ) (u : Vec p) : deltaUAffine uPrev u = deltaU uPrev u := rfl

lemma deltaU_sub_deltaU (uPrev : ℝ) (u₁ u₂ : Vec p) :
    deltaU uPrev u₁ - deltaU uPrev u₂ = deltaULinear p (u₁ - u₂) := by
  ext j
  simp only [deltaU, deltaULinear, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply]
  split_ifs <;> ring

/-- Explicit coercivity bound for `deltaULinear`:
`‖v‖ ^ 2 ≤ (p : ℝ) ^ 2 * ‖deltaULinear p v‖ ^ 2`. -/
theorem norm_sq_le_sq_card_mul_norm_deltaULinear_sq (v : Vec p) :
    ‖v‖ ^ 2 ≤ (p : ℝ) ^ 2 * ‖deltaULinear p v‖ ^ 2 := by
  have hprefix : ∀ (k : ℕ) (hk : k < p),
      v ⟨k, hk⟩ = ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val ≤ k), deltaULinear p v j := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun j : Fin p ↦ j.val ≤ 0) = {⟨0, hk⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
      simp [deltaULinear]
    | succ k ih =>
      intro hk
      have hk' : k < p := Nat.lt_of_succ_lt hk
      have hfilt : Finset.univ.filter (fun j : Fin p ↦ j.val ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin p ↦ j.val ≤ k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k + 1, hk⟩ : Fin p) ∉ Finset.univ.filter (fun j : Fin p ↦ j.val ≤ k) := by
        simp
      rw [hfilt, Finset.sum_insert hnot, ← ih hk']
      simp only [deltaULinear, LinearMap.coe_mk, AddHom.coe_mk, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      ring
  have hcoord : ∀ i : Fin p, v i ^ 2 ≤ (p : ℝ) * ‖deltaULinear p v‖ ^ 2 := by
    intro i
    let s := Finset.univ.filter (fun j : Fin p ↦ j.val ≤ i.val)
    have hsum : v i = ∑ j ∈ s, deltaULinear p v j := hprefix i.val i.isLt
    rw [hsum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun j ↦ deltaULinear p v j)
    simp only [one_pow, mul_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hcs
    have hs_card : (s.card : ℝ) ≤ p := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin p)
    have hs_sum : ∑ j ∈ s, deltaULinear p v j ^ 2 ≤ ‖deltaULinear p v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ j ∈ s, deltaULinear p v j ^ 2
          ≤ ∑ j : Fin p, deltaULinear p v j ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ sq_nonneg _
        _ = ∑ j : Fin p, ‖deltaULinear p v j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
    calc
      (∑ j ∈ s, deltaULinear p v j) ^ 2
        ≤ (s.card : ℝ) * ∑ j ∈ s, deltaULinear p v j ^ 2 := hcs
      _ ≤ (p : ℝ) * ‖deltaULinear p v‖ ^ 2 :=
          mul_le_mul hs_card hs_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Nat.cast_nonneg p)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : Fin p, ‖v i‖ ^ 2
      = ∑ i : Fin p, v i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _i : Fin p, (p : ℝ) * ‖deltaULinear p v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (p : ℝ) ^ 2 * ‖deltaULinear p v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

/-- Coercivity identity for `deltaU`:
`‖u₁ - u₂‖ ^ 2 ≤ (p : ℝ) ^ 2 * ‖deltaU uPrev u₁ - deltaU uPrev u₂‖ ^ 2`. -/
theorem deltaU_coercive_sq (uPrev : ℝ) (u₁ u₂ : Vec p) :
    ‖u₁ - u₂‖ ^ 2 ≤ (p : ℝ) ^ 2 * ‖deltaU uPrev u₁ - deltaU uPrev u₂‖ ^ 2 := by
  rw [deltaU_sub_deltaU]
  exact norm_sq_le_sq_card_mul_norm_deltaULinear_sq (u₁ - u₂)

/-- Continuity of `u ↦ deltaU uPrev u`. -/
theorem continuous_deltaU (uPrev : ℝ) : Continuous (deltaU (p := p) uPrev) := by
  have heq : deltaU (p := p) uPrev = fun u ↦ (deltaUAffine uPrev u : Vec p) := rfl
  rw [heq]
  exact AffineMap.continuous_of_finiteDimensional (deltaUAffine uPrev)

/-- True nonconvex TFE-MPC tracking objective
`F(U) = ‖Y(U) - Yʳ‖₂² + λ ‖ΔU‖₂²`. -/
noncomputable def mpcCost (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) (u : Vec p) : ℝ :=
  ‖tfePredict θ Xp u - yRef‖ ^ 2 + lam * ‖deltaU uPrev u‖ ^ 2

/-- Definitional unfolding of `mpcCost`. -/
theorem mpcCost_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) (u : Vec p) :
    mpcCost θ Xp yRef uPrev lam u =
      ‖tfePredict θ Xp u - yRef‖ ^ 2 + lam * ‖deltaU uPrev u‖ ^ 2 :=
  rfl

theorem mpcCost_nonneg (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (u : Vec p) :
    0 ≤ mpcCost θ Xp yRef uPrev lam u := by
  unfold mpcCost
  positivity

end ControlCost

/-! ### Algorithm 1 convex subproblem, propagation, and convexity -/

section CcpSubproblem

variable {w p d_k : ℕ}

/-- Decision variables `(U, α₁, β₁, α₂, β₂, α₃, β₃)` of the Algorithm 1 CCP subproblem. -/
abbrev CcpVars (w p d_k : ℕ) : Type :=
  Vec p ×
    MatVec (w + p) (w + p) × ℝ ×
    MatVec (w + p) (w + p) × ℝ ×
    MatVec (w + p) d_k × ℝ

/-- Control input sequence `U` from `CcpVars`. -/
def ccpU (d : CcpVars w p d_k) : Vec p := d.1

/-- Stage-1 lower simplex bound `α₁` from `CcpVars`. -/
def ccpAlpha1 (d : CcpVars w p d_k) : MatVec (w + p) (w + p) := d.2.1

/-- Stage-1 upper sum bound `β₁` from `CcpVars`. -/
def ccpBeta1 (d : CcpVars w p d_k) : ℝ := d.2.2.1

/-- Stage-2 lower simplex bound `α₂` from `CcpVars`. -/
def ccpAlpha2 (d : CcpVars w p d_k) : MatVec (w + p) (w + p) := d.2.2.2.1

/-- Stage-2 upper sum bound `β₂` from `CcpVars`. -/
def ccpBeta2 (d : CcpVars w p d_k) : ℝ := d.2.2.2.2.1

/-- Stage-3 lower simplex bound `α₃` from `CcpVars`. -/
def ccpAlpha3 (d : CcpVars w p d_k) : MatVec (w + p) d_k := d.2.2.2.2.2.1

/-- Stage-3 upper sum bound `β₃` from `CcpVars`. -/
def ccpBeta3 (d : CcpVars w p d_k) : ℝ := d.2.2.2.2.2.2

@[simp] lemma ccpU_mk (u : Vec p) (r) : ccpU (w := w) (d_k := d_k) (u, r) = u := rfl
@[simp] lemma ccpAlpha1_mk (u : Vec p) (a1 b1 r) :
    ccpAlpha1 (w := w) (p := p) (d_k := d_k) (u, a1, b1, r) = a1 := rfl
@[simp] lemma ccpBeta1_mk (u : Vec p) (a1 b1 r) :
    ccpBeta1 (w := w) (p := p) (d_k := d_k) (u, a1, b1, r) = b1 := rfl
@[simp] lemma ccpAlpha2_mk (u : Vec p) (a1 b1 a2 b2 r) :
    ccpAlpha2 (w := w) (p := p) (d_k := d_k) (u, a1, b1, a2, b2, r) = a2 := rfl
@[simp] lemma ccpBeta2_mk (u : Vec p) (a1 b1 a2 b2 r) :
    ccpBeta2 (w := w) (p := p) (d_k := d_k) (u, a1, b1, a2, b2, r) = b2 := rfl
@[simp] lemma ccpAlpha3_mk (u : Vec p) (a1 b1 a2 b2 a3 b3) :
    ccpAlpha3 (w := w) (p := p) (d_k := d_k) (u, a1, b1, a2, b2, a3, b3) = a3 := rfl
@[simp] lemma ccpBeta3_mk (u : Vec p) (a1 b1 a2 b2 a3 b3) :
    ccpBeta3 (w := w) (p := p) (d_k := d_k) (u, a1, b1, a2, b2, a3, b3) = b3 := rfl

/-- Linear projection `d ↦ ccpU d`. -/
def ccpULinear (w p d_k : ℕ) : CcpVars w p d_k →ₗ[ℝ] Vec p := LinearMap.fst ℝ _ _

/-- Linear projection `d ↦ (ccpAlpha1 d, ccpBeta1 d)`. -/
def ccpSimplex1Linear (w p d_k : ℕ) :
    CcpVars w p d_k →ₗ[ℝ] MatVec (w + p) (w + p) × ℝ where
  toFun d := (ccpAlpha1 d, ccpBeta1 d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection `d ↦ (ccpAlpha2 d, ccpBeta2 d)`. -/
def ccpSimplex2Linear (w p d_k : ℕ) :
    CcpVars w p d_k →ₗ[ℝ] MatVec (w + p) (w + p) × ℝ where
  toFun d := (ccpAlpha2 d, ccpBeta2 d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear projection `d ↦ (ccpAlpha3 d, ccpBeta3 d)`. -/
def ccpSimplex3Linear (w p d_k : ℕ) :
    CcpVars w p d_k →ₗ[ℝ] MatVec (w + p) d_k × ℝ where
  toFun d := (ccpAlpha3 d, ccpBeta3 d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Feasibility predicate for the Algorithm 1 convex subproblem linearized at `uLin`. -/
def IsCcpFeasible (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ) (uLin : Vec p)
    (d : CcpVars w p d_k) : Prop :=
  let Z₁k := embedZ1 θ Xp uLin
  let Pk := attnLogits θ Z₁k
  let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • Pk)
  let Z₁ := embedZ1 θ Xp (ccpU d)
  ((∀ i j, -vecToMat (ccpAlpha1 d) i j ≤ stage1PLower θ Z₁k Z₁ i j) ∧
    ∑ i, ∑ j, stage1PUpper θ Z₁k Z₁ i j ≤ ccpBeta1 d) ∧
  (∀ pMat ∈ shiftedSimplex (ccpAlpha1 d) (ccpBeta1 d),
    (∀ i j, -vecToMat (ccpAlpha2 d) i j ≤
      stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat pMat) i j) ∧
      ∑ i, ∑ j,
        stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat pMat) i j ≤
          ccpBeta2 d) ∧
  (∀ rMat ∈ shiftedSimplex (ccpAlpha2 d) (ccpBeta2 d),
    (∀ i j, -vecToMat (ccpAlpha3 d) i j ≤ stage3SLower θ Rk Z₁k (vecToMat rMat) Z₁ i j) ∧
      ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat rMat) Z₁ i j ≤ ccpBeta3 d)

/-- Worst-case tracking objective of the Algorithm 1 subproblem over `s ∈ C(α₃, β₃)`. -/
noncomputable def ccpSubCost (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) (d : CcpVars w p d_k) : ℝ :=
  sSup ((fun s : MatVec (w + p) d_k ↦
    ‖readoutY θ (embedZ1 θ Xp (ccpU d)) (vecToMat s) - yRef‖ ^ 2) ''
      shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d)) +
    lam * ‖deltaU uPrev (ccpU d)‖ ^ 2

/-- Definitional unfolding of `ccpSubCost`. -/
theorem ccpSubCost_def (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) (d : CcpVars w p d_k) :
    ccpSubCost θ Xp yRef uPrev lam d =
      sSup ((fun s : MatVec (w + p) d_k ↦
        ‖readoutY θ (embedZ1 θ Xp (ccpU d)) (vecToMat s) - yRef‖ ^ 2) ''
          shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d)) +
        lam * ‖deltaU uPrev (ccpU d)‖ ^ 2 :=
  rfl

/-- Uncertainty propagation along Stages 1–3 for every subproblem-feasible tuple `d`:
`P(Z₁(u)) ∈ C(α₁, β₁)`, `R((√d_k)⁻¹ • P(Z₁(u))) ∈ C(α₂, β₂)`, and
`S(R, Z₁(u)) ∈ C(α₃, β₃)`. -/
theorem IsCcpFeasible.containments {θ : TfeWeights w p d_k} {Xp : Matrix (Fin w) (Fin 2) ℝ}
    {uLin : Vec p} {d : CcpVars w p d_k} (hd : IsCcpFeasible θ Xp uLin d) :
    let Z₁ := embedZ1 θ Xp (ccpU d)
    let P := attnLogits θ Z₁
    let R := rowSoftmax ((Real.sqrt d_k)⁻¹ • P)
    let S := attnOutput θ R Z₁
    matToVec P ∈ shiftedSimplex (ccpAlpha1 d) (ccpBeta1 d) ∧
    matToVec R ∈ shiftedSimplex (ccpAlpha2 d) (ccpBeta2 d) ∧
    matToVec S ∈ shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d) := by
  dsimp only
  set Z₁k := embedZ1 θ Xp uLin
  set Pk := attnLogits θ Z₁k
  set Z₁ := embedZ1 θ Xp (ccpU d)
  set P := attnLogits θ Z₁
  set R := rowSoftmax ((Real.sqrt d_k)⁻¹ • P)
  set S := attnOutput θ R Z₁
  have hP_in : matToVec P ∈ shiftedSimplex (ccpAlpha1 d) (ccpBeta1 d) := by
    rw [mem_shiftedSimplex_iff]
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · exact (hd.1.1 i j).trans (stage1PLower_le_attnLogits θ _ Z₁ i j)
    · rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans hd.1.2
      exact attnLogits_le_stage1PUpper θ _ Z₁ i j
  have hR_cond := hd.2.1 (matToVec P) hP_in
  have hR_in : matToVec R ∈ shiftedSimplex (ccpAlpha2 d) (ccpBeta2 d) := by
    rw [mem_shiftedSimplex_iff]
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · exact (hR_cond.1 i j).trans
        (stage2MatRLower_le_rowSoftmax ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • P) i j)
    · rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans hR_cond.2
      exact rowSoftmax_le_stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • P) i j
  have hS_cond := hd.2.2 (matToVec R) hR_in
  have hS_in : matToVec S ∈ shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d) := by
    rw [mem_shiftedSimplex_iff]
    refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · exact (hS_cond.1 i j).trans (stage3SLower_le_attnOutput θ _ _ R Z₁ i j)
    · rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans hS_cond.2
      exact attnOutput_le_stage3SUpper θ _ _ R Z₁ i j
  exact ⟨hP_in, hR_in, hS_in⟩

/-- Every feasible point of Algorithm 1 upper-bounds the true nonconvex TFE-MPC cost:
`mpcCost θ Xp yRef uPrev lam d.u ≤ ccpSubCost θ Xp yRef uPrev lam d`. -/
theorem IsCcpFeasible.mpcCost_le_ccpSubCost {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {uLin yRef : Vec p} {uPrev lam : ℝ}
    {d : CcpVars w p d_k} (hd : IsCcpFeasible θ Xp uLin d) :
    mpcCost θ Xp yRef uPrev lam (ccpU d) ≤ ccpSubCost θ Xp yRef uPrev lam d := by
  obtain ⟨_, _, hS_in⟩ := hd.containments
  let f : MatVec (w + p) d_k → ℝ := fun s ↦
    ‖readoutY θ (embedZ1 θ Xp (ccpU d)) (vecToMat s) - yRef‖ ^ 2
  have hf_cvx : ConvexOn ℝ Set.univ f := by
    let A : MatVec (w + p) d_k →ᵃ[ℝ] Vec p :=
      (readoutYAffine θ).comp
        (AffineMap.prod (AffineMap.const ℝ _ (matToVec (embedZ1 θ Xp (ccpU d))))
          (AffineMap.id ℝ _)) -
        AffineMap.const ℝ _ yRef
    have heq : f = fun s ↦ ‖A s‖ ^ 2 := by
      ext s
      simp [f, A, readoutYAffine_apply, vecToMat_matToVec]
    rw [heq]
    exact convexOn_univ_norm_sq.comp_affineMap A
  have hscale3 : 0 ≤ simplexScale (ccpAlpha3 d) (ccpBeta3 d) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hS_in⟩
  have hsup : f (matToVec (scaledAttnScore θ (embedZ1 θ Xp (ccpU d)))) ≤
      sSup (f '' shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d)) := by
    rw [sSup_shiftedSimplex_eq_sup'_vertices hf_cvx hscale3]
    exact (convexOn_le_of_vertices hf_cvx hscale3).mpr
      (fun v ↦ Finset.le_sup' (fun v ↦ f (simplexVertex (ccpAlpha3 d) (ccpBeta3 d) v))
        (Finset.mem_univ v))
      _ hS_in
  dsimp only [f] at hsup
  rw [vecToMat_matToVec] at hsup
  rw [mpcCost, ccpSubCost, tfePredict_def]
  linarith

/-- Convexity of `s ↦ ‖readoutY θ (vecToMat (embedZ1Affine θ Xp u)) (vecToMat s) - yRef‖ ^ 2`
jointly in `(u, s) : Vec p × MatVec (w + p) d_k`. -/
theorem convexOn_univ_readoutErrSq (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) :
    ConvexOn ℝ Set.univ (fun q : Vec p × MatVec (w + p) d_k ↦
      ‖readoutY θ (embedZ1 θ Xp q.1) (vecToMat q.2) - yRef‖ ^ 2) := by
  let A : Vec p × MatVec (w + p) d_k →ᵃ[ℝ] Vec p :=
    (readoutYAffine θ).comp
      (AffineMap.prod ((embedZ1Affine θ Xp).comp (AffineMap.fst)) (AffineMap.snd)) -
      AffineMap.const ℝ _ yRef
  have heq : (fun q : Vec p × MatVec (w + p) d_k ↦
      ‖readoutY θ (embedZ1 θ Xp q.1) (vecToMat q.2) - yRef‖ ^ 2) = fun q ↦ ‖A q‖ ^ 2 := by
    ext q
    simp [A, readoutYAffine_apply, embedZ1Affine_apply]
  rw [heq]
  exact convexOn_univ_norm_sq.comp_affineMap A

/-- Closed-form vertex expression for the `sSup` term in `ccpSubCost`. -/
theorem ccpSubCost_eq_sup'_vertices (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (yRef : Vec p) (uPrev lam : ℝ) {d : CcpVars w p d_k}
    (hscale3 : 0 ≤ simplexScale (ccpAlpha3 d) (ccpBeta3 d)) :
    ccpSubCost θ Xp yRef uPrev lam d =
      (Finset.univ : Finset (Option (Fin (w + p) × Fin d_k))).sup' Finset.univ_nonempty
        (fun v ↦ ‖readoutY θ (embedZ1 θ Xp (ccpU d))
          (vecToMat (simplexVertex (ccpAlpha3 d) (ccpBeta3 d) v)) - yRef‖ ^ 2) +
        lam * ‖deltaU uPrev (ccpU d)‖ ^ 2 := by
  let f : MatVec (w + p) d_k → ℝ := fun s ↦
    ‖readoutY θ (embedZ1 θ Xp (ccpU d)) (vecToMat s) - yRef‖ ^ 2
  have hf_cvx : ConvexOn ℝ Set.univ f :=
    (convexOn_univ_readoutErrSq θ Xp yRef).comp_affineMap
      (AffineMap.prod (AffineMap.const ℝ _ (ccpU d)) (AffineMap.id ℝ _))
  rw [ccpSubCost, sSup_shiftedSimplex_eq_sup'_vertices hf_cvx hscale3]

private lemma convexOn_univ_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ j ∈ s, ConvexOn ℝ Set.univ (f j)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
  | @insert a t ha ih =>
    have hf_a : ConvexOn ℝ Set.univ (f a) := hf a (Finset.mem_insert_self a t)
    have hf_t : ConvexOn ℝ Set.univ (fun x ↦ ∑ j ∈ t, f j x) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun x : E ↦ ∑ j ∈ insert a t, f j x) = fun x ↦ f a x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert ha]
    rw [heq]
    exact hf_a.add hf_t

private lemma convexOn_univ_sum2 {E α β : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype α] [Fintype β] (f : α → β → E → ℝ)
    (hf : ∀ i j, ConvexOn ℝ Set.univ (f i j)) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∑ i : α, ∑ j : β, f i j x) :=
  convexOn_univ_sum Finset.univ (fun i x ↦ ∑ j : β, f i j x)
    fun i _ ↦ convexOn_univ_sum Finset.univ (fun j x ↦ f i j x) fun j _ ↦ hf i j

/-- Stage-1 feasibility holds on `convex` combinations and is convex in `CcpVars w p d_k`. -/
private lemma stage1_feasible_convex (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin : Vec p) :
    Convex ℝ {d : CcpVars w p d_k |
      (∀ i j, -vecToMat (ccpAlpha1 d) i j ≤
        stage1PLower θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp (ccpU d)) i j) ∧
      ∑ i, ∑ j, stage1PUpper θ (embedZ1 θ Xp uLin) (embedZ1 θ Xp (ccpU d)) i j ≤
        ccpBeta1 d} := by
  let Z₁k := embedZ1 θ Xp uLin
  let L_u : CcpVars w p d_k →ᵃ[ℝ] MatVec (w + p) d_k :=
    (embedZ1Affine θ Xp).comp (ccpULinear w p d_k).toAffineMap
  have hlow_conc : ∀ i j, ConcaveOn ℝ Set.univ (fun d : CcpVars w p d_k ↦
      stage1PLower θ Z₁k (embedZ1 θ Xp (ccpU d)) i j + vecToMat (ccpAlpha1 d) i j) := by
    intro i j
    have hc1 := (concaveOn_univ_stage1PLower θ Z₁k i j).comp_affineMap L_u
    let aL : CcpVars w p d_k →ₗ[ℝ] ℝ :=
      { toFun := fun d ↦ vecToMat (ccpAlpha1 d) i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact hc1.add (aL.concaveOn convex_univ)
  have hup_cvx : ConvexOn ℝ Set.univ (fun d : CcpVars w p d_k ↦
      ∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d)) i j - ccpBeta1 d) := by
    have hs : ConvexOn ℝ Set.univ (fun d : CcpVars w p d_k ↦
        ∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d)) i j) :=
      convexOn_univ_sum2 _ fun i j ↦ (convexOn_univ_stage1PUpper θ Z₁k i j).comp_affineMap L_u
    let bL : CcpVars w p d_k →ₗ[ℝ] ℝ :=
      { toFun := fun d ↦ -ccpBeta1 d
        map_add' := fun a b ↦ by
          change -ccpBeta1 (a + b) = -ccpBeta1 a + -ccpBeta1 b
          have h : ccpBeta1 (a + b) = ccpBeta1 a + ccpBeta1 b := rfl
          rw [h]; ring
        map_smul' := fun _ _ ↦ by simp [ccpBeta1] }
    have hbL : ConvexOn ℝ Set.univ (fun d : CcpVars w p d_k ↦ -ccpBeta1 d) :=
      (convexOn_id convex_univ).comp_affineMap bL.toAffineMap
    have heq : (fun d : CcpVars w p d_k ↦
        ∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d)) i j - ccpBeta1 d) =
        fun d ↦ (∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d)) i j) + (-ccpBeta1 d) :=
      funext fun _ ↦ sub_eq_add_neg _ _
    rw [heq]
    exact hs.add hbL
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have h1 : 0 ≤ stage1PLower θ Z₁k (embedZ1 θ Xp (ccpU d₁)) i j +
        vecToMat (ccpAlpha1 d₁) i j := by linarith [hd₁.1 i j]
    have h2 : 0 ≤ stage1PLower θ Z₁k (embedZ1 θ Xp (ccpU d₂)) i j +
        vecToMat (ccpAlpha1 d₂) i j := by linarith [hd₂.1 i j]
    have hcomb := (hlow_conc i j).2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
    have hrhs : 0 ≤ a • (stage1PLower θ Z₁k (embedZ1 θ Xp (ccpU d₁)) i j +
          vecToMat (ccpAlpha1 d₁) i j) +
        b • (stage1PLower θ Z₁k (embedZ1 θ Xp (ccpU d₂)) i j +
          vecToMat (ccpAlpha1 d₂) i j) :=
      add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
    linarith [hrhs.trans hcomb]
  · have h1 : ∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d₁)) i j - ccpBeta1 d₁ ≤ 0 :=
      sub_nonpos.mpr hd₁.2
    have h2 : ∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d₂)) i j - ccpBeta1 d₂ ≤ 0 :=
      sub_nonpos.mpr hd₂.2
    have hcomb := hup_cvx.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
    have hrhs : a • (∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d₁)) i j - ccpBeta1 d₁) +
        b • (∑ i, ∑ j, stage1PUpper θ Z₁k (embedZ1 θ Xp (ccpU d₂)) i j - ccpBeta1 d₂) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h1) (mul_nonpos_of_nonneg_of_nonpos hb h2)
    linarith [hcomb.trans hrhs]

/-- Convexity of the Algorithm 1 subproblem feasible set `IsCcpFeasible θ Xp uLin`. -/
theorem convex_isCcpFeasible (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin : Vec p) :
    Convex ℝ {d : CcpVars w p d_k | IsCcpFeasible θ Xp uLin d} := by
  let Z₁k := embedZ1 θ Xp uLin
  let Pk := attnLogits θ Z₁k
  let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • Pk)
  let scaleL : MatVec (w + p) (w + p) →ₗ[ℝ] MatVec (w + p) (w + p) :=
    (Real.sqrt d_k)⁻¹ • LinearMap.id
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  have h1_conv := stage1_feasible_convex θ Xp uLin hd₁.1 hd₂.1 ha hb hab
  have hd_s1 : 0 ≤ simplexScale (ccpAlpha1 (a • d₁ + b • d₂)) (ccpBeta1 (a • d₁ + b • d₂)) := by
    have hP1 : matToVec (attnLogits θ (embedZ1 θ Xp (ccpU (a • d₁ + b • d₂)))) ∈
        shiftedSimplex (ccpAlpha1 (a • d₁ + b • d₂)) (ccpBeta1 (a • d₁ + b • d₂)) := by
      rw [mem_shiftedSimplex_iff]
      refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
      · exact (h1_conv.1 i j).trans (stage1PLower_le_attnLogits θ Z₁k _ i j)
      · rw [Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans h1_conv.2
        exact attnLogits_le_stage1PUpper θ Z₁k _ i j
    exact shiftedSimplex_nonempty_iff.mp ⟨_, hP1⟩
  have hd₁_s1 : 0 ≤ simplexScale (ccpAlpha1 d₁) (ccpBeta1 d₁) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd₁.containments.1⟩
  have hd₂_s1 : 0 ≤ simplexScale (ccpAlpha1 d₂) (ccpBeta1 d₂) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd₂.containments.1⟩
  have h2_conv : ∀ pMat ∈ shiftedSimplex (ccpAlpha1 (a • d₁ + b • d₂)) (ccpBeta1 (a • d₁ + b • d₂)),
      (∀ i j, -vecToMat (ccpAlpha2 (a • d₁ + b • d₂)) i j ≤
        stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat pMat) i j) ∧
      ∑ i, ∑ j,
        stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat pMat) i j ≤
          ccpBeta2 (a • d₁ + b • d₂) := by
    have hstage2_low : ∀ i j, ConcaveOn ℝ Set.univ (fun P : MatVec (w + p) (w + p) ↦
        stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat P) i j) :=
      fun i j ↦
        (concaveOn_univ_stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) i j).comp_linearMap scaleL
    have hstage2_up : ∀ i j, ConvexOn ℝ Set.univ (fun P : MatVec (w + p) (w + p) ↦
        stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat P) i j) :=
      fun i j ↦
        (convexOn_univ_stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) i j).comp_linearMap scaleL
    have hlow_v : ∀ i j v,
        -vecToMat (ccpAlpha2 (a • d₁ + b • d₂)) i j ≤
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ •
              vecToMat (simplexVertex (ccpAlpha1 (a • d₁ + b • d₂))
                (ccpBeta1 (a • d₁ + b • d₂)) v)) i j := by
      intro i j v
      let V : CcpVars w p d_k →ᵃ[ℝ] MatVec (w + p) (w + p) :=
        (simplexVertexAffine v).comp (ccpSimplex1Linear w p d_k).toAffineMap
      have hconc : ConcaveOn ℝ Set.univ (fun d : CcpVars w p d_k ↦
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d)) i j +
            vecToMat (ccpAlpha2 d) i j) := by
        let aL : CcpVars w p d_k →ₗ[ℝ] ℝ :=
          { toFun := fun d ↦ vecToMat (ccpAlpha2 d) i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact ((hstage2_low i j).comp_affineMap V).add (aL.concaveOn convex_univ)
      have h1v := hd₁.2.1 (simplexVertex (ccpAlpha1 d₁) (ccpBeta1 d₁) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₁_s1]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h2v := hd₂.2.1 (simplexVertex (ccpAlpha1 d₂) (ccpBeta1 d₂) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₂_s1]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h1v' : -vecToMat (ccpAlpha2 d₁) i j ≤
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j :=
        h1v.1 i j
      have h2v' : -vecToMat (ccpAlpha2 d₂) i j ≤
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j :=
        h2v.1 i j
      have hn1 : 0 ≤
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j +
            vecToMat (ccpAlpha2 d₁) i j := by
        linarith
      have hn2 : 0 ≤
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j +
            vecToMat (ccpAlpha2 d₂) i j := by
        linarith
      have hcomb := hconc.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
      have hcomb' :
          a * (stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j + vecToMat (ccpAlpha2 d₁) i j) +
          b * (stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j + vecToMat (ccpAlpha2 d₂) i j) ≤
          stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ •
              vecToMat (simplexVertex (ccpAlpha1 (a • d₁ + b • d₂))
                (ccpBeta1 (a • d₁ + b • d₂)) v)) i j +
            vecToMat (ccpAlpha2 (a • d₁ + b • d₂)) i j :=
        hcomb
      have hrhs :
          0 ≤ a * (stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk)
              ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j + vecToMat (ccpAlpha2 d₁) i j) +
            b * (stage2MatRLower ((Real.sqrt d_k)⁻¹ • Pk)
              ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j + vecToMat (ccpAlpha2 d₂) i j) :=
        add_nonneg (mul_nonneg ha hn1) (mul_nonneg hb hn2)
      linarith
    have hup_v : ∀ v,
        ∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
          ((Real.sqrt d_k)⁻¹ •
            vecToMat (simplexVertex (ccpAlpha1 (a • d₁ + b • d₂))
              (ccpBeta1 (a • d₁ + b • d₂)) v)) i j ≤
          ccpBeta2 (a • d₁ + b • d₂) := by
      intro v
      let V : CcpVars w p d_k →ᵃ[ℝ] MatVec (w + p) (w + p) :=
        (simplexVertexAffine v).comp (ccpSimplex1Linear w p d_k).toAffineMap
      have hcvx : ConvexOn ℝ Set.univ (fun d : CcpVars w p d_k ↦
          ∑ i, ∑ j,
            stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d)) i j -
            ccpBeta2 d) := by
        let bL : CcpVars w p d_k →ₗ[ℝ] ℝ :=
          { toFun := fun d ↦ -ccpBeta2 d
            map_add' := fun x y ↦ by
              change -ccpBeta2 (x + y) = -ccpBeta2 x + -ccpBeta2 y
              have h : ccpBeta2 (x + y) = ccpBeta2 x + ccpBeta2 y := rfl
              rw [h]; ring
            map_smul' := fun _ _ ↦ by simp [ccpBeta2] }
        have hs := convexOn_univ_sum2 _ fun i j ↦ (hstage2_up i j).comp_affineMap V
        have hbL : ConvexOn ℝ Set.univ (fun d : CcpVars w p d_k ↦ -ccpBeta2 d) :=
          (convexOn_id convex_univ).comp_affineMap bL.toAffineMap
        have heq : (fun d : CcpVars w p d_k ↦
            ∑ i, ∑ j,
              stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d)) i j -
              ccpBeta2 d) =
            fun d ↦
              (∑ i, ∑ j,
                stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
                  ((Real.sqrt d_k)⁻¹ • vecToMat (V d)) i j) +
                (-ccpBeta2 d) :=
          funext fun _ ↦ sub_eq_add_neg _ _
        rw [heq]
        exact hs.add hbL
      have h1v := hd₁.2.1 (simplexVertex (ccpAlpha1 d₁) (ccpBeta1 d₁) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₁_s1]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h2v := hd₂.2.1 (simplexVertex (ccpAlpha1 d₂) (ccpBeta1 d₂) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₂_s1]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h1v2 :
          ∑ i, ∑ j,
            stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j ≤
            ccpBeta2 d₁ := h1v.2
      have h2v2 :
          ∑ i, ∑ j,
            stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j ≤
            ccpBeta2 d₂ := h2v.2
      have hn1 :
          ∑ i, ∑ j,
            stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j -
            ccpBeta2 d₁ ≤ 0 :=
        sub_nonpos.mpr h1v2
      have hn2 :
          ∑ i, ∑ j,
            stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j -
            ccpBeta2 d₂ ≤ 0 :=
        sub_nonpos.mpr h2v2
      have hcomb := hcvx.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
      have hcomb' :
          ∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ •
              vecToMat (simplexVertex (ccpAlpha1 (a • d₁ + b • d₂))
                (ccpBeta1 (a • d₁ + b • d₂)) v)) i j -
            ccpBeta2 (a • d₁ + b • d₂) ≤
          a * (∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j - ccpBeta2 d₁) +
          b * (∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j - ccpBeta2 d₂) :=
        hcomb
      have hrhs :
          a * (∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ • vecToMat (V d₁)) i j - ccpBeta2 d₁) +
          b * (∑ i, ∑ j, stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk)
            ((Real.sqrt d_k)⁻¹ • vecToMat (V d₂)) i j - ccpBeta2 d₂) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hn1) (mul_nonpos_of_nonneg_of_nonpos hb hn2)
      linarith
    intro pMat hpMat
    refine ⟨fun i j ↦ ?_, ?_⟩
    · exact (concaveOn_ge_of_vertices (hstage2_low i j) hd_s1).mpr (hlow_v i j) pMat hpMat
    · have hsum_cvx := convexOn_univ_sum2 _ hstage2_up
      exact (convexOn_le_of_vertices hsum_cvx hd_s1).mpr hup_v pMat hpMat
  have hd_s2 : 0 ≤ simplexScale (ccpAlpha2 (a • d₁ + b • d₂)) (ccpBeta2 (a • d₁ + b • d₂)) := by
    have hP_in : matToVec (attnLogits θ (embedZ1 θ Xp (ccpU (a • d₁ + b • d₂)))) ∈
        shiftedSimplex (ccpAlpha1 (a • d₁ + b • d₂)) (ccpBeta1 (a • d₁ + b • d₂)) := by
      rw [mem_shiftedSimplex_iff]
      refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
      · exact (h1_conv.1 i j).trans (stage1PLower_le_attnLogits θ Z₁k _ i j)
      · rw [Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans h1_conv.2
        exact attnLogits_le_stage1PUpper θ Z₁k _ i j
    have hRc := h2_conv _ hP_in
    have hR_in :
        matToVec (rowSoftmax ((Real.sqrt d_k)⁻¹ •
          attnLogits θ (embedZ1 θ Xp (ccpU (a • d₁ + b • d₂))))) ∈
        shiftedSimplex (ccpAlpha2 (a • d₁ + b • d₂)) (ccpBeta2 (a • d₁ + b • d₂)) := by
      rw [mem_shiftedSimplex_iff]
      refine ⟨fun ⟨i, j⟩ ↦ ?_, ?_⟩
      · exact (hRc.1 i j).trans
          (stage2MatRLower_le_rowSoftmax ((Real.sqrt d_k)⁻¹ • Pk) _ i j)
      · rw [Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_).trans hRc.2
        exact rowSoftmax_le_stage2MatRUpper ((Real.sqrt d_k)⁻¹ • Pk) _ i j
    exact shiftedSimplex_nonempty_iff.mp ⟨_, hR_in⟩
  have hd₁_s2 : 0 ≤ simplexScale (ccpAlpha2 d₁) (ccpBeta2 d₁) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd₁.containments.2.1⟩
  have hd₂_s2 : 0 ≤ simplexScale (ccpAlpha2 d₂) (ccpBeta2 d₂) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd₂.containments.2.1⟩
  have h3_conv : ∀ rMat ∈ shiftedSimplex (ccpAlpha2 (a • d₁ + b • d₂)) (ccpBeta2 (a • d₁ + b • d₂)),
      (∀ i j, -vecToMat (ccpAlpha3 (a • d₁ + b • d₂)) i j ≤
        stage3SLower θ Rk Z₁k (vecToMat rMat) (embedZ1 θ Xp (ccpU (a • d₁ + b • d₂))) i j) ∧
      ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat rMat) (embedZ1 θ Xp (ccpU (a • d₁ + b • d₂))) i j ≤
        ccpBeta3 (a • d₁ + b • d₂) := by
    let Z_comb := embedZ1 θ Xp (ccpU (a • d₁ + b • d₂))
    let L_u : CcpVars w p d_k →ᵃ[ℝ] MatVec (w + p) d_k :=
      (embedZ1Affine θ Xp).comp (ccpULinear w p d_k).toAffineMap
    have hlow_v : ∀ i j v,
        -vecToMat (ccpAlpha3 (a • d₁ + b • d₂)) i j ≤
          stage3SLower θ Rk Z₁k
            (vecToMat (simplexVertex (ccpAlpha2 (a • d₁ + b • d₂))
              (ccpBeta2 (a • d₁ + b • d₂)) v)) Z_comb i j := by
      intro i j v
      let V : CcpVars w p d_k →ᵃ[ℝ] MatVec (w + p) (w + p) × MatVec (w + p) d_k :=
        AffineMap.prod ((simplexVertexAffine v).comp (ccpSimplex2Linear w p d_k).toAffineMap) L_u
      have hconc : ConcaveOn ℝ Set.univ (fun d : CcpVars w p d_k ↦
          stage3SLower θ Rk Z₁k (vecToMat (V d).1) (vecToMat (V d).2) i j +
            vecToMat (ccpAlpha3 d) i j) := by
        let aL : CcpVars w p d_k →ₗ[ℝ] ℝ :=
          { toFun := fun d ↦ vecToMat (ccpAlpha3 d) i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact ((concaveOn_univ_stage3SLower θ Rk Z₁k i j).comp_affineMap V).add
          (aL.concaveOn convex_univ)
      have h1v := hd₁.2.2 (simplexVertex (ccpAlpha2 d₁) (ccpBeta2 d₁) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₁_s2]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h2v := hd₂.2.2 (simplexVertex (ccpAlpha2 d₂) (ccpBeta2 d₂) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₂_s2]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h1v' : -vecToMat (ccpAlpha3 d₁) i j ≤
          stage3SLower θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j := h1v.1 i j
      have h2v' : -vecToMat (ccpAlpha3 d₂) i j ≤
          stage3SLower θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j := h2v.1 i j
      have hn1 : 0 ≤ stage3SLower θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j +
          vecToMat (ccpAlpha3 d₁) i j := by linarith
      have hn2 : 0 ≤ stage3SLower θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j +
          vecToMat (ccpAlpha3 d₂) i j := by linarith
      have hcomb := hconc.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
      have hcomb' :
          a * (stage3SLower θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j +
            vecToMat (ccpAlpha3 d₁) i j) +
          b * (stage3SLower θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j +
            vecToMat (ccpAlpha3 d₂) i j) ≤
          stage3SLower θ Rk Z₁k (vecToMat (simplexVertex (ccpAlpha2 (a • d₁ + b • d₂))
            (ccpBeta2 (a • d₁ + b • d₂)) v)) Z_comb i j +
            vecToMat (ccpAlpha3 (a • d₁ + b • d₂)) i j := hcomb
      have hrhs : 0 ≤ a * (stage3SLower θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j +
            vecToMat (ccpAlpha3 d₁) i j) +
          b * (stage3SLower θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j +
            vecToMat (ccpAlpha3 d₂) i j) :=
        add_nonneg (mul_nonneg ha hn1) (mul_nonneg hb hn2)
      linarith
    have hup_v : ∀ v,
        ∑ i, ∑ j, stage3SUpper θ Rk Z₁k
          (vecToMat (simplexVertex (ccpAlpha2 (a • d₁ + b • d₂))
            (ccpBeta2 (a • d₁ + b • d₂)) v)) Z_comb i j ≤
          ccpBeta3 (a • d₁ + b • d₂) := by
      intro v
      let V : CcpVars w p d_k →ᵃ[ℝ] MatVec (w + p) (w + p) × MatVec (w + p) d_k :=
        AffineMap.prod ((simplexVertexAffine v).comp (ccpSimplex2Linear w p d_k).toAffineMap) L_u
      have hcvx : ConvexOn ℝ Set.univ (fun d : CcpVars w p d_k ↦
          ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d).1) (vecToMat (V d).2) i j -
            ccpBeta3 d) := by
        let bL : CcpVars w p d_k →ₗ[ℝ] ℝ :=
          { toFun := fun d ↦ -ccpBeta3 d
            map_add' := fun x y ↦ by
              change -ccpBeta3 (x + y) = -ccpBeta3 x + -ccpBeta3 y
              have h : ccpBeta3 (x + y) = ccpBeta3 x + ccpBeta3 y := rfl
              rw [h]; ring
            map_smul' := fun _ _ ↦ by simp [ccpBeta3] }
        have hs := convexOn_univ_sum2 _ fun i j ↦
          (convexOn_univ_stage3SUpper θ Rk Z₁k i j).comp_affineMap V
        have hbL : ConvexOn ℝ Set.univ (fun d : CcpVars w p d_k ↦ -ccpBeta3 d) :=
          (convexOn_id convex_univ).comp_affineMap bL.toAffineMap
        have heq : (fun d : CcpVars w p d_k ↦
            ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d).1) (vecToMat (V d).2) i j -
              ccpBeta3 d) =
            fun d ↦ (∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d).1) (vecToMat (V d).2) i j) +
              (-ccpBeta3 d) :=
          funext fun _ ↦ sub_eq_add_neg _ _
        rw [heq]
        exact hs.add hbL
      have h1v := hd₁.2.2 (simplexVertex (ccpAlpha2 d₁) (ccpBeta2 d₁) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₁_s2]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h2v := hd₂.2.2 (simplexVertex (ccpAlpha2 d₂) (ccpBeta2 d₂) v)
        (by rw [shiftedSimplex_eq_convexHull_vertices hd₂_s2]; exact subset_convexHull ℝ _ ⟨v, rfl⟩)
      have h1v2 : ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j ≤
          ccpBeta3 d₁ := h1v.2
      have h2v2 : ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j ≤
          ccpBeta3 d₂ := h2v.2
      have hn1 : ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j -
          ccpBeta3 d₁ ≤ 0 := sub_nonpos.mpr h1v2
      have hn2 : ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j -
          ccpBeta3 d₂ ≤ 0 := sub_nonpos.mpr h2v2
      have hcomb := hcvx.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
      have hcomb' :
          ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (simplexVertex (ccpAlpha2 (a • d₁ + b • d₂))
            (ccpBeta2 (a • d₁ + b • d₂)) v)) Z_comb i j - ccpBeta3 (a • d₁ + b • d₂) ≤
          a * (∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j -
            ccpBeta3 d₁) +
          b * (∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j -
            ccpBeta3 d₂) := hcomb
      have hrhs : a * (∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₁).1) (vecToMat (V d₁).2) i j -
            ccpBeta3 d₁) +
          b * (∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat (V d₂).1) (vecToMat (V d₂).2) i j -
            ccpBeta3 d₂) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hn1) (mul_nonpos_of_nonneg_of_nonpos hb hn2)
      linarith
    intro rMat hrMat
    refine ⟨fun i j ↦ ?_, ?_⟩
    · have hconc_r : ConcaveOn ℝ Set.univ (fun R : MatVec (w + p) (w + p) ↦
          stage3SLower θ Rk Z₁k (vecToMat R) Z_comb i j) :=
        (concaveOn_univ_stage3SLower θ Rk Z₁k i j).comp_affineMap
          (AffineMap.prod (AffineMap.id ℝ _) (AffineMap.const ℝ _ (matToVec Z_comb)))
      exact (concaveOn_ge_of_vertices hconc_r hd_s2).mpr (hlow_v i j) rMat hrMat
    · have hsum_cvx : ConvexOn ℝ Set.univ (fun R : MatVec (w + p) (w + p) ↦
          ∑ i, ∑ j, stage3SUpper θ Rk Z₁k (vecToMat R) Z_comb i j) :=
        convexOn_univ_sum2 _ fun i j ↦
          (convexOn_univ_stage3SUpper θ Rk Z₁k i j).comp_affineMap
            (AffineMap.prod (AffineMap.id ℝ _) (AffineMap.const ℝ _ (matToVec Z_comb)))
      exact (convexOn_le_of_vertices hsum_cvx hd_s2).mpr hup_v rMat hrMat
  exact ⟨h1_conv, h2_conv, h3_conv⟩

/-- Strong-convexity inequality for `ccpSubCost` along any segment between feasible tuples:
`ccpSubCost (a • d₁ + b • d₂) ≤ a * ccpSubCost d₁ + b * ccpSubCost d₂ -`
`lam * a * b * ‖ΔU₁ - ΔU₂‖²`. -/
theorem ccpSubCost_convex_strong {θ : TfeWeights w p d_k} {Xp : Matrix (Fin w) (Fin 2) ℝ}
    {uLin yRef : Vec p} {uPrev lam : ℝ}
    {d₁ d₂ : CcpVars w p d_k} (hd₁ : IsCcpFeasible θ Xp uLin d₁)
    (hd₂ : IsCcpFeasible θ Xp uLin d₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ccpSubCost θ Xp yRef uPrev lam (a • d₁ + b • d₂) ≤
      a * ccpSubCost θ Xp yRef uPrev lam d₁ + b * ccpSubCost θ Xp yRef uPrev lam d₂ -
        lam * a * b * ‖deltaU uPrev (ccpU d₁) - deltaU uPrev (ccpU d₂)‖ ^ 2 := by
  have hd_comb : IsCcpFeasible θ Xp uLin (a • d₁ + b • d₂) :=
    convex_isCcpFeasible θ Xp uLin hd₁ hd₂ ha hb hab
  have hs1 : 0 ≤ simplexScale (ccpAlpha3 d₁) (ccpBeta3 d₁) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd₁.containments.2.2⟩
  have hs2 : 0 ≤ simplexScale (ccpAlpha3 d₂) (ccpBeta3 d₂) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd₂.containments.2.2⟩
  have hsc : 0 ≤ simplexScale (ccpAlpha3 (a • d₁ + b • d₂)) (ccpBeta3 (a • d₁ + b • d₂)) :=
    shiftedSimplex_nonempty_iff.mp ⟨_, hd_comb.containments.2.2⟩
  rw [ccpSubCost_eq_sup'_vertices θ Xp yRef uPrev lam hs1,
    ccpSubCost_eq_sup'_vertices θ Xp yRef uPrev lam hs2,
    ccpSubCost_eq_sup'_vertices θ Xp yRef uPrev lam hsc]
  have hsup_le :
      (Finset.univ : Finset (Option (Fin (w + p) × Fin d_k))).sup' Finset.univ_nonempty
        (fun v ↦ ‖readoutY θ (embedZ1 θ Xp (ccpU (a • d₁ + b • d₂)))
          (vecToMat (simplexVertex (ccpAlpha3 (a • d₁ + b • d₂))
            (ccpBeta3 (a • d₁ + b • d₂)) v)) - yRef‖ ^ 2) ≤
      a * (Finset.univ : Finset (Option (Fin (w + p) × Fin d_k))).sup' Finset.univ_nonempty
        (fun v ↦ ‖readoutY θ (embedZ1 θ Xp (ccpU d₁))
          (vecToMat (simplexVertex (ccpAlpha3 d₁) (ccpBeta3 d₁) v)) - yRef‖ ^ 2) +
      b * (Finset.univ : Finset (Option (Fin (w + p) × Fin d_k))).sup' Finset.univ_nonempty
        (fun v ↦ ‖readoutY θ (embedZ1 θ Xp (ccpU d₂))
          (vecToMat (simplexVertex (ccpAlpha3 d₂) (ccpBeta3 d₂) v)) - yRef‖ ^ 2) := by
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    let g : CcpVars w p d_k → ℝ := fun d ↦
      ‖readoutY θ (embedZ1 θ Xp (ccpU d))
        (vecToMat (simplexVertex (ccpAlpha3 d) (ccpBeta3 d) v)) - yRef‖ ^ 2
    have hg_cvx : ConvexOn ℝ Set.univ g :=
      (convexOn_univ_readoutErrSq θ Xp yRef).comp_affineMap
        (AffineMap.prod (ccpULinear w p d_k).toAffineMap
          ((simplexVertexAffine v).comp (ccpSimplex3Linear w p d_k).toAffineMap))
    have hpt := hg_cvx.2 (Set.mem_univ d₁) (Set.mem_univ d₂) ha hb hab
    have h1 := Finset.le_sup' (f := fun u ↦ ‖readoutY θ (embedZ1 θ Xp (ccpU d₁))
      (vecToMat (simplexVertex (ccpAlpha3 d₁) (ccpBeta3 d₁) u)) - yRef‖ ^ 2) (Finset.mem_univ v)
    have h2 := Finset.le_sup' (f := fun u ↦ ‖readoutY θ (embedZ1 θ Xp (ccpU d₂))
      (vecToMat (simplexVertex (ccpAlpha3 d₂) (ccpBeta3 d₂) u)) - yRef‖ ^ 2) (Finset.mem_univ v)
    have hmul1 : a * g d₁ ≤ a * _ := mul_le_mul_of_nonneg_left h1 ha
    have hmul2 : b * g d₂ ≤ b * _ := mul_le_mul_of_nonneg_left h2 hb
    simpa [g, smul_eq_mul] using hpt.trans (add_le_add hmul1 hmul2)
  have hsc_du :
      lam * ‖deltaU uPrev (ccpU (a • d₁ + b • d₂))‖ ^ 2 =
        a * (lam * ‖deltaU uPrev (ccpU d₁)‖ ^ 2) + b * (lam * ‖deltaU uPrev (ccpU d₂)‖ ^ 2) -
          lam * a * b * ‖deltaU uPrev (ccpU d₁) - deltaU uPrev (ccpU d₂)‖ ^ 2 := by
    have haff : deltaU uPrev (ccpU (a • d₁ + b • d₂)) =
        a • deltaU uPrev (ccpU d₁) + b • deltaU uPrev (ccpU d₂) := by
      have hc : ccpU (a • d₁ + b • d₂) = a • ccpU d₁ + b • ccpU d₂ := rfl
      rw [hc]
      exact Convex.combo_affine_apply (f := deltaUAffine uPrev) hab
    rw [haff, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, norm_sub_sq_real]
    have hba : b = 1 - a := by linarith
    subst hba
    ring
  linarith

/-- Optimality gap lower bound at any subproblem minimizer `dMin`:
`lam * ‖ΔU(d.u) - ΔU(dMin.u)‖² ≤ ccpSubCost d - ccpSubCost dMin`. -/
theorem lam_norm_deltaU_sub_sq_le_of_isMinOn {θ : TfeWeights w p d_k}
    {Xp : Matrix (Fin w) (Fin 2) ℝ} {uLin yRef : Vec p} {uPrev lam : ℝ}
    {dMin d : CcpVars w p d_k}
    (hmin : IsMinOn (ccpSubCost θ Xp yRef uPrev lam) {x | IsCcpFeasible θ Xp uLin x} dMin)
    (hdMin : IsCcpFeasible θ Xp uLin dMin) (hd : IsCcpFeasible θ Xp uLin d) :
    lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2 ≤
      ccpSubCost θ Xp yRef uPrev lam d - ccpSubCost θ Xp yRef uPrev lam dMin := by
  by_cases hn : ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ = 0
  · simp only [hn, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_nonneg]
    exact hmin hd
  · have ht_lim : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) * lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2 ≤
          ccpSubCost θ Xp yRef uPrev lam d - ccpSubCost θ Xp yRef uPrev lam dMin := by
      intro t ht
      have ha : 0 ≤ (1 - t) := sub_nonneg.mpr ht.2.le
      have hb : 0 ≤ t := ht.1.le
      have hab : (1 - t) + t = 1 := sub_add_cancel 1 t
      have hfeas_t : IsCcpFeasible θ Xp uLin ((1 - t) • dMin + t • d) :=
        convex_isCcpFeasible θ Xp uLin hdMin hd ha hb hab
      have hle_min : ccpSubCost θ Xp yRef uPrev lam dMin ≤
          ccpSubCost θ Xp yRef uPrev lam ((1 - t) • dMin + t • d) := hmin hfeas_t
      have hsc := ccpSubCost_convex_strong (uLin := uLin) (yRef := yRef) (uPrev := uPrev)
        (lam := lam) hdMin hd ha hb hab
      have hnorm_symm :
          ‖deltaU uPrev (ccpU dMin) - deltaU uPrev (ccpU d)‖ ^ 2 =
            ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2 := by
        rw [norm_sub_rev]
      rw [hnorm_symm] at hsc
      have hineq :
          t * ((1 - t) * lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2) ≤
            t * (ccpSubCost θ Xp yRef uPrev lam d - ccpSubCost θ Xp yRef uPrev lam dMin) := by
        linarith
      exact le_of_mul_le_mul_left hineq ht.1
    have hleft : Filter.Tendsto (fun t : ℝ ↦
        (1 - t) * lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2)) := by
      have hcont : Continuous (fun t : ℝ ↦
          (1 - t) * lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2) := by
        fun_prop
      have ht0 : lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2 =
          (1 - 0) * lam * ‖deltaU uPrev (ccpU d) - deltaU uPrev (ccpU dMin)‖ ^ 2 := by ring
      rw [ht0]
      exact hcont.continuousWithinAt.tendsto
    refine le_of_tendsto hleft ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact ht_lim t ht

/-! ### Recursive singleton feasibility at `uLin` -/

/-- Canonical singleton decision tuple at the linearization point `uLin`:
`C(α₁, β₁) = {P(Z₁ᵏ)}`, `C(α₂, β₂) = {R((√d_k)⁻¹ • Pᵏ)}`,
`C(α₃, β₃) = {S(Rᵏ, Z₁ᵏ)}`. -/
noncomputable def singletonIterate (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin : Vec p) : CcpVars w p d_k :=
  let Z₁k := embedZ1 θ Xp uLin
  let Pk := attnLogits θ Z₁k
  let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • Pk)
  let Sk := attnOutput θ Rk Z₁k
  (uLin,
    -matToVec Pk, ∑ ij : Fin (w + p) × Fin (w + p), matToVec Pk ij,
    -matToVec Rk, ∑ ij : Fin (w + p) × Fin (w + p), matToVec Rk ij,
    -matToVec Sk, ∑ ij : Fin (w + p) × Fin d_k, matToVec Sk ij)

@[simp]
lemma ccpU_singletonIterate (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin : Vec p) :
    ccpU (singletonIterate θ Xp uLin) = uLin := rfl

/-- The simplex sets of `singletonIterate θ Xp uLin` are singletons `{Pᵏ}`, `{Rᵏ}`, `{Sᵏ}`. -/
theorem singletonIterate_simplices (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin : Vec p) :
    let d := singletonIterate θ Xp uLin
    let Z₁k := embedZ1 θ Xp uLin
    let Pk := attnLogits θ Z₁k
    let Rk := rowSoftmax ((Real.sqrt d_k)⁻¹ • Pk)
    let Sk := attnOutput θ Rk Z₁k
    shiftedSimplex (ccpAlpha1 d) (ccpBeta1 d) = {matToVec Pk} ∧
    shiftedSimplex (ccpAlpha2 d) (ccpBeta2 d) = {matToVec Rk} ∧
    shiftedSimplex (ccpAlpha3 d) (ccpBeta3 d) = {matToVec Sk} := by
  exact ⟨shiftedSimplex_singleton _, shiftedSimplex_singleton _, shiftedSimplex_singleton _⟩

/-- `singletonIterate θ Xp uLin` is feasible for Algorithm 1 linearized at `uLin`. -/
theorem singletonIterate_feasible (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin : Vec p) :
    IsCcpFeasible θ Xp uLin (singletonIterate θ Xp uLin) := by
  have hsim := singletonIterate_simplices θ Xp uLin
  dsimp only [IsCcpFeasible]
  refine ⟨⟨fun i j ↦ ?_, ?_⟩, ?_, ?_⟩
  · simp [singletonIterate, stage1PLower_self]
  · simp [singletonIterate, stage1PUpper_self, Fintype.sum_prod_type]
  · intro pMat hpMat
    rw [hsim.1, Set.mem_singleton_iff] at hpMat
    subst hpMat
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp [singletonIterate, stage2MatRLower_self]
    · simp [singletonIterate, stage2MatRUpper_self, Fintype.sum_prod_type]
  · intro rMat hrMat
    rw [hsim.2.1, Set.mem_singleton_iff] at hrMat
    subst hrMat
    refine ⟨fun i j ↦ ?_, ?_⟩
    · simp [singletonIterate, stage3SLower_self]
    · simp [singletonIterate, stage3SUpper_self, Fintype.sum_prod_type]

/-- At `singletonIterate θ Xp uLin`, `ccpSubCost` equals the exact tracking cost `mpcCost`. -/
@[simp]
theorem ccpSubCost_singletonIterate (θ : TfeWeights w p d_k) (Xp : Matrix (Fin w) (Fin 2) ℝ)
    (uLin yRef : Vec p) (uPrev lam : ℝ) :
    ccpSubCost θ Xp yRef uPrev lam (singletonIterate θ Xp uLin) =
      mpcCost θ Xp yRef uPrev lam uLin := by
  have hsim := singletonIterate_simplices θ Xp uLin
  dsimp only [ccpSubCost]
  rw [hsim.2.2, Set.image_singleton, csSup_singleton]
  rfl

end CcpSubproblem

end Papers.arxiv_2605_14846
