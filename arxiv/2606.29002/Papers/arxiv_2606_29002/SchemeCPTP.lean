module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelo, Yingda Cheng,
   "Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad
   Equation", arXiv:2606.29002, https://arxiv.org/abs/2606.29002. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29002.Defs

/-!
# Equivalence, Complete Positivity, and Complexity of Gregory NPI Schemes (`arXiv:2606.29002`)

Formalization of Sections 3 and 4 of Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
*Gregory Nested Picard Iteration Schemes for Open Quantum Systems Governed by the Lindblad
Equation* (`arXiv:2606.29002`):

1. **Compact-iteration equivalence (Section 4)**: exact equivalence between the general Gregory
   nested Picard iteration (`Eq. (4.1)`, `main.tex:496-501`) and the flow-free compact inner
   iteration (`Algorithm 1`, `main.tex:533-569`) when the terminal flow operator equals the
   identity `U(t^{n+N_q^{(p)}}, t^{n+N_q^{(p)}}) = I`.
2. **Kraus-channel structure & complete positivity for orders `2 ≤ p ≤ 9`**: positivity of all
   minimal-node Gregory weights for `2 ≤ p ≤ 9`, Kraus operator-sum identities for nonnegative
   scalar multiples, conjugations, compositions, and sums, positive-semidefiniteness preservation
   of `gregoryNpiOfflineBase`, `gregoryNpiIterateCompact`, and `gregoryNpiStep`, full multistep
   `QuantumInformation.IsCompletelyPositive` superoperator structure, and density-matrix
   preservation under trace renormalization.
3. **Evaluation-count complexity & startup ramping (Sections 3.1 & 4)**: linear `2p - 2`
   flow-operator evaluations for Gregory NPI versus exponential `≥ 2^p` (and `O(p! / 2^p)`)
   growth for Gaussian NPI (including `1`-node midpoint rules at orders `k = 1, 2`),
   positive-semidefiniteness preservation across the progressive fine-grid startup order ramp
   `q = 2, ..., p`, fourth-order density-matrix non-vacuity witness, and tenth-order
   weight-negativity breakdown witness.

## Main declarations

- **Equivalence (`Eq. (4.1)` vs. `Algorithm 1`)**: `gregoryNpiPicardStep_eq_compact_of_one`,
  `gregoryNpiPicardStep_offline_eq_sum`, `gregoryNpiIterateGeneral_eq_compact`,
  `gregoryNpiIterateGeneral_steps_eq_step`.
- **Gregory weight positivity & Kraus calculus**: `gregoryWeight_pos_of_le_nine`,
  `nonneg_smul_krausMap_eq_krausMap`, `isCompletelyPositive_nonneg_smul_krausMap`,
  `conj_eq_krausMap`, `mul_krausMap_mul_conjTranspose_eq_krausMap`, `krausMap_add_eq_krausMap`,
  `sum_krausMap_eq_krausMap`.
- **Positivity, complete positivity & trace renormalization**:
  `posSemidef_gregoryNpiOfflineBase`, `posSemidef_gregoryNpiIterateCompact`,
  `posSemidef_gregoryNpiStep`, `gregoryNpiMultistepLinear`,
  `exists_krausMap_gregoryNpiMultistepLinear`, `isCompletelyPositive_gregoryNpiMultistep`,
  `isDensityMatrix_gregoryNpiRenormalizedStep`, `trace_gregoryNpiStep_ne_zero_of_isUnit`,
  `isDensityMatrix_gregoryNpiRenormalizedStep_of_isUnit`.
- **Complexity, startup order ramping & witnesses**: `gregoryNpiFlowEvals_eq`,
  `gaussianNpiNodesWith_ge`, `gaussianNpiFlowEvals_ge_two_pow`,
  `gregoryNpiFlowEvals_lt_gaussianNpiFlowEvals`, `startupOrder`, `startupOrderRamp`,
  `posSemidef_startupOrderRamp`, `exists_isDensityMatrix_gregoryNpi_order4`,
  `gregoryWeight_ten_four_neg`.

## Source correspondence

`main.tex` (`arXiv:2606.29002`):
- Section 2.2: `gregoryWeight_pos_of_le_nine`,
  `gregoryWeight_ten_four_neg`.
- Section 3.1: `gaussianNpiNodesWith_ge`, `gaussianNpiFlowEvals_ge_two_pow`,
  `gregoryNpiFlowEvals_lt_gaussianNpiFlowEvals`.
- Section 4: `gregoryNpiPicardStep_eq_compact_of_one`,
  `gregoryNpiPicardStep_offline_eq_sum`, `gregoryNpiIterateGeneral_eq_compact`,
  `gregoryNpiIterateGeneral_steps_eq_step`, `posSemidef_gregoryNpiOfflineBase`,
  `posSemidef_gregoryNpiIterateCompact`, `posSemidef_gregoryNpiStep`,
  `isCompletelyPositive_gregoryNpiMultistep`, `isDensityMatrix_gregoryNpiRenormalizedStep`,
  `isDensityMatrix_gregoryNpiRenormalizedStep_of_isUnit`, `gregoryNpiFlowEvals_eq`,
  `startupOrder`, `startupOrderRamp`, `posSemidef_startupOrderRamp`.

## Formalization Notes

None.
-/

public section

universe u₁ u₂

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_29002

/-! ### 1. Equivalence of General and Compact Gregory NPI Iterations -/

section Equivalence

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- Splitting the `2p - 2`-node Gregory quadrature sum into the offline history accumulation
`gregoryNpiOfflineBase` over `j = 0, ..., 2p - 4` plus the terminal Picard update at
`j = 2p - 3` (`main.tex`, Section 4). -/
theorem gregoryNpiPicardStep_offline_eq_sum (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    {p : ℕ} (hp2 : 2 ≤ p) (dt : ℝ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) :
    let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
    let hnodes : gregoryNodes p = gregorySteps p + 1 := gregoryNodes_eq_steps_add_one hp2
    let ρ_ext : Fin (gregoryNodes p) → Matrix ι ι ℂ :=
      fun j ↦ Fin.snoc (α := fun _ ↦ Matrix ι ι ℂ) ρ_hist X (finCongr hnodes j)
    gregoryNpiPicardStep L (U (gregorySteps p)) dt
      (Quadrature.gregoryWeight p (gregorySteps p))
      (gregoryNpiOfflineBase L U p dt ρ_hist) X =
    U 0 * ρ_hist i₀ * (U 0)ᴴ +
      ∑ j : Fin (gregoryNodes p),
        ((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
          (U j.1 * QuantumInformation.lindbladJumpOp L (ρ_ext j) * (U j.1)ᴴ) := by
  dsimp only
  rw [gregoryNpiPicardStep_def, gregoryNpiOfflineBase_def]
  simp only [hp2, ↓reduceDIte]
  rw [add_assoc]
  congr 1
  have hnodes : gregoryNodes p = gregorySteps p + 1 := gregoryNodes_eq_steps_add_one hp2
  rw [← Equiv.sum_comp (finCongr hnodes).symm, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : ((finCongr hnodes).symm j.castSucc).1 = j.1 := rfl
    have hsnoc : Fin.snoc (α := fun _ ↦ Matrix ι ι ℂ) ρ_hist X
        (finCongr hnodes ((finCongr hnodes).symm j.castSucc)) = ρ_hist j := by
      simp [Fin.snoc_castSucc]
    rw [hval, hsnoc]
  · have hval : ((finCongr hnodes).symm (Fin.last (gregorySteps p))).1 = gregorySteps p := rfl
    have hsnoc : Fin.snoc (α := fun _ ↦ Matrix ι ι ℂ) ρ_hist X
        (finCongr hnodes ((finCongr hnodes).symm (Fin.last (gregorySteps p)))) = X := by
      simp [Fin.snoc_last]
    rw [hval, hsnoc]

section CompactEquiv

variable [DecidableEq ι]

/-- When the terminal flow operator equals the identity (`U_end = 1`), the general inner Picard
step (`Eq. (4.1)`, `main.tex:496-501`) coincides with the flow-free compact inner Picard step
(`Algorithm 1`, line 4, `main.tex:533-569`). -/
theorem gregoryNpiPicardStep_eq_compact_of_one (L : α → Matrix ι ι ℂ)
    (dt ω_end : ℝ) (ρ_tilde X : Matrix ι ι ℂ) :
    gregoryNpiPicardStep L 1 dt ω_end ρ_tilde X =
      gregoryNpiCompactPicardStep L dt ω_end ρ_tilde X := by
  rw [gregoryNpiPicardStep_def, gregoryNpiCompactPicardStep_def,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Every inner Picard iterate `k` of the general Gregory NPI scheme
(`Eq. (4.1)`, `main.tex:496-501`) equals the `k`-th iterate of the compact scheme
(`Algorithm 1`, `main.tex:533-569`) whenever `U (gregorySteps p) = 1`. -/
theorem gregoryNpiIterateGeneral_eq_compact (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (hU_end : U (gregorySteps p) = 1) (dt : ℝ)
    (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) (k : ℕ) :
    gregoryNpiIterateGeneral L U p dt ρ_hist k =
      gregoryNpiIterateCompact L U p dt ρ_hist k := by
  induction k with
  | zero => rw [gregoryNpiIterateGeneral_zero, gregoryNpiIterateCompact_zero]
  | succ k ih =>
    rw [gregoryNpiIterateGeneral_succ, gregoryNpiIterateCompact_succ, hU_end, ih,
      gregoryNpiPicardStep_eq_compact_of_one]

/-- After `p` inner iterations, `Eq. (4.1)` (`main.tex:496-501`) produces `gregoryNpiStep`
whenever `U (gregorySteps p) = 1`. -/
theorem gregoryNpiIterateGeneral_steps_eq_step (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (hU_end : U (gregorySteps p) = 1) (dt : ℝ)
    (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiIterateGeneral L U p dt ρ_hist p = gregoryNpiStep L U p dt ρ_hist :=
  (gregoryNpiIterateGeneral_eq_compact L U p hU_end dt ρ_hist p).trans
    (gregoryNpiStep_def L U p dt ρ_hist).symm

end CompactEquiv

end Equivalence

/-! ### 2. Gregory Weight Positivity and Kraus-Channel Building Blocks -/

section KrausBlocks

/-- For every order `2 ≤ p ≤ 9` and every node index `0 ≤ j ≤ 2p - 3`, the minimal-node
Gregory quadrature weight `\omega_j^{(p)}` is strictly positive (`Table 1`, `main.tex:305-327`). -/
theorem gregoryWeight_pos_of_le_nine {p j : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    (hj : j ≤ 2 * p - 3) : 0 < Quadrature.gregoryWeight p j := by
  have hpos := Quadrature.isPositive_gregoryUnitRule hp2 hp9 ⟨j, by omega⟩
  rw [Quadrature.gregoryUnitRule_weights] at hpos
  have hden : (0 : ℝ) < ((2 * p - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (div_pos_iff_of_pos_right hden).mp hpos

/-- Scaling a Kraus map by a nonnegative real scalar `c ≥ 0` yields a Kraus map with scaled
Kraus operators `\sqrt{c} G_a`. -/
theorem nonneg_smul_krausMap_eq_krausMap {β m n : Type*} [Fintype β] [Fintype n]
    {c : ℝ} (hc : 0 ≤ c) (G : β → Matrix m n ℂ) :
    (c : ℂ) • QuantumInformation.krausMap G =
      QuantumInformation.krausMap (fun a ↦ ((Real.sqrt c : ℝ) : ℂ) • G a) := by
  ext X i j
  simp only [LinearMap.smul_apply, QuantumInformation.krausMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hc, Finset.smul_sum]

/-- Scaling a Kraus map by a nonnegative real scalar `c ≥ 0` is completely positive. -/
theorem isCompletelyPositive_nonneg_smul_krausMap {β m n : Type*} [Fintype β]
    [Finite m] [Fintype n] {c : ℝ} (hc : 0 ≤ c) (G : β → Matrix m n ℂ) :
    QuantumInformation.IsCompletelyPositive ((c : ℂ) • QuantumInformation.krausMap G) := by
  rw [nonneg_smul_krausMap_eq_krausMap hc G]
  exact QuantumInformation.isCompletelyPositive_krausMap _

/-- Congruence `X ↦ M X M^\dagger` is a single-operator Kraus map. -/
theorem conj_eq_krausMap {m n : Type*} [Fintype n] (M : Matrix m n ℂ) (X : Matrix n n ℂ) :
    M * X * Mᴴ = QuantumInformation.krausMap (fun _ : Unit ↦ M) X := by
  rw [QuantumInformation.krausMap_apply, Fintype.sum_unique]

/-- Post-conjugating a Kraus map by `M` yields a Kraus map with operators `M G_a`. -/
theorem mul_krausMap_mul_conjTranspose_eq_krausMap {β l m n : Type*}
    [Fintype β] [Fintype m] [Fintype n] (M : Matrix l m ℂ) (G : β → Matrix m n ℂ)
    (X : Matrix n n ℂ) :
    M * QuantumInformation.krausMap G X * Mᴴ =
      QuantumInformation.krausMap (fun a ↦ M * G a) X := by
  rw [QuantumInformation.krausMap_apply, QuantumInformation.krausMap_apply,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Composing two Kraus maps yields a Kraus map indexed by the product of their Kraus sets. -/
theorem krausMap_comp_krausMap_eq {β₁ β₂ l m n : Type*} [Fintype β₁] [Fintype β₂]
    [Fintype m] [Fintype n] (G₁ : β₁ → Matrix l m ℂ) (G₂ : β₂ → Matrix m n ℂ)
    (X : Matrix n n ℂ) :
    QuantumInformation.krausMap G₁ (QuantumInformation.krausMap G₂ X) =
      QuantumInformation.krausMap (fun p : β₁ × β₂ ↦ G₁ p.1 * G₂ p.2) X := by
  simp only [QuantumInformation.krausMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The sum of two Kraus maps is a Kraus map indexed by the disjoint union `Sum.elim G₁ G₂`. -/
theorem krausMap_add_eq_krausMap {β₁ β₂ m n : Type*} [Fintype β₁] [Fintype β₂] [Fintype n]
    (G₁ : β₁ → Matrix m n ℂ) (G₂ : β₂ → Matrix m n ℂ) (X : Matrix n n ℂ) :
    QuantumInformation.krausMap G₁ X + QuantumInformation.krausMap G₂ X =
      QuantumInformation.krausMap (Sum.elim G₁ G₂) X := by
  rw [QuantumInformation.krausMap_apply, QuantumInformation.krausMap_apply,
    QuantumInformation.krausMap_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- A finite sum of Kraus maps is a Kraus map indexed by pairs `(j, a)`. -/
theorem sum_krausMap_eq_krausMap {γ β m n : Type*} [Fintype γ] [Fintype β] [Fintype n]
    (G : γ → β → Matrix m n ℂ) (X : Matrix n n ℂ) :
    (∑ j : γ, QuantumInformation.krausMap (G j) X) =
      QuantumInformation.krausMap (fun p : γ × β ↦ G p.1 p.2) X := by
  simp only [QuantumInformation.krausMap_apply, Fintype.sum_prod_type]

end KrausBlocks

/-! ### 3. Positive Semidefiniteness, Complete Positivity, and Trace Renormalization -/

section CPTP

variable {α : Type u₁} {ι : Type u₂} [Fintype α] [Fintype ι]

private theorem posSemidef_gregoryNpiPicardStep (L : α → Matrix ι ι ℂ) (U_end : Matrix ι ι ℂ)
    {dt ω_end : ℝ} (hc : 0 ≤ ω_end * dt) {ρ_tilde X : Matrix ι ι ℂ}
    (hρ : ρ_tilde.PosSemidef) (hX : X.PosSemidef) :
    (gregoryNpiPicardStep L U_end dt ω_end ρ_tilde X).PosSemidef := by
  rw [gregoryNpiPicardStep_def, QuantumInformation.lindbladJumpOp_def,
    mul_krausMap_mul_conjTranspose_eq_krausMap]
  have hsmul := congrFun (congrArg DFunLike.coe
    (nonneg_smul_krausMap_eq_krausMap hc (fun a ↦ U_end * L a))) X
  rw [LinearMap.smul_apply] at hsmul
  rw [hsmul]
  exact hρ.add (hX.krausMap _)

private theorem posSemidef_gregoryNpiCompactPicardStep
    (L : α → Matrix ι ι ℂ) {dt ω_end : ℝ} (hc : 0 ≤ ω_end * dt) {ρ_tilde X : Matrix ι ι ℂ}
    (hρ : ρ_tilde.PosSemidef) (hX : X.PosSemidef) :
    (gregoryNpiCompactPicardStep L dt ω_end ρ_tilde X).PosSemidef := by
  classical
  rw [← gregoryNpiPicardStep_eq_compact_of_one]
  exact posSemidef_gregoryNpiPicardStep L 1 hc hρ hX

/-- For orders `2 ≤ p ≤ 9` and step size `0 ≤ dt`, the offline history accumulation matrix
`gregoryNpiOfflineBase L U p dt ρ_hist` is positive semidefinite whenever every history state
`ρ_hist j` is positive semidefinite. -/
theorem posSemidef_gregoryNpiOfflineBase (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt : ℝ} (hdt : 0 ≤ dt)
    {ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ} (hρ : ∀ j, (ρ_hist j).PosSemidef) :
    (gregoryNpiOfflineBase L U p dt ρ_hist).PosSemidef := by
  let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
  rw [gregoryNpiOfflineBase_def]
  simp only [hp2, ↓reduceDIte]
  refine Matrix.PosSemidef.add ?_ (Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_)
  · rw [conj_eq_krausMap]
    exact (hρ i₀).krausMap _
  · have hsteps : gregorySteps p = 2 * p - 3 := gregorySteps_def p
    have hj_le : j.1 ≤ 2 * p - 3 := by
      have := j.isLt
      omega
    have hc : 0 ≤ Quadrature.gregoryWeight p j.1 * dt :=
      mul_nonneg (gregoryWeight_pos_of_le_nine hp2 hp9 hj_le).le hdt
    rw [QuantumInformation.lindbladJumpOp_def, mul_krausMap_mul_conjTranspose_eq_krausMap]
    have hsmul := congrFun (congrArg DFunLike.coe
      (nonneg_smul_krausMap_eq_krausMap hc (fun a ↦ U j.1 * L a))) (ρ_hist j)
    rw [LinearMap.smul_apply] at hsmul
    rw [hsmul]
    exact (hρ j).krausMap _

/-- For orders `2 ≤ p ≤ 9` and `0 ≤ dt`, every compact inner Picard iterate
`gregoryNpiIterateCompact L U p dt ρ_hist k` preserves positive semidefiniteness. -/
theorem posSemidef_gregoryNpiIterateCompact (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt : ℝ} (hdt : 0 ≤ dt)
    {ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ} (hρ : ∀ j, (ρ_hist j).PosSemidef)
    (k : ℕ) :
    (gregoryNpiIterateCompact L U p dt ρ_hist k).PosSemidef := by
  have hbase := posSemidef_gregoryNpiOfflineBase L U hp2 hp9 hdt hρ
  have hwend : 0 ≤ Quadrature.gregoryWeight p (gregorySteps p) * dt :=
    mul_nonneg
      (gregoryWeight_pos_of_le_nine hp2 hp9 (by rw [gregorySteps_def])).le hdt
  induction k with
  | zero =>
    rw [gregoryNpiIterateCompact_zero]
    simp only [hp2, ↓reduceDIte]
    exact hρ _
  | succ k ih =>
    rw [gregoryNpiIterateCompact_succ]
    exact posSemidef_gregoryNpiCompactPicardStep L hwend hbase ih

/-- For orders `2 ≤ p ≤ 9` and `0 ≤ dt`, a single macro-step `gregoryNpiStep L U p dt ρ_hist`
preserves positive semidefiniteness whenever all `2p - 3` history states are positive
semidefinite. -/
theorem posSemidef_gregoryNpiStep (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt : ℝ} (hdt : 0 ≤ dt)
    {ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ} (hρ : ∀ j, (ρ_hist j).PosSemidef) :
    (gregoryNpiStep L U p dt ρ_hist).PosSemidef := by
  rw [gregoryNpiStep_def]
  exact posSemidef_gregoryNpiIterateCompact L U hp2 hp9 hdt hρ p

private noncomputable def extractBlock {m : ℕ} (j : Fin m) :
    Matrix (Fin m × ι) (Fin m × ι) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := Matrix.of fun a b ↦ X (j, a) (j, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projBlock {m : ℕ} [DecidableEq ι] (j : Fin m) :
    Matrix ι (Fin m × ι) ℂ :=
  Matrix.of fun a p ↦ if j = p.1 ∧ a = p.2 then 1 else 0

private theorem extractBlock_eq_krausMap {m : ℕ} [DecidableEq ι] (j : Fin m)
    (X : Matrix (Fin m × ι) (Fin m × ι) ℂ) :
    extractBlock j X = QuantumInformation.krausMap (fun _ : Unit ↦ projBlock j) X := by
  ext a b
  rw [← conj_eq_krausMap, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [projBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hrow : ∀ r : Fin m, ∀ u : ι,
      (if j = r ∧ a = u then (1 : ℂ) else 0) *
        ∑ s : Fin m, ∑ v : ι, X (r, u) (s, v) * star (if j = s ∧ b = v then (1 : ℂ) else 0) =
      if j = r ∧ a = u then X (j, a) (j, b) else 0 := by
    intro r u
    split_ifs with hru
    · rcases hru with ⟨rfl, rfl⟩
      rw [one_mul, Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hvb
          simp [Ne.symm hvb]
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      · intro s _ hsj
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [Ne.symm hsj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · rw [zero_mul]
  simp only [hrow]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single a]
    · simp; rfl
    · intro u _ hua
      simp [Ne.symm hua]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · intro r _ hrj
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [Ne.symm hrj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private noncomputable def gregoryNpiOfflineBaseLinear (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (dt : ℝ) :
    (Fin (gregorySteps p) → Matrix ι ι ℂ) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ_hist := gregoryNpiOfflineBase L U p dt ρ_hist
  map_add' ρ₁ ρ₂ := by
    rw [gregoryNpiOfflineBase_def, gregoryNpiOfflineBase_def, gregoryNpiOfflineBase_def]
    split_ifs with hp2
    · simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, map_add, smul_add,
        Finset.sum_add_distrib]
      abel
    · rw [add_zero]
  map_smul' c ρ_hist := by
    rw [gregoryNpiOfflineBase_def, gregoryNpiOfflineBase_def, RingHom.id_apply]
    split_ifs with hp2
    · simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_comm _ c,
        Finset.smul_sum, smul_add]
    · rw [smul_zero]

private theorem gregoryNpiIterateCompact_add (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (k : ℕ) (ρ₁ ρ₂ : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiIterateCompact L U p dt (ρ₁ + ρ₂) k =
      gregoryNpiIterateCompact L U p dt ρ₁ k + gregoryNpiIterateCompact L U p dt ρ₂ k := by
  induction k with
  | zero =>
    rw [gregoryNpiIterateCompact_zero, gregoryNpiIterateCompact_zero,
      gregoryNpiIterateCompact_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [gregoryNpiIterateCompact_succ, gregoryNpiIterateCompact_succ,
      gregoryNpiIterateCompact_succ, gregoryNpiCompactPicardStep_def,
      gregoryNpiCompactPicardStep_def, gregoryNpiCompactPicardStep_def]
    have hbase : gregoryNpiOfflineBase L U p dt (ρ₁ + ρ₂) =
        gregoryNpiOfflineBase L U p dt ρ₁ + gregoryNpiOfflineBase L U p dt ρ₂ :=
      (gregoryNpiOfflineBaseLinear L U p dt).map_add ρ₁ ρ₂
    rw [hbase, ih, map_add, smul_add]
    abel

private theorem gregoryNpiIterateCompact_smul (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (k : ℕ) (c : ℂ) (ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ) :
    gregoryNpiIterateCompact L U p dt (c • ρ_hist) k =
      c • gregoryNpiIterateCompact L U p dt ρ_hist k := by
  induction k with
  | zero =>
    rw [gregoryNpiIterateCompact_zero, gregoryNpiIterateCompact_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [gregoryNpiIterateCompact_succ, gregoryNpiIterateCompact_succ,
      gregoryNpiCompactPicardStep_def, gregoryNpiCompactPicardStep_def]
    have hbase : gregoryNpiOfflineBase L U p dt (c • ρ_hist) =
        c • gregoryNpiOfflineBase L U p dt ρ_hist :=
      (gregoryNpiOfflineBaseLinear L U p dt).map_smul c ρ_hist
    rw [hbase, ih, map_smul, smul_comm _ c, smul_add]

/-- Bundling the `2p - 3` history matrices `(ρ_hist j)` into a block matrix
`X : Matrix (Fin (gregorySteps p) × ι) (Fin (gregorySteps p) × ι) ℂ` via
`ρ_hist j = Matrix.of fun a b ↦ X (j, a) (j, b)`, the unrenormalized Gregory NPI macro-step
defines a `ℂ`-linear superoperator on `M_{(2p-3) × ι}(ℂ)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gregoryNpiMultistepLinear (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) (p : ℕ) (dt : ℝ) :
    Matrix (Fin (gregorySteps p) × ι) (Fin (gregorySteps p) × ι) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := gregoryNpiStep L U p dt (fun j ↦ Matrix.of fun a b ↦ X (j, a) (j, b))
  map_add' X Y := by
    rw [gregoryNpiStep_def, gregoryNpiStep_def, gregoryNpiStep_def]
    exact gregoryNpiIterateCompact_add L U p dt p
      (fun j ↦ Matrix.of fun a b ↦ X (j, a) (j, b))
      (fun j ↦ Matrix.of fun a b ↦ Y (j, a) (j, b))
  map_smul' c X := by
    rw [gregoryNpiStep_def, gregoryNpiStep_def, RingHom.id_apply]
    exact gregoryNpiIterateCompact_smul L U p dt p c
      (fun j ↦ Matrix.of fun a b ↦ X (j, a) (j, b))

theorem gregoryNpiMultistepLinear_def (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) :
    ⇑(gregoryNpiMultistepLinear L U p dt) = fun X ↦
      gregoryNpiStep L U p dt (fun j ↦ Matrix.of fun a b ↦ X (j, a) (j, b)) := rfl

@[simp, grind =]
theorem gregoryNpiMultistepLinear_apply (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt : ℝ) (X : Matrix (Fin (gregorySteps p) × ι) (Fin (gregorySteps p) × ι) ℂ) :
    gregoryNpiMultistepLinear L U p dt X =
      gregoryNpiStep L U p dt (fun j ↦ Matrix.of fun a b ↦ X (j, a) (j, b)) := rfl

private theorem exists_krausMap_gregoryNpiOfflineBase_block
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∃ (β : Type u₁) (_ : Fintype β) (G : β → Matrix ι (Fin (gregorySteps p) × ι) ℂ),
      ∀ X : Matrix (Fin (gregorySteps p) × ι) (Fin (gregorySteps p) × ι) ℂ,
        gregoryNpiOfflineBase L U p dt (fun j ↦ extractBlock j X) =
          QuantumInformation.krausMap G X := by
  classical
  let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
  let G₀ : PUnit.{u₁ + 1} → Matrix ι (Fin (gregorySteps p) × ι) ℂ :=
    fun _ ↦ U 0 * projBlock i₀
  let G_sum : Fin (gregorySteps p) × α → Matrix ι (Fin (gregorySteps p) × ι) ℂ :=
    fun ja ↦ ((Real.sqrt (Quadrature.gregoryWeight p ja.1.1 * dt) : ℝ) : ℂ) •
      (U ja.1.1 * L ja.2 * projBlock ja.1)
  refine ⟨PUnit.{u₁ + 1} ⊕ (Fin (gregorySteps p) × α), inferInstance,
    Sum.elim G₀ G_sum, fun X ↦ ?_⟩
  rw [← krausMap_add_eq_krausMap, gregoryNpiOfflineBase_def]
  simp only [hp2, ↓reduceDIte]
  congr 1
  · rw [extractBlock_eq_krausMap i₀, mul_krausMap_mul_conjTranspose_eq_krausMap]
    rfl
  · rw [← sum_krausMap_eq_krausMap (fun j a ↦ G_sum (j, a))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsteps : gregorySteps p = 2 * p - 3 := gregorySteps_def p
    have hj_le : j.1 ≤ 2 * p - 3 := by
      have := j.isLt
      omega
    have hc : 0 ≤ Quadrature.gregoryWeight p j.1 * dt :=
      mul_nonneg (gregoryWeight_pos_of_le_nine hp2 hp9 hj_le).le hdt
    rw [QuantumInformation.lindbladJumpOp_def, extractBlock_eq_krausMap j,
      krausMap_comp_krausMap_eq, mul_krausMap_mul_conjTranspose_eq_krausMap]
    have hsmul := congrFun (congrArg DFunLike.coe
      (nonneg_smul_krausMap_eq_krausMap hc
        (fun a : α × Unit ↦ U j.1 * (L a.1 * projBlock j)))) X
    rw [LinearMap.smul_apply] at hsmul
    rw [hsmul, QuantumInformation.krausMap_apply, QuantumInformation.krausMap_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_unique]
    simp only [G_sum, Matrix.mul_assoc]

private theorem exists_krausMap_gregoryNpiIterateCompact_block
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ)
    {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt : ℝ} (hdt : 0 ≤ dt) (k : ℕ) :
    ∃ (β : Type u₁) (_ : Fintype β) (G : β → Matrix ι (Fin (gregorySteps p) × ι) ℂ),
      ∀ X : Matrix (Fin (gregorySteps p) × ι) (Fin (gregorySteps p) × ι) ℂ,
        gregoryNpiIterateCompact L U p dt (fun j ↦ extractBlock j X) k =
          QuantumInformation.krausMap G X := by
  classical
  obtain ⟨β_base, hfin_base, G_base, hbase⟩ :=
    exists_krausMap_gregoryNpiOfflineBase_block L U hp2 hp9 hdt
  have hwend : 0 ≤ Quadrature.gregoryWeight p (gregorySteps p) * dt :=
    mul_nonneg
      (gregoryWeight_pos_of_le_nine hp2 hp9 (by rw [gregorySteps_def])).le hdt
  induction k with
  | zero =>
    let ilast : Fin (gregorySteps p) := ⟨gregorySteps p - 1, by rw [gregorySteps_def]; omega⟩
    refine ⟨PUnit.{u₁ + 1}, inferInstance, fun _ ↦ projBlock ilast, fun X ↦ ?_⟩
    rw [gregoryNpiIterateCompact_zero]
    simp only [hp2, ↓reduceDIte]
    exact extractBlock_eq_krausMap ilast X
  | succ k ih =>
    obtain ⟨β_k, hfin_k, G_k, hG_k⟩ := ih
    let G_step : α × β_k → Matrix ι (Fin (gregorySteps p) × ι) ℂ :=
      fun ab ↦ ((Real.sqrt (Quadrature.gregoryWeight p (gregorySteps p) * dt) : ℝ) : ℂ) •
        (L ab.1 * G_k ab.2)
    refine ⟨β_base ⊕ (α × β_k), inferInstance, Sum.elim G_base G_step, fun X ↦ ?_⟩
    rw [gregoryNpiIterateCompact_succ, gregoryNpiCompactPicardStep_def, hbase X, hG_k X,
      QuantumInformation.lindbladJumpOp_def, krausMap_comp_krausMap_eq]
    have hsmul := congrFun (congrArg DFunLike.coe
      (nonneg_smul_krausMap_eq_krausMap hwend (fun ab : α × β_k ↦ L ab.1 * G_k ab.2))) X
    rw [LinearMap.smul_apply] at hsmul
    rw [hsmul, ← krausMap_add_eq_krausMap]

/-- For orders `2 ≤ p ≤ 9` and `0 ≤ dt`, the multistep linear superoperator
`gregoryNpiMultistepLinear L U p dt` admits an explicit Kraus operator-sum representation
`QuantumInformation.krausMap G`. -/
theorem exists_krausMap_gregoryNpiMultistepLinear (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt : ℝ} (hdt : 0 ≤ dt) :
    ∃ (β : Type u₁) (_ : Fintype β) (G : β → Matrix ι (Fin (gregorySteps p) × ι) ℂ),
      gregoryNpiMultistepLinear L U p dt = QuantumInformation.krausMap G := by
  obtain ⟨β, hfin, G, hG⟩ :=
    exists_krausMap_gregoryNpiIterateCompact_block L U hp2 hp9 hdt p
  refine ⟨β, hfin, G, ?_⟩
  ext X i j
  rw [gregoryNpiMultistepLinear_apply, gregoryNpiStep_def]
  exact congrFun (congrFun (hG X) i) j

/-- **Complete positivity of Gregory NPI schemes (`2 ≤ p ≤ 9`)**: when `2 ≤ p ≤ 9` and `0 ≤ dt`,
the multistep superoperator `gregoryNpiMultistepLinear L U p dt` is completely positive
(`QuantumInformation.IsCompletelyPositive`). -/
theorem isCompletelyPositive_gregoryNpiMultistep (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt : ℝ} (hdt : 0 ≤ dt) :
    QuantumInformation.IsCompletelyPositive (gregoryNpiMultistepLinear L U p dt) := by
  obtain ⟨β, hfin, G, hG⟩ :=
    exists_krausMap_gregoryNpiMultistepLinear L U hp2 hp9 hdt
  rw [hG]
  exact QuantumInformation.isCompletelyPositive_krausMap G

/-- For orders `2 ≤ p ≤ 9` and `0 ≤ dt`, trace renormalization of a non-vanishing-trace Gregory
NPI step produces a valid density matrix (`QuantumInformation.IsDensityMatrix`). -/
theorem isDensityMatrix_gregoryNpiRenormalizedStep (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt : ℝ} (hdt : 0 ≤ dt) {ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ}
    (hρ : ∀ j, (ρ_hist j).PosSemidef)
    (htr : (gregoryNpiStep L U p dt ρ_hist).trace ≠ 0) :
    QuantumInformation.IsDensityMatrix (gregoryNpiRenormalizedStep L U p dt ρ_hist) := by
  rw [gregoryNpiRenormalizedStep_def]
  exact QuantumInformation.isDensityMatrix_renormalizeTrace
    (posSemidef_gregoryNpiStep L U hp2 hp9 hdt hρ) htr

/-- Whenever `2 ≤ p ≤ 9`, `0 ≤ dt`, all history matrices are positive semidefinite, the initial
history state `ρ_hist ⟨0, _⟩` is a density matrix, and the leading flow operator `U 0` is
invertible (`IsUnit (U 0)`), the unrenormalized Gregory NPI output has strictly positive real
trace (hence nonzero trace). -/
theorem trace_gregoryNpiStep_ne_zero_of_isUnit [DecidableEq ι] (L : α → Matrix ι ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt : ℝ} (hdt : 0 ≤ dt) {ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ}
    (hρ : ∀ j, (ρ_hist j).PosSemidef)
    (hρ₀ : QuantumInformation.IsDensityMatrix (ρ_hist ⟨0, by rw [gregorySteps_def]; omega⟩))
    (hU₀ : IsUnit (U 0)) :
    (gregoryNpiStep L U p dt ρ_hist).trace ≠ 0 := by
  let i₀ : Fin (gregorySteps p) := ⟨0, by rw [gregorySteps_def]; omega⟩
  have hp1 : p = (p - 1) + 1 := by omega
  have hstep_split :
      gregoryNpiStep L U p dt ρ_hist =
        gregoryNpiOfflineBase L U p dt ρ_hist +
          ((Quadrature.gregoryWeight p (gregorySteps p) * dt : ℝ) : ℂ) •
            QuantumInformation.lindbladJumpOp L
              (gregoryNpiIterateCompact L U p dt ρ_hist (p - 1)) := by
    rw [gregoryNpiStep_def, show gregoryNpiIterateCompact L U p dt ρ_hist p =
        gregoryNpiIterateCompact L U p dt ρ_hist ((p - 1) + 1) by congr 1,
      gregoryNpiIterateCompact_succ, gregoryNpiCompactPicardStep_def]
  have hrem_psd :
      (((Quadrature.gregoryWeight p (gregorySteps p) * dt : ℝ) : ℂ) •
        QuantumInformation.lindbladJumpOp L
          (gregoryNpiIterateCompact L U p dt ρ_hist (p - 1))).PosSemidef := by
    have hwend : 0 ≤ Quadrature.gregoryWeight p (gregorySteps p) * dt :=
      mul_nonneg
        (gregoryWeight_pos_of_le_nine hp2 hp9 (by rw [gregorySteps_def])).le hdt
    have hiter := posSemidef_gregoryNpiIterateCompact L U hp2 hp9 hdt hρ (p - 1)
    rw [QuantumInformation.lindbladJumpOp_def]
    have hsmul := congrFun (congrArg DFunLike.coe
      (nonneg_smul_krausMap_eq_krausMap hwend L))
      (gregoryNpiIterateCompact L U p dt ρ_hist (p - 1))
    rw [LinearMap.smul_apply] at hsmul
    rw [hsmul]
    exact hiter.krausMap _
  have hsum_psd :
      (∑ j : Fin (gregorySteps p),
        ((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
          (U j.1 * QuantumInformation.lindbladJumpOp L (ρ_hist j) * (U j.1)ᴴ)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
    have hsteps : gregorySteps p = 2 * p - 3 := gregorySteps_def p
    have hj_le : j.1 ≤ 2 * p - 3 := by
      have := j.isLt
      omega
    have hc : 0 ≤ Quadrature.gregoryWeight p j.1 * dt :=
      mul_nonneg (gregoryWeight_pos_of_le_nine hp2 hp9 hj_le).le hdt
    rw [QuantumInformation.lindbladJumpOp_def, mul_krausMap_mul_conjTranspose_eq_krausMap]
    have hsmul := congrFun (congrArg DFunLike.coe
      (nonneg_smul_krausMap_eq_krausMap hc (fun a ↦ U j.1 * L a))) (ρ_hist j)
    rw [LinearMap.smul_apply] at hsmul
    rw [hsmul]
    exact (hρ j).krausMap _
  have hlead_psd : (U 0 * ρ_hist i₀ * (U 0)ᴴ).PosSemidef := by
    rw [conj_eq_krausMap]
    exact (hρ i₀).krausMap _
  have hlead_ne : U 0 * ρ_hist i₀ * (U 0)ᴴ ≠ 0 := by
    intro hzero
    obtain ⟨V, hV⟩ := hU₀
    have hV_left : (V⁻¹ : (Matrix ι ι ℂ)ˣ) * U 0 = 1 := by
      rw [← hV]
      exact Units.inv_mul V
    have hV_right : U 0 * (V⁻¹ : (Matrix ι ι ℂ)ˣ) = 1 := by
      rw [← hV]
      exact Units.mul_inv V
    have hVH_right : (U 0)ᴴ * ((V⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hV_left, Matrix.conjTranspose_one]
    have hrecover : ρ_hist i₀ = 0 := by
      calc ρ_hist i₀
          = (1 : Matrix ι ι ℂ) * ρ_hist i₀ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((V⁻¹ : (Matrix ι ι ℂ)ˣ) * U 0) * ρ_hist i₀ *
              ((U 0)ᴴ * ((V⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)ᴴ) := by
            rw [hV_left, hVH_right]
        _ = ((V⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) * (U 0 * ρ_hist i₀ * (U 0)ᴴ) *
              ((V⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
    exact hρ₀.ne_zero hrecover
  have hlead_tr_ne : (U 0 * ρ_hist i₀ * (U 0)ᴴ).trace ≠ 0 :=
    mt hlead_psd.trace_eq_zero_iff.mp hlead_ne
  have hlead_re_pos : 0 < (U 0 * ρ_hist i₀ * (U 0)ᴴ).trace.re := by
    rcases QuantumInformation.trace_im_eq_zero_and_re_nonneg_of_posSemidef hlead_psd with
      ⟨him, hre⟩
    refine lt_of_le_of_ne hre fun heq ↦ hlead_tr_ne ?_
    exact Complex.ext heq.symm him
  have hbase_eq :
      gregoryNpiOfflineBase L U p dt ρ_hist =
        U 0 * ρ_hist i₀ * (U 0)ᴴ +
          ∑ j : Fin (gregorySteps p),
            ((Quadrature.gregoryWeight p j.1 * dt : ℝ) : ℂ) •
              (U j.1 * QuantumInformation.lindbladJumpOp L (ρ_hist j) * (U j.1)ᴴ) := by
    rw [gregoryNpiOfflineBase_def]
    simp only [hp2, ↓reduceDIte]
    rfl
  have hsum_re :=
    (QuantumInformation.trace_im_eq_zero_and_re_nonneg_of_posSemidef hsum_psd).2
  have hrem_re :=
    (QuantumInformation.trace_im_eq_zero_and_re_nonneg_of_posSemidef hrem_psd).2
  have htot_re : 0 < (gregoryNpiStep L U p dt ρ_hist).trace.re := by
    rw [hstep_split, hbase_eq, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
    linarith
  intro htr0
  rw [htr0, Complex.zero_re] at htot_re
  exact lt_irrefl 0 htot_re

/-- **CPTP density-matrix preservation under trace renormalization (`2 ≤ p ≤ 9`)**: if
`2 ≤ p ≤ 9`, `0 ≤ dt`, all `2p - 3` history states are positive semidefinite, `ρ_hist 0` is a
density matrix, and `U 0` is invertible, then `gregoryNpiRenormalizedStep L U p dt ρ_hist` is a
density matrix (`QuantumInformation.IsDensityMatrix`). -/
theorem isDensityMatrix_gregoryNpiRenormalizedStep_of_isUnit [DecidableEq ι]
    (L : α → Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9)
    {dt : ℝ} (hdt : 0 ≤ dt) {ρ_hist : Fin (gregorySteps p) → Matrix ι ι ℂ}
    (hρ : ∀ j, (ρ_hist j).PosSemidef)
    (hρ₀ : QuantumInformation.IsDensityMatrix (ρ_hist ⟨0, by rw [gregorySteps_def]; omega⟩))
    (hU₀ : IsUnit (U 0)) :
    QuantumInformation.IsDensityMatrix (gregoryNpiRenormalizedStep L U p dt ρ_hist) :=
  isDensityMatrix_gregoryNpiRenormalizedStep L U hp2 hp9 hdt hρ
    (trace_gregoryNpiStep_ne_zero_of_isUnit L U hp2 hp9 hdt hρ hρ₀ hU₀)

end CPTP

/-! ### 4. Flow-Operator Evaluation Complexity, Startup Ramping, and Witnesses -/

section ComplexityAndStartup

/-- Per-step flow-operator evaluation count of the order-`p` Gregory NPI scheme equals `2p - 2`
(`Section 4`). -/
theorem gregoryNpiFlowEvals_eq (p : ℕ) : gregoryNpiFlowEvals p = 2 * p - 2 := rfl

/-- Exponential lower bound `2 ^ p - 2 ≤ M(p)` (and `1 ≤ M(p)` for `1 ≤ p`) on the recursive
quadrature-node count of Gaussian-quadrature NPI whenever orders `k = 1, 2` use at least `1` node
(allowing the `1`-point midpoint rule at `k = 2`, `main.tex:472`) and every order `k ≥ 3` uses
at least `2` nodes (`Section 3.1`, `main.tex:474-479`). -/
theorem gaussianNpiNodesWith_ge (nodesPerOrder : ℕ → ℕ)
    (hnodes1 : ∀ k, 1 ≤ k → 1 ≤ nodesPerOrder k)
    (hnodes3 : ∀ k, 3 ≤ k → 2 ≤ nodesPerOrder k) (p : ℕ) :
    2 ^ p - 2 ≤ gaussianNpiNodesWith nodesPerOrder p := by
  have h1 : ∀ q, 1 ≤ q → 1 ≤ gaussianNpiNodesWith nodesPerOrder q := by
    intro q hq
    induction q with
    | zero => omega
    | succ q _ =>
      rw [gaussianNpiNodesWith_succ]
      exact Nat.mul_pos (Nat.succ_pos _) (hnodes1 (q + 1) (by omega))
  rcases lt_or_ge p 2 with hp2 | hp2
  · interval_cases p <;> simp
  · induction p, hp2 using Nat.le_induction with
    | base =>
      rw [gaussianNpiNodesWith_succ]
      have hM1 := h1 1 le_rfl
      have hn2 := hnodes1 2 (by decide)
      have hmul : (1 + 1) * 1 ≤
          (gaussianNpiNodesWith nodesPerOrder 1 + 1) * nodesPerOrder 2 :=
        Nat.mul_le_mul (by omega) hn2
      omega
    | succ k hk ih =>
      rw [gaussianNpiNodesWith_succ]
      have hn : 2 ≤ nodesPerOrder (k + 1) := hnodes3 (k + 1) (by omega)
      have hpow : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hmul : (2 ^ k - 2 + 1) * 2 ≤
          (gaussianNpiNodesWith nodesPerOrder k + 1) * nodesPerOrder (k + 1) :=
        Nat.mul_le_mul (by omega) hn
      omega

/-- **Exponential flow-evaluation lower bound for Gaussian NPI (`Section 3.1`,
`main.tex:474-479`)**: when orders `k = 1, 2` use at least `1` node and every order `k ≥ 3`
uses at least `2` quadrature nodes, the Gaussian-quadrature NPI flow-operator evaluation count
`F(p)` satisfies `2^p - 1 ≤ F(p)` (and `2^p ≤ F(p)` for `p ≥ 1`). -/
theorem gaussianNpiFlowEvals_ge_two_pow (nodesPerOrder : ℕ → ℕ)
    (hnodes1 : ∀ k, 1 ≤ k → 1 ≤ nodesPerOrder k)
    (hnodes3 : ∀ k, 3 ≤ k → 2 ≤ nodesPerOrder k) (p : ℕ) :
    2 ^ p - 1 ≤ gaussianNpiFlowEvalsWith nodesPerOrder p := by
  have hF2 : 4 ≤ gaussianNpiFlowEvalsWith nodesPerOrder 2 := by
    simp only [gaussianNpiFlowEvalsWith_succ, gaussianNpiFlowEvalsWith_zero, zero_mul, zero_add,
      Nat.reduceAdd]
    have hn1 := hnodes1 1 le_rfl
    have hn2 := hnodes1 2 (by decide)
    have hmul : (1 + 1) * 1 ≤ (nodesPerOrder 1 + 1) * nodesPerOrder 2 :=
      Nat.mul_le_mul (by omega) hn2
    omega
  have hge2 : ∀ q, 2 ≤ q → 2 ^ q ≤ gaussianNpiFlowEvalsWith nodesPerOrder q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simpa using hF2
    | succ k hk ih =>
      rw [gaussianNpiFlowEvalsWith_succ]
      have hn : 2 ≤ nodesPerOrder (k + 1) := hnodes3 (k + 1) (by omega)
      have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hmul : 2 ^ k * 2 ≤
          gaussianNpiFlowEvalsWith nodesPerOrder k * nodesPerOrder (k + 1) :=
        Nat.mul_le_mul ih hn
      omega
  rcases lt_or_ge p 2 with hp2 | hp2
  · interval_cases p
    · simp
    · simp only [gaussianNpiFlowEvalsWith_succ, gaussianNpiFlowEvalsWith_zero, zero_mul, zero_add,
        pow_one]
      have hn1 := hnodes1 1 le_rfl
      omega
  · exact (Nat.sub_le _ _).trans (hge2 p hp2)

/-- For every order `p ≥ 2`, Gregory NPI requires strictly fewer flow-operator evaluations
(`2p - 2`) than Gaussian-quadrature NPI (`≥ 2^p`, allowing `1`-node rules at `k = 1, 2` and
`≥ 2`-node rules for `k ≥ 3`). -/
theorem gregoryNpiFlowEvals_lt_gaussianNpiFlowEvals (nodesPerOrder : ℕ → ℕ)
    (hnodes1 : ∀ k, 1 ≤ k → 1 ≤ nodesPerOrder k)
    (hnodes3 : ∀ k, 3 ≤ k → 2 ≤ nodesPerOrder k) {p : ℕ} (hp : 2 ≤ p) :
    gregoryNpiFlowEvals p < gaussianNpiFlowEvalsWith nodesPerOrder p := by
  have hF2 : 4 ≤ gaussianNpiFlowEvalsWith nodesPerOrder 2 := by
    simp only [gaussianNpiFlowEvalsWith_succ, gaussianNpiFlowEvalsWith_zero, zero_mul, zero_add,
      Nat.reduceAdd]
    have hn1 := hnodes1 1 le_rfl
    have hn2 := hnodes1 2 (by decide)
    have hmul : (1 + 1) * 1 ≤ (nodesPerOrder 1 + 1) * nodesPerOrder 2 :=
      Nat.mul_le_mul (by omega) hn2
    omega
  rw [gregoryNpiFlowEvals_eq]
  rcases eq_or_lt_of_le hp with rfl | hp3
  · omega
  · have hpow3 : 2 * p - 1 < 2 ^ p := by
      induction p, hp3 using Nat.le_induction with
      | base => decide
      | succ k hk ih' =>
        have hk3 : 3 ≤ k := hk
        have hk_pow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
    have hgauss := gaussianNpiFlowEvals_ge_two_pow nodesPerOrder hnodes1 hnodes3 p
    omega

/-- **Factorial scaling of Gaussian-NPI quadrature nodes (`Section 3.1`, `main.tex:474-479`)**:
for any quadrature-rule family satisfying the minimal Gaussian node bound
`⌈k / 2⌉ ≤ nodesPerOrder k` (i.e. `(k + 1) / 2 ≤ nodesPerOrder k` for `k ≥ 1`, including `1`-node
midpoint rules at `k = 1, 2`), `M(p)` grows at least as `p! / 2^(p - 1)` for all `p ≥ 1`. -/
theorem gaussianNpiNodesWith_ge_factorial_div_two_pow (nodesPerOrder : ℕ → ℕ)
    (hnodes : ∀ k, 1 ≤ k → (k + 1) / 2 ≤ nodesPerOrder k) {p : ℕ} (hp : 1 ≤ p) :
    (p.factorial : ℝ) / 2 ^ (p - 1) ≤ (gaussianNpiNodesWith nodesPerOrder p : ℝ) := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [gaussianNpiNodesWith_succ, gaussianNpiNodesWith_zero, zero_add, one_mul]
    have hn1 : 1 ≤ nodesPerOrder 1 := by simpa using hnodes 1 le_rfl
    norm_num
    exact_mod_cast hn1
  | succ k hk ih =>
    rw [gaussianNpiNodesWith_succ, Nat.factorial_succ]
    have hn_nat : (k + 2) / 2 ≤ nodesPerOrder (k + 1) := hnodes (k + 1) (by omega)
    have hhalf : k + 1 ≤ 2 * ((k + 2) / 2) := by omega
    have hn_real : ((k + 1 : ℕ) : ℝ) / 2 ≤ (nodesPerOrder (k + 1) : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 * (nodesPerOrder (k + 1) : ℝ) := by
        exact_mod_cast hhalf.trans (Nat.mul_le_mul_left 2 hn_nat)
      linarith
    have hM_le : (gaussianNpiNodesWith nodesPerOrder k : ℝ) ≤
        ((gaussianNpiNodesWith nodesPerOrder k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hk_sub : k + 1 - 1 = k := by omega
    have hk_sub' : (k - 1) + 1 = k := by omega
    calc (((k + 1) * k.factorial : ℕ) : ℝ) / 2 ^ (k + 1 - 1)
        = ((k.factorial : ℝ) / 2 ^ (k - 1)) * (((k + 1 : ℕ) : ℝ) / 2) := by
          rw [hk_sub, ← hk_sub', pow_succ]
          push_cast; ring
      _ ≤ (gaussianNpiNodesWith nodesPerOrder k : ℝ) * (nodesPerOrder (k + 1) : ℝ) :=
          mul_le_mul ih hn_real (by positivity) (Nat.cast_nonneg _)
      _ ≤ ((gaussianNpiNodesWith nodesPerOrder k + 1 : ℕ) : ℝ) *
            (nodesPerOrder (k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg _)
      _ = (((gaussianNpiNodesWith nodesPerOrder k + 1) * nodesPerOrder (k + 1) : ℕ) : ℝ) := by
          push_cast; rfl

/-- **Factorial scaling of Gaussian-NPI flow evaluations (`Section 3.1`, `main.tex:474-479`)**:
under the Gaussian node bound `⌈k / 2⌉ ≤ nodesPerOrder k` for `k ≥ 1`, `F(p)` grows at least as
`p! / 2^(p - 1)` for all `p ≥ 1`. -/
theorem gaussianNpiFlowEvals_ge_factorial_div_two_pow (nodesPerOrder : ℕ → ℕ)
    (hnodes : ∀ k, 1 ≤ k → (k + 1) / 2 ≤ nodesPerOrder k) {p : ℕ} (hp : 1 ≤ p) :
    (p.factorial : ℝ) / 2 ^ (p - 1) ≤ (gaussianNpiFlowEvalsWith nodesPerOrder p : ℝ) := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [gaussianNpiFlowEvalsWith_succ, gaussianNpiFlowEvalsWith_zero, zero_mul, zero_add]
    have hn1 : 1 ≤ nodesPerOrder 1 := by simpa using hnodes 1 le_rfl
    norm_num
  | succ k hk ih =>
    rw [gaussianNpiFlowEvalsWith_succ, Nat.factorial_succ]
    have hn_nat : (k + 2) / 2 ≤ nodesPerOrder (k + 1) := hnodes (k + 1) (by omega)
    have hhalf : k + 1 ≤ 2 * ((k + 2) / 2) := by omega
    have hn_real : ((k + 1 : ℕ) : ℝ) / 2 ≤ (nodesPerOrder (k + 1) : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 * (nodesPerOrder (k + 1) : ℝ) := by
        exact_mod_cast hhalf.trans (Nat.mul_le_mul_left 2 hn_nat)
      linarith
    have hk_sub : k + 1 - 1 = k := by omega
    have hk_sub' : (k - 1) + 1 = k := by omega
    calc (((k + 1) * k.factorial : ℕ) : ℝ) / 2 ^ (k + 1 - 1)
        = ((k.factorial : ℝ) / 2 ^ (k - 1)) * (((k + 1 : ℕ) : ℝ) / 2) := by
          rw [hk_sub, ← hk_sub', pow_succ]
          push_cast; ring
      _ ≤ (gaussianNpiFlowEvalsWith nodesPerOrder k : ℝ) * (nodesPerOrder (k + 1) : ℝ) :=
          mul_le_mul ih hn_real (by positivity) (Nat.cast_nonneg _)
      _ ≤ ((gaussianNpiFlowEvalsWith nodesPerOrder k * nodesPerOrder (k + 1) +
            nodesPerOrder (k + 1) + 1 : ℕ) : ℝ) := by
          push_cast; linarith

/-- Active integration order `q = \min(p, \lfloor (s + 3) / 2 \rfloor)` used at fine-grid step
`s ≥ 1` during the progressive startup initialization (`main.tex`, Section 4): order `2` for
`s = 1, 2`, order `q` for `s = 2q - 3, 2q - 2` (`3 ≤ q ≤ p - 1`), and order `p` for
`s ≥ 2p - 3`. -/
@[expose, nolint defsWithUnderscore]
def startupOrder (p s : ℕ) : ℕ := min p ((s + 3) / 2)

theorem startupOrder_def (p s : ℕ) : startupOrder p s = min p ((s + 3) / 2) := rfl

lemma startupOrder_ge_two {p s : ℕ} (hp2 : 2 ≤ p) (hs1 : 1 ≤ s) :
    2 ≤ startupOrder p s := by
  rw [startupOrder_def, le_min_iff]
  exact ⟨hp2, by omega⟩

lemma startupOrder_le_target (p s : ℕ) : startupOrder p s ≤ p := by
  rw [startupOrder_def]; exact min_le_left _ _

lemma gregorySteps_startupOrder_le {p s : ℕ} (hp2 : 2 ≤ p) (hs1 : 1 ≤ s) :
    gregorySteps (startupOrder p s) ≤ s := by
  have hq2 := startupOrder_ge_two hp2 hs1
  have hq_le : startupOrder p s ≤ (s + 3) / 2 := by
    rw [startupOrder_def]
    exact min_le_right _ _
  rw [gregorySteps_def]
  omega

/-- For `2 ≤ q ≤ p`, `startupOrder p` assigns order `q` to the pair of fine-grid nodes
`s = 2q - 3` and `s = 2q - 2`. -/
theorem startupOrder_eq_of_pair {p q s : ℕ} (hq2 : 2 ≤ q) (hq : q ≤ p)
    (hs : s = 2 * q - 3 ∨ s = 2 * q - 2) :
    startupOrder p s = q := by
  rw [startupOrder_def]
  have hdiv : (s + 3) / 2 = q := by omega
  rw [hdiv, min_eq_right hq]

/-- For `2 ≤ p` and `s ≥ 2p - 3`, `startupOrder p s` reaches the target order `p`. -/
theorem startupOrder_eq_of_ge {p s : ℕ} (hp2 : 2 ≤ p) (hs : 2 * p - 3 ≤ s) :
    startupOrder p s = p := by
  rw [startupOrder_def]
  exact min_eq_left (by omega)

section StartupRamp

variable {α ι : Type*} [Finite α] [Finite ι]

/-- Progressive fine-grid startup sequence (`main.tex`, Section 4): starting from `ρ₀` at
`s = 0`, fine-grid node `s + 1` is computed by the Gregory NPI scheme of order
`q = startupOrder p (s + 1)` using the preceding `2q - 3` fine-grid states and order-`q`
discrete flow operators `U q (s + 1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def startupOrderRamp (L : α → Matrix ι ι ℂ)
    (U : ℕ → ℕ → ℕ → Matrix ι ι ℂ) (p : ℕ) (dt_fine : ℝ) (ρ₀ : Matrix ι ι ℂ) :
    ℕ → Matrix ι ι ℂ :=
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype ι := Fintype.ofFinite ι
  WellFounded.fix Nat.lt_wfRel.wf fun s rec ↦
    match s with
    | 0 => ρ₀
    | s + 1 =>
      let q := startupOrder p (s + 1)
      gregoryNpiStep L (U q (s + 1)) q dt_fine fun j : Fin (gregorySteps q) ↦
        rec (s + 1 - gregorySteps q + j.1) (Nat.lt_succ_iff.mpr (by
          by_cases hp2 : 2 ≤ p
          · have hq_steps : gregorySteps q ≤ s + 1 :=
              gregorySteps_startupOrder_le hp2 (by omega)
            have hj := j.isLt
            omega
          · have hqp : q = p := by
              dsimp [q]
              rw [startupOrder_def]
              exact min_eq_left (by omega)
            have hsteps : gregorySteps q = 0 := by
              rw [hqp, gregorySteps_def]
              omega
            have hj := j.isLt
            omega))

theorem startupOrderRamp_def (L : α → Matrix ι ι ℂ) (U : ℕ → ℕ → ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt_fine : ℝ) (ρ₀ : Matrix ι ι ℂ) :
    startupOrderRamp L U p dt_fine ρ₀ =
      let _ : Fintype α := Fintype.ofFinite α
      let _ : Fintype ι := Fintype.ofFinite ι
      WellFounded.fix Nat.lt_wfRel.wf fun s rec ↦
        match s with
        | 0 => ρ₀
        | s + 1 =>
          let q := startupOrder p (s + 1)
          gregoryNpiStep L (U q (s + 1)) q dt_fine fun j : Fin (gregorySteps q) ↦
            rec (s + 1 - gregorySteps q + j.1) (Nat.lt_succ_iff.mpr (by
              by_cases hp2 : 2 ≤ p
              · have hq_steps : gregorySteps q ≤ s + 1 :=
                  gregorySteps_startupOrder_le hp2 (by omega)
                have hj := j.isLt
                omega
              · have hqp : q = p := by
                  dsimp [q]
                  rw [startupOrder_def]
                  exact min_eq_left (by omega)
                have hsteps : gregorySteps q = 0 := by
                  rw [hqp, gregorySteps_def]
                  omega
                have hj := j.isLt
                omega)) := rfl

@[simp, grind =]
theorem startupOrderRamp_zero (L : α → Matrix ι ι ℂ) (U : ℕ → ℕ → ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt_fine : ℝ) (ρ₀ : Matrix ι ι ℂ) :
    startupOrderRamp L U p dt_fine ρ₀ 0 = ρ₀ := by
  rw [startupOrderRamp_def]
  dsimp only
  rw [WellFounded.fix_eq]

theorem startupOrderRamp_succ (L : α → Matrix ι ι ℂ) (U : ℕ → ℕ → ℕ → Matrix ι ι ℂ)
    (p : ℕ) (dt_fine : ℝ) (ρ₀ : Matrix ι ι ℂ) (s : ℕ) :
    startupOrderRamp L U p dt_fine ρ₀ (s + 1) =
      let _ : Fintype α := Fintype.ofFinite α
      let _ : Fintype ι := Fintype.ofFinite ι
      let q := startupOrder p (s + 1)
      gregoryNpiStep L (U q (s + 1)) q dt_fine fun j : Fin (gregorySteps q) ↦
        startupOrderRamp L U p dt_fine ρ₀ (s + 1 - gregorySteps q + j.1) := by
  rw [startupOrderRamp_def]
  dsimp only
  rw [WellFounded.fix_eq]

/-- **Positive semidefiniteness across the progressive startup order ramp (`2 ≤ p ≤ 9`)**:
starting from any positive semidefinite initial matrix `ρ₀`, every fine-grid state produced
by ramping the scheme order `q = 2, ..., p` with step size `0 ≤ dt_fine` remains positive
semidefinite. -/
theorem posSemidef_startupOrderRamp (L : α → Matrix ι ι ℂ) (U : ℕ → ℕ → ℕ → Matrix ι ι ℂ)
    {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) {dt_fine : ℝ} (hdt : 0 ≤ dt_fine)
    {ρ₀ : Matrix ι ι ℂ} (hρ₀ : ρ₀.PosSemidef) (s : ℕ) :
    (startupOrderRamp L U p dt_fine ρ₀ s).PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype ι := Fintype.ofFinite ι
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    cases s with
    | zero =>
      rw [startupOrderRamp_zero]
      exact hρ₀
    | succ s =>
      rw [startupOrderRamp_succ]
      dsimp only
      set q := startupOrder p (s + 1)
      have hq2 : 2 ≤ q := startupOrder_ge_two hp2 (by omega)
      have hq9 : q ≤ 9 := (startupOrder_le_target p (s + 1)).trans hp9
      have hq_steps : gregorySteps q ≤ s + 1 := gregorySteps_startupOrder_le hp2 (by omega)
      refine posSemidef_gregoryNpiStep L (U q (s + 1)) hq2 hq9 hdt fun j ↦ ?_
      refine ih (s + 1 - gregorySteps q + j.1) ?_
      have hj := j.isLt
      omega

end StartupRamp

/-- **Fourth-order CPTP non-vacuity witness**: for the `4`-th order (`5`-step) Gregory NPI
scheme on a `2 × 2` qubit system with relaxation jump operator `qubitJumpRelax 1`, step size
`Δt = 1/10`, identity flow operators, and pure excited-state history `|1⟩⟨1|`, the
trace-renormalized output is a valid density matrix. -/
theorem exists_isDensityMatrix_gregoryNpi_order4 :
    let L : PUnit → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ qubitJumpRelax 1
    let U : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let ρ_hist : Fin (gregorySteps 4) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ QuantumInformation.ketbraMatrix ![0, 1]
    QuantumInformation.IsDensityMatrix
      (gregoryNpiRenormalizedStep L U 4 (1 / 10) ρ_hist) := by
  intro L U ρ_hist
  have hnorm : ∑ i : Fin 2, ‖(![0, 1] : Fin 2 → ℂ) i‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_two]
  have hdm : QuantumInformation.IsDensityMatrix (QuantumInformation.ketbraMatrix ![0, 1]) :=
    QuantumInformation.isDensityMatrix_ketbraMatrix hnorm
  exact isDensityMatrix_gregoryNpiRenormalizedStep_of_isUnit L U (by decide) (by decide)
    (by norm_num) (fun _ ↦ hdm.posSemidef) hdm isUnit_one

/-- **Tenth-order weight negativity breakdown witness (`Section 2.2`)**: at order `p = 10`, the
fifth Gregory weight `\omega_4^{(10)} = -797/5670` is strictly negative, breaking the Kraus
positivity mechanism used for orders `2 ≤ p ≤ 9`. -/
theorem gregoryWeight_ten_four_neg : Quadrature.gregoryWeight 10 4 < 0 :=
  Quadrature.gregoryWeight_four_neg_of_ge_ten le_rfl

end ComplexityAndStartup

end Papers.arxiv_2606_29002
