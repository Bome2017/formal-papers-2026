module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01406.Couplings
public import Papers.arxiv_2604_01406.GaussianDisintegration

/-!
# Temporal Joint Gaussian Disintegration and Future Conditional Distributions

This module formalizes the sequential temporal disintegration of nondegenerate joint Gaussian laws
on `EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)` and the future conditional Gaussian
distributions $\\pi(z_{t:T} \\mid z_{1:t-1})$ from Section 3 of Daran Xu and Amirhossein Taghvaei,
*"Causal Optimal Coupling for Gaussian Input-Output Distributional Data"* (`arXiv:2604.01406v1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

/-! ### 1. Temporal disintegration of a nondegenerate joint Gaussian -/

section TemporalJoint

/-- Parameters of the sequential temporal disintegration of a nondegenerate joint Gaussian
distribution on `EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)`, specifying at each time `t`
the conditional law of $U_t$ given $(U_{1:t-1}, Y_{1:t-1})$ and of $Y_t$ given
$(U_{1:t}, Y_{1:t-1})$. -/
@[ext]
structure TemporalJointGaussian (T : ℕ) where
  /-- Linear gain of $U_t$ on past inputs $U_{1:t-1}$. -/
  gainUU : (t : Fin T) → Fin t.val → ℝ
  /-- Linear gain of $U_t$ on past outputs $Y_{1:t-1}$. -/
  gainUY : (t : Fin T) → Fin t.val → ℝ
  /-- Constant affine offset of $U_t$ given $(U_{1:t-1}, Y_{1:t-1})$. -/
  offsetU : Fin T → ℝ
  /-- Conditional variance of $U_t$ given $(U_{1:t-1}, Y_{1:t-1})$. -/
  varU : Fin T → ℝ
  /-- Positivity of the conditional variance of $U_t$. -/
  varU_pos : ∀ t, 0 < varU t
  /-- Linear gain of $Y_t$ on inputs $U_{1:t}$. -/
  gainYU : (t : Fin T) → Fin (t.val + 1) → ℝ
  /-- Linear gain of $Y_t$ on past outputs $Y_{1:t-1}$. -/
  gainYY : (t : Fin T) → Fin t.val → ℝ
  /-- Constant affine offset of $Y_t$ given $(U_{1:t}, Y_{1:t-1})$. -/
  offsetY : Fin T → ℝ
  /-- Conditional variance of $Y_t$ given $(U_{1:t}, Y_{1:t-1})$. -/
  varY : Fin T → ℝ
  /-- Positivity of the conditional variance of $Y_t$. -/
  varY_pos : ∀ t, 0 < varY t

lemma toEuclideanLin_ofLp_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (w : EuclideanSpace ℝ κ) (r : ι) :
    (A.toEuclideanLin w).ofLp r = ∑ c : κ, A r c * w c := by
  have ha : (A.toEuclideanLin w).ofLp = A.mulVec w.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A w
  rw [ha, Matrix.mulVec, dotProduct]

lemma log_gaussianPDFReal_ratio (m₁ : ℝ) {v₁ : ℝ} (hv₁ : 0 < v₁)
    (m₂ : ℝ) {v₂ : ℝ} (hv₂ : 0 < v₂) (x : ℝ) :
    Real.log (gaussianPDFReal m₁ ⟨v₁, hv₁.le⟩ x / gaussianPDFReal m₂ ⟨v₂, hv₂.le⟩ x) =
      2⁻¹ * (Real.log (v₂ / v₁) - (x - m₁) ^ 2 / v₁ + (x - m₂) ^ 2 / v₂) := by
  change Real.log
      ((√(2 * Real.pi * v₁))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * v₁)) /
        ((√(2 * Real.pi * v₂))⁻¹ * Real.exp (-(x - m₂) ^ 2 / (2 * v₂)))) = _
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_inv, Real.log_exp, Real.log_exp,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_div hv₂.ne' hv₁.ne',
    Real.log_mul (by positivity) hv₁.ne', Real.log_mul (by positivity) hv₂.ne']
  ring

/-- Index map embedding `{0} ⊕ Fin k` into `{k} ∪ {0, ..., k-1} ⊆ Fin n`. -/
@[expose] def pfxIdx {n : ℕ} (k : Fin n) : Unit ⊕ Fin k.val → Fin n :=
  Sum.elim (fun _ ↦ k) (Fin.castLE k.isLt.le)

lemma pfxIdx_injective {n : ℕ} (k : Fin n) : Function.Injective (pfxIdx k) := by
  rintro (_ | s₁) (_ | s₂) h <;> simp only [pfxIdx, Sum.elim_inl, Sum.elim_inr] at h
  · rfl
  · exact absurd (congrArg Fin.val h) (by simp; omega)
  · exact absurd (congrArg Fin.val h) (by simp; omega)
  · exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))

/-- Prefix reindexing `(m k, m_{0:k-1})` of a vector `m : EuclideanSpace ℝ (Fin n)`. -/
@[expose] def pfxVec {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    EuclideanSpace ℝ (Unit ⊕ Fin k.val) :=
  WithLp.toLp 2 fun i ↦ m (pfxIdx k i)

/-- Prefix reindexing of a covariance matrix `S : Matrix (Fin n) (Fin n) ℝ` along `pfxIdx k`. -/
@[expose] def pfxCov {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    Matrix (Unit ⊕ Fin k.val) (Unit ⊕ Fin k.val) ℝ :=
  S.submatrix (pfxIdx k) (pfxIdx k)

lemma posDef_pfxCov {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (k : Fin n) :
    (pfxCov S k).PosDef :=
  hS.submatrix (pfxIdx_injective k)

/-- Interleaving equivalence `Fin (2 * T) ≃ Fin T ⊕ Fin T` ordering
`(u_0, y_0, ..., u_{T-1}, y_{T-1})`. -/
@[expose] def interleaveEquiv (T : ℕ) : Fin (2 * T) ≃ Fin T ⊕ Fin T where
  toFun k := if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by have := k.isLt; omega⟩
    else Sum.inr ⟨k.val / 2, by have := k.isLt; omega⟩
  invFun := Sum.elim (fun t ↦ ⟨2 * t.val, by omega⟩) (fun t ↦ ⟨2 * t.val + 1, by omega⟩)
  left_inv k := by dsimp only; split_ifs with h <;> ext <;> dsimp <;> omega
  right_inv := fun
    | Sum.inl t => by
      dsimp only [Sum.elim_inl]
      split_ifs with h
      · congr 1; apply Fin.ext; dsimp; omega
      · omega
    | Sum.inr t => by
      dsimp only [Sum.elim_inr]
      split_ifs with h
      · omega
      · congr 1; apply Fin.ext; dsimp; omega

/-- Definitional unfolding of `interleaveEquiv`. -/
theorem interleaveEquiv_def (T : ℕ) :
    interleaveEquiv T =
      { toFun := fun k ↦ if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by have := k.isLt; omega⟩
          else Sum.inr ⟨k.val / 2, by have := k.isLt; omega⟩
        invFun := Sum.elim (fun t ↦ ⟨2 * t.val, by omega⟩) (fun t ↦ ⟨2 * t.val + 1, by omega⟩)
        left_inv := (interleaveEquiv T).left_inv
        right_inv := (interleaveEquiv T).right_inv } := rfl

/-- Pointwise evaluation of `interleaveEquiv`. -/
theorem interleaveEquiv_apply (T : ℕ) (k : Fin (2 * T)) :
    interleaveEquiv T k =
      if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by have := k.isLt; omega⟩
      else Sum.inr ⟨k.val / 2, by have := k.isLt; omega⟩ := rfl

/-- Prefix interleaving equivalence for the `2 * t` history $(u_{1:t-1}, y_{1:t-1})$. -/
@[expose] def prefixEvenEquiv {T : ℕ} (t : Fin T) : Fin (2 * t.val) ≃ Fin t.val ⊕ Fin t.val :=
  interleaveEquiv t.val

/-- Prefix interleaving equivalence for the `2 * t + 1` history $(u_{1:t}, y_{1:t-1})$. -/
@[expose] def prefixOddEquiv {T : ℕ} (t : Fin T) :
    Fin (2 * t.val + 1) ≃ Fin (t.val + 1) ⊕ Fin t.val where
  toFun k := if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by have := k.isLt; omega⟩
    else Sum.inr ⟨k.val / 2, by have := k.isLt; omega⟩
  invFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun j ↦ ⟨2 * j.val + 1, by omega⟩)
  left_inv k := by dsimp only; split_ifs with h <;> ext <;> dsimp <;> omega
  right_inv := fun
    | Sum.inl i => by
      dsimp only [Sum.elim_inl]
      split_ifs with h
      · congr 1; apply Fin.ext; dsimp; omega
      · omega
    | Sum.inr j => by
      dsimp only [Sum.elim_inr]
      split_ifs with h
      · omega
      · congr 1; apply Fin.ext; dsimp; omega

/-- Interleaved vector `(u_0, y_0, ..., u_{T-1}, y_{T-1})` from
`x : EuclideanSpace ℝ (Fin T ⊕ Fin T)`. -/
@[expose] def interleaveVec {T : ℕ} (x : EuclideanSpace ℝ (Fin T ⊕ Fin T)) :
    EuclideanSpace ℝ (Fin (2 * T)) :=
  WithLp.toLp 2 fun k ↦ x (interleaveEquiv T k)

/-- Interleaved covariance matrix `S.submatrix (interleaveEquiv T) (interleaveEquiv T)`. -/
@[expose] def interleaveCov {T : ℕ} (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ) :
    Matrix (Fin (2 * T)) (Fin (2 * T)) ℝ :=
  S.submatrix (interleaveEquiv T) (interleaveEquiv T)

lemma posDef_interleaveCov {T : ℕ} {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hS : S.PosDef) : (interleaveCov S).PosDef :=
  hS.submatrix (interleaveEquiv T).injective

/-- Extracts the sequential temporal Gaussian parameters `TemporalJointGaussian T` of a
nondegenerate joint Gaussian distribution `multivariateGaussian m S` via Schur complements. -/
@[expose] noncomputable def temporalJointOfGaussian {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) : TemporalJointGaussian T :=
  let mc := marginalCondOfGaussian (interleaveVec m) (posDef_interleaveCov hS)
  { gainUU := fun t i ↦ mc.gain ⟨2 * t.val, by omega⟩ ((prefixEvenEquiv t).symm (Sum.inl i))
    gainUY := fun t j ↦ mc.gain ⟨2 * t.val, by omega⟩ ((prefixEvenEquiv t).symm (Sum.inr j))
    offsetU := fun t ↦ mc.offset ⟨2 * t.val, by omega⟩
    varU := fun t ↦ mc.condVar ⟨2 * t.val, by omega⟩
    varU_pos := fun t ↦ mc.condVar_pos ⟨2 * t.val, by omega⟩
    gainYU := fun t i ↦ mc.gain ⟨2 * t.val + 1, by omega⟩ ((prefixOddEquiv t).symm (Sum.inl i))
    gainYY := fun t j ↦ mc.gain ⟨2 * t.val + 1, by omega⟩ ((prefixOddEquiv t).symm (Sum.inr j))
    offsetY := fun t ↦ mc.offset ⟨2 * t.val + 1, by omega⟩
    varY := fun t ↦ mc.condVar ⟨2 * t.val + 1, by omega⟩
    varY_pos := fun t ↦ mc.condVar_pos ⟨2 * t.val + 1, by omega⟩ }

/-- Definitional unfolding of `temporalJointOfGaussian`. -/
theorem temporalJointOfGaussian_def {T : ℕ} (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    temporalJointOfGaussian m hS =
      let mc := marginalCondOfGaussian (interleaveVec m) (posDef_interleaveCov hS)
      { gainUU := fun t i ↦ mc.gain ⟨2 * t.val, by omega⟩ ((prefixEvenEquiv t).symm (Sum.inl i))
        gainUY := fun t j ↦ mc.gain ⟨2 * t.val, by omega⟩ ((prefixEvenEquiv t).symm (Sum.inr j))
        offsetU := fun t ↦ mc.offset ⟨2 * t.val, by omega⟩
        varU := fun t ↦ mc.condVar ⟨2 * t.val, by omega⟩
        varU_pos := fun t ↦ mc.condVar_pos ⟨2 * t.val, by omega⟩
        gainYU := fun t i ↦ mc.gain ⟨2 * t.val + 1, by omega⟩ ((prefixOddEquiv t).symm (Sum.inl i))
        gainYY := fun t j ↦ mc.gain ⟨2 * t.val + 1, by omega⟩ ((prefixOddEquiv t).symm (Sum.inr j))
        offsetY := fun t ↦ mc.offset ⟨2 * t.val + 1, by omega⟩
        varY := fun t ↦ mc.condVar ⟨2 * t.val + 1, by omega⟩
        varY_pos := fun t ↦ mc.condVar_pos ⟨2 * t.val + 1, by omega⟩ } := rfl

private def temporalLowerMatrix {T : ℕ} (p : TemporalJointGaussian T) :
    Matrix (Fin (2 * T)) (Fin (2 * T)) ℝ :=
  Matrix.of fun k s ↦
    if hk : k.val % 2 = 0 then
      let t : Fin T := ⟨k.val / 2, by have := k.isLt; omega⟩
      if hs : s.val < 2 * t.val then
        match prefixEvenEquiv t ⟨s.val, hs⟩ with
        | Sum.inl i => p.gainUU t i
        | Sum.inr j => p.gainUY t j
      else 0
    else
      let t : Fin T := ⟨k.val / 2, by have := k.isLt; omega⟩
      if hs : s.val < 2 * t.val + 1 then
        match prefixOddEquiv t ⟨s.val, hs⟩ with
        | Sum.inl i => p.gainYU t i
        | Sum.inr j => p.gainYY t j
      else 0

private lemma temporalLowerMatrix_eq_zero_of_le {T : ℕ} (p : TemporalJointGaussian T)
    (k s : Fin (2 * T)) (hks : k.val ≤ s.val) : temporalLowerMatrix p k s = 0 := by
  dsimp only [temporalLowerMatrix, Matrix.of_apply]
  split_ifs with hk hs1 hs2
  · exfalso
    have h1 : k.val = 2 * (k.val / 2) := by omega
    have h2 : s.val < 2 * (k.val / 2) := hs1
    linarith
  · rfl
  · exfalso
    have h1 : k.val = 2 * (k.val / 2) + 1 := by omega
    have h2 : s.val < 2 * (k.val / 2) + 1 := hs2
    linarith
  · rfl

attribute [local irreducible] temporalLowerMatrix

private def temporalOffsetVec {T : ℕ} (p : TemporalJointGaussian T) :
    EuclideanSpace ℝ (Fin (2 * T)) :=
  WithLp.toLp 2 fun k ↦
    if k.val % 2 = 0 then p.offsetU ⟨k.val / 2, by have := k.isLt; omega⟩
    else p.offsetY ⟨k.val / 2, by have := k.isLt; omega⟩

private def temporalVarVec {T : ℕ} (p : TemporalJointGaussian T) : Fin (2 * T) → ℝ :=
  fun k ↦ if k.val % 2 = 0 then p.varU ⟨k.val / 2, by have := k.isLt; omega⟩
    else p.varY ⟨k.val / 2, by have := k.isLt; omega⟩

private lemma temporalVarVec_pos {T : ℕ} (p : TemporalJointGaussian T) (k : Fin (2 * T)) :
    0 < temporalVarVec p k := by
  simp only [temporalVarVec]; split_ifs
  · exact p.varU_pos _
  · exact p.varY_pos _

private lemma pow_strictlyLower_eq_zero_of_lt {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0) (r : ℕ) (i j : Fin n)
    (hij : i.val < j.val + r) : (L ^ r) i j = 0 := by
  induction r generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply_ne (fun h ↦ by subst h; omega)]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k.val ≤ j.val
    · rw [hL k j hkj, mul_zero]
    · rw [ih i k (by omega), zero_mul]

private def lowerTriangularInv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ r : Fin n, L ^ r.val

private lemma one_sub_mul_lowerTriangularInv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0) : (1 - L) * lowerTriangularInv L = 1 := by
  have hpow : L ^ n = 0 := by ext i j; exact pow_strictlyLower_eq_zero_of_lt hL n i j (by omega)
  rw [lowerTriangularInv, Fin.sum_univ_eq_sum_range, sub_mul, one_mul, Finset.mul_sum]
  have hshift : ∑ r ∈ Finset.range n, L * L ^ r = ∑ r ∈ Finset.range n, L ^ (r + 1) :=
    Finset.sum_congr rfl fun r _ ↦ (pow_succ' L r).symm
  rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun r ↦ L ^ r) n]; simp [hpow]

private lemma lowerTriangularInv_mul_one_sub {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0) : lowerTriangularInv L * (1 - L) = 1 := by
  have hpow : L ^ n = 0 := by ext i j; exact pow_strictlyLower_eq_zero_of_lt hL n i j (by omega)
  rw [lowerTriangularInv, Fin.sum_univ_eq_sum_range, mul_sub, mul_one, Finset.sum_mul]
  have hshift : ∑ r ∈ Finset.range n, L ^ r * L = ∑ r ∈ Finset.range n, L ^ (r + 1) :=
    Finset.sum_congr rfl fun r _ ↦ (pow_succ L r).symm
  rw [hshift, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun r ↦ L ^ r) n]; simp [hpow]

private lemma isUnit_lowerTriangularInv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0) : IsUnit (lowerTriangularInv L) :=
  ⟨⟨lowerTriangularInv L, 1 - L,
    lowerTriangularInv_mul_one_sub hL, one_sub_mul_lowerTriangularInv hL⟩, rfl⟩

private lemma lowerTriangularInv_apply_eq_zero {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0) (i j : Fin n) (hij : i.val < j.val) :
    lowerTriangularInv L i j = 0 := by
  simp only [lowerTriangularInv, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun r _ ↦ pow_strictlyLower_eq_zero_of_lt hL r.val i j (by omega)

private lemma lowerTriangularInv_diag {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i j : Fin n, i.val ≤ j.val → L i j = 0) (i : Fin n) :
    lowerTriangularInv L i i = 1 := by
  simp only [lowerTriangularInv, Matrix.sum_apply]
  rw [Finset.sum_eq_single ⟨0, i.pos⟩]
  · simp
  · intro r _ hr
    exact pow_strictlyLower_eq_zero_of_lt hL r.val i i
      (by have : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr (Fin.ext h); omega)
  · intro h; exact absurd (Finset.mem_univ _) h

attribute [local irreducible] lowerTriangularInv

private lemma posDef_reconstructed_interleaved {T : ℕ} (p : TemporalJointGaussian T) :
    (lowerTriangularInv (temporalLowerMatrix p) * Matrix.diagonal (temporalVarVec p) *
      (lowerTriangularInv (temporalLowerMatrix p))ᵀ).PosDef := by
  have hU := isUnit_lowerTriangularInv (temporalLowerMatrix_eq_zero_of_le p)
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  have hstar : lowerTriangularInv (temporalLowerMatrix p) * Matrix.diagonal (temporalVarVec p) *
      star (lowerTriangularInv (temporalLowerMatrix p)) =
      star (star (lowerTriangularInv (temporalLowerMatrix p))) *
        Matrix.diagonal (temporalVarVec p) *
        star (lowerTriangularInv (temporalLowerMatrix p)) := by rw [star_star]
  rw [hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hU.star).mpr
    (Matrix.PosDef.diagonal (temporalVarVec_pos p))

/-- Reconstructs the joint Gaussian mean vector and positive-definite covariance matrix on
`Fin T ⊕ Fin T` from a `TemporalJointGaussian T` parametrization by solving the lower-triangular
linear system $Z = L Z + c + \mathrm{diag}(\sqrt{v}) \xi$. -/
noncomputable def gaussianOfTemporalJoint {T : ℕ} (p : TemporalJointGaussian T) :
    EuclideanSpace ℝ (Fin T ⊕ Fin T) ×
      {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ // S.PosDef} :=
  let A := lowerTriangularInv (temporalLowerMatrix p)
  let mInt := A.toEuclideanLin (temporalOffsetVec p)
  let SInt := A * Matrix.diagonal (temporalVarVec p) * Aᵀ
  (WithLp.toLp 2 fun x ↦ mInt ((interleaveEquiv T).symm x),
    ⟨SInt.submatrix (interleaveEquiv T).symm (interleaveEquiv T).symm,
      (posDef_reconstructed_interleaved p).submatrix (interleaveEquiv T).symm.injective⟩)

private lemma marginalCondOfGaussian_reconstructed_interleaved {T : ℕ}
    (p : TemporalJointGaussian T) :
    let A := lowerTriangularInv (temporalLowerMatrix p)
    let mInt := A.toEuclideanLin (temporalOffsetVec p)
    let mc := marginalCondOfGaussian mInt (posDef_reconstructed_interleaved p)
    (∀ (k : Fin (2 * T)) (s : Fin k.val),
        mc.gain k s = temporalLowerMatrix p k (Fin.castLE k.isLt.le s)) ∧
      (∀ k : Fin (2 * T), mc.offset k = temporalOffsetVec p k) ∧
      (∀ k : Fin (2 * T), mc.condVar k = temporalVarVec p k) := by
  intro A mInt mc
  let L := temporalLowerMatrix p; let v := temporalVarVec p; let c := temporalOffsetVec p
  let SInt := A * Matrix.diagonal v * Aᵀ
  have hL : ∀ k s : Fin (2 * T), k.val ≤ s.val → L k s = 0 :=
    temporalLowerMatrix_eq_zero_of_le p
  have h1L_SInt : (1 - L) * SInt = Matrix.diagonal v * Aᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, one_sub_mul_lowerTriangularInv hL, Matrix.one_mul]
  have hsum_le_split : ∀ (k : Fin (2 * T)) (f : Fin (2 * T) → ℝ),
      ∑ j : Fin (2 * T), ((if k = j then (1 : ℝ) else 0) - L k j) * f j =
        f k - ∑ s : Fin k.val, L k (Fin.castLE k.isLt.le s) * f (Fin.castLE k.isLt.le s) := by
    intro k f
    have hsub : ∑ j : Fin (2 * T), ((if k = j then (1 : ℝ) else 0) - L k j) * f j =
        ∑ j : Fin (k.val + 1),
          ((if k = Fin.castLE (Nat.succ_le_of_lt k.isLt) j then (1 : ℝ) else 0) -
            L k (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)) *
          f (Fin.castLE (Nat.succ_le_of_lt k.isLt) j) := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (Fin.castLE (Nat.succ_le_of_lt k.isLt))))]
      · rw [Finset.sum_image (fun a _ b _ h ↦
          Fin.castLE_injective (Nat.succ_le_of_lt k.isLt) h)]
      · intro j _ hj
        have hlt : k.val < j.val := Nat.lt_of_not_le fun hle ↦ hj
          (Finset.mem_image.mpr ⟨⟨j.val, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hne : k ≠ j := fun h ↦ by subst h; omega
        simp [hne, hL k j hlt.le]
    rw [hsub, Fin.sum_univ_castSucc]
    have hlast : Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.val) = k := Fin.ext rfl
    rw [hlast, hL k k le_rfl]
    simp only [↓reduceIte, sub_zero, one_mul, Fin.castLE_castSucc]
    have hprev : ∑ s : Fin k.val,
        ((if k = Fin.castLE k.isLt.le s then (1 : ℝ) else 0) -
          L k (Fin.castLE k.isLt.le s)) * f (Fin.castLE k.isLt.le s) =
        -(∑ s : Fin k.val, L k (Fin.castLE k.isLt.le s) * f (Fin.castLE k.isLt.le s)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hne : k ≠ Fin.castLE k.isLt.le s := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    rw [hprev]; ring
  have h1L_entry : ∀ k j : Fin (2 * T),
      SInt k j - ∑ s : Fin k.val, L k (Fin.castLE k.isLt.le s) *
        SInt (Fin.castLE k.isLt.le s) j = v k * A j k := by
    intro k j
    have hkj := congrFun (congrFun h1L_SInt k) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hkj
    rwa [hsum_le_split k (fun s ↦ SInt s j)] at hkj
  have hS_row : ∀ (k : Fin (2 * T)) (b : Fin k.val),
      SInt k (Fin.castLE k.isLt.le b) = ∑ s : Fin k.val,
        L k (Fin.castLE k.isLt.le s) * SInt (Fin.castLE k.isLt.le s) (Fin.castLE k.isLt.le b) := by
    intro k b
    have h := h1L_entry k (Fin.castLE k.isLt.le b)
    have ha0 : A (Fin.castLE k.isLt.le b) k = 0 :=
      lowerTriangularInv_apply_eq_zero hL _ _ (by simp)
    rw [ha0, mul_zero] at h; linarith
  have hgain : ∀ (k : Fin (2 * T)) (s : Fin k.val),
      (marginalCondOfGaussian mInt (posDef_reconstructed_interleaved p)).gain k s =
        L k (Fin.castLE k.isLt.le s) := by
    intro k s
    let S₂₂ := (pfxCov SInt k).submatrix Sum.inr Sum.inr
    have hS₂₂ := posDef_submatrix_inr (posDef_pfxCov (posDef_reconstructed_interleaved p) k)
    have hunit : IsUnit S₂₂.det := isUnit_iff_ne_zero.mpr hS₂₂.det_pos.ne'
    let rowL : Matrix Unit (Fin k.val) ℝ := Matrix.of fun _ j ↦ L k (Fin.castLE k.isLt.le j)
    have h12 : (pfxCov SInt k).submatrix Sum.inl Sum.inr = rowL * S₂₂ := by
      ext _ b; exact hS_row k b
    have hmul : (pfxCov SInt k).submatrix Sum.inl Sum.inr * S₂₂⁻¹ = rowL := by
      rw [h12, Matrix.mul_nonsing_inv_cancel_right _ _ hunit]
    rw [marginalCondOfGaussian_gain]
    exact congrFun (congrFun hmul ()) s
  refine ⟨hgain, fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [mc]; rw [marginalCondOfGaussian_offset]; simp_rw [hgain]
    have hm_eq : (1 - L).toEuclideanLin mInt = c := by
      change ((1 - L).toEuclideanLin.comp A.toEuclideanLin) c = c
      rw [← Matrix.toLpLin_mul, one_sub_mul_lowerTriangularInv hL,
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hmk := congrFun (congrArg WithLp.ofLp hm_eq) k
    rw [toEuclideanLin_ofLp_apply] at hmk
    simp only [Matrix.sub_apply, Matrix.one_apply] at hmk
    rw [← hmk, hsum_le_split k mInt]
  · dsimp only [mc]; rw [marginalCondOfGaussian_condVar]
    let S₂₂ := (pfxCov SInt k).submatrix Sum.inr Sum.inr
    have hS₂₂ := posDef_submatrix_inr (posDef_pfxCov (posDef_reconstructed_interleaved p) k)
    have hunit : IsUnit S₂₂.det := isUnit_iff_ne_zero.mpr hS₂₂.det_pos.ne'
    let rowL : Matrix Unit (Fin k.val) ℝ := Matrix.of fun _ j ↦ L k (Fin.castLE k.isLt.le j)
    have h12 : (pfxCov SInt k).submatrix Sum.inl Sum.inr = rowL * S₂₂ := by
      ext _ b; exact hS_row k b
    change (pfxCov SInt k).gaussianCondCov () () = v k
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂]
    change ((pfxCov SInt k).submatrix Sum.inl Sum.inl -
      (pfxCov SInt k).submatrix Sum.inl Sum.inr * S₂₂⁻¹ *
        (pfxCov SInt k).submatrix Sum.inr Sum.inl) () () = v k
    rw [h12, Matrix.mul_nonsing_inv_cancel_right _ _ hunit, Matrix.sub_apply, Matrix.mul_apply]
    have hdiag := h1L_entry k k
    have ha1 : A k k = 1 := lowerTriangularInv_diag hL k
    rw [ha1, mul_one] at hdiag
    simpa [rowL, pfxCov, pfxIdx] using hdiag

attribute [local semireducible] temporalLowerMatrix

/-- Extracting the `TemporalJointGaussian` parameters from `gaussianOfTemporalJoint p` recovers
`p`. -/
theorem temporalJointOfGaussian_gaussianOfTemporalJoint {T : ℕ} (p : TemporalJointGaussian T) :
    temporalJointOfGaussian (gaussianOfTemporalJoint p).1 (gaussianOfTemporalJoint p).2.2 = p := by
  have hinter_m : interleaveVec (gaussianOfTemporalJoint p).1 =
      (lowerTriangularInv (temporalLowerMatrix p)).toEuclideanLin (temporalOffsetVec p) := by
    ext k; simp [interleaveVec, gaussianOfTemporalJoint]
  have hinter_S : interleaveCov (gaussianOfTemporalJoint p).2.1 =
      lowerTriangularInv (temporalLowerMatrix p) * Matrix.diagonal (temporalVarVec p) *
        (lowerTriangularInv (temporalLowerMatrix p))ᵀ := by
    ext i j; simp [interleaveCov, gaussianOfTemporalJoint]
  have hmc_eq : marginalCondOfGaussian (interleaveVec (gaussianOfTemporalJoint p).1)
      (posDef_interleaveCov (gaussianOfTemporalJoint p).2.2) =
      marginalCondOfGaussian
        ((lowerTriangularInv (temporalLowerMatrix p)).toEuclideanLin (temporalOffsetVec p))
        (posDef_reconstructed_interleaved p) := by
    ext k s <;> simp only [hinter_m, hinter_S]
  obtain ⟨hgain, hoffset, hvar⟩ := marginalCondOfGaussian_reconstructed_interleaved p
  ext t i <;> dsimp [temporalJointOfGaussian] <;> rw [hmc_eq]
  · rw [hgain]
    have ht : (⟨(2 * t.val) / 2,
        by have := (⟨2 * t.val, by omega⟩ : Fin (2 * T)).isLt; omega⟩ : Fin T) = t := by
      ext; change (2 * t.val) / 2 = t.val; omega
    dsimp only [temporalLowerMatrix, prefixEvenEquiv, Matrix.of_apply, Fin.castLE]
    rw [dite_eq_left (show (2 * t.val) % 2 = 0 by omega)]
    refine (congrArg (fun x : Fin T ↦
      if hx : ((interleaveEquiv t.val).symm (Sum.inl i)).val < 2 * x.val then
        match (interleaveEquiv x.val) ⟨((interleaveEquiv t.val).symm (Sum.inl i)).val, hx⟩ with
        | Sum.inl a => p.gainUU x a
        | Sum.inr b => p.gainUY x b
      else 0) ht).trans ?_
    rw [dite_eq_left ((interleaveEquiv t.val).symm (Sum.inl i)).isLt, Equiv.apply_symm_apply]
  · rw [hgain]
    have ht : (⟨(2 * t.val) / 2,
        by have := (⟨2 * t.val, by omega⟩ : Fin (2 * T)).isLt; omega⟩ : Fin T) = t := by
      ext; change (2 * t.val) / 2 = t.val; omega
    dsimp only [temporalLowerMatrix, prefixEvenEquiv, Matrix.of_apply, Fin.castLE]
    rw [dite_eq_left (show (2 * t.val) % 2 = 0 by omega)]
    refine (congrArg (fun x : Fin T ↦
      if hx : ((interleaveEquiv t.val).symm (Sum.inr i)).val < 2 * x.val then
        match (interleaveEquiv x.val) ⟨((interleaveEquiv t.val).symm (Sum.inr i)).val, hx⟩ with
        | Sum.inl a => p.gainUU x a
        | Sum.inr b => p.gainUY x b
      else 0) ht).trans ?_
    rw [dite_eq_left ((interleaveEquiv t.val).symm (Sum.inr i)).isLt, Equiv.apply_symm_apply]
  · rw [hoffset]; simp [temporalOffsetVec]
  · rw [hvar]; simp [temporalVarVec]
  · rw [hgain]
    have ht : (⟨(2 * t.val + 1) / 2,
        by have := (⟨2 * t.val + 1, by omega⟩ : Fin (2 * T)).isLt; omega⟩ : Fin T) = t := by
      ext; change (2 * t.val + 1) / 2 = t.val; omega
    dsimp only [temporalLowerMatrix, prefixOddEquiv, Matrix.of_apply, Fin.castLE]
    rw [dite_eq_right (show ¬ (2 * t.val + 1) % 2 = 0 by omega)]
    refine (congrArg (fun x : Fin T ↦
      if hx : ((interleaveEquiv (t.val + 1)).symm (Sum.inl i)).val < 2 * x.val + 1 then
        match (prefixOddEquiv x) ⟨((interleaveEquiv (t.val + 1)).symm (Sum.inl i)).val, hx⟩ with
        | Sum.inl a => p.gainYU x a
        | Sum.inr b => p.gainYY x b
      else 0) ht).trans ?_
    rw [dite_eq_left (show ((interleaveEquiv (t.val + 1)).symm (Sum.inl i)).val < 2 * t.val + 1 by
      simp [interleaveEquiv]; omega)]
    simp [prefixOddEquiv, interleaveEquiv]
  · rw [hgain]
    have ht : (⟨(2 * t.val + 1) / 2,
        by have := (⟨2 * t.val + 1, by omega⟩ : Fin (2 * T)).isLt; omega⟩ : Fin T) = t := by
      ext; change (2 * t.val + 1) / 2 = t.val; omega
    dsimp only [temporalLowerMatrix, prefixOddEquiv, Matrix.of_apply, Fin.castLE]
    rw [dite_eq_right (show ¬ (2 * t.val + 1) % 2 = 0 by omega)]
    refine (congrArg (fun x : Fin T ↦
      if hx : ((interleaveEquiv (t.val + 1)).symm (Sum.inr (Fin.castSucc i))).val <
          2 * x.val + 1 then
        match (prefixOddEquiv x)
            ⟨((interleaveEquiv (t.val + 1)).symm (Sum.inr (Fin.castSucc i))).val, hx⟩ with
        | Sum.inl a => p.gainYU x a
        | Sum.inr b => p.gainYY x b
      else 0) ht).trans ?_
    rw [dite_eq_left
      (show ((interleaveEquiv (t.val + 1)).symm (Sum.inr (Fin.castSucc i))).val <
          2 * t.val + 1 by
        simp [interleaveEquiv])]
    suffices h : p.gainYY t ⟨(2 * i.val + 1) / 2, by omega⟩ = p.gainYY t i by
      simpa [prefixOddEquiv, interleaveEquiv] using h
    congr 1; ext; change (2 * i.val + 1) / 2 = i.val; omega
  · rw [hoffset]
    have hd : (2 * t.val + 1) / 2 = t.val := by omega
    simp [temporalOffsetVec, hd]
  · rw [hvar]
    have hd : (2 * t.val + 1) / 2 = t.val := by omega
    simp [temporalVarVec, hd]

lemma marginalCondOfGaussian_injective {n : ℕ}
    {m₁ m₂ : EuclideanSpace ℝ (Fin n)} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (h : marginalCondOfGaussian m₁ hS₁ = marginalCondOfGaussian m₂ hS₂) :
    m₁ = m₂ ∧ S₁ = S₂ := by
  have hstrong : ∀ k : ℕ, (∀ i : Fin n, i.val < k → m₁ i = m₂ i) ∧
      (∀ i j : Fin n, i.val < k → j.val < k → S₁ i j = S₂ i j) := by
    intro k; induction k with
    | zero => exact ⟨fun _ hi ↦ by omega, fun _ _ hi _ ↦ by omega⟩
    | succ k ih =>
      obtain ⟨ihm, ihS⟩ := ih
      by_cases hk : k < n
      · let tk : Fin n := ⟨k, hk⟩
        have hsub22 : (pfxCov S₁ tk).submatrix Sum.inr Sum.inr =
            (pfxCov S₂ tk).submatrix Sum.inr Sum.inr := by ext a b; exact ihS _ _ a.isLt b.isLt
        have hS₂₂_1 := posDef_submatrix_inr (posDef_pfxCov hS₁ tk)
        have hS₂₂_2 := posDef_submatrix_inr (posDef_pfxCov hS₂ tk)
        have hunit : IsUnit ((pfxCov S₁ tk).submatrix Sum.inr Sum.inr).det :=
          isUnit_iff_ne_zero.mpr hS₂₂_1.det_pos.ne'
        have hgain_k := congrFun (congrArg MarginalCondGaussian.gain h) tk
        have h12_eq : (pfxCov S₁ tk).submatrix Sum.inl Sum.inr =
            (pfxCov S₂ tk).submatrix Sum.inl Sum.inr := by
          have hmul : (pfxCov S₁ tk).submatrix Sum.inl Sum.inr *
              ((pfxCov S₁ tk).submatrix Sum.inr Sum.inr)⁻¹ =
              (pfxCov S₂ tk).submatrix Sum.inl Sum.inr *
              ((pfxCov S₂ tk).submatrix Sum.inr Sum.inr)⁻¹ := by
            ext _ s
            have hs := congrFun hgain_k s
            rwa [marginalCondOfGaussian_gain, marginalCondOfGaussian_gain] at hs
          rw [← hsub22] at hmul
          have hinv1 : ((pfxCov S₁ tk).submatrix Sum.inr Sum.inr)⁻¹ *
              (pfxCov S₁ tk).submatrix Sum.inr Sum.inr = (1 : Matrix (Fin k) (Fin k) ℝ) :=
            Matrix.nonsing_inv_mul _ hunit
          have h1m : ∀ M : Matrix Unit (Fin k) ℝ, M * (1 : Matrix (Fin k) (Fin k) ℝ) = M :=
            fun M ↦ Matrix.mul_one M
          calc (pfxCov S₁ tk).submatrix Sum.inl Sum.inr
              = (pfxCov S₁ tk).submatrix Sum.inl Sum.inr *
                  (1 : Matrix (Fin k) (Fin k) ℝ) := (h1m _).symm
            _ = (pfxCov S₁ tk).submatrix Sum.inl Sum.inr *
                  (((pfxCov S₁ tk).submatrix Sum.inr Sum.inr)⁻¹ *
                    (pfxCov S₁ tk).submatrix Sum.inr Sum.inr) := by rw [hinv1]
            _ = ((pfxCov S₁ tk).submatrix Sum.inl Sum.inr *
                  ((pfxCov S₁ tk).submatrix Sum.inr Sum.inr)⁻¹) *
                  (pfxCov S₁ tk).submatrix Sum.inr Sum.inr := (Matrix.mul_assoc _ _ _).symm
            _ = ((pfxCov S₂ tk).submatrix Sum.inl Sum.inr *
                  ((pfxCov S₁ tk).submatrix Sum.inr Sum.inr)⁻¹) *
                  (pfxCov S₁ tk).submatrix Sum.inr Sum.inr := by rw [hmul]
            _ = (pfxCov S₂ tk).submatrix Sum.inl Sum.inr *
                  (((pfxCov S₁ tk).submatrix Sum.inr Sum.inr)⁻¹ *
                    (pfxCov S₁ tk).submatrix Sum.inr Sum.inr) := Matrix.mul_assoc _ _ _
            _ = (pfxCov S₂ tk).submatrix Sum.inl Sum.inr *
                  (1 : Matrix (Fin k) (Fin k) ℝ) := by rw [hinv1]
            _ = (pfxCov S₂ tk).submatrix Sum.inl Sum.inr := h1m _
        have hrow_k : ∀ s : Fin k, S₁ tk (Fin.castLE hk.le s) = S₂ tk (Fin.castLE hk.le s) :=
          fun s ↦ congrFun (congrFun h12_eq ()) s
        have hvar_k := congrFun (congrArg MarginalCondGaussian.condVar h) tk
        have h21_eq : (pfxCov S₁ tk).submatrix Sum.inr Sum.inl =
            (pfxCov S₂ tk).submatrix Sum.inr Sum.inl := by
          ext s _
          simpa [pfxCov, pfxIdx, ← hS₁.isHermitian.apply (Fin.castLE hk.le s) tk,
            ← hS₂.isHermitian.apply (Fin.castLE hk.le s) tk] using hrow_k s
        have hdiag_k : S₁ tk tk = S₂ tk tk := by
          rw [marginalCondOfGaussian_condVar, marginalCondOfGaussian_condVar] at hvar_k
          change (pfxCov S₁ tk).gaussianCondCov () () =
            (pfxCov S₂ tk).gaussianCondCov () () at hvar_k
          rw [Matrix.gaussianCondCov_of_posDef hS₂₂_1,
            Matrix.gaussianCondCov_of_posDef hS₂₂_2, ← hsub22, h12_eq, h21_eq] at hvar_k
          simpa [pfxCov, pfxIdx] using hvar_k
        have hoff_k := congrFun (congrArg MarginalCondGaussian.offset h) tk
        rw [marginalCondOfGaussian_offset, marginalCondOfGaussian_offset] at hoff_k
        have hsum_m : ∑ s : Fin k, (marginalCondOfGaussian m₁ hS₁).gain tk s *
            m₁ (Fin.castLE hk.le s) =
            ∑ s : Fin k, (marginalCondOfGaussian m₂ hS₂).gain tk s *
              m₂ (Fin.castLE hk.le s) :=
          Finset.sum_congr rfl fun s _ ↦ by rw [congrFun hgain_k s, ihm _ s.isLt]
        have hmk : m₁ tk = m₂ tk := by linarith
        refine ⟨fun i hi ↦ ?_, fun i j hi hj ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact ihm i hlt
          · have hit : i = tk := Fin.ext heq; rw [hit]; exact hmk
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlti | heqi <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | heqj
          · exact ihS i j hlti hltj
          · have hjt : j = tk := Fin.ext heqj
            rw [hjt, ← hS₁.isHermitian.apply i tk, ← hS₂.isHermitian.apply i tk]
            simpa using hrow_k ⟨i.val, hlti⟩
          · have hit : i = tk := Fin.ext heqi; rw [hit]; simpa using hrow_k ⟨j.val, hltj⟩
          · have hit : i = tk := Fin.ext heqi; have hjt : j = tk := Fin.ext heqj
            rw [hit, hjt]; exact hdiag_k
      · exact ⟨fun i hi ↦ ihm i (by omega), fun i j hi hj ↦ ihS i j (by omega) (by omega)⟩
  obtain ⟨hm_all, hS_all⟩ := hstrong n
  refine ⟨?_, ?_⟩
  · ext i; exact hm_all i i.isLt
  · ext i j; exact hS_all i j i.isLt j.isLt

/-- Reconstructing joint Gaussian parameters from `temporalJointOfGaussian m hS` recovers
`(m, S)`. -/
theorem gaussianOfTemporalJoint_temporalJointOfGaussian {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef) :
    (gaussianOfTemporalJoint (temporalJointOfGaussian m hS)).1 = m ∧
      (gaussianOfTemporalJoint (temporalJointOfGaussian m hS)).2.1 = S := by
  have htp := temporalJointOfGaussian_gaussianOfTemporalJoint (temporalJointOfGaussian m hS)
  have hmc : marginalCondOfGaussian
      (interleaveVec (gaussianOfTemporalJoint (temporalJointOfGaussian m hS)).1)
      (posDef_interleaveCov (gaussianOfTemporalJoint (temporalJointOfGaussian m hS)).2.2) =
      marginalCondOfGaussian (interleaveVec m) (posDef_interleaveCov hS) := by
    ext k s
    · rcases k with ⟨k_val, hk_lt⟩
      obtain ⟨t_val, rfl | rfl⟩ : ∃ t_val, k_val = 2 * t_val ∨ k_val = 2 * t_val + 1 :=
        ⟨k_val / 2, by omega⟩
      · let t : Fin T := ⟨t_val, by omega⟩
        cases hs : prefixEvenEquiv t s with
        | inl i => rw [(Equiv.eq_symm_apply _).mpr hs]
                   exact congrFun (congrFun (congrArg TemporalJointGaussian.gainUU htp) t) i
        | inr j => rw [(Equiv.eq_symm_apply _).mpr hs]
                   exact congrFun (congrFun (congrArg TemporalJointGaussian.gainUY htp) t) j
      · let t : Fin T := ⟨t_val, by omega⟩
        cases hs : prefixOddEquiv t s with
        | inl i => rw [(Equiv.eq_symm_apply _).mpr hs]
                   exact congrFun (congrFun (congrArg TemporalJointGaussian.gainYU htp) t) i
        | inr j => rw [(Equiv.eq_symm_apply _).mpr hs]
                   exact congrFun (congrFun (congrArg TemporalJointGaussian.gainYY htp) t) j
    · rcases k with ⟨k_val, hk_lt⟩
      obtain ⟨t_val, rfl | rfl⟩ : ∃ t_val, k_val = 2 * t_val ∨ k_val = 2 * t_val + 1 :=
        ⟨k_val / 2, by omega⟩
      · exact congrFun (congrArg TemporalJointGaussian.offsetU htp) ⟨t_val, by omega⟩
      · exact congrFun (congrArg TemporalJointGaussian.offsetY htp) ⟨t_val, by omega⟩
    · rcases k with ⟨k_val, hk_lt⟩
      obtain ⟨t_val, rfl | rfl⟩ : ∃ t_val, k_val = 2 * t_val ∨ k_val = 2 * t_val + 1 :=
        ⟨k_val / 2, by omega⟩
      · exact congrFun (congrArg TemporalJointGaussian.varU htp) ⟨t_val, by omega⟩
      · exact congrFun (congrArg TemporalJointGaussian.varY htp) ⟨t_val, by omega⟩
  obtain ⟨hm_eq, hS_eq⟩ := marginalCondOfGaussian_injective
    (posDef_interleaveCov (gaussianOfTemporalJoint (temporalJointOfGaussian m hS)).2.2)
    (posDef_interleaveCov hS) hmc
  refine ⟨?_, ?_⟩
  · ext x; simpa [interleaveVec] using
      congrFun (congrArg WithLp.ofLp hm_eq) ((interleaveEquiv T).symm x)
  · ext i j; simpa [interleaveCov] using
      congrFun (congrFun hS_eq ((interleaveEquiv T).symm i)) ((interleaveEquiv T).symm j)

private lemma continuous_multivariateGaussianPDFReal {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (S₀ : Matrix ι' ι' ℝ) :
    Continuous fun r : EuclideanSpace ℝ ι' × EuclideanSpace ℝ ι' ↦
      multivariateGaussianPDFReal r.1 S₀ r.2 := by
  simp only [multivariateGaussianPDFReal_def]
  have hlin : Continuous fun w : EuclideanSpace ℝ ι' ↦ S₀⁻¹.toEuclideanLin w :=
    S₀⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  fun_prop

private lemma multivariateGaussianPDFReal_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x =
      multivariateGaussianPDFReal (WithLp.toLp 2 (fun k ↦ m (e k))) (S.submatrix e e)
        (WithLp.toLp 2 (fun k ↦ x (e k))) := by
  let L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
  have hL_apply (z : EuclideanSpace ℝ ι) : L z = WithLp.toLp 2 fun k ↦ z (e k) := by
    ext k; simp [L, Equiv.piCongrLeft'_apply]
  have hS' : (S.submatrix e e).PosDef := hS.submatrix e.injective
  let p : EuclideanSpace ℝ κ → ℝ := fun y ↦ multivariateGaussianPDFReal m S (L.symm y)
  let q : EuclideanSpace ℝ κ → ℝ := fun y ↦ multivariateGaussianPDFReal (L m) (S.submatrix e e) y
  have hmeas :
      (volume : Measure (EuclideanSpace ℝ κ)).withDensity (fun y ↦ ENNReal.ofReal (p y)) =
        (volume : Measure (EuclideanSpace ℝ κ)).withDensity (fun y ↦ ENNReal.ofReal (q y)) := by
    calc (volume : Measure (EuclideanSpace ℝ κ)).withDensity (fun y ↦ ENNReal.ofReal (p y))
        = (volume.map L).withDensity (fun y ↦ multivariateGaussianPDF m S (L.symm y)) := by
          rw [L.measurePreserving.map_eq]; simp only [p, multivariateGaussianPDF_def]
      _ = (volume.withDensity (multivariateGaussianPDF m S)).map
            L.toHomeomorph.toMeasurableEquiv :=
          (MeasurableEquiv.map_withDensity L.toHomeomorph.toMeasurableEquiv volume
            (multivariateGaussianPDF m S)).symm
      _ = (multivariateGaussian m S).map L := by rw [← multivariateGaussian_eq_withDensity hS]; rfl
      _ = multivariateGaussian (L m) (S.submatrix e e) := by
          simpa only [← hL_apply] using map_comp_multivariateGaussian m hS.posSemidef e
      _ = (volume : Measure (EuclideanSpace ℝ κ)).withDensity (fun y ↦ ENNReal.ofReal (q y)) := by
          rw [multivariateGaussian_eq_withDensity hS']; simp only [q, multivariateGaussianPDF_def]
  have hpq := continuous_eq_of_withDensity_ofReal_eq
    ((continuous_multivariateGaussianPDFReal S).comp (continuous_const.prodMk L.symm.continuous))
    ((continuous_multivariateGaussianPDFReal (S.submatrix e e)).comp
      (continuous_const.prodMk continuous_id))
    (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)
    (fun _ ↦ multivariateGaussianPDFReal_nonneg _ _ _) hmeas
  have h := congrFun hpq (L x); dsimp only [p, q, Function.comp_apply, id_eq] at h
  rwa [L.symm_apply_apply, hL_apply, hL_apply] at h

/-- Step-$t$ conditional Gaussian density $p(u_t \mid u_{1:t-1}, y_{1:t-1})$. -/
@[expose] def stepUPDF {T : ℕ} (p : TemporalJointGaussian T) (t : Fin T)
    (u : PathSpace T) (y : PathSpace T) : ℝ :=
  gaussianPDFReal
    ((∑ i : Fin t.val, p.gainUU t i * u (Fin.castLE t.isLt.le i)) +
      (∑ j : Fin t.val, p.gainUY t j * y (Fin.castLE t.isLt.le j)) + p.offsetU t)
    ⟨p.varU t, (p.varU_pos t).le⟩ (u t)

/-- Step-$t$ conditional Gaussian density $p(y_t \mid u_{1:t}, y_{1:t-1})$. -/
@[expose] def stepYPDF {T : ℕ} (p : TemporalJointGaussian T) (t : Fin T)
    (u : PathSpace T) (y : PathSpace T) : ℝ :=
  gaussianPDFReal
    ((∑ i : Fin (t.val + 1), p.gainYU t i * u (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
      (∑ j : Fin t.val, p.gainYY t j * y (Fin.castLE t.isLt.le j)) + p.offsetY t)
    ⟨p.varY t, (p.varY_pos t).le⟩ (y t)

theorem stepUPDF_def {T : ℕ} (p : TemporalJointGaussian T) (t : Fin T)
    (u : PathSpace T) (y : PathSpace T) :
    stepUPDF p t u y = gaussianPDFReal
      ((∑ i : Fin t.val, p.gainUU t i * u (Fin.castLE t.isLt.le i)) +
        (∑ j : Fin t.val, p.gainUY t j * y (Fin.castLE t.isLt.le j)) + p.offsetU t)
      ⟨p.varU t, (p.varU_pos t).le⟩ (u t) := rfl

theorem stepYPDF_def {T : ℕ} (p : TemporalJointGaussian T) (t : Fin T)
    (u : PathSpace T) (y : PathSpace T) :
    stepYPDF p t u y = gaussianPDFReal
      ((∑ i : Fin (t.val + 1), p.gainYU t i * u (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
        (∑ j : Fin t.val, p.gainYY t j * y (Fin.castLE t.isLt.le j)) + p.offsetY t)
      ⟨p.varY t, (p.varY_pos t).le⟩ (y t) := rfl

/-- **Sequential joint Gaussian density factorization**: `multivariateGaussianPDFReal m S z`
factors everywhere into the temporal product of the univariate conditional densities of $U_t$ given
$(U_{1:t-1}, Y_{1:t-1})$ and $Y_t$ given $(U_{1:t}, Y_{1:t-1})$. -/
theorem multivariateGaussianPDFReal_eq_prod_temporalJoint {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ (Fin T ⊕ Fin T)) :
    multivariateGaussianPDFReal m S z =
      ∏ t : Fin T,
        gaussianPDFReal
          ((∑ i : Fin t.val, (temporalJointOfGaussian m hS).gainUU t i *
              (EuclideanSpace.sumEquivProd z).1 (Fin.castLE t.isLt.le i)) +
            (∑ j : Fin t.val, (temporalJointOfGaussian m hS).gainUY t j *
              (EuclideanSpace.sumEquivProd z).2 (Fin.castLE t.isLt.le j)) +
            (temporalJointOfGaussian m hS).offsetU t)
          ⟨(temporalJointOfGaussian m hS).varU t,
            ((temporalJointOfGaussian m hS).varU_pos t).le⟩
          ((EuclideanSpace.sumEquivProd z).1 t) *
        gaussianPDFReal
          ((∑ i : Fin (t.val + 1), (temporalJointOfGaussian m hS).gainYU t i *
              (EuclideanSpace.sumEquivProd z).1
                (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
            (∑ j : Fin t.val, (temporalJointOfGaussian m hS).gainYY t j *
              (EuclideanSpace.sumEquivProd z).2 (Fin.castLE t.isLt.le j)) +
            (temporalJointOfGaussian m hS).offsetY t)
          ⟨(temporalJointOfGaussian m hS).varY t,
            ((temporalJointOfGaussian m hS).varY_pos t).le⟩
          ((EuclideanSpace.sumEquivProd z).2 t) := by
  let mInt := interleaveVec m; let SInt := interleaveCov S
  have hSInt := posDef_interleaveCov hS; let zInt := interleaveVec z
  rw [multivariateGaussianPDFReal_reindex (interleaveEquiv T) m hS z]
  change multivariateGaussianPDFReal mInt SInt zInt = _
  rw [multivariateGaussianPDFReal_eq_prod_marginalCond mInt hSInt zInt,
    ← Equiv.prod_comp (interleaveEquiv T).symm, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hinl : (interleaveEquiv T).symm (Sum.inl t) = ⟨2 * t.val, by omega⟩ := rfl
  have hinr : (interleaveEquiv T).symm (Sum.inr t) = ⟨2 * t.val + 1, by omega⟩ := rfl
  rw [hinl, hinr]; congr 1
  · have hdt : (2 * t.val) / 2 = t.val := by omega
    have hmean : (∑ s : Fin (2 * t.val),
        (marginalCondOfGaussian mInt hSInt).gain ⟨2 * t.val, by omega⟩ s *
          zInt (Fin.castLE (by omega) s)) +
        (marginalCondOfGaussian mInt hSInt).offset ⟨2 * t.val, by omega⟩ =
        (∑ i : Fin t.val, (temporalJointOfGaussian m hS).gainUU t i *
          (EuclideanSpace.sumEquivProd z).1 (Fin.castLE t.isLt.le i)) +
        (∑ j : Fin t.val, (temporalJointOfGaussian m hS).gainUY t j *
          (EuclideanSpace.sumEquivProd z).2 (Fin.castLE t.isLt.le j)) +
        (temporalJointOfGaussian m hS).offsetU t := by
      rw [← Equiv.sum_comp (prefixEvenEquiv t).symm, Fintype.sum_sum_type]; congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd : (2 * i.val) / 2 = i.val := by omega
        simp [mInt, temporalJointOfGaussian, zInt, interleaveVec, prefixEvenEquiv, interleaveEquiv,
          hd, Fin.castLE]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hd : (2 * j.val + 1) / 2 = j.val := by omega
        simp [mInt, temporalJointOfGaussian, zInt, interleaveVec, prefixEvenEquiv, interleaveEquiv,
          hd, Fin.castLE]
    rw [hmean]; congr 1; simp [zInt, interleaveVec, interleaveEquiv, hdt]
  · have hd : (2 * t.val + 1) / 2 = t.val := by omega
    have hmean : (∑ s : Fin (2 * t.val + 1),
        (marginalCondOfGaussian mInt hSInt).gain ⟨2 * t.val + 1, by omega⟩ s *
          zInt (Fin.castLE (by omega) s)) +
        (marginalCondOfGaussian mInt hSInt).offset ⟨2 * t.val + 1, by omega⟩ =
        (∑ i : Fin (t.val + 1), (temporalJointOfGaussian m hS).gainYU t i *
          (EuclideanSpace.sumEquivProd z).1 (Fin.castLE (Nat.succ_le_of_lt t.isLt) i)) +
        (∑ j : Fin t.val, (temporalJointOfGaussian m hS).gainYY t j *
          (EuclideanSpace.sumEquivProd z).2 (Fin.castLE t.isLt.le j)) +
        (temporalJointOfGaussian m hS).offsetY t := by
      rw [← Equiv.sum_comp (prefixOddEquiv t).symm, Fintype.sum_sum_type]; congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hd' : (2 * i.val) / 2 = i.val := by omega
        simp [mInt, temporalJointOfGaussian, zInt, interleaveVec, prefixOddEquiv, interleaveEquiv,
          hd', Fin.castLE]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hd' : (2 * j.val + 1) / 2 = j.val := by omega
        simp [mInt, temporalJointOfGaussian, zInt, interleaveVec, prefixOddEquiv, interleaveEquiv,
          hd', Fin.castLE]
    rw [hmean]; congr 1; simp [zInt, interleaveVec, interleaveEquiv, hd]

/-- Index map selecting $(u_t, u_{1:t-1}, y_{1:t-1})$ inside `Fin T ⊕ Fin T`. -/
@[expose] def stepUFullIdx {T : ℕ} (t : Fin T) :
    Unit ⊕ (Fin t.val ⊕ Fin t.val) → Fin T ⊕ Fin T :=
  Sum.elim (fun _ ↦ Sum.inl t) (Sum.map (Fin.castLE t.isLt.le) (Fin.castLE t.isLt.le))

lemma stepUFullIdx_injective {T : ℕ} (t : Fin T) :
    Function.Injective (stepUFullIdx t) := by
  rintro (_ | (i₁ | j₁)) (_ | (i₂ | j₂)) h <;>
    simp only [stepUFullIdx, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_castLE, reduceCtorEq] at h
  · rfl
  · omega
  · omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext h)
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h)

lemma stepU_cond_eq_marginal_of_gainUY_zero {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (hgain : (temporalJointOfGaussian m hS).gainUY = 0) (t : Fin T) :
    let mFull : EuclideanSpace ℝ (Unit ⊕ (Fin t.val ⊕ Fin t.val)) :=
      WithLp.toLp 2 fun a ↦ m (stepUFullIdx t a)
    let SFull := S.submatrix (stepUFullIdx t) (stepUFullIdx t)
    let mU := (EuclideanSpace.sumEquivProd m).1
    let SU := S.submatrix Sum.inl Sum.inl
    (∀ p : PathSpace t.val × PathSpace t.val,
      mFull.gaussianCondKernel SFull (EuclideanSpace.sumEquivProd.symm p) =
        (pfxVec mU t).gaussianCondKernel (pfxCov SU t) p.1) ∧
    (∀ i : Fin t.val,
      (marginalCondOfGaussian mU (posDef_submatrix_inl hS)).gain t i =
        (temporalJointOfGaussian m hS).gainUU t i) ∧
    (marginalCondOfGaussian mU (posDef_submatrix_inl hS)).offset t =
      (temporalJointOfGaussian m hS).offsetU t ∧
    (marginalCondOfGaussian mU (posDef_submatrix_inl hS)).condVar t =
      (temporalJointOfGaussian m hS).varU t := by
  intro mFull SFull mU SU
  have hSFull := hS.submatrix (stepUFullIdx_injective t)
  have hSFull₂₂ := posDef_submatrix_inr hSFull
  have hunit_full : IsUnit (SFull.submatrix Sum.inr Sum.inr).det :=
    isUnit_iff_ne_zero.mpr hSFull₂₂.det_pos.ne'
  have hSU := posDef_submatrix_inl hS
  have hSU₂₂ := posDef_submatrix_inr (posDef_pfxCov hSU t)
  have hunit_U : IsUnit ((pfxCov SU t).submatrix Sum.inr Sum.inr).det :=
    isUnit_iff_ne_zero.mpr hSU₂₂.det_pos.ne'
  let ePast := prefixEvenEquiv t
  let eFull : Unit ⊕ Fin (2 * t.val) ≃ Unit ⊕ (Fin t.val ⊕ Fin t.val) :=
    Equiv.sumCongr (Equiv.refl Unit) ePast
  let tk2 : Fin (2 * T) := ⟨2 * t.val, by omega⟩
  have hmap_idx : ∀ a : Unit ⊕ (Fin t.val ⊕ Fin t.val),
      interleaveEquiv T (pfxIdx tk2 (eFull.symm a)) = stepUFullIdx t a := by
    rintro (_ | (i | j))
    · simp only [pfxIdx, eFull, ePast, prefixEvenEquiv, interleaveEquiv, stepUFullIdx, tk2,
        Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Sum.map_inl, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Sum.elim_inl]
      split_ifs with h
      · congr 1; apply Fin.ext; dsimp; omega
      · omega
    · simp only [pfxIdx, eFull, ePast, prefixEvenEquiv, interleaveEquiv, stepUFullIdx, tk2,
        Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Sum.map_inr, Sum.map_inl, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr, Fin.val_castLE]
      split_ifs with h
      · congr 1; apply Fin.ext; dsimp; omega
      · omega
    · simp only [pfxIdx, eFull, ePast, prefixEvenEquiv, interleaveEquiv, stepUFullIdx, tk2,
        Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Sum.map_inr, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_castLE]
      split_ifs with h
      · omega
      · congr 1; apply Fin.ext; dsimp; omega
  have hprefix_cov : (pfxCov (interleaveCov S) tk2).submatrix eFull.symm eFull.symm = SFull := by
    ext a b
    simp only [Matrix.submatrix_apply, pfxCov, interleaveCov, SFull]
    rw [hmap_idx a, hmap_idx b]
  have hPref₂₂ := posDef_submatrix_inr (posDef_pfxCov (posDef_interleaveCov hS) tk2)
  have hePast_sub : (pfxCov (interleaveCov S) tk2).submatrix Sum.inr Sum.inr =
      (SFull.submatrix Sum.inr Sum.inr).submatrix ePast ePast := by
    ext a b; simpa [eFull] using congrFun (congrFun hprefix_cov (Sum.inr (ePast a)))
      (Sum.inr (ePast b))
  have hinv_ePast : ((pfxCov (interleaveCov S) tk2).submatrix Sum.inr Sum.inr)⁻¹ =
      ((SFull.submatrix Sum.inr Sum.inr)⁻¹).submatrix ePast ePast := by
    refine Matrix.inv_eq_right_inv ?_
    have hsub1 : (1 : Matrix (Fin t.val ⊕ Fin t.val) (Fin t.val ⊕ Fin t.val) ℝ).submatrix
        ePast ePast = 1 := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, ePast.injective.eq_iff]
    rw [hePast_sub, ← Matrix.submatrix_mul _ _ _ _ _ ePast.bijective,
      Matrix.mul_nonsing_inv _ hunit_full, hsub1]
  have hgainUY_t := congrFun hgain t
  have h12_match : ∀ c : Fin t.val ⊕ Fin t.val,
      (SFull.submatrix Sum.inl Sum.inr) () c =
        ((pfxCov (interleaveCov S) tk2).submatrix Sum.inl Sum.inr) () (ePast.symm c) := fun c ↦ by
    simpa [eFull] using (congrFun (congrFun hprefix_cov (Sum.inl ())) (Sum.inr c)).symm
  have hreg_entry : ∀ c : Fin t.val ⊕ Fin t.val,
      (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹) () c =
        (marginalCondOfGaussian (interleaveVec m) (posDef_interleaveCov hS)).gain tk2
          (ePast.symm c) := by
    intro c
    rw [Matrix.mul_apply, ← Equiv.sum_comp ePast, marginalCondOfGaussian_gain,
      Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h12_match (ePast k), Equiv.symm_apply_apply]
    have hinv_k := congrFun (congrFun hinv_ePast k) (ePast.symm c)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at hinv_k
    change ((pfxCov (interleaveCov S) tk2).submatrix Sum.inl Sum.inr) () k *
        (SFull.submatrix Sum.inr Sum.inr)⁻¹ (ePast k) c =
      ((pfxCov (interleaveCov S) tk2).submatrix Sum.inl Sum.inr) () k *
        ((pfxCov (interleaveCov S) tk2).submatrix Sum.inr Sum.inr)⁻¹ k (ePast.symm c)
    rw [hinv_k]
  have hreg_block :
      (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹) () =
        Sum.elim ((temporalJointOfGaussian m hS).gainUU t) 0 := by
    ext (i | j)
    · exact hreg_entry (Sum.inl i)
    · rw [hreg_entry (Sum.inr j)]
      exact congrFun hgainUY_t j
  have hcov_UU : (pfxCov SU t).submatrix Sum.inl Sum.inr =
      (Matrix.of fun _ i ↦ (temporalJointOfGaussian m hS).gainUU t i) *
        ((pfxCov SU t).submatrix Sum.inr Sum.inr) := by
    have hreg_mul : (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹) *
        (SFull.submatrix Sum.inr Sum.inr) = SFull.submatrix Sum.inl Sum.inr := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit_full, Matrix.mul_one]
    ext _ b
    cases ‹Unit›
    change (pfxCov SU t).submatrix Sum.inl Sum.inr () b =
      ((Matrix.of fun _ i ↦ (temporalJointOfGaussian m hS).gainUU t i) *
        ((pfxCov SU t).submatrix Sum.inr Sum.inr)) () b
    have hb := congrFun (congrFun hreg_mul ()) (Sum.inl b)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hb
    have hri : ∀ a : Fin t.val,
        (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inl a) =
          (temporalJointOfGaussian m hS).gainUU t a := fun a ↦ by rw [hreg_block]; rfl
    have hrc : ∀ c : Fin t.val,
        (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inr c) =
          0 :=
      fun c ↦ by rw [hreg_block]; rfl
    simp_rw [hri, hrc, zero_mul, Finset.sum_const_zero, add_zero] at hb; exact hb.symm
  have hreg_U : ((pfxCov SU t).submatrix Sum.inl Sum.inr *
      ((pfxCov SU t).submatrix Sum.inr Sum.inr)⁻¹) () =
      (temporalJointOfGaussian m hS).gainUU t := by
    rw [hcov_UU, Matrix.mul_nonsing_inv_cancel_right _ _ hunit_U]; ext i; rfl
  have hvar_eq : SFull.gaussianCondCov () () = (pfxCov SU t).gaussianCondCov () () := by
    rw [Matrix.gaussianCondCov_of_posDef hSFull₂₂, Matrix.gaussianCondCov_of_posDef hSU₂₂]
    change SFull (Sum.inl ()) (Sum.inl ()) -
      (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹ *
        SFull.submatrix Sum.inr Sum.inl) () () =
      (pfxCov SU t) (Sum.inl ()) (Sum.inl ()) -
      ((pfxCov SU t).submatrix Sum.inl Sum.inr *
        ((pfxCov SU t).submatrix Sum.inr Sum.inr)⁻¹ *
        (pfxCov SU t).submatrix Sum.inr Sum.inl) () ()
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]; congr 1
    have hri : ∀ a : Fin t.val,
        (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inl a) =
          ((pfxCov SU t).submatrix Sum.inl Sum.inr *
            ((pfxCov SU t).submatrix Sum.inr Sum.inr)⁻¹) () a := fun a ↦ by
      rw [hreg_block, hreg_U]; rfl
    have hrc : ∀ c : Fin t.val,
        (SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹) () (Sum.inr c) =
          0 :=
      fun c ↦ by rw [hreg_block]; rfl
    simp_rw [hri, hrc, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  have hvar_inter : (temporalJointOfGaussian m hS).varU t = SFull.gaussianCondCov () () := by
    change (marginalCondOfGaussian (interleaveVec m) (posDef_interleaveCov hS)).condVar tk2 = _
    rw [marginalCondOfGaussian_condVar]
    change (pfxCov (interleaveCov S) tk2).gaussianCondCov () () = SFull.gaussianCondCov () ()
    rw [Matrix.gaussianCondCov_of_posDef hPref₂₂, Matrix.gaussianCondCov_of_posDef hSFull₂₂]
    simp only [Matrix.sub_apply]
    have h11 : (pfxCov (interleaveCov S) tk2).submatrix Sum.inl Sum.inl () () =
        SFull.submatrix Sum.inl Sum.inl () () := by
      simpa [eFull] using congrFun (congrFun hprefix_cov (Sum.inl ())) (Sum.inl ())
    rw [h11]; congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp ePast]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h21 : (pfxCov (interleaveCov S) tk2).submatrix Sum.inr Sum.inl k () =
        (SFull.submatrix Sum.inr Sum.inl) (ePast k) () := by
      simpa [eFull] using congrFun (congrFun hprefix_cov (Sum.inr (ePast k))) (Sum.inl ())
    rw [h21]; congr 1
    have hrow := hreg_entry (ePast k)
    rw [Equiv.symm_apply_apply] at hrow
    have hgain_k : ((pfxCov (interleaveCov S) tk2).submatrix Sum.inl Sum.inr *
        ((pfxCov (interleaveCov S) tk2).submatrix Sum.inr Sum.inr)⁻¹) () k =
        (marginalCondOfGaussian (interleaveVec m) (posDef_interleaveCov hS)).gain tk2 k :=
      (marginalCondOfGaussian_gain (interleaveVec m) (posDef_interleaveCov hS) tk2 k).symm
    rw [hgain_k, ← hrow]
  have hoff_inter : (temporalJointOfGaussian m hS).offsetU t =
      mU t - ∑ i : Fin t.val, (temporalJointOfGaussian m hS).gainUU t i *
        mU (Fin.castLE t.isLt.le i) := by
    simp only [temporalJointOfGaussian, marginalCondOfGaussian_offset]
    rw [← Equiv.sum_comp (prefixEvenEquiv t).symm, Fintype.sum_sum_type]
    have hzero : ∑ j : Fin t.val,
        (marginalCondOfGaussian (interleaveVec m) (posDef_interleaveCov hS)).gain
          ⟨2 * t.val, by omega⟩ ((prefixEvenEquiv t).symm (Sum.inr j)) *
          interleaveVec m (Fin.castLE (by omega) ((prefixEvenEquiv t).symm (Sum.inr j))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj0 := congrFun hgainUY_t j
        simp only [temporalJointOfGaussian, Pi.zero_apply] at hj0
        rw [hj0, zero_mul]
    rw [hzero, add_zero]
    have hm : (2 * t.val) % 2 = 0 := by omega
    have hhead : interleaveVec m ⟨2 * t.val, by omega⟩ = mU t := by
      simp [interleaveVec, interleaveEquiv, hm, mU]
    rw [hhead]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      congr 1; simp [interleaveVec, prefixEvenEquiv, interleaveEquiv, mU, Fin.castLE]
  have hg : ∀ i : Fin t.val,
      (marginalCondOfGaussian mU (posDef_submatrix_inl hS)).gain t i =
        (temporalJointOfGaussian m hS).gainUU t i := fun i ↦ by
    rw [marginalCondOfGaussian_gain]; exact congrFun hreg_U i
  refine ⟨fun p ↦ ?_, hg, ?_, ?_⟩
  · rw [EuclideanSpace.gaussianCondKernel_apply, EuclideanSpace.gaussianCondKernel_apply]; congr 1
    · ext _
      cases ‹Unit›
      rw [EuclideanSpace.gaussianCondMean_of_posDef _ hSFull₂₂,
        EuclideanSpace.gaussianCondMean_of_posDef _ hSU₂₂]
      change (EuclideanSpace.sumEquivProd mFull).1 () +
          ((SFull.submatrix Sum.inl Sum.inr * (SFull.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (EuclideanSpace.sumEquivProd.symm p - (EuclideanSpace.sumEquivProd mFull).2)) () =
        (EuclideanSpace.sumEquivProd (pfxVec mU t)).1 () +
          (((pfxCov SU t).submatrix Sum.inl Sum.inr *
            ((pfxCov SU t).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (p.1 - (EuclideanSpace.sumEquivProd (pfxVec mU t)).2)) ()
      simp only [map_sub, PiLp.sub_apply, toEuclideanLin_ofLp_apply,
        Fintype.sum_sum_type, hreg_block, hreg_U, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    · ext _ _; exact hvar_eq
  · rw [marginalCondOfGaussian_offset]
    simp_rw [hg]
    exact hoff_inter.symm
  · rw [marginalCondOfGaussian_condVar]
    change (pfxCov SU t).gaussianCondCov () () = _
    rw [← hvar_eq, ← hvar_inter]

/-- **Causality from zero output-to-input gains**: if `(temporalJointOfGaussian m hS).gainUY = 0`,
the joint Gaussian law `jointGaussianMeasure m S` satisfies `IsCausalCoupling`. -/
theorem isCausalCoupling_jointGaussian_of_gainUY_eq_zero {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (hgain : (temporalJointOfGaussian m hS).gainUY = 0) :
    IsCausalCoupling (jointGaussianMeasure m S) := by
  rw [isCausalCoupling_iff_step]; intro t
  let jLaw := jointGaussianMeasure m S
  let f : JointPathSpace T → ℝ := fun z ↦ z.1 t
  let k : JointPathSpace T → PathSpace t.val := fun z ↦ prefixVec t.val t.isLt.le z.1
  let g : JointPathSpace T → PathSpace t.val := fun z ↦ prefixVec t.val t.isLt.le z.2
  refine (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight (μ := jLaw)
    (by fun_prop) (by fun_prop) (by fun_prop)).mpr ?_
  let mFull : EuclideanSpace ℝ (Unit ⊕ (Fin t.val ⊕ Fin t.val)) :=
    WithLp.toLp 2 fun a ↦ m (stepUFullIdx t a)
  let SFull := S.submatrix (stepUFullIdx t) (stepUFullIdx t)
  have hSFull := hS.submatrix (stepUFullIdx_injective t)
  let mU := (EuclideanSpace.sumEquivProd m).1; let SU := S.submatrix Sum.inl Sum.inl
  have hSU := posDef_submatrix_inl hS
  let XFull : JointPathSpace T → EuclideanSpace ℝ (Unit ⊕ (Fin t.val ⊕ Fin t.val)) :=
    fun z ↦ WithLp.toLp 2 fun a ↦ (EuclideanSpace.sumEquivProd.symm z) (stepUFullIdx t a)
  have hXFull : HasLaw XFull (multivariateGaussian mFull SFull) jLaw := by
    refine ⟨by fun_prop, ?_⟩
    change (jointGaussianMeasure m S).map XFull = multivariateGaussian mFull SFull
    rw [jointGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (XFull ∘ EuclideanSpace.sumEquivProd) =
        fun x : EuclideanSpace ℝ (Fin T ⊕ Fin T) ↦ WithLp.toLp 2 fun a ↦ x (stepUFullIdx t a) := by
      funext x; ext a; dsimp only [XFull, Function.comp_apply]
      rcases stepUFullIdx t a with i | j <;> rfl
    rw [hcomp]; exact map_comp_multivariateGaussian m hS.posSemidef (stepUFullIdx t)
  let XU : JointPathSpace T → EuclideanSpace ℝ (Unit ⊕ Fin t.val) := fun z ↦ pfxVec z.1 t
  have hXU : HasLaw XU (multivariateGaussian (pfxVec mU t) (pfxCov SU t)) jLaw := by
    refine ⟨by dsimp only [XU, pfxVec]; fun_prop, ?_⟩
    change (jointGaussianMeasure m S).map XU = multivariateGaussian (pfxVec mU t) (pfxCov SU t)
    rw [jointGaussianMeasure_def,
      Measure.map_map (by dsimp only [XU, pfxVec]; fun_prop) (by fun_prop)]
    have hcomp : (XU ∘ EuclideanSpace.sumEquivProd) =
        fun x : EuclideanSpace ℝ (Fin T ⊕ Fin T) ↦
          WithLp.toLp 2 fun a ↦ x (Sum.inl (pfxIdx t a)) := by funext x; ext a; rfl
    rw [hcomp]; exact map_comp_multivariateGaussian m hS.posSemidef (fun a ↦ Sum.inl (pfxIdx t a))
  have hcond1 := condDistrib_multivariateGaussian XFull mFull hXFull hSFull.posSemidef
  have hcomp1 := condDistrib_comp (μ := jLaw)
    (X := fun z ↦ (EuclideanSpace.sumEquivProd (XFull z)).2)
    (Y := fun z ↦ (EuclideanSpace.sumEquivProd (XFull z)).1)
    (by fun_prop) (by fun_prop) (f := fun v : EuclideanSpace ℝ Unit ↦ v ()) (by fun_prop)
  have hcond2 :=
    condDistrib_multivariateGaussian XU (pfxVec mU t) hXU (posDef_pfxCov hSU t).posSemidef
  have hcomp2 := condDistrib_comp (μ := jLaw)
    (X := fun z ↦ (EuclideanSpace.sumEquivProd (XU z)).2)
    (Y := fun z ↦ (EuclideanSpace.sumEquivProd (XU z)).1)
    (by fun_prop) (by fun_prop) (f := fun v : EuclideanSpace ℝ Unit ↦ v ()) (by fun_prop)
  have hXFull_snd : (fun z ↦ (EuclideanSpace.sumEquivProd (XFull z)).2) =
      fun z ↦ EuclideanSpace.sumEquivProd.symm (k z, g z) := by funext z; ext (i | j) <;> rfl
  have hXU_snd : (fun z ↦ (EuclideanSpace.sumEquivProd (XU z)).2) = k := by funext z; ext i; rfl
  have hfst_eq1 : (fun v : EuclideanSpace ℝ Unit ↦ v ()) ∘
      (fun z ↦ (EuclideanSpace.sumEquivProd (XFull z)).1) = f := by funext z; rfl
  have hfst_eq2 : (fun v : EuclideanSpace ℝ Unit ↦ v ()) ∘
      (fun z ↦ (EuclideanSpace.sumEquivProd (XU z)).1) = f := by funext z; rfl
  rw [hfst_eq1, hXFull_snd] at hcomp1; rw [hXFull_snd] at hcond1
  rw [hfst_eq2, hXU_snd] at hcomp2; rw [hXU_snd] at hcond2
  have h_ae_pair : condDistrib f (fun z ↦ (k z, g z)) jLaw =ᵐ[jLaw.map (fun z ↦ (k z, g z))]
      fun p : PathSpace t.val × PathSpace t.val ↦
        (mFull.gaussianCondKernel SFull (EuclideanSpace.sumEquivProd.symm p)).map
          (fun v : EuclideanSpace ℝ Unit ↦ v ()) := by
    let κ1 : Kernel (EuclideanSpace ℝ (Fin t.val ⊕ Fin t.val)) ℝ :=
      (mFull.gaussianCondKernel SFull).map (fun v : EuclideanSpace ℝ Unit ↦ v ())
    let κ2 : Kernel (PathSpace t.val × PathSpace t.val) ℝ :=
      κ1.comap EuclideanSpace.sumEquivProd.symm (by fun_prop)
    have h_ae_symm : condDistrib f (fun z ↦ EuclideanSpace.sumEquivProd.symm (k z, g z)) jLaw
        =ᵐ[jLaw.map (fun z ↦ EuclideanSpace.sumEquivProd.symm (k z, g z))] κ1 := by
      filter_upwards [hcomp1, hcond1] with q hq1 hq2
      rw [hq1, Kernel.map_apply _ (by fun_prop), hq2]; dsimp only [κ1]
      rw [Kernel.map_apply _ (by fun_prop)]
    have hcp1 :=
      (condDistrib_ae_eq_iff_measure_eq_compProd (by fun_prop) (by fun_prop) κ1).mp h_ae_symm
    have h_ae_κ2 :
        condDistrib f (fun z ↦ (k z, g z)) jLaw =ᵐ[jLaw.map (fun z ↦ (k z, g z))] κ2 := by
      refine condDistrib_ae_eq_of_measure_eq_compProd (μ := jLaw)
        (X := fun z ↦ (k z, g z)) (Y := f) (κ := κ2) (by fun_prop) (by fun_prop) ?_
      have hmap_lhs : jLaw.map (fun z ↦ ((k z, g z), f z)) =
          (jLaw.map (fun z ↦ (EuclideanSpace.sumEquivProd.symm (k z, g z), f z))).map
            (Prod.map EuclideanSpace.sumEquivProd id) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1
      rw [hmap_lhs, hcp1]
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      have hpreA : MeasurableSet (EuclideanSpace.sumEquivProd ⁻¹' A) := hA.preimage (by fun_prop)
      have hpre : Prod.map EuclideanSpace.sumEquivProd id ⁻¹' (A ×ˢ B) =
          (EuclideanSpace.sumEquivProd ⁻¹' A) ×ˢ B := by
        ext ⟨q, r⟩; simp
      have hmap_base : jLaw.map (fun z ↦ EuclideanSpace.sumEquivProd.symm (k z, g z)) =
          (jLaw.map (fun z ↦ (k z, g z))).map EuclideanSpace.sumEquivProd.symm := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1
      have hmeas1 : Measurable fun q : EuclideanSpace ℝ (Fin t.val ⊕ Fin t.val) ↦
          κ1 q (Prod.mk q ⁻¹' ((EuclideanSpace.sumEquivProd ⁻¹' A) ×ˢ B)) := by
        have heq : (fun q : EuclideanSpace ℝ (Fin t.val ⊕ Fin t.val) ↦
            κ1 q (Prod.mk q ⁻¹' ((EuclideanSpace.sumEquivProd ⁻¹' A) ×ˢ B))) =
            (EuclideanSpace.sumEquivProd ⁻¹' A).indicator (fun q ↦ κ1 q B) := by
          funext q; by_cases hq : q ∈ EuclideanSpace.sumEquivProd ⁻¹' A <;> simp [hq]
        rw [heq]; exact (Kernel.measurable_coe κ1 hB).indicator hpreA
      rw [Measure.map_apply (by fun_prop) (hA.prod hB), hpre,
        Measure.compProd_apply (hpreA.prod hB),
        Measure.compProd_apply (hA.prod hB), hmap_base,
        lintegral_map hmeas1 (by fun_prop)]
      refine lintegral_congr fun a ↦ ?_
      by_cases ha : a ∈ A <;> simp [ha, κ2, Kernel.comap_apply]
    filter_upwards [h_ae_κ2] with p hp
    rw [hp]; dsimp only [κ2, κ1]; rw [Kernel.comap_apply, Kernel.map_apply _ (by fun_prop)]
  have h_ae_k : condDistrib f k jLaw =ᵐ[jLaw.map k]
      fun uPre : PathSpace t.val ↦
        ((pfxVec mU t).gaussianCondKernel (pfxCov SU t) uPre).map
          (fun v : EuclideanSpace ℝ Unit ↦ v ()) := by
    filter_upwards [hcomp2, hcond2] with uPre hu1 hu2
    rw [hu1, Kernel.map_apply _ (by fun_prop), hu2]
  have hk_map : jLaw.map k = (jLaw.map (fun z ↦ (k z, g z))).map Prod.fst := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have h_ae_prodMkRight :
      (condDistrib f k jLaw).prodMkRight (PathSpace t.val) =ᵐ[jLaw.map (fun z ↦ (k z, g z))]
        fun p : PathSpace t.val × PathSpace t.val ↦
          ((pfxVec mU t).gaussianCondKernel (pfxCov SU t) p.1).map
            (fun v : EuclideanSpace ℝ Unit ↦ v ()) := by
    have hae := ae_of_ae_map (f := Prod.fst) (by fun_prop) (hk_map ▸ h_ae_k)
    filter_upwards [hae] with p hp; rw [Kernel.prodMkRight_apply, hp]
  have hkernel := (stepU_cond_eq_marginal_of_gainUY_zero m hS hgain t).1
  filter_upwards [h_ae_pair, h_ae_prodMkRight] with p hp1 hp2
  rw [hp1, hp2, hkernel p]

end TemporalJoint

end Papers.arxiv_2604_01406

end

end
