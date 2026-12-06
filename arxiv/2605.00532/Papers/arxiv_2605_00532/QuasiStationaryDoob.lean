module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lorenzo Gregoris,
   Nelly Litvak, "Linking PageRank, Time Reversal, and Policy Evaluation", arXiv:2605.00532,
   https://arxiv.org/abs/2605.00532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00532.PageRank

/-!
# Quasi-Stationary Distributions, Doob $h$-Transforms, and Transient PageRank

Formalization of Section 3.3 (`conference_final.tex`, `arXiv:2605.00532v2`) of
Konstantin Avrachenkov, Lorenzo Gregoris, and Nelly Litvak, *Linking PageRank, Time Reversal, and
Policy Evaluation*:
- Perron root bounds, `quasiStationaryDist`, and `perronRightEigenvector`.
- Doob $h$-transform `doobTransformMatrix` (Equation (12)) and `doobTransformStationaryDist`.
- Time-reversed Doob transform `timeRevDoobMatrix` (Equation (13)) and
  `stationaryDist_timeRevDoobMatrix`.
- Transient PageRank Lemma `transPoisson_eq_pageRankVector` (Lemma 1),
  `transPoisson_zero`, `trans_teleport_prob_ge`, boundary witnesses, and concrete `Fin 2` witness
  `finTwoTransMatrix`.
-/

public section

namespace Papers.arxiv_2605_00532

open Matrix

/-! ### 1. Quasi-stationary distribution & Perron right eigenvector
(`conference_final.tex:756–767`) -/

section QuasiStationary

variable {S : Type*} [Fintype S]

/-- Every row-substochastic matrix has Perron root at most `1`. -/
theorem perronRoot_le_one_of_isRowSubstochastic {Q : Matrix S S ℝ}
    (hQ : Q.IsRowSubstochastic) : Matrix.perronRoot Q ≤ 1 := by
  classical
  cases isEmpty_or_nonempty S with
  | inl _ => rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_le_one
  | inr _ =>
    refine le_of_forall_gt_imp_ge_of_dense fun θ hθ ↦ ?_
    simpa using (Matrix.perronRoot_lt_of_pow_rowSum_lt hQ.nonneg Nat.one_pos (M := θ) fun i ↦
      by rw [pow_one]; exact (hQ.rowSum_le_one i).trans_lt hθ).le

/-- An irreducible strictly row-substochastic matrix has Perron root strictly less than `1`. -/
theorem perronRoot_lt_one_of_isIrreducible_of_isStrictlyRowSubstochastic {Q : Matrix S S ℝ}
    (hQ_irr : Q.IsIrreducible) (hQ_strict : Q.IsStrictlyRowSubstochastic) :
    Matrix.perronRoot Q < 1 := by
  classical
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one
    hQ_strict.isRowSubstochastic fun i ↦ ?_
  obtain ⟨i₀, hi₀⟩ := hQ_strict.exists_rowSum_lt_one
  obtain ⟨k, _, hk⟩ := hQ_irr.hasAccess i i₀
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hsum : ∑ j, (Q ^ (k + 1)) i j = ∑ l, (Q ^ k) i l * ∑ j, Q l j := by
    simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
  have hlt := Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left
    (hQ_strict.isRowSubstochastic.rowSum_le_one l)
    (pow_apply_nonneg hQ_strict.isRowSubstochastic.nonneg k i l))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ hk⟩
  rw [hsum]; simp only [mul_one] at hlt
  exact hlt.trans_le ((hQ_strict.isRowSubstochastic.pow k).rowSum_le_one i)

/-- Existence and uniqueness of the normalized strictly positive left Perron eigenvector. -/
theorem existsUnique_quasiStationaryDist [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) :
    ∃! ν : S → ℝ, (∀ s, 0 < ν s) ∧ (∑ s, ν s = 1) ∧ ν ᵥ* Q = Matrix.perronRoot Q • ν := by
  obtain ⟨r, _, v₀, hr, hh, hv₀, hQh, hv₀Q, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hQ
  have hr_eq := Matrix.perronRoot_eq_of_isIrreducible_mulVec hQ hr.le hh hQh
  have hv₀_sum : 0 < ∑ s, v₀ s := Finset.sum_pos (fun s _ ↦ hv₀ s) Finset.univ_nonempty
  let ν : S → ℝ := (∑ s, v₀ s)⁻¹ • v₀
  have hν_pos : ∀ s, 0 < ν s := fun s ↦ mul_pos (inv_pos.mpr hv₀_sum) (hv₀ s)
  have hν_sum : ∑ s, ν s = 1 := by
    simp only [ν, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hv₀_sum.ne'
  have hνQ : ν ᵥ* Q = Matrix.perronRoot Q • ν := by rw [smul_vecMul, hv₀Q, hr_eq, smul_comm]
  refine ⟨ν, ⟨hν_pos, hν_sum, hνQ⟩, fun ν' ⟨_, hν'_sum, hν'Q⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hQ.transpose.exists_eq_smul_of_mulVec_eq_smul hν_pos
    (by rwa [Matrix.mulVec_transpose]) (by rwa [Matrix.mulVec_transpose])
  have hc_eq : c = 1 := by
    have hs : ∑ s, ν' s = c * ∑ s, ν s := by
      simp only [hc, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hν'_sum, hν_sum, mul_one] at hs; exact hs.symm
  rw [hc, hc_eq, one_smul]

/-- Quasi-stationary distribution of an irreducible matrix `Q` (and `0` outside that domain). -/
@[expose, nolint defsWithUnderscore]
noncomputable def quasiStationaryDist (Q : Matrix S S ℝ) : S → ℝ := by
  classical
  exact if h : Nonempty S ∧ Q.IsIrreducible then
    (@existsUnique_quasiStationaryDist S _ h.1 Q h.2).exists.choose
  else 0

/-- Definitional formula for `quasiStationaryDist`. -/
theorem quasiStationaryDist_def (Q : Matrix S S ℝ) :
    quasiStationaryDist Q = by
      classical
      exact if h : Nonempty S ∧ Q.IsIrreducible then
        (@existsUnique_quasiStationaryDist S _ h.1 Q h.2).exists.choose
      else 0 := rfl

private lemma quasiStationaryDist_spec [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible) :
    (∀ s, 0 < quasiStationaryDist Q s) ∧ (∑ s, quasiStationaryDist Q s = 1) ∧
      quasiStationaryDist Q ᵥ* Q = Matrix.perronRoot Q • quasiStationaryDist Q := by
  classical
  have h : Nonempty S ∧ Q.IsIrreducible := ⟨‹_›, hQ⟩
  rw [quasiStationaryDist_def]; split_ifs
  exact (@existsUnique_quasiStationaryDist S _ h.1 Q h.2).exists.choose_spec

/-- Every entry of `quasiStationaryDist Q` is strictly positive for irreducible `Q`. -/
theorem quasiStationaryDist_pos [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible)
    (s : S) : 0 < quasiStationaryDist Q s := (quasiStationaryDist_spec hQ).1 s

/-- The entries of `quasiStationaryDist Q` sum to `1`. -/
theorem sum_quasiStationaryDist_eq_one [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) : ∑ s, quasiStationaryDist Q s = 1 := (quasiStationaryDist_spec hQ).2.1

/-- `quasiStationaryDist Q` is a probability vector. -/
theorem isProbVec_quasiStationaryDist [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) : Matrix.IsProbVec (quasiStationaryDist Q) :=
  ⟨fun s ↦ (quasiStationaryDist_pos hQ s).le, sum_quasiStationaryDist_eq_one hQ⟩

/-- `quasiStationaryDist Q` satisfies `ν ᵥ* Q = Matrix.perronRoot Q • ν`. -/
theorem vecMul_quasiStationaryDist [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible) :
    quasiStationaryDist Q ᵥ* Q = Matrix.perronRoot Q • quasiStationaryDist Q :=
  (quasiStationaryDist_spec hQ).2.2

/-- Uniqueness of the normalized left Perron eigenvector among nonnegative vectors. -/
theorem eq_quasiStationaryDist_of_vecMul [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible)
    {ν : S → ℝ} (hν_nn : ∀ s, 0 ≤ ν s) (hν_sum : ∑ s, ν s = 1)
    (hνQ : ν ᵥ* Q = Matrix.perronRoot Q • ν) : ν = quasiStationaryDist Q := by
  have hν0 : ν ≠ 0 := fun h ↦ by simp [h] at hν_sum
  exact (existsUnique_quasiStationaryDist hQ).unique
    ⟨hQ.transpose.pos_of_mulVec_eq_smul hν_nn hν0 (by rwa [Matrix.mulVec_transpose]),
      hν_sum, hνQ⟩ (quasiStationaryDist_spec hQ)

/-- Existence and uniqueness of the right Perron eigenvector normalized by `ν ⬝ᵥ h = 1`. -/
theorem existsUnique_perronRightEigenvector [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) :
    ∃! h : S → ℝ, (∀ s, 0 < h s) ∧ Q *ᵥ h = Matrix.perronRoot Q • h ∧
      quasiStationaryDist Q ⬝ᵥ h = 1 := by
  obtain ⟨r, hr, h₀, hh₀, hQh₀⟩ := hQ.exists_mulVec_eq_smul
  have hr_eq := Matrix.perronRoot_eq_of_isIrreducible_mulVec hQ hr.le hh₀ hQh₀
  have hdot_pos : 0 < quasiStationaryDist Q ⬝ᵥ h₀ :=
    Finset.sum_pos (fun s _ ↦ mul_pos (quasiStationaryDist_pos hQ s) (hh₀ s)) Finset.univ_nonempty
  let h : S → ℝ := (quasiStationaryDist Q ⬝ᵥ h₀)⁻¹ • h₀
  have hh_pos : ∀ s, 0 < h s := fun s ↦ mul_pos (inv_pos.mpr hdot_pos) (hh₀ s)
  have hQh : Q *ᵥ h = Matrix.perronRoot Q • h := by rw [mulVec_smul, hQh₀, hr_eq, smul_comm]
  have hdot : quasiStationaryDist Q ⬝ᵥ h = 1 := by
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdot_pos.ne']
  refine ⟨h, ⟨hh_pos, hQh, hdot⟩, fun h' ⟨_, hQh', hdot'⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hQ.exists_eq_smul_of_mulVec_eq_smul hh_pos hQh hQh'
  have hd : quasiStationaryDist Q ⬝ᵥ h' = c * (quasiStationaryDist Q ⬝ᵥ h) := by
    rw [hc, dotProduct_smul, smul_eq_mul]
  rw [hdot', hdot, mul_one] at hd; rw [hc, ← hd, one_smul]

/-- Canonical right Perron eigenvector `h` normalized by `quasiStationaryDist Q ⬝ᵥ h = 1`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perronRightEigenvector (Q : Matrix S S ℝ) : S → ℝ := by
  classical
  exact if h : Nonempty S ∧ Q.IsIrreducible then
    (@existsUnique_perronRightEigenvector S _ h.1 Q h.2).exists.choose
  else 0

/-- Definitional formula for `perronRightEigenvector`. -/
theorem perronRightEigenvector_def (Q : Matrix S S ℝ) :
    perronRightEigenvector Q = by
      classical
      exact if h : Nonempty S ∧ Q.IsIrreducible then
        (@existsUnique_perronRightEigenvector S _ h.1 Q h.2).exists.choose
      else 0 := rfl

private lemma perronRightEigenvector_spec [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) :
    (∀ s, 0 < perronRightEigenvector Q s) ∧
      Q *ᵥ perronRightEigenvector Q = Matrix.perronRoot Q • perronRightEigenvector Q ∧
      quasiStationaryDist Q ⬝ᵥ perronRightEigenvector Q = 1 := by
  classical
  have h : Nonempty S ∧ Q.IsIrreducible := ⟨‹_›, hQ⟩
  rw [perronRightEigenvector_def]; split_ifs
  exact (@existsUnique_perronRightEigenvector S _ h.1 Q h.2).exists.choose_spec

/-- Every entry of `perronRightEigenvector Q` is strictly positive for irreducible `Q`. -/
theorem perronRightEigenvector_pos [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible)
    (s : S) : 0 < perronRightEigenvector Q s := (perronRightEigenvector_spec hQ).1 s

/-- `perronRightEigenvector Q` satisfies `Q *ᵥ h = Matrix.perronRoot Q • h`. -/
theorem mulVec_perronRightEigenvector [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible) :
    Q *ᵥ perronRightEigenvector Q = Matrix.perronRoot Q • perronRightEigenvector Q :=
  (perronRightEigenvector_spec hQ).2.1

/-- Normalization pairing `quasiStationaryDist Q ⬝ᵥ perronRightEigenvector Q = 1`. -/
theorem dotProduct_quasiStationaryDist_perronRightEigenvector [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) : quasiStationaryDist Q ⬝ᵥ perronRightEigenvector Q = 1 :=
  (perronRightEigenvector_spec hQ).2.2

/-- Uniqueness of `perronRightEigenvector Q` under `ν ⬝ᵥ h = 1`. -/
theorem eq_perronRightEigenvector_of_mulVec [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible)
    {h : S → ℝ} (hQh : Q *ᵥ h = Matrix.perronRoot Q • h)
    (hdot : quasiStationaryDist Q ⬝ᵥ h = 1) : h = perronRightEigenvector Q := by
  obtain ⟨c, hc⟩ := hQ.exists_eq_smul_of_mulVec_eq_smul (perronRightEigenvector_pos hQ)
    (mulVec_perronRightEigenvector hQ) hQh
  have hd : quasiStationaryDist Q ⬝ᵥ h =
      c * (quasiStationaryDist Q ⬝ᵥ perronRightEigenvector Q) := by
    rw [hc, dotProduct_smul, smul_eq_mul]
  rw [hdot, dotProduct_quasiStationaryDist_perronRightEigenvector hQ, mul_one] at hd
  rw [hc, ← hd, one_smul]

end QuasiStationary

/-! ### 2. Doob $h$-transform (Equation (12), `conference_final.tex:769–779`) -/

section DoobTransform

variable {S : Type*} [Fintype S]

/-- Candidate stationary distribution `\widetilde ν(s) = ν(s) * h(s)` of the Doob $h$-transform.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def doobTransformStationaryDist (Q : Matrix S S ℝ) (s : S) : ℝ :=
  quasiStationaryDist Q s * perronRightEigenvector Q s

/-- Definitional formula for `doobTransformStationaryDist`. -/
theorem doobTransformStationaryDist_def (Q : Matrix S S ℝ) :
    doobTransformStationaryDist Q =
      fun s ↦ quasiStationaryDist Q s * perronRightEigenvector Q s := rfl

/-- Pointwise evaluation of `doobTransformStationaryDist`. -/
@[simp, grind =]
theorem doobTransformStationaryDist_apply (Q : Matrix S S ℝ) (s : S) :
    doobTransformStationaryDist Q s = quasiStationaryDist Q s * perronRightEigenvector Q s := rfl

/-- Every entry of `doobTransformStationaryDist Q` is strictly positive for irreducible `Q`. -/
theorem doobTransformStationaryDist_pos [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible)
    (s : S) : 0 < doobTransformStationaryDist Q s :=
  mul_pos (quasiStationaryDist_pos hQ s) (perronRightEigenvector_pos hQ s)

/-- The entries of `doobTransformStationaryDist Q` sum to `1`. -/
theorem sum_doobTransformStationaryDist_eq_one [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) : ∑ s, doobTransformStationaryDist Q s = 1 := by
  simpa [doobTransformStationaryDist_apply, dotProduct] using
    dotProduct_quasiStationaryDist_perronRightEigenvector hQ

variable [DecidableEq S]

/-- Doob $h$-transform `\widetilde Q = λ⁻¹ H⁻¹ Q H` (Equation (12)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def doobTransformMatrix (Q : Matrix S S ℝ) (lam : ℝ)
    (h : S → ℝ) : Matrix S S ℝ :=
  lam⁻¹ • (Matrix.diagonal (fun s ↦ (h s)⁻¹) * Q * Matrix.diagonal h)

/-- Definitional formula for `doobTransformMatrix`. -/
theorem doobTransformMatrix_def (Q : Matrix S S ℝ) (lam : ℝ) (h : S → ℝ) :
    doobTransformMatrix Q lam h =
      lam⁻¹ • (Matrix.diagonal (fun s ↦ (h s)⁻¹) * Q * Matrix.diagonal h) := rfl

/-- Entrywise evaluation of `doobTransformMatrix`. -/
@[simp, grind =]
theorem doobTransformMatrix_apply (Q : Matrix S S ℝ) (lam : ℝ) (h : S → ℝ) (x y : S) :
    doobTransformMatrix Q lam h x y = (h y / (lam * h x)) * Q x y := by
  simp only [doobTransformMatrix_def, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

/-- The Doob $h$-transform of a nonnegative matrix `Q` by `Q *ᵥ h = lam • h` (`lam > 0`, `h > 0`)
is row-stochastic. -/
theorem doobTransformMatrix_mem_rowStochastic {Q : Matrix S S ℝ} (hQ_nn : ∀ i j, 0 ≤ Q i j)
    {lam : ℝ} (hlam : 0 < lam) {h : S → ℝ} (hh_pos : ∀ s, 0 < h s)
    (hQh : Q *ᵥ h = lam • h) : doobTransformMatrix Q lam h ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [doobTransformMatrix_apply]
    exact mul_nonneg (div_nonneg (hh_pos y).le (mul_pos hlam (hh_pos x)).le) (hQ_nn x y)
  · calc ∑ y : S, doobTransformMatrix Q lam h x y
        = (lam * h x)⁻¹ * ∑ y : S, Q x y * h y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [doobTransformMatrix_apply]; ring
      _ = (lam * h x)⁻¹ * (lam * h x) := by
          change (lam * h x)⁻¹ * (Q *ᵥ h) x = _; rw [hQh, Pi.smul_apply, smul_eq_mul]
      _ = 1 := inv_mul_cancel₀ (mul_pos hlam (hh_pos x)).ne'

private lemma pow_doobTransformMatrix (Q : Matrix S S ℝ) (lam : ℝ) {h : S → ℝ}
    (hh : ∀ s, h s ≠ 0) (t : ℕ) :
    (doobTransformMatrix Q lam h) ^ t = doobTransformMatrix (Q ^ t) (lam ^ t) h := by
  have hDD : Matrix.diagonal h * Matrix.diagonal (fun s ↦ (h s)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, mul_inv_cancel₀ (hh _)]
  induction t with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, doobTransformMatrix_def, inv_one, one_smul,
      Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, inv_mul_cancel₀ (hh _)]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    simp only [doobTransformMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, mul_comm lam (lam ^ t)]
    congr 1; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal h), hDD, Matrix.one_mul]

/-- The Doob $h$-transform preserves irreducibility when `lam > 0` and `h > 0`. -/
theorem doobTransformMatrix_isIrreducible {Q : Matrix S S ℝ} (hQ_irr : Q.IsIrreducible)
    {lam : ℝ} (hlam : 0 < lam) {h : S → ℝ} (hh_pos : ∀ s, 0 < h s) :
    (doobTransformMatrix Q lam h).IsIrreducible := by
  have hnn : ∀ x y, 0 ≤ doobTransformMatrix Q lam h x y := fun x y ↦ by
    rw [doobTransformMatrix_apply]
    exact mul_nonneg (div_nonneg (hh_pos y).le (mul_pos hlam (hh_pos x)).le) (hQ_irr.nonneg x y)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]; intro x y
  obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hQ_irr.nonneg).mp hQ_irr x y
  refine ⟨k, hk_pos, ?_⟩
  rw [pow_doobTransformMatrix Q lam (fun a ↦ (hh_pos a).ne') k, doobTransformMatrix_apply]
  exact mul_pos (div_pos (hh_pos y) (mul_pos (pow_pos hlam k) (hh_pos x))) hk

/-- `doobTransformStationaryDist Q` is left-invariant under the Doob $h$-transform. -/
theorem vecMul_doobTransformStationaryDist [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) :
    doobTransformStationaryDist Q ᵥ*
        doobTransformMatrix Q (Matrix.perronRoot Q) (perronRightEigenvector Q) =
      doobTransformStationaryDist Q := by
  have hlam := Matrix.perronRoot_pos_of_isIrreducible hQ
  have hh := perronRightEigenvector_pos hQ
  ext y
  calc (doobTransformStationaryDist Q ᵥ*
          doobTransformMatrix Q (Matrix.perronRoot Q) (perronRightEigenvector Q)) y
      = (perronRightEigenvector Q y / Matrix.perronRoot Q) *
          ∑ x : S, quasiStationaryDist Q x * Q x y := by
          simp only [Matrix.vecMul, dotProduct, doobTransformStationaryDist_apply,
            doobTransformMatrix_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_; field_simp [hlam.ne', (hh x).ne']
    _ = (perronRightEigenvector Q y / Matrix.perronRoot Q) *
          (Matrix.perronRoot Q * quasiStationaryDist Q y) := by
          have hv := congrFun (vecMul_quasiStationaryDist hQ) y
          simpa [Matrix.vecMul, dotProduct] using
            congrArg ((perronRightEigenvector Q y / Matrix.perronRoot Q) * ·) hv
    _ = doobTransformStationaryDist Q y := by
          rw [doobTransformStationaryDist_apply]; field_simp [hlam.ne']

/-- Unique stationary distribution of the Doob $h$-transform equals `doobTransformStationaryDist`.
-/
theorem stationaryDist_doobTransformMatrix [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsIrreducible) :
    stationaryDist (doobTransformMatrix Q (Matrix.perronRoot Q) (perronRightEigenvector Q)) =
      doobTransformStationaryDist Q := by
  have hlam := Matrix.perronRoot_pos_of_isIrreducible hQ
  exact (eq_stationaryDist_of_vecMul
    (doobTransformMatrix_mem_rowStochastic hQ.nonneg hlam (perronRightEigenvector_pos hQ)
      (mulVec_perronRightEigenvector hQ))
    (doobTransformMatrix_isIrreducible hQ hlam (perronRightEigenvector_pos hQ))
    (doobTransformStationaryDist_pos hQ) (sum_doobTransformStationaryDist_eq_one hQ)
    (vecMul_doobTransformStationaryDist hQ)).symm

end DoobTransform

/-! ### 3. Time reversal of the Doob transform (Equation (13),
`conference_final.tex:782–794`) -/

section TimeRevDoob

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Time reversal of the Doob transform `\widetilde Q^* = λ⁻¹ D⁻¹ Qᵀ D` (Equation (13)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def timeRevDoobMatrix (Q : Matrix S S ℝ) (lam : ℝ)
    (ν : S → ℝ) : Matrix S S ℝ :=
  lam⁻¹ • timeRevMatrix Q ν

/-- Definitional formula for `timeRevDoobMatrix`. -/
theorem timeRevDoobMatrix_def (Q : Matrix S S ℝ) (lam : ℝ) (ν : S → ℝ) :
    timeRevDoobMatrix Q lam ν = lam⁻¹ • timeRevMatrix Q ν := rfl

/-- Entrywise evaluation of `timeRevDoobMatrix`. -/
@[simp, grind =]
theorem timeRevDoobMatrix_apply (Q : Matrix S S ℝ) (lam : ℝ) (ν : S → ℝ) (x s : S) :
    timeRevDoobMatrix Q lam ν x s = (ν s / (lam * ν x)) * Q s x := by
  simp only [timeRevDoobMatrix_def, Matrix.smul_apply, smul_eq_mul, timeRevMatrix_apply]; ring

/-- Independence of `h`: `timeRevMatrix (doobTransformMatrix Q lam h) (fun s ↦ ν s * h s)`
equals `timeRevDoobMatrix Q lam ν` whenever `∀ s, h s ≠ 0`. -/
theorem timeRevMatrix_doobTransformMatrix_eq (Q : Matrix S S ℝ) (lam : ℝ) {h : S → ℝ}
    (hh : ∀ s, h s ≠ 0) (ν : S → ℝ) :
    timeRevMatrix (doobTransformMatrix Q lam h) (fun s ↦ ν s * h s) =
      timeRevDoobMatrix Q lam ν := by
  ext x s; simp only [timeRevMatrix_apply, doobTransformMatrix_apply, timeRevDoobMatrix_apply]
  by_cases hlam : lam = 0
  · simp [hlam]
  · by_cases hνx : ν x = 0 <;> [simp [hνx]; field_simp [hlam, hνx, hh x, hh s]]

/-- `timeRevDoobMatrix Q lam ν` is row-stochastic when `Q ≥ 0`, `lam > 0`, `ν > 0`, and
`ν ᵥ* Q = lam • ν`. -/
theorem timeRevDoobMatrix_mem_rowStochastic {Q : Matrix S S ℝ} (hQ_nn : ∀ i j, 0 ≤ Q i j)
    {lam : ℝ} (hlam : 0 < lam) {ν : S → ℝ} (hν_pos : ∀ s, 0 < ν s)
    (hνQ : ν ᵥ* Q = lam • ν) : timeRevDoobMatrix Q lam ν ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun x s ↦ ?_, fun x ↦ ?_⟩
  · rw [timeRevDoobMatrix_apply]
    exact mul_nonneg (div_nonneg (hν_pos s).le (mul_pos hlam (hν_pos x)).le) (hQ_nn s x)
  · calc ∑ s : S, timeRevDoobMatrix Q lam ν x s
        = (lam * ν x)⁻¹ * ∑ s : S, ν s * Q s x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [timeRevDoobMatrix_apply]; ring
      _ = (lam * ν x)⁻¹ * (lam * ν x) := by
          change (lam * ν x)⁻¹ * (ν ᵥ* Q) x = _; rw [hνQ, Pi.smul_apply, smul_eq_mul]
      _ = 1 := inv_mul_cancel₀ (mul_pos hlam (hν_pos x)).ne'

/-- `timeRevDoobMatrix Q lam ν` is irreducible when `Q` is irreducible, `lam > 0`, `ν > 0`. -/
theorem timeRevDoobMatrix_isIrreducible {Q : Matrix S S ℝ} (hQ_irr : Q.IsIrreducible)
    {lam : ℝ} (hlam : 0 < lam) {ν : S → ℝ} (hν_pos : ∀ s, 0 < ν s) :
    (timeRevDoobMatrix Q lam ν).IsIrreducible := by
  have hirr' := timeRevMatrix_isIrreducible hQ_irr hν_pos
  have hnn : ∀ x s, 0 ≤ timeRevDoobMatrix Q lam ν x s := fun x s ↦ by
    rw [timeRevDoobMatrix_apply]
    exact mul_nonneg (div_nonneg (hν_pos s).le (mul_pos hlam (hν_pos x)).le) (hQ_irr.nonneg s x)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]; intro x s
  obtain ⟨k, hk_pos, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr'.nonneg).mp hirr' x s
  refine ⟨k, hk_pos, ?_⟩
  rw [timeRevDoobMatrix_def, smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (pow_pos (inv_pos.mpr hlam) k) hk

/-- The time-reversed Doob transform has unique stationary distribution
`doobTransformStationaryDist Q`. -/
theorem stationaryDist_timeRevDoobMatrix [Nonempty S] {Q : Matrix S S ℝ} (hQ : Q.IsIrreducible) :
    stationaryDist (timeRevDoobMatrix Q (Matrix.perronRoot Q) (quasiStationaryDist Q)) =
      doobTransformStationaryDist Q := by
  have hlam := Matrix.perronRoot_pos_of_isIrreducible hQ
  have hh_pos := perronRightEigenvector_pos hQ
  have heq : timeRevDoobMatrix Q (Matrix.perronRoot Q) (quasiStationaryDist Q) =
      timeRevMatrix (doobTransformMatrix Q (Matrix.perronRoot Q) (perronRightEigenvector Q))
        (stationaryDist
          (doobTransformMatrix Q (Matrix.perronRoot Q) (perronRightEigenvector Q))) := by
    rw [stationaryDist_doobTransformMatrix hQ, doobTransformStationaryDist_def]
    exact (timeRevMatrix_doobTransformMatrix_eq Q (Matrix.perronRoot Q)
      (fun s ↦ (hh_pos s).ne') (quasiStationaryDist Q)).symm
  rw [heq, stationaryDist_timeRevMatrix (doobTransformMatrix_mem_rowStochastic hQ.nonneg hlam
    hh_pos (mulVec_perronRightEigenvector hQ)) (doobTransformMatrix_isIrreducible hQ hlam hh_pos),
    stationaryDist_doobTransformMatrix hQ]

end TimeRevDoob

/-! ### 4. Transient PageRank Lemma (Lemma 1, `conference_final.tex:797–843`) -/

section TransientPageRank

variable {S : Type*} [Fintype S]

/-- Scaling law for the real Perron root: `Matrix.perronRoot (γ • Q) = |γ| * Matrix.perronRoot Q`.
-/
theorem perronRoot_smul (γ : ℝ) (Q : Matrix S S ℝ) :
    Matrix.perronRoot (γ • Q) = |γ| * Matrix.perronRoot Q := by
  classical
  let _ : NormedRing (Matrix S S ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix S S ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  have hmap : (γ • Q).map Complex.ofReal = (γ : ℂ) • (Q.map Complex.ofReal) := by
    ext i j; simp [Matrix.smul_apply]
  rw [hmap, gelfandRadius_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **Remark (`conference_final.tex:841–843`)**: For row-substochastic `Q` and `γ ≥ 0`,
`γ * ρ(Q) ≤ γ` and `1 - γ ≤ 1 - γ * ρ(Q)` (with strict inequality when `0 < γ` and `ρ(Q) < 1`).
-/
theorem trans_teleport_prob_ge {Q : Matrix S S ℝ} (hQ : Q.IsRowSubstochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) :
    γ * Matrix.perronRoot Q ≤ γ ∧ 1 - γ ≤ 1 - γ * Matrix.perronRoot Q ∧
      (0 < γ → Matrix.perronRoot Q < 1 →
        γ * Matrix.perronRoot Q < γ ∧ 1 - γ < 1 - γ * Matrix.perronRoot Q) := by
  have hle : γ * Matrix.perronRoot Q ≤ γ := by
    simpa [mul_one] using
      mul_le_mul_of_nonneg_left (perronRoot_le_one_of_isRowSubstochastic hQ) hγ0
  refine ⟨hle, by linarith, fun hγ_pos hlam_lt ↦ ?_⟩
  have hlt : γ * Matrix.perronRoot Q < γ := by
    simpa [mul_one] using mul_lt_mul_of_pos_left hlam_lt hγ_pos
  exact ⟨hlt, by linarith⟩

variable [DecidableEq S]

/-- Whenever `0 ≤ γ` and `γ * Matrix.perronRoot Q < 1`, the resolvent `1 - γ • Q` is a unit. -/
theorem isUnit_one_sub_smul_of_mul_perronRoot_lt_one {Q : Matrix S S ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγlam : γ * Matrix.perronRoot Q < 1) :
    IsUnit ((1 : Matrix S S ℝ) - γ • Q) := by
  refine Matrix.isUnit_one_sub_of_perronRoot_lt_one ?_
  rwa [perronRoot_smul, abs_of_nonneg hγ0]

/-- Whenever `Matrix.perronRoot Q < 1` and `γ ∈ [0, 1]`, the resolvent `1 - γ • Q` is a unit. -/
theorem isUnit_one_sub_smul_of_perronRoot_lt_one {Q : Matrix S S ℝ}
    (hlam : Matrix.perronRoot Q < 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsUnit ((1 : Matrix S S ℝ) - γ • Q) :=
  isUnit_one_sub_smul_of_mul_perronRoot_lt_one hγ0 <|
    (mul_le_mul_of_nonneg_right hγ1 (Matrix.perronRoot_nonneg Q)).trans_lt
      (by simpa only [one_mul] using hlam)

/-- **Transient PageRank Lemma (Lemma 1, `conference_final.tex:797–816`)**:
For an irreducible row-substochastic matrix `Q`, `γ ∈ [0, 1]` satisfying
`γ * Matrix.perronRoot Q < 1`, and a nonzero nonnegative vector `b`, `(1 - γ • Q) x = b` has
unique solution `x = (1 - γ • Q)⁻¹ *ᵥ b`, expressed via
`w = pageRankVector (timeRevDoobMatrix Q λ ν) (γ * λ) (rewardRestartVec b ν)`. -/
theorem transPoisson_eq_pageRankVector [Nonempty S] {Q : Matrix S S ℝ}
    (hQ_sub : Q.IsRowSubstochastic) (hQ_irr : Q.IsIrreducible)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (hγlam : γ * Matrix.perronRoot Q < 1)
    {b : S → ℝ} (hb_nn : ∀ s, 0 ≤ b s) (hb_ne : ∃ s, 0 < b s) :
    let ν := quasiStationaryDist Q
    let lam := Matrix.perronRoot Q
    let Qstar := timeRevDoobMatrix Q lam ν
    let u := rewardRestartVec b ν
    let w := pageRankVector Qstar (γ * lam) u
    let x := ((1 : Matrix S S ℝ) - γ • Q)⁻¹ *ᵥ b
    (0 < lam ∧ lam ≤ 1) ∧ (0 ≤ γ * lam ∧ γ * lam < 1) ∧
      Matrix.IsProbVec u ∧ Matrix.IsProbVec w ∧
      (∀ s, x s = ((∑ t, b t * ν t) / (1 - γ * lam)) * (w s / ν s)) ∧
      ((1 : Matrix S S ℝ) - γ • Q) *ᵥ x = b ∧
      ∀ x' : S → ℝ, ((1 : Matrix S S ℝ) - γ • Q) *ᵥ x' = b → x' = x := by
  intro ν lam Qstar u w x
  have hlam_pos : 0 < lam := Matrix.perronRoot_pos_of_isIrreducible hQ_irr
  have hlam_le : lam ≤ 1 := perronRoot_le_one_of_isRowSubstochastic hQ_sub
  have hγlam_nn : 0 ≤ γ * lam := mul_nonneg hγ0 hlam_pos.le
  have hγlam_lt : γ * lam < 1 := hγlam
  have hν_pos : ∀ s, 0 < ν s := quasiStationaryDist_pos hQ_irr
  have hQstar_sto : Qstar ∈ Matrix.rowStochastic ℝ S := timeRevDoobMatrix_mem_rowStochastic
    hQ_sub.nonneg hlam_pos hν_pos (vecMul_quasiStationaryDist hQ_irr)
  have hu : Matrix.IsProbVec u := isProbVec_rewardRestartVec hb_nn hb_ne hν_pos
  have hw_prob : Matrix.IsProbVec w := isProbVec_pageRankVector hQstar_sto hγlam_nn hγlam_lt hu
  have hdet : IsUnit ((1 : Matrix S S ℝ) - γ • Q).det :=
    ((1 : Matrix S S ℝ) - γ • Q).isUnit_iff_isUnit_det.mp
      (isUnit_one_sub_smul_of_mul_perronRoot_lt_one hγ0 hγlam)
  have hx_eq : ((1 : Matrix S S ℝ) - γ • Q) *ᵥ x = b := by
    dsimp only [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hx_uniq : ∀ x' : S → ℝ, ((1 : Matrix S S ℝ) - γ • Q) *ᵥ x' = b → x' = x := fun x' hx' ↦ by
    calc x' = (((1 : Matrix S S ℝ) - γ • Q)⁻¹ * ((1 : Matrix S S ℝ) - γ • Q)) *ᵥ x' := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = x := by rw [← Matrix.mulVec_mulVec, hx']
  have hden : 0 < ∑ t, b t * ν t := sum_mul_pos_of_nonneg_of_exists_pos hb_nn hb_ne hν_pos
  let w' : S → ℝ := fun s ↦ ((1 - γ * lam) / (∑ t, b t * ν t)) * (x s * ν s)
  have hw'Q : w' ᵥ* Qstar = fun s ↦
      ((1 - γ * lam) / (∑ t, b t * ν t)) * ((ν s / lam) * (Q *ᵥ x) s) := by
    ext s
    calc (w' ᵥ* Qstar) s
        = ∑ k : S, (((1 - γ * lam) / ∑ t, b t * ν t) * (x k * ν k)) *
            ((ν s / (lam * ν k)) * Q s k) := by
            simp only [Matrix.vecMul, dotProduct, w', Qstar, timeRevDoobMatrix_apply]
      _ = ((1 - γ * lam) / ∑ t, b t * ν t) * ((ν s / lam) * ∑ k : S, Q s k * x k) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hlam_pos.ne', (hν_pos k).ne']
      _ = ((1 - γ * lam) / ∑ t, b t * ν t) * ((ν s / lam) * (Q *ᵥ x) s) := rfl
  have hpr : IsPageRankVector Qstar (γ * lam) u w' := by
    rw [isPageRankVector_iff]; ext s
    have hxs : γ * (Q *ᵥ x) s + b s = x s := by
      have hs := congrFun hx_eq s
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at hs
      linarith
    have hlhs : ((γ * lam) • (w' ᵥ* Qstar) + (1 - γ * lam) • u) s =
        ((1 - γ * lam) / (∑ t, b t * ν t)) * (ν s * (γ * (Q *ᵥ x) s + b s)) := by
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hw'Q]
      dsimp only [u]; rw [rewardRestartVec_apply]; field_simp [hlam_pos.ne', hden.ne']
    rw [hlhs, hxs]; simp only [w', mul_comm (ν s) (x s)]
  have hw'_eq : w' = w :=
    (isPageRankVector_iff_eq_pageRankVector hQstar_sto hγlam_nn hγlam_lt u w').mp hpr
  refine ⟨⟨hlam_pos, hlam_le⟩, ⟨hγlam_nn, hγlam_lt⟩, hu, hw_prob, fun s ↦ ?_, hx_eq, hx_uniq⟩
  have hws : w s = ((1 - γ * lam) / (∑ t, b t * ν t)) * (x s * ν s) := by rw [← hw'_eq]
  rw [hws]; field_simp [sub_ne_zero.mpr hγlam_lt.ne', hden.ne', (hν_pos s).ne']

/-- Zero right-hand side (`b = 0`) under `0 ≤ γ` and `γ * Matrix.perronRoot Q < 1`:
`(1 - γ • Q)⁻¹ *ᵥ 0 = 0` and uniqueness. -/
theorem transPoisson_zero_of_mul_perronRoot_lt_one {Q : Matrix S S ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγlam : γ * Matrix.perronRoot Q < 1) :
    ((1 : Matrix S S ℝ) - γ • Q)⁻¹ *ᵥ (0 : S → ℝ) = 0 ∧
      ∀ x : S → ℝ, ((1 : Matrix S S ℝ) - γ • Q) *ᵥ x = 0 ↔ x = 0 := by
  have hdet : IsUnit ((1 : Matrix S S ℝ) - γ • Q).det :=
    ((1 : Matrix S S ℝ) - γ • Q).isUnit_iff_isUnit_det.mp
      (isUnit_one_sub_smul_of_mul_perronRoot_lt_one hγ0 hγlam)
  refine ⟨Matrix.mulVec_zero _, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩⟩
  calc x = (((1 : Matrix S S ℝ) - γ • Q)⁻¹ * ((1 : Matrix S S ℝ) - γ • Q)) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- Zero right-hand side (`b = 0`) in Lemma 1: `(1 - γ • Q)⁻¹ *ᵥ 0 = 0` and uniqueness. -/
theorem transPoisson_zero {Q : Matrix S S ℝ} (hlam : Matrix.perronRoot Q < 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ((1 : Matrix S S ℝ) - γ • Q)⁻¹ *ᵥ (0 : S → ℝ) = 0 ∧
      ∀ x : S → ℝ, ((1 : Matrix S S ℝ) - γ • Q) *ᵥ x = 0 ↔ x = 0 :=
  transPoisson_zero_of_mul_perronRoot_lt_one hγ0 <|
    (mul_le_mul_of_nonneg_right hγ1 (Matrix.perronRoot_nonneg Q)).trans_lt
      (by simpa only [one_mul] using hlam)

end TransientPageRank

/-! ### 5. Boundary witnesses and concrete `Fin 2` witness -/

section WitnessesAndBoundaries

/-- Zero-reward boundary witness (`conference_final.tex:801, 814`): `rewardRestartVec 0 ν = 0` is
not a probability vector. -/
theorem not_isProbVec_rewardRestartVec_zero_qsd {S : Type*} [Fintype S] (Q : Matrix S S ℝ) :
    ¬ Matrix.IsProbVec (rewardRestartVec (0 : S → ℝ) (quasiStationaryDist Q)) := by
  intro hprob
  have hzero : rewardRestartVec (0 : S → ℝ) (quasiStationaryDist Q) = 0 := by
    ext s; simp [rewardRestartVec_apply]
  have hsum := hprob.sum_eq_one; rw [hzero] at hsum; simp at hsum

/-- Boundary witness (`conference_final.tex:802`): `(1 : Matrix (Fin 1) (Fin 1) ℝ)` is
row-substochastic and irreducible with `perronRoot = 1`, so at `γ = 1` (`γ * perronRoot Q = 1`)
the resolvent `1 - (1 : ℝ) • Q = 0` is singular. -/
theorem not_isUnit_one_sub_one_smul_id_fin_one :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    Q.IsRowSubstochastic ∧ Q.IsIrreducible ∧ Matrix.perronRoot Q = 1 ∧
      ¬ IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : ℝ) • Q) := by
  intro Q
  have hsub : Q.IsRowSubstochastic := Matrix.isRowSubstochastic_one
  have hsto : Q ∈ Matrix.rowStochastic ℝ (Fin 1) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨hsub.nonneg, fun i ↦ by fin_cases i; simp [Q]⟩
  have hirr : Q.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos hsub.nonneg).mpr fun i j ↦
      ⟨1, Nat.one_pos, by fin_cases i; fin_cases j; simp [Q]⟩
  refine ⟨hsub, hirr, Matrix.perronRoot_eq_one_of_mem_rowStochastic hsto, fun hu ↦ ?_⟩
  rw [one_smul, sub_self, Matrix.isUnit_iff_isUnit_det, Matrix.det_zero] at hu
  exact not_isUnit_zero hu

/-- Stochastic boundary witness (`conference_final.tex:797–816`): when `Q = 1` on `Fin 1` has
`Matrix.perronRoot Q = 1` and `γ = 1 / 2 < 1` (`γ * perronRoot Q = 1 / 2 < 1`),
`transPoisson_eq_pageRankVector` applies directly and yields `((1 - (1/2) • Q)⁻¹ *ᵥ ![3]) = ![6]`.
-/
theorem transPoisson_eq_pageRankVector_stochastic_boundary :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : Fin 1 → ℝ := ![(3 : ℝ)]
    Matrix.perronRoot Q = 1 ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • Q)⁻¹ *ᵥ b = ![(6 : ℝ)] := by
  intro Q b
  have hsub : Q.IsRowSubstochastic := Matrix.isRowSubstochastic_one
  have hsto : Q ∈ Matrix.rowStochastic ℝ (Fin 1) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨hsub.nonneg, fun i ↦ by fin_cases i; simp [Q]⟩
  have hirr : Q.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos hsub.nonneg).mpr fun i j ↦
      ⟨1, Nat.one_pos, by fin_cases i; fin_cases j; simp [Q]⟩
  have hperron : Matrix.perronRoot Q = 1 := Matrix.perronRoot_eq_one_of_mem_rowStochastic hsto
  have hlemma := transPoisson_eq_pageRankVector hsub hirr (γ := 1 / 2) (by norm_num)
    (by norm_num) (by rw [hperron]; norm_num) (b := b) (fun s ↦ by fin_cases s; norm_num [b])
    ⟨0, by norm_num [b]⟩
  refine ⟨hperron, ?_⟩
  have hsol : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 / 2 : ℝ) • Q) *ᵥ ![(6 : ℝ)] = b := by
    ext i; fin_cases i; norm_num [Q, b, Matrix.mulVec, dotProduct]
  exact (hlemma.2.2.2.2.2.2 ![(6 : ℝ)] hsol).symm

/-- Asymmetric irreducible strictly row-substochastic `2 × 2` witness `[[3/8, 1/4], [1/16, 3/8]]`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def finTwoTransMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3 / 8 : ℝ), 1 / 4], ![1 / 16, 3 / 8]]

/-- Definitional formula for `finTwoTransMatrix`. -/
theorem finTwoTransMatrix_def :
    finTwoTransMatrix = Matrix.of ![![(3 / 8 : ℝ), 1 / 4], ![1 / 16, 3 / 8]] := rfl

/-- Entrywise evaluation of `finTwoTransMatrix`. -/
@[simp, grind =]
theorem finTwoTransMatrix_apply (i j : Fin 2) :
    finTwoTransMatrix i j = ![![(3 / 8 : ℝ), 1 / 4], ![1 / 16, 3 / 8]] i j := rfl

/-- Non-vacuity witness verifying Section 3.3 and Lemma 1 at `γ = 1` on `finTwoTransMatrix`. -/
theorem finTwoTransMatrix_properties :
    let ν : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let h : Fin 2 → ℝ := ![(3 / 2 : ℝ), 3 / 4]
    let Qtilde := Matrix.of ![![(3 / 4 : ℝ), 1 / 4], ![1 / 4, 3 / 4]]
    finTwoTransMatrix.IsStrictlyRowSubstochastic ∧ finTwoTransMatrix.IsIrreducible ∧
      Matrix.perronRoot finTwoTransMatrix = 1 / 2 ∧
      quasiStationaryDist finTwoTransMatrix = ν ∧ perronRightEigenvector finTwoTransMatrix = h ∧
      doobTransformMatrix finTwoTransMatrix (1 / 2) h = Qtilde ∧
      timeRevDoobMatrix finTwoTransMatrix (1 / 2) ν = Qtilde ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • finTwoTransMatrix)⁻¹ *ᵥ ![(1 : ℝ), 2] =
        ![(3 : ℝ), 7 / 2] := by
  intro ν h Qtilde
  have hnn : ∀ i j : Fin 2, 0 ≤ finTwoTransMatrix i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoTransMatrix_apply]
  have hstrict : finTwoTransMatrix.IsStrictlyRowSubstochastic :=
    ⟨⟨hnn, fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, finTwoTransMatrix_apply]⟩,
      0, by norm_num [Fin.sum_univ_two, finTwoTransMatrix_apply]⟩
  have hirr : finTwoTransMatrix.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦
      ⟨1, Nat.one_pos, by fin_cases i <;> fin_cases j <;> norm_num [finTwoTransMatrix_apply]⟩
  have hQh : finTwoTransMatrix *ᵥ h = (1 / 2 : ℝ) • h := by
    ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h, finTwoTransMatrix_apply]
  have hperron := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num)
    (fun s ↦ by fin_cases s <;> norm_num [h]) hQh
  have hqsd : quasiStationaryDist finTwoTransMatrix = ν := by
    refine (eq_quasiStationaryDist_of_vecMul hirr (fun s ↦ by fin_cases s <;> norm_num [ν])
      (by norm_num [Fin.sum_univ_two, ν]) ?_).symm
    rw [hperron]; ext j; fin_cases j <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ν, finTwoTransMatrix_apply]
  have hright := (eq_perronRightEigenvector_of_mulVec hirr (hperron ▸ hQh)
    (by rw [hqsd]; norm_num [dotProduct, Fin.sum_univ_two, ν, h])).symm
  have hdoob : doobTransformMatrix finTwoTransMatrix (1 / 2) h = Qtilde := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [doobTransformMatrix_apply, finTwoTransMatrix_apply, h, Qtilde]
  have hqstar : timeRevDoobMatrix finTwoTransMatrix (1 / 2) ν = Qtilde := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [timeRevDoobMatrix_apply, finTwoTransMatrix_apply, ν, Qtilde]
  have hQtilde_sto : Qtilde ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    Matrix.mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Qtilde],
       fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, Qtilde]⟩
  have hu : rewardRestartVec ![(1 : ℝ), 2] ν = ![(1 / 5 : ℝ), 4 / 5] := by
    ext s; fin_cases s <;> norm_num [rewardRestartVec_apply, Fin.sum_univ_two, ν]
  have hpr : pageRankVector Qtilde (1 / 2) ![(1 / 5 : ℝ), 4 / 5] = ![(3 / 10 : ℝ), 7 / 10] := by
    symm; rw [← isPageRankVector_iff_eq_pageRankVector hQtilde_sto (by norm_num) (by norm_num),
      isPageRankVector_iff]
    ext i; fin_cases i <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Qtilde]
  have hlemma := transPoisson_eq_pageRankVector hstrict.isRowSubstochastic hirr
    (γ := 1) zero_le_one le_rfl (by rw [hperron]; norm_num) (b := ![(1 : ℝ), 2])
    (fun s ↦ by fin_cases s <;> norm_num) ⟨0, by norm_num⟩
  have hx : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • finTwoTransMatrix)⁻¹ *ᵥ ![(1 : ℝ), 2] =
      ![(3 : ℝ), 7 / 2] := by
    ext s; have hxs := hlemma.2.2.2.2.1 s
    rw [hqsd, hperron, hqstar, hu, one_mul, hpr] at hxs; rw [hxs]
    fin_cases s <;> norm_num [Fin.sum_univ_two, ν]
  exact ⟨hstrict, hirr, hperron, hqsd, hright, hdoob, hqstar, hx⟩

end WitnessesAndBoundaries

end Papers.arxiv_2605_00532
