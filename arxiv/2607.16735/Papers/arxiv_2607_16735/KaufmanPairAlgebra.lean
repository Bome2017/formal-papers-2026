module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.KaufmanFermions
public import Papers.arxiv_2607_16735.OnsagerDoubleIntegral
public import Papers.arxiv_2607_16735.TransferMatrix2DApprox
import Mathlib.Analysis.Matrix.Normed

/-!
# Kaufman Dispersion, Symmetrized Transfer Matrix, and Momentum-Pair Algebra

Onsager–Kaufman dispersion (`kaufmanGamma`, `kaufmanSignedGamma`), Hermitian symmetrization
(`V1Half`, `transfer2DApproxSym`), momentum-pair `ℂ`-algebra embedding (`pairE`, `pairAlgHom`),
and `2 × 2` Bogoliubov rotation (`pairB`, `pairC`, `pairU2`, `pairU2_conj_block`) for Mathieu
Gaudreault (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`, Section III.B, `line 289`, following
`\label{eq:tranfer_2d_10}`), under standard Lean axioms. Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2607_16735
open Complex Matrix
open scoped Matrix BigOperators ComplexConjugate

/-! ### Part 1: Kaufman dispersion `kaufmanGamma` and `kaufmanSignedGamma` -/
section Dispersion

/-- Positivity of `eta2D β J H` from `0 < β * J`. -/
theorem eta2D_pos_of_mul_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) : 0 < eta2D β J H := by
  rw [eta2D_eq_add_half_log_cosh]; linarith [Real.log_nonneg (Real.one_le_cosh (2 * β * H))]

/-- Onsager–Kaufman hyperbolic dispersion `γ(θ) = arcosh(2 / κ(η) - cos θ)`. -/
noncomputable def kaufmanGamma (β J H θ : ℝ) : ℝ :=
  Real.arcosh (2 / kappa2D (eta2D β J H) - Real.cos θ)
/-- Definitional formula for `kaufmanGamma`. -/
theorem kaufmanGamma_def (β J H θ : ℝ) :
    kaufmanGamma β J H θ = Real.arcosh (2 / kappa2D (eta2D β J H) - Real.cos θ) := by rfl

/-- Signed Kaufman dispersion `γ_r` in sector `σ`, taking `2 ω_a - 2 η` at `(σ = false, r = 0)`
and `kaufmanGamma β J H (kaufmanAngle n σ r)` elsewhere. -/
noncomputable def kaufmanSignedGamma (β J H : ℝ) (n : ℕ) (σ : Bool) (r : Fin n) : ℝ :=
  if !σ ∧ r.val = 0 then 2 * omega2DApprox β J H - 2 * eta2D β J H
  else kaufmanGamma β J H (kaufmanAngle n σ r)
/-- Definitional formula for `kaufmanSignedGamma`. -/
theorem kaufmanSignedGamma_def (β J H : ℝ) (n : ℕ) (σ : Bool) (r : Fin n) :
    kaufmanSignedGamma β J H n σ r =
      if !σ ∧ r.val = 0 then 2 * omega2DApprox β J H - 2 * eta2D β J H
      else kaufmanGamma β J H (kaufmanAngle n σ r) := by rfl

/-- In the even-parity sector `σ = true`, `kaufmanSignedGamma` equals `kaufmanGamma`. -/
@[simp] theorem kaufmanSignedGamma_true (β J H : ℝ) (n : ℕ) (r : Fin n) :
    kaufmanSignedGamma β J H n true r = kaufmanGamma β J H (kaufmanAngle n true r) := by
  simp [kaufmanSignedGamma_def]

private lemma two_div_kappa2D_ge_two {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    2 ≤ 2 / kappa2D (eta2D β J H) := by
  rw [le_div_iff₀ (kappa2D_pos_of_pos (eta2D_pos_of_mul_pos hβJ H))]
  linarith [kappa2D_le_one (eta2D β J H)]

/-- Hyperbolic cosine identity for `kaufmanGamma` when `0 < β * J`. -/
theorem cosh_kaufmanGamma {β J : ℝ} (hβJ : 0 < β * J) (H θ : ℝ) :
    Real.cosh (kaufmanGamma β J H θ) =
        Real.cosh (2 * omega2DApprox β J H) * Real.cosh (2 * eta2D β J H) -
          Real.sinh (2 * omega2DApprox β J H) * Real.sinh (2 * eta2D β J H) * Real.cos θ ∧
      Real.cosh (kaufmanGamma β J H θ) = 2 / kappa2D (eta2D β J H) - Real.cos θ := by
  have hc2 : Real.cosh (kaufmanGamma β J H θ) = 2 / kappa2D (eta2D β J H) - Real.cos θ := by
    rw [kaufmanGamma_def,
      Real.cosh_arcosh (by linarith [two_div_kappa2D_ge_two hβJ H, Real.cos_le_one θ])]
  have hcc := two_mul_cosh_two_omega2DApprox_mul_cosh_two_eta2D hβJ H
  have hss := sinh_two_omega2DApprox_mul_sinh_two_eta2D hβJ H
  exact ⟨by rw [hc2, hss, one_mul]; linarith [show 4 / kappa2D (eta2D β J H) =
    2 * (2 / kappa2D (eta2D β J H)) by ring], hc2⟩

/-- Nonnegativity of `kaufmanGamma β J H θ` for `0 < β * J`. -/
theorem kaufmanGamma_nonneg {β J : ℝ} (hβJ : 0 < β * J) (H θ : ℝ) : 0 ≤ kaufmanGamma β J H θ := by
  rw [kaufmanGamma_def]
  exact Real.arcosh_nonneg (by linarith [two_div_kappa2D_ge_two hβJ H, Real.cos_le_one θ])

/-- Strict positivity of `kaufmanGamma β J H θ` whenever `0 < β * J` and `κ(η) < 1`. -/
theorem kaufmanGamma_pos_of_kappa_lt_one {β J : ℝ} (hβJ : 0 < β * J) {H : ℝ}
    (hκ : kappa2D (eta2D β J H) < 1) (θ : ℝ) : 0 < kaufmanGamma β J H θ := by
  have h2κ : 2 < 2 / kappa2D (eta2D β J H) :=
    (lt_div_iff₀ (kappa2D_pos_of_pos (eta2D_pos_of_mul_pos hβJ H))).mpr (by linarith)
  rw [kaufmanGamma_def]; exact Real.arcosh_pos (by linarith [Real.cos_le_one θ])

private lemma eq_of_cosh_eq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Real.cosh x = Real.cosh y) : x = y := by rw [← Real.arcosh_cosh hx, h, Real.arcosh_cosh hy]

/-- Absolute value of `kaufmanSignedGamma` equals `kaufmanGamma` for all modes when `0 < β * J`. -/
theorem abs_kaufmanSignedGamma_eq {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ)
    (σ : Bool) (r : Fin n) :
    |kaufmanSignedGamma β J H n σ r| = kaufmanGamma β J H (kaufmanAngle n σ r) := by
  rw [kaufmanSignedGamma_def]; split_ifs with h
  · have hθ : kaufmanAngle n σ r = 0 := by cases σ <;> simp [kaufmanAngle_def, h.2] at h ⊢
    rw [hθ]; refine eq_of_cosh_eq_of_nonneg (abs_nonneg _) (kaufmanGamma_nonneg hβJ H 0) ?_
    rw [Real.cosh_abs, Real.cosh_sub, (cosh_kaufmanGamma hβJ H 0).1, Real.cos_zero, mul_one]
  · exact abs_of_nonneg (kaufmanGamma_nonneg hβJ H _)

/-- For any paired mode `r < kaufmanRefl n σ r`, its angle lies strictly inside `(0, π)`. -/
theorem kaufmanAngle_mem_Ioo_of_lt_refl {n : ℕ} [NeZero n] {σ : Bool} {r : Fin n}
    (hlt : r.val < (kaufmanRefl n σ r).val) : kaufmanAngle n σ r ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  cases σ
  · have hr0 : r.val ≠ 0 := fun h0 ↦ by simp [kaufmanRefl_def, h0] at hlt
    have : 2 * (r.val : ℝ) < (n : ℝ) := by
      exact_mod_cast (by simp [kaufmanRefl_def, hr0] at hlt; omega : 2 * r.val < n)
    simp only [kaufmanAngle_def, Bool.false_eq_true, ↓reduceIte]
    exact ⟨div_pos (mul_pos (mul_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)))
      Real.pi_pos) hn0, (div_lt_iff₀ hn0).mpr (by nlinarith [Real.pi_pos])⟩
  · have : 2 * (r.val : ℝ) + 1 < (n : ℝ) := by
      exact_mod_cast (by simp [kaufmanRefl_def] at hlt; omega : 2 * r.val + 1 < n)
    simp only [kaufmanAngle_def, ↓reduceIte]
    exact ⟨div_pos (mul_pos (by positivity) Real.pi_pos) hn0,
      (div_lt_iff₀ hn0).mpr (by nlinarith [Real.pi_pos])⟩

/-- Strict positivity of `kaufmanGamma` on paired modes `r < kaufmanRefl n σ r` for `0 < β * J`. -/
theorem kaufmanGamma_pos_of_lt_refl {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) {n : ℕ} [NeZero n]
    {σ : Bool} {r : Fin n} (hlt : r.val < (kaufmanRefl n σ r).val) :
    0 < kaufmanGamma β J H (kaufmanAngle n σ r) := by
  have ⟨h1, h2⟩ := kaufmanAngle_mem_Ioo_of_lt_refl hlt
  have hcos : Real.cos (kaufmanAngle n σ r) < 1 := by
    nlinarith [Real.sin_pos_of_pos_of_lt_pi h1 h2, Real.sin_sq_add_cos_sq (kaufmanAngle n σ r),
      Real.cos_le_one (kaufmanAngle n σ r)]
  rw [kaufmanGamma_def]; exact Real.arcosh_pos (by linarith [two_div_kappa2D_ge_two hβJ H])

end Dispersion

/-! ### Part 2: Half-step `V1Half`, Hermitian symmetrization `transfer2DApproxSym`, and traces -/
section Symmetrization

/-- Product of exponentials of commuting matrices over a nodup list equals `exp (∑ ...)`. -/
theorem list_prod_exp_eq_exp_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {l : List α} (hl : l.Nodup) (f : α → Matrix ι ι ℂ)
    (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b)) :
    (l.map fun a ↦ NormedSpace.exp (f a)).prod = NormedSpace.exp (∑ a ∈ l.toFinset, f a) := by
  induction l with
  | nil => simp [NormedSpace.exp_zero]
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
    rw [ih ht (fun x hx y hy ↦ hc x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)),
      Finset.sum_insert (by simpa [List.mem_toFinset] using ha), ← Matrix.exp_add_of_commute _ _
        (Commute.sum_right _ _ _ fun b hb ↦ hc a List.mem_cons_self b
          (List.mem_cons_of_mem a (List.mem_toFinset.mp hb)))]

/-- Half-step transverse-field exponential `V₁(ω/2) = ∏_k exp((ω/2) X_k)`. -/
noncomputable def V1Half (ω : ℝ) (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.ofFn fun k : Fin n ↦ NormedSpace.exp (((ω / 2 : ℝ) : ℂ) • pauliXSite k)).prod
/-- Definitional formula for `V1Half`. -/
theorem V1Half_def (ω : ℝ) (n : ℕ) : V1Half ω n =
    (List.ofFn fun k : Fin n ↦ NormedSpace.exp (((ω / 2 : ℝ) : ℂ) • pauliXSite k)).prod := by rfl
/-- Exponential-sum representation of `V1Half`. -/
theorem V1Half_eq_exp_sum (ω : ℝ) (n : ℕ) :
    V1Half ω n = NormedSpace.exp (((ω / 2 : ℝ) : ℂ) • ∑ k : Fin n, pauliXSite k) := by
  rw [V1Half_def, List.ofFn_eq_map, list_prod_exp_eq_exp_sum (List.nodup_finRange n) _
    (fun a _ b _ ↦ (commute_pauliXSite a b).smul_left _ |>.smul_right _),
    List.toFinset_finRange, ← Finset.smul_sum]
/-- Multiplicative semigroup law `V1Half ω₁ n * V1Half ω₂ n = V1Half (ω₁ + ω₂) n`. -/
theorem V1Half_mul (ω₁ ω₂ : ℝ) (n : ℕ) : V1Half ω₁ n * V1Half ω₂ n = V1Half (ω₁ + ω₂) n := by
  rw [V1Half_eq_exp_sum, V1Half_eq_exp_sum, V1Half_eq_exp_sum,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _), ← add_smul]
  congr 2; push_cast; ring
/-- Right inverse law `V1Half ω n * V1Half (-ω) n = 1`. -/
@[simp] theorem V1Half_mul_neg (ω : ℝ) (n : ℕ) : V1Half ω n * V1Half (-ω) n = 1 := by
  rw [V1Half_mul, add_neg_cancel, V1Half_eq_exp_sum]; simp [NormedSpace.exp_zero]
/-- Left inverse law `V1Half (-ω) n * V1Half ω n = 1`. -/
@[simp] theorem V1Half_neg_mul (ω : ℝ) (n : ℕ) : V1Half (-ω) n * V1Half ω n = 1 := by
  rw [V1Half_mul, neg_add_cancel, V1Half_eq_exp_sum]; simp [NormedSpace.exp_zero]
/-- `V1Half ω n` is Hermitian for every real `ω`. -/
theorem V1Half_isHermitian (ω : ℝ) (n : ℕ) : (V1Half ω n).IsHermitian := by
  rw [V1Half_eq_exp_sum]; refine exp_smul_isHermitian ?_ (ω / 2)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ pauliXSite_conjTranspose k
/-- `V1Half ω n` commutes with `spinFlipOp n`. -/
theorem commute_spinFlipOp_V1Half (ω : ℝ) (n : ℕ) : Commute (spinFlipOp n) (V1Half ω n) := by
  rw [V1Half_def]; refine Commute.list_prod_right _ _ fun _ hm ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hm
  rw [matrix_exp_smul_of_sq_eq_one (pauliXSite_mul_self k)]
  exact ((Commute.one_right _).smul_right _).add_right
    ((commute_spinFlipOp_pauliXSite k).smul_right _)

private lemma commute_sectorProj_of_spinFlipOp {n : ℕ} (σ : Bool)
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (h : Commute (spinFlipOp n) M) :
    Commute (sectorProj n σ) M := by
  rw [sectorProj_def]; exact ((Commute.one_left _).add_left (h.smul_left _)).smul_left _
/-- `V1Half ω n` commutes with `sectorProj n σ`. -/
theorem commute_sectorProj_V1Half (ω : ℝ) (n : ℕ) (σ : Bool) :
    Commute (sectorProj n σ) (V1Half ω n) :=
  commute_sectorProj_of_spinFlipOp σ (commute_spinFlipOp_V1Half ω n)

/-- Hermitian symmetrization `transfer2DApproxSym = C_n • (V1Half(ω_a) * V2(η) * V1Half(ω_a))`. -/
noncomputable def transfer2DApproxSym (β J H : ℝ) (n : ℕ) [NeZero n] :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((√(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n : ℝ) : ℂ) •
    (V1Half (omega2DApprox β J H) n * (List.ofFn fun k : Fin n ↦
      NormedSpace.exp ((eta2D β J H : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod *
      V1Half (omega2DApprox β J H) n)
/-- Definitional formula for `transfer2DApproxSym`. -/
theorem transfer2DApproxSym_def (β J H : ℝ) (n : ℕ) [NeZero n] :
    transfer2DApproxSym β J H n =
      ((√(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n : ℝ) : ℂ) •
        (V1Half (omega2DApprox β J H) n * (List.ofFn fun k : Fin n ↦ NormedSpace.exp
          ((eta2D β J H : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod *
          V1Half (omega2DApprox β J H) n) := by rfl

/-- `transfer2DApproxSym β J H n` is Hermitian. -/
theorem transfer2DApproxSym_isHermitian (β J H : ℝ) (n : ℕ) [NeZero n] :
    (transfer2DApproxSym β J H n).IsHermitian := by
  have hV2 : ((List.ofFn fun k : Fin n ↦ NormedSpace.exp ((eta2D β J H : ℂ) •
      (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod).IsHermitian := by
    rw [List.ofFn_eq_map, list_prod_exp_eq_exp_sum (List.nodup_finRange n) _ (fun a _ b _ ↦
      ((((commute_pauliZSite a b).mul_right (commute_pauliZSite a _)).mul_left
        ((commute_pauliZSite _ b).mul_right (commute_pauliZSite _ _))).smul_left _).smul_right _),
      List.toFinset_finRange, ← Finset.smul_sum]
    refine exp_smul_isHermitian ?_ (eta2D β J H)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.conjTranspose_mul, pauliZSite_conjTranspose,
      pauliZSite_conjTranspose, (commute_pauliZSite _ _).eq]
  rw [transfer2DApproxSym_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (V1Half_isHermitian _ _).eq, hV2.eq, Matrix.mul_assoc]

/-- Exact similarity relating `transfer2DApproxSym` and `transfer2DApprox`. -/
theorem V1Half_mul_transfer2DApproxSym_mul_V1Half_neg (β J H : ℝ) (n : ℕ) [NeZero n] :
    V1Half (omega2DApprox β J H) n * transfer2DApproxSym β J H n *
        V1Half (-omega2DApprox β J H) n = transfer2DApprox β J H n := by
  have hV1 : V1Half (omega2DApprox β J H) n * V1Half (omega2DApprox β J H) n =
      (List.ofFn fun k : Fin n ↦
        NormedSpace.exp ((omega2DApprox β J H : ℂ) • pauliXSite k)).prod := by
    rw [V1Half_mul, V1Half_eq_exp_sum, List.ofFn_eq_map, list_prod_exp_eq_exp_sum
      (List.nodup_finRange n) _
      (fun a _ b _ ↦ (commute_pauliXSite a b).smul_left _ |>.smul_right _),
      List.toFinset_finRange, ← Finset.smul_sum]; congr 2; push_cast; ring
  rw [transfer2DApproxSym_def, transfer2DApprox_def, mul_smul_comm, smul_mul_assoc]; congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V1Half _ n) (V1Half _ n), hV1, V1Half_mul_neg, mul_one]

/-- Power similarity: `T_a^k = V1Half(ω_a) * T_sym^k * V1Half(-ω_a)`. -/
theorem transfer2DApprox_pow_eq_conj_sym (β J H : ℝ) (n : ℕ) [NeZero n] (k : ℕ) :
    (transfer2DApprox β J H n) ^ k =
      V1Half (omega2DApprox β J H) n * (transfer2DApproxSym β J H n) ^ k *
        V1Half (-omega2DApprox β J H) n := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, ← V1Half_mul_transfer2DApproxSym_mul_V1Half_neg β J H n]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V1Half (-omega2DApprox β J H) n), V1Half_neg_mul, one_mul]

/-- `spinFlipOp n` commutes with `transfer2DApproxSym β J H n`. -/
theorem commute_spinFlipOp_transfer2DApproxSym (β J H : ℝ) (n : ℕ) [NeZero n] :
    Commute (spinFlipOp n) (transfer2DApproxSym β J H n) := by
  have hsym : transfer2DApproxSym β J H n = V1Half (-omega2DApprox β J H) n *
      transfer2DApprox β J H n * V1Half (omega2DApprox β J H) n := by
    rw [← V1Half_mul_transfer2DApproxSym_mul_V1Half_neg β J H n]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V1Half _ n) (V1Half _ n), V1Half_neg_mul, one_mul, mul_one]
  rw [hsym]; exact ((commute_spinFlipOp_V1Half _ n).mul_right
    (commute_spinFlipOp_transfer2DApprox β J H n)).mul_right (commute_spinFlipOp_V1Half _ n)
/-- `sectorProj n σ` commutes with `transfer2DApprox β J H n`. -/
theorem commute_sectorProj_transfer2DApprox (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    Commute (sectorProj n σ) (transfer2DApprox β J H n) :=
  commute_sectorProj_of_spinFlipOp σ (commute_spinFlipOp_transfer2DApprox β J H n)
/-- `sectorProj n σ` commutes with `transfer2DApproxSym β J H n`. -/
theorem commute_sectorProj_transfer2DApproxSym (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    Commute (sectorProj n σ) (transfer2DApproxSym β J H n) :=
  commute_sectorProj_of_spinFlipOp σ (commute_spinFlipOp_transfer2DApproxSym β J H n)
/-- Trace equality `Tr(T_a^k) = Tr(T_sym^k)`. -/
theorem trace_transfer2DApprox_pow (β J H : ℝ) (n : ℕ) [NeZero n] (k : ℕ) :
    ((transfer2DApprox β J H n) ^ k).trace = ((transfer2DApproxSym β J H n) ^ k).trace := by
  rw [transfer2DApprox_pow_eq_conj_sym, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    V1Half_neg_mul, one_mul]
/-- Sector trace equality `Tr(P_σ T_a^k) = Tr(P_σ T_sym^k)`. -/
theorem trace_sectorProj_mul_transfer2DApprox_pow (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool)
    (k : ℕ) : (sectorProj n σ * (transfer2DApprox β J H n) ^ k).trace =
      (sectorProj n σ * (transfer2DApproxSym β J H n) ^ k).trace := by
  rw [transfer2DApprox_pow_eq_conj_sym, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (commute_sectorProj_V1Half _ n σ).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm (V1Half (omega2DApprox β J H) n), Matrix.mul_assoc, Matrix.mul_assoc,
    V1Half_neg_mul, mul_one]

end Symmetrization

/-! ### Part 3: Momentum-pair $\mathfrak{su}(2)$ algebra and `2 × 2` Bogoliubov block -/
section PairAlgebra

private lemma spinFlipOp_anticommute_kaufmanMode (n : ℕ) (σ : Bool) (r : Fin n) :
    spinFlipOp n * kaufmanMode n σ r = -(kaufmanMode n σ r * spinFlipOp n) := by
  have hjw (t : Fin n) : spinFlipOp n * jwFermion t = -(jwFermion t * spinFlipOp n) := by
    have ht := t.isLt
    rw [jwFermion_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc,
      eq_neg_of_add_eq_zero_left (spinFlipOp_anticommute_jwGamma (n := n) ⟨2 * t.val, by omega⟩),
      eq_neg_of_add_eq_zero_left
        (spinFlipOp_anticommute_jwGamma (n := n) ⟨2 * t.val + 1, by omega⟩),
      smul_neg, ← neg_add, ← smul_neg]
  rw [kaufmanMode_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    ← smul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
    rw [mul_smul_comm, smul_mul_assoc, hjw t, smul_neg])

private lemma spinFlipOp_anticommute_kaufmanMode_adjoint (n : ℕ) (σ : Bool) (r : Fin n) :
    spinFlipOp n * (kaufmanMode n σ r)ᴴ = -((kaufmanMode n σ r)ᴴ * spinFlipOp n) := by
  have h := congrArg conjTranspose (spinFlipOp_anticommute_kaufmanMode n σ r)
  simp only [Matrix.conjTranspose_mul, spinFlipOp_conjTranspose, Matrix.conjTranspose_neg] at h
  exact eq_neg_of_add_eq_zero_right (by rw [h]; abel)

/-- Anticommutation `a_r a_s = -a_s a_r` for Kaufman Fourier modes. -/
theorem kaufmanMode_anti {n : ℕ} (σ : Bool) (r s : Fin n) :
    kaufmanMode n σ r * kaufmanMode n σ s = -(kaufmanMode n σ s * kaufmanMode n σ r) :=
  eq_neg_of_add_eq_zero_left (kaufmanMode_anticommute n σ r s)

/-- Anticommutation `a_r† a_s† = -a_s† a_r†` for adjoint Kaufman Fourier modes. -/
theorem kaufmanMode_adj_anti {n : ℕ} (σ : Bool) (r s : Fin n) :
    (kaufmanMode n σ r)ᴴ * (kaufmanMode n σ s)ᴴ =
      -((kaufmanMode n σ s)ᴴ * (kaufmanMode n σ r)ᴴ) := by
  have h := congrArg conjTranspose (kaufmanMode_anticommute n σ s r)
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma kaufmanMode_adj_anti_ne {n : ℕ} [NeZero n] (σ : Bool) {r s : Fin n} (hrs : r ≠ s) :
    (kaufmanMode n σ r)ᴴ * kaufmanMode n σ s = -(kaufmanMode n σ s * (kaufmanMode n σ r)ᴴ) := by
  have h := kaufmanMode_adjoint_anticommute n σ r s
  rw [ite_eq_right hrs] at h; exact eq_neg_of_add_eq_zero_left h

private lemma kaufmanMode_mul_adj_self {n : ℕ} [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanMode n σ r * (kaufmanMode n σ r)ᴴ = 1 - kaufmanNum n σ r := by
  have h := kaufmanMode_adjoint_anticommute n σ r r
  simp only [↓reduceIte, ← kaufmanNum_def] at h; exact eq_sub_of_add_eq' h

private lemma commute_mul_anti {M : Type*} [Ring M] {x c d : M} (h1 : x * c = -(c * x))
    (h2 : x * d = -(d * x)) : Commute x (c * d) := by
  rw [Commute, SemiconjBy, ← mul_assoc, h1, neg_mul, mul_assoc, h2, mul_neg, neg_neg, mul_assoc]

private lemma commute_quad_disjoint {n : ℕ} [NeZero n] (σ : Bool) {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (sa sb sc sd : Bool) :
    let op (x : Fin n) (f : Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      if f then (kaufmanMode n σ x)ᴴ else kaufmanMode n σ x
    Commute (op a sa * op b sb) (op c sc * op d sd) := by
  intro op
  have hanti (x y : Fin n) (hxy : x ≠ y) (fx fy : Bool) :
      op x fx * op y fy = -(op y fy * op x fx) := by
    cases fx <;> cases fy <;> dsimp [op]
    · exact kaufmanMode_anti σ x y
    · exact eq_neg_of_add_eq_zero_right (by
        have h := kaufmanMode_adjoint_anticommute n σ y x; rwa [ite_eq_right hxy.symm] at h)
    · exact kaufmanMode_adj_anti_ne σ hxy
    · exact kaufmanMode_adj_anti σ x y
  exact (commute_mul_anti (hanti a c hac sa sc) (hanti a d had sa sd)).mul_left
    (commute_mul_anti (hanti b c hbc sb sc) (hanti b d hbd sb sd))

/-- Matrix units `E_{ab}` spanning the even-parity `2 × 2` pair subspace for `(r, r')`. -/
noncomputable def pairE (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) (a b : Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  match a, b with
  | false, false => kaufmanNum n σ r * kaufmanNum n σ (kaufmanRefl n σ r)
  | false, true  => (kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ
  | true,  false => kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r
  | true,  true  => (1 - kaufmanNum n σ r) * (1 - kaufmanNum n σ (kaufmanRefl n σ r))

/-- Adjoint identity `(pairE n σ r a b)ᴴ = pairE n σ r b a`. -/
theorem pairE_conjTranspose (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) (a b : Bool) :
    (pairE n σ r a b)ᴴ = pairE n σ r b a := by
  cases a <;> cases b <;> dsimp [pairE]
  · rw [Matrix.conjTranspose_mul, kaufmanNum_conjTranspose, kaufmanNum_conjTranspose,
      (commute_kaufmanNum n σ _ r).eq]
  · simp
  · simp
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, kaufmanNum_conjTranspose, kaufmanNum_conjTranspose,
      ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
        (commute_kaufmanNum n σ _ r))).eq]

/-- Matrix-unit multiplication table `E_{ab} E_{cd} = δ_{bc} E_{ad}` for `r ≠ r'`. -/
theorem pairE_mul {n : ℕ} [NeZero n] (σ : Bool) {r : Fin n} (hne : r ≠ kaufmanRefl n σ r)
    (a b c d : Bool) :
    pairE n σ r a b * pairE n σ r c d = if b = c then pairE n σ r a d else 0 := by
  let r' := kaufmanRefl n σ r; have hne' : r ≠ r' := hne
  have hadj {x y u v : Bool} {z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
      (h : pairE n σ r x y * pairE n σ r u v = z) : pairE n σ r v u * pairE n σ r y x = zᴴ := by
    simpa [pairE_conjTranspose] using congrArg conjTranspose h
  have h10 : pairE n σ r false true * pairE n σ r false true = 0 := by
    dsimp [pairE]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kaufmanMode n σ r')ᴴ,
      kaufmanMode_adj_anti σ r' r, neg_mul, mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      kaufmanMode_adjoint_mul_self, zero_mul, zero_mul, neg_zero]
  have hNm (x y : Fin n) (hxy : x ≠ y) : Commute (kaufmanNum n σ x) (kaufmanMode n σ y) := by
    rw [kaufmanNum_def]; exact (commute_mul_anti (eq_neg_of_add_eq_zero_right (by
      have h := kaufmanMode_adjoint_anticommute n σ x y; rwa [ite_eq_right hxy] at h))
      (kaufmanMode_anti σ y x)).symm
  have hNma (x y : Fin n) (hxy : x ≠ y) : Commute (kaufmanNum n σ x) (kaufmanMode n σ y)ᴴ := by
    rw [kaufmanNum_def]
    exact (commute_mul_anti (kaufmanMode_adj_anti σ y x) (kaufmanMode_adj_anti_ne σ hxy.symm)).symm
  have hft_tf : pairE n σ r false true * pairE n σ r true false = pairE n σ r false false := by
    dsimp [pairE]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kaufmanMode n σ r')ᴴ, ← kaufmanNum_def,
      (hNm r' r hne'.symm).eq, ← Matrix.mul_assoc, ← kaufmanNum_def]
  have htf_ft : pairE n σ r true false * pairE n σ r false true = pairE n σ r true true := by
    dsimp [pairE]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kaufmanMode n σ r),
      kaufmanMode_mul_adj_self, ← Matrix.mul_assoc,
      ((Commute.one_right _).sub_right (hNm r r' hne').symm).eq, Matrix.mul_assoc,
      kaufmanMode_mul_adj_self]
  have hff_ft : pairE n σ r false false * pairE n σ r false true = pairE n σ r false true := by
    have hN (s : Fin n) : kaufmanNum n σ s * (kaufmanMode n σ s)ᴴ = (kaufmanMode n σ s)ᴴ := by
      rw [kaufmanNum_def, Matrix.mul_assoc, kaufmanMode_mul_adj_self, mul_sub, mul_one,
        kaufmanNum_def, ← Matrix.mul_assoc, kaufmanMode_adjoint_mul_self, zero_mul, sub_zero]
    dsimp [pairE]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kaufmanNum n σ r'),
      (hNma r' r hne'.symm).eq, Matrix.mul_assoc, hN r', ← Matrix.mul_assoc, hN r]
  have hft_tt : pairE n σ r false true * pairE n σ r true true = pairE n σ r false true := by
    have hZ (s : Fin n) : (kaufmanMode n σ s)ᴴ * (1 - kaufmanNum n σ s) = (kaufmanMode n σ s)ᴴ := by
      rw [mul_sub, mul_one, kaufmanNum_def, ← Matrix.mul_assoc, kaufmanMode_adjoint_mul_self,
        zero_mul, sub_zero]
    dsimp [pairE]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kaufmanMode n σ r')ᴴ,
      ((Commute.one_right _).sub_right (hNma r r' hne').symm).eq, Matrix.mul_assoc, hZ r',
      ← Matrix.mul_assoc, hZ r]
  have htf_ff := by simpa [pairE_conjTranspose] using hadj hff_ft
  have htt_tf := by simpa [pairE_conjTranspose] using hadj hft_tt
  have hff_ff : pairE n σ r false false * pairE n σ r false false = pairE n σ r false false := by
    rw [← hft_tf, Matrix.mul_assoc, show pairE n σ r true false * (pairE n σ r false true *
      pairE n σ r true false) = pairE n σ r true false by rw [hft_tf, htf_ff]]
  have htt_tt : pairE n σ r true true * pairE n σ r true true = pairE n σ r true true := by
    rw [← htf_ft, Matrix.mul_assoc, show pairE n σ r false true * (pairE n σ r true false *
      pairE n σ r false true) = pairE n σ r false true by rw [htf_ft, hft_tt]]
  have hft_ff : pairE n σ r false true * pairE n σ r false false = 0 := by
    rw [← hft_tf, ← Matrix.mul_assoc, h10, zero_mul]
  have htt_ft : pairE n σ r true true * pairE n σ r false true = 0 := by
    rw [← htf_ft, Matrix.mul_assoc, h10, mul_zero]
  have htf_tt := by simpa [pairE_conjTranspose] using hadj htt_ft
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [hff_ff, hff_ft, hft_ff, h10, hft_tf, hft_tt, htf_ff, htf_ft, htf_tt, htt_ft, htt_tf,
      htt_tt, hadj h10, hadj hft_ff,
      show pairE n σ r false false * pairE n σ r true true = 0 by
        rw [← hft_tf, Matrix.mul_assoc, htf_tt, mul_zero],
      show pairE n σ r true true * pairE n σ r false false = 0 by
        rw [← htf_ft, Matrix.mul_assoc, hft_ff, mul_zero]]

/-- Unital `ℂ`-algebra embedding `ℂ × M₂(ℂ) →ₐ[ℂ] M_{2^n}(ℂ)` on the pair `(r, r')`. -/
noncomputable def pairAlgHom {n : ℕ} [NeZero n] (σ : Bool) {r : Fin n}
    (hne : r ≠ kaufmanRefl n σ r) :
    (ℂ × Matrix Bool Bool ℂ) →ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun p := p.1 • (1 - pairE n σ r false false - pairE n σ r true true) +
    ∑ a : Bool, ∑ b : Bool, p.2 a b • pairE n σ r a b
  map_one' := by
    simp only [Prod.fst_one, one_smul, Prod.snd_one, Fintype.sum_bool, Matrix.one_apply,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_smul, add_zero, zero_add]; abel
  map_mul' p q := by
    have hP0 : (1 - pairE n σ r false false - pairE n σ r true true) *
        (1 - pairE n σ r false false - pairE n σ r true true) =
        1 - pairE n σ r false false - pairE n σ r true true := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, pairE_mul σ hne, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, sub_zero]; abel
    have hPE (a b : Bool) : (1 - pairE n σ r false false - pairE n σ r true true) *
        pairE n σ r a b = 0 := by cases a <;> simp [sub_mul, pairE_mul σ hne]
    have hEP (a b : Bool) : pairE n σ r a b *
        (1 - pairE n σ r false false - pairE n σ r true true) = 0 := by
      cases b <;> simp [mul_sub, pairE_mul σ hne]
    simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      hP0, hPE, hEP, smul_zero, add_zero, zero_add, smul_smul, Matrix.mul_apply,
      Fintype.sum_bool, pairE_mul σ hne, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    congr 1; · rw [mul_comm]
    · simp only [smul_add, add_smul, smul_smul]; module
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]; abel
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one,
      Prod.snd_one, smul_eq_mul, mul_one, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_zero, zero_smul, add_zero,
      zero_add, smul_sub]; abel

/-- `pairAlgHom` is a `*`-homomorphism. -/
theorem pairAlgHom_conjTranspose {n : ℕ} [NeZero n] (σ : Bool) {r : Fin n}
    (hne : r ≠ kaufmanRefl n σ r) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    (pairAlgHom σ hne (c, A))ᴴ = pairAlgHom σ hne (star c, Aᴴ) := by
  change (c • (1 - pairE n σ r false false - pairE n σ r true true) +
      ∑ a : Bool, ∑ b : Bool, A a b • pairE n σ r a b)ᴴ =
    star c • (1 - pairE n σ r false false - pairE n σ r true true) +
      ∑ a : Bool, ∑ b : Bool, Aᴴ a b • pairE n σ r a b
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, pairE_conjTranspose,
    Matrix.conjTranspose_apply]; congr 1; exact Finset.sum_comm

/-- `pairAlgHom` intertwines the matrix exponential. -/
theorem pairAlgHom_exp {n : ℕ} [NeZero n] (σ : Bool) {r : Fin n}
    (hne : r ≠ kaufmanRefl n σ r) (A : Matrix Bool Bool ℂ) :
    NormedSpace.exp (pairAlgHom σ hne (0, A)) = pairAlgHom σ hne (1, NormedSpace.exp A) := by
  let _ := @Matrix.linftyOpNormedRing
  let _ := @Matrix.linftyOpNormedAlgebra
  have hexp := NormedSpace.map_exp (pairAlgHom σ hne)
    (pairAlgHom σ hne).toLinearMap.continuous_of_finiteDimensional (0, A)
  have hprod : NormedSpace.exp ((0 : ℂ), A) = (1, NormedSpace.exp A) :=
    Prod.ext ((NormedSpace.map_exp (RingHom.fst ℂ (Matrix Bool Bool ℂ)) continuous_fst
        ((0 : ℂ), A)).trans (by simp [NormedSpace.exp_zero]))
      (NormedSpace.map_exp (RingHom.snd ℂ (Matrix Bool Bool ℂ)) continuous_snd ((0 : ℂ), A))
  exact hexp.symm.trans (congrArg _ hprod)

private lemma commute_pairAlgHom_of_gens {n : ℕ} [NeZero n] (σ : Bool) {r : Fin n}
    (hr : r ≠ kaufmanRefl n σ r) {x : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h1 : Commute x (kaufmanNum n σ r)) (h2 : Commute x (kaufmanNum n σ (kaufmanRefl n σ r)))
    (h3 : Commute x ((kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ))
    (h4 : Commute x (kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r))
    (p : ℂ × Matrix Bool Bool ℂ) : Commute x (pairAlgHom σ hr p) := by
  have hx (a b : Bool) : Commute x (pairE n σ r a b) := by
    cases a <;> cases b <;> dsimp [pairE]
    · exact h1.mul_right h2
    · exact h3
    · exact h4
    · exact ((Commute.one_right _).sub_right h1).mul_right ((Commute.one_right _).sub_right h2)
  change Commute x (p.1 • (1 - pairE n σ r false false - pairE n σ r true true) +
    ∑ a : Bool, ∑ b : Bool, p.2 a b • pairE n σ r a b)
  exact ((((Commute.one_right x).sub_right (hx false false)).sub_right (hx true true)).smul_right
    p.1).add_right (Commute.sum_right _ _ _ fun a _ ↦
      Commute.sum_right _ _ _ fun b _ ↦ (hx a b).smul_right _)

/-- Number operator `kaufmanNum n σ a` commutes with `pairAlgHom σ hr` when `a ∉ {r, r'}`. -/
theorem commute_kaufmanNum_pairAlgHom {n : ℕ} [NeZero n] (σ : Bool) {a r : Fin n}
    (hr : r ≠ kaufmanRefl n σ r) (ha1 : a ≠ r) (ha2 : a ≠ kaufmanRefl n σ r)
    (p : ℂ × Matrix Bool Bool ℂ) : Commute (kaufmanNum n σ a) (pairAlgHom σ hr p) :=
  commute_pairAlgHom_of_gens σ hr (commute_kaufmanNum n σ a r) (commute_kaufmanNum n σ a _)
    (commute_quad_disjoint σ ha1 ha2 ha1 ha2 true false true true)
    (commute_quad_disjoint σ ha2 ha1 ha2 ha1 true false false false) p

/-- Images of `pairAlgHom` on disjoint momentum pairs commute. -/
theorem commute_pairAlgHom {n : ℕ} [NeZero n] (σ : Bool) {r s : Fin n}
    (hr : r ≠ kaufmanRefl n σ r) (hs : s ≠ kaufmanRefl n σ s)
    (h1 : r ≠ s) (h2 : r ≠ kaufmanRefl n σ s) (h3 : kaufmanRefl n σ r ≠ s)
    (h4 : kaufmanRefl n σ r ≠ kaufmanRefl n σ s) (p q : ℂ × Matrix Bool Bool ℂ) :
    Commute (pairAlgHom σ hr p) (pairAlgHom σ hs q) := by
  refine (commute_pairAlgHom_of_gens σ hr
    (commute_kaufmanNum_pairAlgHom σ hs h1 h2 q).symm
    (commute_kaufmanNum_pairAlgHom σ hs h3 h4 q).symm
    (commute_pairAlgHom_of_gens σ hs
      (commute_quad_disjoint σ h1 h1 h3 h3 true true true false)
      (commute_quad_disjoint σ h2 h2 h4 h4 true true true false)
      (commute_quad_disjoint σ h1 h2 h3 h4 true true true true)
      (commute_quad_disjoint σ h2 h1 h4 h3 true true false false) q).symm
    (commute_pairAlgHom_of_gens σ hs
      (commute_quad_disjoint σ h3 h3 h1 h1 false false true false)
      (commute_quad_disjoint σ h4 h4 h2 h2 false false true false)
      (commute_quad_disjoint σ h3 h4 h1 h2 false false true true)
      (commute_quad_disjoint σ h4 h3 h2 h1 false false false false) q).symm p).symm

/-- Global spin-flip operator `spinFlipOp n` commutes with `pairAlgHom σ hr p`. -/
theorem commute_spinFlipOp_pairAlgHom {n : ℕ} [NeZero n] (σ : Bool) {r : Fin n}
    (hr : r ≠ kaufmanRefl n σ r) (p : ℂ × Matrix Bool Bool ℂ) :
    Commute (spinFlipOp n) (pairAlgHom σ hr p) := by
  have hN (s : Fin n) : Commute (spinFlipOp n) (kaufmanNum n σ s) := by
    rw [kaufmanNum_def]; exact commute_mul_anti (spinFlipOp_anticommute_kaufmanMode_adjoint n σ s)
      (spinFlipOp_anticommute_kaufmanMode n σ s)
  exact commute_pairAlgHom_of_gens σ hr (hN r) (hN _)
    (commute_mul_anti (spinFlipOp_anticommute_kaufmanMode_adjoint n σ r)
      (spinFlipOp_anticommute_kaufmanMode_adjoint n σ _))
    (commute_mul_anti (spinFlipOp_anticommute_kaufmanMode n σ _)
      (spinFlipOp_anticommute_kaufmanMode n σ r)) p

/-- Images of `pauliBoolZ`, `pauliBoolX`, and `pauliBoolY` under `pairAlgHom`. -/
theorem pairAlgHom_pauli {n : ℕ} [NeZero n] (σ : Bool) {r : Fin n} (hne : r ≠ kaufmanRefl n σ r) :
    pairAlgHom σ hne (0, pauliBoolZ) = kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1 ∧
      pairAlgHom σ hne (0, pauliBoolX) = (kaufmanMode n σ r)ᴴ *
          (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ +
        kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r ∧
      pairAlgHom σ hne (0, pauliBoolY) = (-Complex.I) • ((kaufmanMode n σ r)ᴴ *
          (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ -
        kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [pairAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      zero_smul, zero_add, Fintype.sum_bool, pauliBoolZ_false_false, pauliBoolZ_false_true,
      pauliBoolZ_true_false, pauliBoolZ_true_true, pauliBoolX_false_false, pauliBoolX_false_true,
      pauliBoolX_true_false, pauliBoolX_true_true, pauliBoolY_false_false, pauliBoolY_false_true,
      pauliBoolY_true_false, pauliBoolY_true_true, one_smul, neg_smul, add_zero, pairE,
      sub_mul, mul_sub, one_mul, mul_one, smul_sub]; abel)

/-- Coefficient `b(θ)` of `pauliBoolZ` in the symmetrized `2 × 2` Kaufman block. -/
noncomputable def pairB (β J H θ : ℝ) : ℝ :=
  Real.sinh (2 * omega2DApprox β J H) * Real.cosh (2 * eta2D β J H) -
    Real.cosh (2 * omega2DApprox β J H) * Real.sinh (2 * eta2D β J H) * Real.cos θ
/-- Definitional formula for `pairB`. -/
theorem pairB_def (β J H θ : ℝ) :
    pairB β J H θ = Real.sinh (2 * omega2DApprox β J H) * Real.cosh (2 * eta2D β J H) -
      Real.cosh (2 * omega2DApprox β J H) * Real.sinh (2 * eta2D β J H) * Real.cos θ := by rfl

/-- Coefficient `c(θ)` of `pauliBoolY` in the symmetrized `2 × 2` Kaufman block. -/
noncomputable def pairC (β J H θ : ℝ) : ℝ := Real.sinh (2 * eta2D β J H) * Real.sin θ
/-- Definitional formula for `pairC`. -/
theorem pairC_def (β J H θ : ℝ) :
    pairC β J H θ = Real.sinh (2 * eta2D β J H) * Real.sin θ := by rfl

/-- `2 × 2` Bogoliubov rotation matrix `U₂(θ) = u • 1 + (i v) • σ_x`. -/
noncomputable def pairU2 (β J H θ : ℝ) : Matrix Bool Bool ℂ :=
  let b := pairB β J H θ; let c := pairC β J H θ; let rn := √(b ^ 2 + c ^ 2)
  (√((1 + b / rn) / 2) : ℂ) • (1 : Matrix Bool Bool ℂ) +
    (Complex.I * (√((1 - b / rn) / 2) : ℂ)) • pauliBoolX
/-- Definitional formula for `pairU2`. -/
theorem pairU2_def (β J H θ : ℝ) : pairU2 β J H θ =
    (√((1 + pairB β J H θ / √(pairB β J H θ ^ 2 + pairC β J H θ ^ 2)) / 2) : ℂ) •
      (1 : Matrix Bool Bool ℂ) + (Complex.I *
        (√((1 - pairB β J H θ / √(pairB β J H θ ^ 2 + pairC β J H θ ^ 2)) / 2) : ℂ)) •
      pauliBoolX := by rfl

private lemma pair_half_angle (b c : ℝ) :
    let r := √(b ^ 2 + c ^ 2); let u := √((1 + b / r) / 2); let v := √((1 - b / r) / 2)
    u ^ 2 + v ^ 2 = 1 ∧ u ^ 2 - v ^ 2 = b / r ∧ (0 < c → 2 * u * v = c / r) := by
  intro r u v
  have hbr : |b / r| ≤ 1 := by
    by_cases hr : r = 0
    · simp [hr]
    · have hrp : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      rw [abs_div, abs_of_pos hrp, div_le_one hrp, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
  have hu2 : u ^ 2 = (1 + b / r) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hbr).1])
  have hv2 : v ^ 2 = (1 - b / r) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hbr).2])
  refine ⟨by linarith, by linarith, fun hc ↦ ?_⟩
  have hrp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  refine (sq_eq_sq₀ (by positivity) (div_nonneg hc.le hrp.le)).mp ?_
  calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    _ = 1 - (b / r) ^ 2 := by rw [hu2, hv2]; ring
    _ = (c / r) ^ 2 := by field_simp [hrp.ne']; linarith

private lemma conj_pauli_block (u v a b c s : ℝ) (h1 : u ^ 2 + v ^ 2 = 1)
    (h2 : b * (u ^ 2 - v ^ 2) + c * (2 * u * v) = s)
    (h3 : -b * (2 * u * v) + c * (u ^ 2 - v ^ 2) = 0) :
    let U : Matrix Bool Bool ℂ := (u : ℂ) • 1 + (Complex.I * (v : ℂ)) • pauliBoolX
    Uᴴ * ((a : ℂ) • 1 + (b : ℂ) • pauliBoolZ + (c : ℂ) • pauliBoolY) * U =
      (a : ℂ) • 1 + (s : ℂ) • pauliBoolZ := by
  intro U; have h1C : (u : ℂ) ^ 2 + (v : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2C : (b : ℂ) * ((u : ℂ) ^ 2 - (v : ℂ) ^ 2) + (c : ℂ) * (2 * (u : ℂ) * (v : ℂ)) = s := by
    exact_mod_cast h2
  have h3C : -(b : ℂ) * (2 * (u : ℂ) * (v : ℂ)) + (c : ℂ) * ((u : ℂ) ^ 2 - (v : ℂ) ^ 2) = 0 := by
    exact_mod_cast h3
  ext p q; cases p <;> cases q <;>
    simp only [U, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, pauliBoolX_false_false, pauliBoolX_false_true,
      pauliBoolX_true_false, pauliBoolX_true_true, pauliBoolZ_false_false, pauliBoolZ_false_true,
      pauliBoolZ_true_false, pauliBoolZ_true_true, pauliBoolY_false_false, pauliBoolY_false_true,
      pauliBoolY_true_false, pauliBoolY_true_true, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add, Complex.star_def, map_add,
      map_mul, map_one, map_zero, Complex.conj_ofReal, Complex.conj_I]
  · ring_nf; simp only [Complex.I_sq]; linear_combination (a : ℂ) * h1C + h2C
  · linear_combination -Complex.I * h3C - Complex.I * (c : ℂ) * (v : ℂ) ^ 2 * Complex.I_sq
  · linear_combination Complex.I * h3C + Complex.I * (c : ℂ) * (v : ℂ) ^ 2 * Complex.I_sq
  · ring_nf; simp only [Complex.I_sq]; linear_combination (a : ℂ) * h1C - h2C

/-- Left-unitarity `(pairU2 β J H θ)ᴴ * pairU2 β J H θ = 1`. -/
theorem pairU2_unitary (β J H θ : ℝ) : (pairU2 β J H θ)ᴴ * pairU2 β J H θ = 1 := by
  simpa [pairU2_def] using conj_pauli_block _ _ 1 0 0 0
    (pair_half_angle (pairB β J H θ) (pairC β J H θ)).1 (by ring) (by ring)

/-- Right-unitarity `pairU2 β J H θ * (pairU2 β J H θ)ᴴ = 1`. -/
theorem pairU2_mul_conjTranspose (β J H θ : ℝ) : pairU2 β J H θ * (pairU2 β J H θ)ᴴ = 1 := by
  let b := pairB β J H θ; let c := pairC β J H θ; let rn := √(b ^ 2 + c ^ 2)
  let u := √((1 + b / rn) / 2); let v := √((1 - b / rn) / 2)
  have h := conj_pauli_block u (-v) 1 0 0 0 (by linarith [(pair_half_angle b c).1]) (by ring)
    (by ring)
  have hU : ((u : ℂ) • (1 : Matrix Bool Bool ℂ) + (Complex.I * ((-v : ℝ) : ℂ)) • pauliBoolX)ᴴ =
      pairU2 β J H θ := by
    rw [pairU2_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, pauliBoolX_conjTranspose]; simp [u, v, rn, b, c]
  rw [← hU, Matrix.conjTranspose_conjTranspose]; simpa using h

private lemma exp_pauliZ_sandwich_M (ω η θ : ℝ) :
    let M : Matrix Bool Bool ℂ := (-(Real.cos θ : ℂ)) • pauliBoolZ + (Real.sin θ : ℂ) • pauliBoolY
    NormedSpace.exp ((ω : ℂ) • pauliBoolZ) * NormedSpace.exp (((2 * η : ℝ) : ℂ) • M) *
        NormedSpace.exp ((ω : ℂ) • pauliBoolZ) =
      ((Real.cosh (2 * ω) * Real.cosh (2 * η) -
          Real.sinh (2 * ω) * Real.sinh (2 * η) * Real.cos θ : ℝ) : ℂ) • 1 +
        ((Real.sinh (2 * ω) * Real.cosh (2 * η) -
          Real.cosh (2 * ω) * Real.sinh (2 * η) * Real.cos θ : ℝ) : ℂ) • pauliBoolZ +
        ((Real.sinh (2 * η) * Real.sin θ : ℝ) : ℂ) • pauliBoolY := by
  intro M
  have hM2 : M * M = 1 := by
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    ext a b; cases a <;> cases b <;>
      simp only [M, Matrix.mul_apply, Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, pauliBoolZ_false_false, pauliBoolZ_false_true, pauliBoolZ_true_false,
        pauliBoolZ_true_true, pauliBoolY_false_false, pauliBoolY_false_true,
        pauliBoolY_true_false, pauliBoolY_true_true, smul_eq_mul, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add]
    · ring_nf; simp only [Complex.I_sq]; linear_combination hsc
    · ring
    · ring
    · ring_nf; simp only [Complex.I_sq]; linear_combination hsc
  have hc : (Real.cosh ω : ℂ) ^ 2 - (Real.sinh ω : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq ω
  rw [matrix_exp_smul_of_sq_eq_one hM2, matrix_exp_smul_of_sq_eq_one pauliBoolZ_mul_self,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Real.cosh_two_mul ω, Real.sinh_two_mul ω]
  ext p q; cases p <;> cases q <;>
    simp only [M, Matrix.mul_apply, Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, pauliBoolZ_false_false, pauliBoolZ_false_true, pauliBoolZ_true_false,
      pauliBoolZ_true_true, pauliBoolY_false_false, pauliBoolY_false_true, pauliBoolY_true_false,
      pauliBoolY_true_true, smul_eq_mul, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      mul_one, mul_zero, add_zero, zero_add, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  · ring
  · linear_combination -Complex.I * (Real.sinh (2 * η) : ℂ) * (Real.sin θ : ℂ) * hc
  · linear_combination Complex.I * (Real.sinh (2 * η) : ℂ) * (Real.sin θ : ℂ) * hc
  · ring

/-- `2 × 2` Bogoliubov diagonalization of the symmetrized momentum-pair transfer block. -/
theorem pairU2_conj_block {β J : ℝ} (hβJ : 0 < β * J) (H θ : ℝ) (hsin : 0 < Real.sin θ) :
    let ω := omega2DApprox β J H; let η := eta2D β J H; let γ := kaufmanGamma β J H θ
    let M : Matrix Bool Bool ℂ := (-(Real.cos θ : ℂ)) • pauliBoolZ + (Real.sin θ : ℂ) • pauliBoolY
    (pairU2 β J H θ)ᴴ *
        (NormedSpace.exp ((ω : ℂ) • pauliBoolZ) * NormedSpace.exp (((2 * η : ℝ) : ℂ) • M) *
          NormedSpace.exp ((ω : ℂ) • pauliBoolZ)) * pairU2 β J H θ =
      NormedSpace.exp ((γ : ℂ) • pauliBoolZ) := by
  intro ω η γ M
  have hcos_lt : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  have hshpos : 0 < Real.sinh γ := Real.sinh_pos_iff.mpr <| by
    dsimp [γ]; rw [kaufmanGamma_def]
    exact Real.arcosh_pos (by linarith [two_div_kappa2D_ge_two hβJ H])
  have hchγ := (cosh_kaufmanGamma hβJ H θ).1
  have hbc : pairB β J H θ ^ 2 + pairC β J H θ ^ 2 = Real.sinh γ ^ 2 := by
    dsimp [pairB, pairC]
    linear_combination -(Real.cosh γ + (Real.cosh (2 * ω) * Real.cosh (2 * η) -
        Real.sinh (2 * ω) * Real.sinh (2 * η) * Real.cos θ)) * hchγ +
      Real.cosh_sq_sub_sinh_sq γ - (Real.cosh (2 * η) ^ 2 -
        Real.sinh (2 * η) ^ 2 * Real.cos θ ^ 2) * Real.cosh_sq_sub_sinh_sq (2 * ω) -
      Real.cosh_sq_sub_sinh_sq (2 * η) + Real.sinh (2 * η) ^ 2 * Real.sin_sq_add_cos_sq θ
  have hr_eq : √(pairB β J H θ ^ 2 + pairC β J H θ ^ 2) = Real.sinh γ := by
    rw [hbc, Real.sqrt_sq hshpos.le]
  have ⟨huv1, huv2, huv3⟩ := pair_half_angle (pairB β J H θ) (pairC β J H θ)
  have h2uv :=
    huv3 (mul_pos (Real.sinh_pos_iff.mpr (by linarith [eta2D_pos_of_mul_pos hβJ H])) hsin)
  rw [hr_eq] at huv1 huv2 h2uv
  rw [exp_pauliZ_sandwich_M, ← hchγ, ← pairB_def, ← pairC_def,
    matrix_exp_smul_of_sq_eq_one pauliBoolZ_mul_self, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    pairU2_def, hr_eq]
  refine conj_pauli_block _ _ (Real.cosh γ) (pairB β J H θ) (pairC β J H θ) (Real.sinh γ)
    huv1 ?_ ?_
  · rw [huv2, h2uv]; field_simp [hshpos.ne']; linarith [hbc]
  · rw [huv2, h2uv]; ring

end PairAlgebra
end Papers.arxiv_2607_16735
