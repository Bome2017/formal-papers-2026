module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13539.Step1Sharp

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Step 2 (Part 2): Invariant-Line Fixed Point (`arXiv:2608.13539`)

Formalization of Section 3.2.2 of *HRT counterexamples with
exponential tails* (`arXiv:2608.13539`):

* Strip-norm algebra and quasi-periodic integer-shift identities on `omegaStrip ρ'`, including
  multiplier norm invariance (`multiplier_norm_le_stripNorm`) and exponential slice bounds for
  quasi-periodic vector-Zak sections (`norm_eq_exp_mul_stripSplit_of_quasiPeriodic`).
* `SectionKerSpace ρ'`: the complex Banach space `(ℬ, ‖·‖_{ρ'})` of strip-holomorphic
  vector-Zak sections `E` supported on `omegaStrip ρ'` with `F^#(z̄)^* E(z) = 0` and finite
  fundamental-domain norm `stripNorm ρ' E`, equipped with `NormedAddCommGroup`, `NormedSpace ℂ`,
  and `CompleteSpace`.
* `lem_invariant_line`: Banach fixed-point construction of a nowhere-zero strip-holomorphic
  section `F^♭ = F^# + E` and a `ℤ²`-periodic strip-holomorphic scalar `q` arbitrarily close
  to `1` solving `e^{2π i β z₀} F^♭(z - τ) = q(z) A(z) F^♭(z)` on `omegaStrip ρ'`.

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`, Section 3.2.2):
* Section 3.2.2: `SectionKerSpace`, `lem_invariant_line`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2608_13539

/-! ### Strip Norm Algebra and Quasi-Periodic Integer-Shift Bounds -/

section StripNormAndShifts

/-- Fundamental-domain boundedness is antitone in the strip half-width `ρ`. -/
theorem stripBounded_mono {E : Type*} [NormedAddCommGroup E] {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂)
    {f : (Fin 2 → ℂ) → E} (hf : stripBounded ρ₂ f) : stripBounded ρ₁ f := by
  rw [stripBounded_iff] at hf ⊢
  refine hf.mono (Set.image_mono fun z hz ↦ ?_)
  rw [mem_stripFundamental_iff] at hz ⊢; exact ⟨omegaStrip_mono h hz.1, hz.2⟩

/-- Monotonicity of `stripNorm` with respect to the strip half-width `ρ`. -/
theorem stripNorm_mono {E : Type*} [NormedAddCommGroup E] {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (h : ρ₁ ≤ ρ₂) {f : (Fin 2 → ℂ) → E} (hf : stripBounded ρ₂ f) :
    stripNorm ρ₁ f ≤ stripNorm ρ₂ f := by
  rw [stripNorm_def, stripNorm_def]
  refine csSup_le_csSup (stripBounded_iff.mp hf) ((stripFundamental_nonempty hρ₁).image _)
    (Set.image_mono fun z hz ↦ ?_)
  rw [mem_stripFundamental_iff] at hz ⊢; exact ⟨omegaStrip_mono h hz.1, hz.2⟩

/-- The zero map is strip-bounded on every strip. -/
theorem stripBounded_zero {E : Type*} [NormedAddCommGroup E] (ρ : ℝ) :
    stripBounded ρ (0 : (Fin 2 → ℂ) → E) := stripBounded_of_bound (M := 0) fun _ _ ↦ by simp

/-- The strip norm of the zero map is `0` when `0 < ρ`. -/
theorem stripNorm_zero {E : Type*} [NormedAddCommGroup E] {ρ : ℝ} (hρ : 0 < ρ) :
    stripNorm ρ (0 : (Fin 2 → ℂ) → E) = 0 :=
  le_antisymm (stripNorm_le hρ fun _ _ ↦ by simp) (stripNorm_nonneg hρ (stripBounded_zero ρ))

/-- Negation preserves strip-boundedness. -/
theorem stripBounded.neg {E : Type*} [NormedAddCommGroup E] {ρ : ℝ} {f : (Fin 2 → ℂ) → E}
    (hf : stripBounded ρ f) : stripBounded ρ (fun z ↦ -f z) := by
  obtain ⟨M, hM⟩ := stripBounded_iff.mp hf
  exact stripBounded_of_bound (M := M) fun z hz ↦ by rw [norm_neg]; exact hM ⟨z, hz, rfl⟩

/-- Negation preserves `stripNorm`. -/
theorem stripNorm_neg {E : Type*} [NormedAddCommGroup E] (ρ : ℝ) (f : (Fin 2 → ℂ) → E) :
    stripNorm ρ (fun z ↦ -f z) = stripNorm ρ f := by simp only [stripNorm_def, norm_neg]

/-- Addition preserves strip-boundedness. -/
theorem stripBounded.add {E : Type*} [NormedAddCommGroup E] {ρ : ℝ} {f g : (Fin 2 → ℂ) → E}
    (hf : stripBounded ρ f) (hg : stripBounded ρ g) :
    stripBounded ρ (fun z ↦ f z + g z) := by
  obtain ⟨Mf, hMf⟩ := stripBounded_iff.mp hf; obtain ⟨Mg, hMg⟩ := stripBounded_iff.mp hg
  exact stripBounded_of_bound (M := Mf + Mg) fun z hz ↦
    (norm_add_le (f z) (g z)).trans (add_le_add (hMf ⟨z, hz, rfl⟩) (hMg ⟨z, hz, rfl⟩))

/-- Triangle inequality for `stripNorm`. -/
theorem stripNorm_add_le {E : Type*} [NormedAddCommGroup E] {ρ : ℝ} (hρ : 0 < ρ)
    {f g : (Fin 2 → ℂ) → E} (hf : stripBounded ρ f) (hg : stripBounded ρ g) :
    stripNorm ρ (fun z ↦ f z + g z) ≤ stripNorm ρ f + stripNorm ρ g :=
  stripNorm_le hρ fun z hz ↦
    (norm_add_le (f z) (g z)).trans (add_le_add (norm_le_stripNorm hf hz) (norm_le_stripNorm hg hz))

/-- Subtraction preserves strip-boundedness. -/
theorem stripBounded.sub {E : Type*} [NormedAddCommGroup E] {ρ : ℝ} {f g : (Fin 2 → ℂ) → E}
    (hf : stripBounded ρ f) (hg : stripBounded ρ g) :
    stripBounded ρ (fun z ↦ f z - g z) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication preserves strip-boundedness. -/
theorem stripBounded.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : ℝ}
    (c : ℂ) {f : (Fin 2 → ℂ) → E} (hf : stripBounded ρ f) :
    stripBounded ρ (fun z ↦ c • f z) := by
  obtain ⟨M, hM⟩ := stripBounded_iff.mp hf
  exact stripBounded_of_bound (M := ‖c‖ * max M 0) fun z hz ↦ by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hM ⟨z, hz, rfl⟩).trans (le_max_left M 0)) (norm_nonneg c)

private lemma stripNorm_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : ℝ}
    (hρ : 0 < ρ) (c : ℂ) {f : (Fin 2 → ℂ) → E} (hf : stripBounded ρ f) :
    stripNorm ρ (fun z ↦ c • f z) ≤ ‖c‖ * stripNorm ρ f :=
  stripNorm_le hρ fun z hz ↦ by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_le_stripNorm hf hz) (norm_nonneg c)

/-- Homogeneity of `stripNorm` under complex scalar multiplication. -/
theorem stripNorm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : ℝ} (hρ : 0 < ρ)
    (c : ℂ) {f : (Fin 2 → ℂ) → E} (hf : stripBounded ρ f) :
    stripNorm ρ (fun z ↦ c • f z) = ‖c‖ * stripNorm ρ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, norm_zero, zero_mul]; exact stripNorm_zero hρ
  · refine le_antisymm (stripNorm_smul_le hρ c hf) ?_
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hrev := stripNorm_smul_le hρ c⁻¹ (hf.const_smul c)
    simp only [inv_smul_smul₀ hc, norm_inv] at hrev
    have hmul := mul_le_mul_of_nonneg_left hrev hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- `mulVec2 pauliZ` preserves Euclidean norm. -/
theorem norm_mulVec2_pauliZ (v : EuclideanSpace ℂ (Fin 2)) : ‖mulVec2 pauliZ v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mulVec2_pauliZ_zero,
      mulVec2_pauliZ_one, norm_neg])

/-- `mulVec2 pauliX` preserves Euclidean norm. -/
theorem norm_mulVec2_pauliX (v : EuclideanSpace ℂ (Fin 2)) : ‖mulVec2 pauliX v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mulVec2_pauliX_zero,
      mulVec2_pauliX_one]; ring)

private lemma norm_conj_of_involution {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hnorm : ‖P‖ = 1) (hsq : P * P = 1) (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖P * A * P‖ = ‖A‖ := by
  have hmul : ∀ B, ‖P * B * P‖ ≤ ‖B‖ := fun B ↦
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
      (norm_nonneg _))).trans_eq (by rw [hnorm, one_mul, mul_one])
  refine le_antisymm (hmul A) ?_
  have heq : A = P * (P * A * P) * P := by
    simp only [Matrix.mul_assoc, hsq, Matrix.mul_one]; rw [← Matrix.mul_assoc, hsq, Matrix.one_mul]
  calc ‖A‖ = ‖P * (P * A * P) * P‖ := by rw [← heq]
    _ ≤ ‖P * A * P‖ := hmul (P * A * P)

/-- Conjugating a `2 × 2` matrix by `pauliZ` preserves the `L²` operator norm. -/
theorem norm_conj_pauliZ (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖pauliZ * A * pauliZ‖ = ‖A‖ :=
  norm_conj_of_involution l2_opNorm_pauliZ pauliZ_mul_self A

/-- Conjugating a `2 × 2` matrix by `pauliX` preserves the `L²` operator norm. -/
theorem norm_conj_pauliX (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖pauliX * A * pauliX‖ = ‖A‖ :=
  norm_conj_of_involution l2_opNorm_pauliX pauliX_mul_self A

/-- Adding an integer multiple of `Pi.single j 1` preserves membership in `omegaStrip ρ`. -/
theorem add_int_smul_single_mem_omegaStrip {ρ : ℝ} (j : Fin 2) {z : Fin 2 → ℂ}
    (hz : z ∈ omegaStrip ρ) (k : ℤ) :
    z + (k : ℂ) • (Pi.single j (1 : ℂ) : Fin 2 → ℂ) ∈ omegaStrip ρ := by
  rw [mem_omegaStrip_iff] at hz ⊢; fin_cases j <;> simpa using hz

/-- Shifting by a real point preserves membership in `omegaStrip ρ`. -/
theorem add_realPt_mem_omegaStrip_iff {ρ : ℝ} (z : Fin 2 → ℂ) (a b : ℝ) :
    z + realPt a b ∈ omegaStrip ρ ↔ z ∈ omegaStrip ρ := by
  simp [mem_omegaStrip_iff, realPt_zero, realPt_one]

/-- Subtracting a real point preserves membership in `omegaStrip ρ`. -/
theorem sub_realPt_mem_omegaStrip_iff {ρ : ℝ} (z : Fin 2 → ℂ) (a b : ℝ) :
    z - realPt a b ∈ omegaStrip ρ ↔ z ∈ omegaStrip ρ := by
  simp [mem_omegaStrip_iff, realPt_zero, realPt_one]

/-- Canonical fundamental-domain representative of `z ∈ ℂ²`:
`mkC2 (z 0 - ⌊(z 0).re⌋) (z 1 - ⌊(z 1).re⌋)`. -/
def stripSplit (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  mkC2 (z 0 - (⌊(z 0).re⌋ : ℂ)) (z 1 - (⌊(z 1).re⌋ : ℂ))

theorem stripSplit_def (z : Fin 2 → ℂ) :
    stripSplit z = mkC2 (z 0 - (⌊(z 0).re⌋ : ℂ)) (z 1 - (⌊(z 1).re⌋ : ℂ)) := by rfl

@[simp, grind =]
theorem stripSplit_zero (z : Fin 2 → ℂ) : stripSplit z 0 = z 0 - (⌊(z 0).re⌋ : ℂ) := by
  rw [stripSplit_def, mkC2_zero]

@[simp, grind =]
theorem stripSplit_one (z : Fin 2 → ℂ) : stripSplit z 1 = z 1 - (⌊(z 1).re⌋ : ℂ) := by
  rw [stripSplit_def, mkC2_one]

theorem stripSplit_mem_stripFundamental {ρ : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    stripSplit z ∈ stripFundamental ρ := by
  rw [mem_omegaStrip_iff] at hz; rw [mem_stripFundamental_iff, mem_omegaStrip_iff]
  refine ⟨⟨by simpa using hz.1, by simpa using hz.2⟩, ?_, ?_⟩ <;>
    simp only [stripSplit_zero, stripSplit_one, Complex.sub_re, Complex.intCast_re, mem_Icc] <;>
    exact ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩

theorem eq_stripSplit_add (z : Fin 2 → ℂ) :
    z = stripSplit z + (⌊(z 0).re⌋ : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      (⌊(z 1).re⌋ : ℂ) • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
  ext i; fin_cases i <;> simp [stripSplit_zero, stripSplit_one]

private lemma norm_exp_pi_I_mul (w : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * w)‖ = Real.exp (-(Real.pi * w.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

private lemma invar_add_int_smul_single {α : Type*} {ρ : ℝ} {f : (Fin 2 → ℂ) → α} (j : Fin 2)
    (hf : ∀ z ∈ omegaStrip ρ, f (z + Pi.single j (1 : ℂ)) = f z)
    (k : ℤ) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    f (z + (k : ℂ) • (Pi.single j (1 : ℂ) : Fin 2 → ℂ)) = f z := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ m ih =>
    have hsplit : z + (((m : ℤ) + 1 : ℤ) : ℂ) • (Pi.single j (1 : ℂ) : Fin 2 → ℂ) =
        (z + ((m : ℤ) : ℂ) • (Pi.single j (1 : ℂ) : Fin 2 → ℂ)) + Pi.single j 1 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [hsplit, hf _ (add_int_smul_single_mem_omegaStrip j hz m), ih hz]
  | pred m ih =>
    have hmem := add_int_smul_single_mem_omegaStrip j hz (-(m : ℤ) - 1)
    have hsplit : (z + (((-(m : ℤ) - 1 : ℤ) : ℂ) • (Pi.single j (1 : ℂ) : Fin 2 → ℂ))) +
          Pi.single j 1 =
        z + ((-(m : ℤ) : ℤ) : ℂ) • (Pi.single j (1 : ℂ) : Fin 2 → ℂ) := by
      push_cast; module
    have hstep := hf _ hmem; rw [hsplit, ih hz] at hstep; exact hstep.symm

private lemma norm_add_int_smul_single_zero {ρ : ℝ}
    {G : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)}
    (hqp1 : ∀ z ∈ omegaStrip ρ, G (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (G z))
    (m : ℤ) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ) :
    ‖G (z + (m : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))‖ =
      Real.exp (-(Real.pi * (m : ℝ) * (z 1).im)) * ‖G z‖ := by
  induction m using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    have hsplit : z + (((k : ℤ) + 1 : ℤ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) =
        (z + ((k : ℤ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)) + Pi.single 0 1 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    have hmem := add_int_smul_single_mem_omegaStrip 0 hz k
    have h1 : (z + ((k : ℤ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)) 1 = z 1 := by simp
    rw [hsplit, hqp1 _ hmem, norm_smul, norm_mulVec2_pauliZ, h1, norm_exp_pi_I_mul, ih hz,
      ← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  | pred k ih =>
    have hmem := add_int_smul_single_mem_omegaStrip 0 hz (-(k : ℤ) - 1)
    have hsplit : (z + (((-(k : ℤ) - 1 : ℤ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) +
          Pi.single 0 1 =
        z + ((-(k : ℤ) : ℤ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) := by
      push_cast; module
    have h1 : (z + (((-(k : ℤ) - 1 : ℤ) : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ))) 1 = z 1 := by
      simp
    have hstep := congrArg norm (hqp1 _ hmem)
    rw [hsplit, ih hz, norm_smul, norm_mulVec2_pauliZ, h1, norm_exp_pi_I_mul] at hstep
    rw [← mul_left_cancel_iff_of_pos (Real.exp_pos (-(Real.pi * (z 1).im))), ← hstep,
      ← mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring

/-- Integer-shift norm identity for any vector-Zak quasi-periodic section on `omegaStrip ρ'`:
`‖G z‖ = exp (-π ⌊Re z₀⌋ Im z₁) * ‖G (stripSplit z)‖`. -/
theorem norm_eq_exp_mul_stripSplit_of_quasiPeriodic {ρ' : ℝ}
    {G : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)}
    (hqp1 : ∀ z ∈ omegaStrip ρ', G (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (G z))
    (hqp2 : ∀ z ∈ omegaStrip ρ', G (z + Pi.single 1 1) = mulVec2 pauliX (G z))
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    ‖G z‖ = Real.exp (-(Real.pi * (⌊(z 0).re⌋ : ℝ) * (z 1).im)) * ‖G (stripSplit z)‖ := by
  have hz' : stripSplit z ∈ omegaStrip ρ' :=
    stripFundamental_subset_omegaStrip ρ' (stripSplit_mem_stripFundamental hz)
  have hz'0 := add_int_smul_single_mem_omegaStrip 0 hz' ⌊(z 0).re⌋
  have hinvar1 : ∀ w ∈ omegaStrip ρ', ‖G (w + Pi.single 1 (1 : ℂ))‖ = ‖G w‖ := fun w hw ↦ by
    rw [hqp2 w hw, norm_mulVec2_pauliX]
  have him : (stripSplit z 1).im = (z 1).im := by simp [stripSplit_one]
  conv_lhs => rw [eq_stripSplit_add z]
  rw [invar_add_int_smul_single (f := fun w ↦ ‖G w‖) 1 hinvar1 _ hz'0,
    norm_add_int_smul_single_zero hqp1 _ hz', him]

/-- Pointwise norm bound on all of `omegaStrip ρ'` for any quasi-periodic strip-bounded section. -/
theorem norm_le_exp_mul_stripNorm_of_quasiPeriodic {ρ' : ℝ}
    {G : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)}
    (hqp1 : ∀ z ∈ omegaStrip ρ', G (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (G z))
    (hqp2 : ∀ z ∈ omegaStrip ρ', G (z + Pi.single 1 1) = mulVec2 pauliX (G z))
    (hbdd : stripBounded ρ' G) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    ‖G z‖ ≤ Real.exp (Real.pi * (|(z 0).re| + 1) * ρ') * stripNorm ρ' G := by
  rw [norm_eq_exp_mul_stripSplit_of_quasiPeriodic hqp1 hqp2 hz]
  have hm_abs : |(⌊(z 0).re⌋ : ℝ)| ≤ |(z 0).re| + 1 := by
    have h1 := Int.floor_le (z 0).re; have h2 := Int.lt_floor_add_one (z 0).re
    exact abs_le.mpr ⟨by linarith [neg_abs_le (z 0).re], by linarith [le_abs_self (z 0).re]⟩
  have him : |(z 1).im| ≤ ρ' := (mem_omegaStrip_iff.mp hz).2.le
  have hexp_le : Real.exp (-(Real.pi * (⌊(z 0).re⌋ : ℝ) * (z 1).im)) ≤
      Real.exp (Real.pi * (|(z 0).re| + 1) * ρ') := by
    rw [Real.exp_le_exp]
    calc -(Real.pi * (⌊(z 0).re⌋ : ℝ) * (z 1).im)
        ≤ |-(Real.pi * (⌊(z 0).re⌋ : ℝ) * (z 1).im)| := le_abs_self _
      _ = Real.pi * |(⌊(z 0).re⌋ : ℝ)| * |(z 1).im| := by
          simp [abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      _ ≤ Real.pi * (|(z 0).re| + 1) * ρ' := by gcongr
  exact mul_le_mul hexp_le (norm_le_stripNorm hbdd (stripSplit_mem_stripFundamental hz))
    (norm_nonneg _) (Real.exp_pos _).le

/-- Open bounded-real-part slice `U K = {z ∈ omegaStrip ρ' | |(z 0).re| < K}`. -/
def stripSlice (ρ' : ℝ) (K : ℕ) : Set (Fin 2 → ℂ) :=
  {z ∈ omegaStrip ρ' | |(z 0).re| < (K : ℝ)}

theorem stripSlice_def (ρ' : ℝ) (K : ℕ) :
    stripSlice ρ' K = {z ∈ omegaStrip ρ' | |(z 0).re| < (K : ℝ)} := by rfl

@[simp, grind =]
theorem mem_stripSlice_iff {ρ' : ℝ} {K : ℕ} {z : Fin 2 → ℂ} :
    z ∈ stripSlice ρ' K ↔ z ∈ omegaStrip ρ' ∧ |(z 0).re| < (K : ℝ) := Iff.rfl

theorem isOpen_stripSlice (ρ' : ℝ) (K : ℕ) : IsOpen (stripSlice ρ' K) :=
  (isOpen_omegaStrip ρ').inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp (continuous_apply 0)))
      continuous_const)

theorem stripSlice_subset_omegaStrip (ρ' : ℝ) (K : ℕ) : stripSlice ρ' K ⊆ omegaStrip ρ' :=
  fun _ hz ↦ (mem_stripSlice_iff.mp hz).1

theorem stripFundamental_subset_stripSlice_two (ρ' : ℝ) :
    stripFundamental ρ' ⊆ stripSlice ρ' 2 := by
  intro z hz; rw [mem_stripFundamental_iff] at hz
  refine mem_stripSlice_iff.mpr ⟨hz.1, ?_⟩
  rw [abs_lt, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  constructor <;> linarith [hz.2.1.1, hz.2.1.2]

/-- Uniform bound on each open slice `stripSlice ρ' K` for quasi-periodic sections. -/
theorem norm_le_exp_slice_mul_stripNorm {ρ' : ℝ} (hρ' : 0 < ρ') (K : ℕ)
    {G : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)}
    (hqp1 : ∀ z ∈ omegaStrip ρ', G (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (G z))
    (hqp2 : ∀ z ∈ omegaStrip ρ', G (z + Pi.single 1 1) = mulVec2 pauliX (G z))
    (hbdd : stripBounded ρ' G) {z : Fin 2 → ℂ} (hz : z ∈ stripSlice ρ' K) :
    ‖G z‖ ≤ Real.exp (Real.pi * ((K : ℝ) + 2) * ρ') * stripNorm ρ' G := by
  rw [mem_stripSlice_iff] at hz
  refine (norm_le_exp_mul_stripNorm_of_quasiPeriodic hqp1 hqp2 hbdd hz.1).trans ?_
  have h1 : |(z 0).re| + 1 ≤ (K : ℝ) + 2 := by linarith [hz.2]
  have hexp : Real.exp (Real.pi * (|(z 0).re| + 1) * ρ') ≤
      Real.exp (Real.pi * ((K : ℝ) + 2) * ρ') := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hρ'.le
  exact mul_le_mul_of_nonneg_right hexp (stripNorm_nonneg hρ' hbdd)

/-- Norm invariance for quasi-periodic multipliers on `omegaStrip ρ'`:
`‖M z‖ = ‖M (stripSplit z)‖` for all `z ∈ omegaStrip ρ'`. -/
theorem multiplier_norm_eq_stripSplit {ρ' : ℝ}
    {M : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hqp1 : ∀ z ∈ omegaStrip ρ', M (z + Pi.single 0 1) = pauliZ * M z * pauliZ)
    (hqp2 : ∀ z ∈ omegaStrip ρ', M (z + Pi.single 1 1) = pauliX * M z * pauliX)
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    ‖M z‖ = ‖M (stripSplit z)‖ := by
  have hz' := stripFundamental_subset_omegaStrip ρ' (stripSplit_mem_stripFundamental hz)
  have hz'0 := add_int_smul_single_mem_omegaStrip 0 hz' ⌊(z 0).re⌋
  have hn0 : ∀ w ∈ omegaStrip ρ', ‖M (w + Pi.single 0 (1 : ℂ))‖ = ‖M w‖ := fun w hw ↦ by
    rw [hqp1 w hw, norm_conj_pauliZ]
  have hn1 : ∀ w ∈ omegaStrip ρ', ‖M (w + Pi.single 1 (1 : ℂ))‖ = ‖M w‖ := fun w hw ↦ by
    rw [hqp2 w hw, norm_conj_pauliX]
  conv_lhs => rw [eq_stripSplit_add z]
  rw [invar_add_int_smul_single (f := fun w ↦ ‖M w‖) 1 hn1 _ hz'0,
    invar_add_int_smul_single (f := fun w ↦ ‖M w‖) 0 hn0 _ hz']

/-- Multiplier norm invariance on `omegaStrip ρ'`: every quasi-periodic strip-bounded multiplier
satisfies `‖M z‖ ≤ stripNorm ρ' M` uniformly on `omegaStrip ρ'`. -/
theorem multiplier_norm_le_stripNorm {ρ' : ℝ}
    {M : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hqp1 : ∀ z ∈ omegaStrip ρ', M (z + Pi.single 0 1) = pauliZ * M z * pauliZ)
    (hqp2 : ∀ z ∈ omegaStrip ρ', M (z + Pi.single 1 1) = pauliX * M z * pauliX)
    (hbdd : stripBounded ρ' M) {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    ‖M z‖ ≤ stripNorm ρ' M := by
  rw [multiplier_norm_eq_stripSplit hqp1 hqp2 hz]
  exact norm_le_stripNorm hbdd (stripSplit_mem_stripFundamental hz)

/-- A `ℤ²`-periodic function on `omegaStrip ρ'` equals its value at `stripSplit z`. -/
theorem periodic_eq_stripSplit {α : Type*} {ρ' : ℝ} {f : (Fin 2 → ℂ) → α}
    (hqp1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z)
    (hqp2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z)
    {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') : f z = f (stripSplit z) := by
  have hz' := stripFundamental_subset_omegaStrip ρ' (stripSplit_mem_stripFundamental hz)
  have hz'0 := add_int_smul_single_mem_omegaStrip 0 hz' ⌊(z 0).re⌋
  conv_lhs => rw [eq_stripSplit_add z]
  rw [invar_add_int_smul_single 1 hqp2 _ hz'0, invar_add_int_smul_single 0 hqp1 _ hz']

end StripNormAndShifts

/-! ### Banach Space `SectionKerSpace` -/

/-- The Banach space `(ℬ, ‖·‖_{ρ'})` of holomorphic vector-Zak sections `E` on `omegaStrip ρ'`
(extended by `0` outside `omegaStrip ρ'`) with finite fundamental-domain norm `stripNorm ρ' E`
and pointwise orthogonality `F^#(z̄)^* E(z) = 0`. -/
structure SectionKerSpace (ρ' : ℝ) where
  /-- Underlying complex-vector-valued function on `ℂ²`, supported on `omegaStrip ρ'`. -/
  toFun : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)
  /-- Vanishes identically outside `omegaStrip ρ'` so extensionality needs no quotient. -/
  support_subset' : ∀ z ∉ omegaStrip ρ', toFun z = 0
  /-- Holomorphic on `omegaStrip ρ'`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (omegaStrip ρ')
  /-- Quasi-periodicity under unit shift in the first coordinate. -/
  add_single_zero' : ∀ z ∈ omegaStrip ρ',
    toFun (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (toFun z)
  /-- Quasi-periodicity under unit shift in the second coordinate. -/
  add_single_one' : ∀ z ∈ omegaStrip ρ', toFun (z + Pi.single 1 1) = mulVec2 pauliX (toFun z)
  /-- Finite fundamental-domain supremum norm on `stripFundamental ρ'`. -/
  stripBounded' : stripBounded ρ' toFun
  /-- Orthogonality to `FSharpHolo (star z)` on `omegaStrip ρ'`. -/
  orth' : ∀ z ∈ omegaStrip ρ', (∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * toFun z i) = 0

namespace SectionKerSpace

instance (ρ' : ℝ) : FunLike (SectionKerSpace ρ') (Fin 2 → ℂ) (EuclideanSpace ℂ (Fin 2)) where
  coe E := E.toFun
  coe_injective E₁ E₂ h := by cases E₁; cases E₂; congr

@[ext]
theorem ext {ρ' : ℝ} {E₁ E₂ : SectionKerSpace ρ'} (h : ∀ z, E₁ z = E₂ z) : E₁ = E₂ :=
  DFunLike.ext E₁ E₂ h

@[simp]
theorem toFun_eq_coe {ρ' : ℝ} (E : SectionKerSpace ρ') : E.toFun = E := by rfl

@[simp]
theorem coe_mk {ρ' : ℝ} (f : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2))
    (hs : ∀ z ∉ omegaStrip ρ', f z = 0) (hd : DifferentiableOn ℂ f (omegaStrip ρ'))
    (hq0 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (f z))
    (hq1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = mulVec2 pauliX (f z))
    (hb : stripBounded ρ' f)
    (ho : ∀ z ∈ omegaStrip ρ', (∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * f z i) = 0) :
    ((⟨f, hs, hd, hq0, hq1, hb, ho⟩ : SectionKerSpace ρ') :
      (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)) = f := by rfl

theorem support_subset {ρ' : ℝ} (E : SectionKerSpace ρ') {z : Fin 2 → ℂ}
    (hz : z ∉ omegaStrip ρ') : E z = 0 := E.support_subset' z hz

theorem differentiableOn {ρ' : ℝ} (E : SectionKerSpace ρ') :
    DifferentiableOn ℂ E (omegaStrip ρ') := E.differentiableOn'

theorem add_single_zero {ρ' : ℝ} (E : SectionKerSpace ρ') {z : Fin 2 → ℂ}
    (hz : z ∈ omegaStrip ρ') :
    E (z + Pi.single 0 1) = Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (E z) :=
  E.add_single_zero' z hz

theorem add_single_one {ρ' : ℝ} (E : SectionKerSpace ρ') {z : Fin 2 → ℂ}
    (hz : z ∈ omegaStrip ρ') : E (z + Pi.single 1 1) = mulVec2 pauliX (E z) :=
  E.add_single_one' z hz

theorem stripBounded_coe {ρ' : ℝ} (E : SectionKerSpace ρ') : stripBounded ρ' E := E.stripBounded'

theorem orth {ρ' : ℝ} (E : SectionKerSpace ρ') {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    (∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * E z i) = 0 := E.orth' z hz

theorem ext_omegaStrip {ρ' : ℝ} {E₁ E₂ : SectionKerSpace ρ'}
    (h : ∀ z ∈ omegaStrip ρ', E₁ z = E₂ z) : E₁ = E₂ := by
  refine ext fun z ↦ ?_; by_cases hz : z ∈ omegaStrip ρ'
  · exact h z hz
  · rw [E₁.support_subset hz, E₂.support_subset hz]

instance instZero (ρ' : ℝ) : Zero (SectionKerSpace ρ') where
  zero :=
    { toFun := 0, support_subset' := fun _ _ ↦ rfl, differentiableOn' := differentiableOn_const 0,
      add_single_zero' := fun _ _ ↦ by simp, add_single_one' := fun _ _ ↦ by simp,
      stripBounded' := stripBounded_zero ρ', orth' := fun _ _ ↦ by simp }

@[simp]
theorem zero_apply {ρ' : ℝ} (z : Fin 2 → ℂ) : (0 : SectionKerSpace ρ') z = 0 := by rfl

theorem eq_zero_of_stripNorm_eq_zero {ρ' : ℝ} (E : SectionKerSpace ρ')
    (h : stripNorm ρ' E = 0) : E = 0 := by
  refine ext_omegaStrip fun z hz ↦ ?_
  have hsplit : ‖E (stripSplit z)‖ = 0 := le_antisymm
    ((norm_le_stripNorm E.stripBounded_coe (stripSplit_mem_stripFundamental hz)).trans_eq h)
    (norm_nonneg _)
  have hnorm : ‖E z‖ = 0 := by
    rw [norm_eq_exp_mul_stripSplit_of_quasiPeriodic (fun w hw ↦ E.add_single_zero hw)
      (fun w hw ↦ E.add_single_one hw) hz, hsplit, mul_zero]
  rw [zero_apply]; exact norm_eq_zero.mp hnorm

instance instAdd (ρ' : ℝ) : Add (SectionKerSpace ρ') where
  add E₁ E₂ :=
    { toFun := fun z ↦ E₁ z + E₂ z
      support_subset' := fun z hz ↦ by simp [E₁.support_subset hz, E₂.support_subset hz]
      differentiableOn' := E₁.differentiableOn.add E₂.differentiableOn
      add_single_zero' := fun z hz ↦ by
        simp only [E₁.add_single_zero hz, E₂.add_single_zero hz, mulVec2_add, smul_add]
      add_single_one' := fun z hz ↦ by simp only [E₁.add_single_one hz, E₂.add_single_one hz,
        mulVec2_add]
      stripBounded' := E₁.stripBounded_coe.add E₂.stripBounded_coe
      orth' := fun z hz ↦ by
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, E₁.orth hz, E₂.orth hz,
          add_zero] }

@[simp]
theorem add_apply {ρ' : ℝ} (E₁ E₂ : SectionKerSpace ρ') (z : Fin 2 → ℂ) :
    (E₁ + E₂) z = E₁ z + E₂ z := by rfl

instance instNeg (ρ' : ℝ) : Neg (SectionKerSpace ρ') where
  neg E :=
    { toFun := fun z ↦ -E z
      support_subset' := fun z hz ↦ by simp [E.support_subset hz]
      differentiableOn' := E.differentiableOn.neg
      add_single_zero' := fun z hz ↦ by
        rw [E.add_single_zero hz, show mulVec2 pauliZ (-E z) = -mulVec2 pauliZ (E z) by
          ext i; simp [mulVec2_apply, Finset.sum_neg_distrib], smul_neg]
      add_single_one' := fun z hz ↦ by
        rw [E.add_single_one hz, show mulVec2 pauliX (-E z) = -mulVec2 pauliX (E z) by
          ext i; simp [mulVec2_apply, Finset.sum_neg_distrib]]
      stripBounded' := E.stripBounded_coe.neg
      orth' := fun z hz ↦ by
        simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib, E.orth hz, neg_zero] }

@[simp]
theorem neg_apply {ρ' : ℝ} (E : SectionKerSpace ρ') (z : Fin 2 → ℂ) : (-E) z = -E z := by rfl

instance instSub (ρ' : ℝ) : Sub (SectionKerSpace ρ') where
  sub E₁ E₂ :=
    { toFun := fun z ↦ E₁ z - E₂ z
      support_subset' := fun z hz ↦ by simp [E₁.support_subset hz, E₂.support_subset hz]
      differentiableOn' := E₁.differentiableOn.sub E₂.differentiableOn
      add_single_zero' := fun z hz ↦ by
        rw [E₁.add_single_zero hz, E₂.add_single_zero hz,
          show mulVec2 pauliZ (E₁ z - E₂ z) = mulVec2 pauliZ (E₁ z) - mulVec2 pauliZ (E₂ z) by
            ext i; simp [mulVec2_apply, mul_sub, Finset.sum_sub_distrib], smul_sub]
      add_single_one' := fun z hz ↦ by
        rw [E₁.add_single_one hz, E₂.add_single_one hz,
          show mulVec2 pauliX (E₁ z - E₂ z) = mulVec2 pauliX (E₁ z) - mulVec2 pauliX (E₂ z) by
            ext i; simp [mulVec2_apply, mul_sub, Finset.sum_sub_distrib]]
      stripBounded' := E₁.stripBounded_coe.sub E₂.stripBounded_coe
      orth' := fun z hz ↦ by
        simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, E₁.orth hz, E₂.orth hz,
          sub_zero] }

@[simp]
theorem sub_apply {ρ' : ℝ} (E₁ E₂ : SectionKerSpace ρ') (z : Fin 2 → ℂ) :
    (E₁ - E₂) z = E₁ z - E₂ z := by rfl

instance instSMulComplex (ρ' : ℝ) : SMul ℂ (SectionKerSpace ρ') where
  smul c E :=
    { toFun := fun z ↦ c • E z
      support_subset' := fun z hz ↦ by simp [E.support_subset hz]
      differentiableOn' := E.differentiableOn.const_smul c
      add_single_zero' := fun z hz ↦ by rw [E.add_single_zero hz, mulVec2_smul, smul_comm]
      add_single_one' := fun z hz ↦ by rw [E.add_single_one hz, mulVec2_smul]
      stripBounded' := E.stripBounded_coe.const_smul c
      orth' := fun z hz ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]
        calc ∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * (c * E z i)
            = c * ∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * E z i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 0 := by rw [E.orth hz, mul_zero] }

@[simp]
theorem smul_apply {ρ' : ℝ} (c : ℂ) (E : SectionKerSpace ρ') (z : Fin 2 → ℂ) :
    (c • E) z = c • E z := by rfl

instance instAddCommGroup (ρ' : ℝ) : AddCommGroup (SectionKerSpace ρ') where
  add_assoc a b c := by ext z; simp [add_assoc]
  zero_add a := by ext z; simp
  add_zero a := by ext z; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext z; simp
  sub_eq_add_neg a b := by ext z; simp [sub_eq_add_neg]
  add_comm a b := by ext z; simp [add_comm]

instance instModuleComplex (ρ' : ℝ) : Module ℂ (SectionKerSpace ρ') where
  one_smul a := by ext z; simp
  mul_smul c₁ c₂ a := by ext z; simp [mul_smul]
  smul_zero c := by ext z; simp
  smul_add c a b := by ext z; simp [smul_add]
  add_smul c₁ c₂ a := by ext z; simp [add_smul]
  zero_smul a := by ext z; simp

instance instNormedAddCommGroup (ρ' : ℝ) [Fact (0 < ρ')] :
    NormedAddCommGroup (SectionKerSpace ρ') where
  norm E := stripNorm ρ' E
  dist x y := stripNorm ρ' (-x + y)
  dist_self E := by rw [neg_add_cancel]; exact stripNorm_zero Fact.out
  dist_comm E₁ E₂ := by
    rw [show -E₁ + E₂ = -(-E₂ + E₁) by abel]; exact stripNorm_neg ρ' (-E₂ + E₁)
  dist_triangle E₁ E₂ E₃ := by
    rw [show -E₁ + E₃ = (-E₁ + E₂) + (-E₂ + E₃) by abel]
    exact stripNorm_add_le Fact.out (-E₁ + E₂).stripBounded_coe (-E₂ + E₃).stripBounded_coe
  eq_of_dist_eq_zero {E₁ E₂} h := neg_add_eq_zero.mp (eq_zero_of_stripNorm_eq_zero (-E₁ + E₂) h)
  dist_eq _ _ := rfl

theorem norm_eq_stripNorm {ρ' : ℝ} [Fact (0 < ρ')] (E : SectionKerSpace ρ') :
    ‖E‖ = stripNorm ρ' E := by rfl

theorem norm_apply_le_stripNorm {ρ' : ℝ} [Fact (0 < ρ')] (E : SectionKerSpace ρ')
    {z : Fin 2 → ℂ} (hz : z ∈ stripFundamental ρ') : ‖E z‖ ≤ ‖E‖ :=
  norm_le_stripNorm E.stripBounded_coe hz

theorem norm_apply_le_exp_slice {ρ' : ℝ} [Fact (0 < ρ')] (E : SectionKerSpace ρ') (K : ℕ)
    {z : Fin 2 → ℂ} (hz : z ∈ stripSlice ρ' K) :
    ‖E z‖ ≤ Real.exp (Real.pi * ((K : ℝ) + 2) * ρ') * ‖E‖ :=
  norm_le_exp_slice_mul_stripNorm Fact.out K (fun _ hw ↦ E.add_single_zero hw)
    (fun _ hw ↦ E.add_single_one hw) E.stripBounded_coe hz

instance instNormedSpaceComplex (ρ' : ℝ) [Fact (0 < ρ')] :
    NormedSpace ℂ (SectionKerSpace ρ') where
  norm_smul_le c E := (stripNorm_smul Fact.out c E.stripBounded_coe).le

private lemma tendsto_mulVec2_pauliZ (c : ℂ) :
    Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦ c • mulVec2 pauliZ v) := by
  rw [show mulVec2 pauliZ = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ from
    funext (mulVec2_def pauliZ)]
  exact (continuous_const_smul c).comp
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ).continuous

private lemma tendsto_mulVec2_pauliX :
    Continuous (fun v : EuclideanSpace ℂ (Fin 2) ↦ mulVec2 pauliX v) := by
  rw [show mulVec2 pauliX = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX from
    funext (mulVec2_def pauliX)]
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliX).continuous

instance instCompleteSpace (ρ' : ℝ) [Fact (0 < ρ')] : CompleteSpace (SectionKerSpace ρ') := by
  refine Metric.complete_of_cauchySeq_tendsto fun E hE ↦ ?_
  have hρ' : 0 < ρ' := Fact.out
  have hCauchySlice : ∀ K : ℕ,
      UniformCauchySeqOn (fun k z ↦ E k z) atTop (stripSlice ρ' K) := fun K ↦ by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    let C : ℝ := Real.exp (Real.pi * ((K : ℝ) + 2) * ρ'); have hC : 0 < C := Real.exp_pos _
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hE (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    rw [dist_eq_norm, show E m z - E n z = (E m - E n) z from rfl]
    calc ‖(E m - E n) z‖ ≤ C * ‖E m - E n‖ := norm_apply_le_exp_slice (E m - E n) K hz
      _ = C * dist (E m) (E n) := by rw [dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN m hm n hn) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have hex_lim : ∀ z ∈ omegaStrip ρ',
      ∃ v : EuclideanSpace ℂ (Fin 2), Tendsto (fun k ↦ E k z) atTop (𝓝 v) := fun z hz ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt |(z 0).re|
    exact cauchySeq_tendsto_of_complete
      ((hCauchySlice K).cauchySeq (mem_stripSlice_iff.mpr ⟨hz, hK⟩))
  classical
  let limFun : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2) :=
    fun z ↦ if hz : z ∈ omegaStrip ρ' then Classical.choose (hex_lim z hz) else 0
  have hlim_tendsto : ∀ z ∈ omegaStrip ρ', Tendsto (fun k ↦ E k z) atTop (𝓝 (limFun z)) :=
    fun z hz ↦ by dsimp only [limFun]; split_ifs; exact Classical.choose_spec (hex_lim z hz)
  have hUnifSlice : ∀ K : ℕ, TendstoUniformlyOn (fun k z ↦ E k z) limFun atTop (stripSlice ρ' K) :=
    fun K ↦ (hCauchySlice K).tendstoUniformlyOn_of_tendsto fun z hz ↦
      hlim_tendsto z (mem_stripSlice_iff.mp hz).1
  have hlim_supp : ∀ z ∉ omegaStrip ρ', limFun z = 0 := fun z hz ↦ by
    dsimp only [limFun]; split_ifs; rfl
  have hlim_diff : DifferentiableOn ℂ limFun (omegaStrip ρ') := fun z hz ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt |(z 0).re|
    have hzK : z ∈ stripSlice ρ' K := mem_stripSlice_iff.mpr ⟨hz, hK⟩
    have hdiffK := (hUnifSlice K).differentiableOn
      (Eventually.of_forall fun k ↦ (E k).differentiableOn.mono (stripSlice_subset_omegaStrip ρ' K))
      (isOpen_stripSlice ρ' K)
    exact ((hdiffK z hzK).differentiableAt
      ((isOpen_stripSlice ρ' K).mem_nhds hzK)).differentiableWithinAt
  have hlim_qp0 : ∀ z ∈ omegaStrip ρ', limFun (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (limFun z) := fun z hz ↦ by
    have hz0 : z + Pi.single 0 1 ∈ omegaStrip ρ' := by
      simpa using add_int_smul_single_mem_omegaStrip 0 hz 1
    have hev : (fun k ↦ E k (z + Pi.single 0 1)) =
        fun k ↦ Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (E k z) := by
      ext k i; rw [(E k).add_single_zero hz]
    exact tendsto_nhds_unique (hlim_tendsto _ hz0) (by
      rw [hev]; exact ((tendsto_mulVec2_pauliZ _).tendsto _).comp (hlim_tendsto z hz))
  have hlim_qp1 : ∀ z ∈ omegaStrip ρ', limFun (z + Pi.single 1 1) = mulVec2 pauliX (limFun z) :=
    fun z hz ↦ by
      have hz1 : z + Pi.single 1 1 ∈ omegaStrip ρ' := by
        simpa using add_int_smul_single_mem_omegaStrip 1 hz 1
      have hev : (fun k ↦ E k (z + Pi.single 1 1)) = fun k ↦ mulVec2 pauliX (E k z) := by
        ext k i; rw [(E k).add_single_one hz]
      exact tendsto_nhds_unique (hlim_tendsto _ hz1) (by
        rw [hev]; exact (tendsto_mulVec2_pauliX.tendsto _).comp (hlim_tendsto z hz))
  have hlim_orth : ∀ z ∈ omegaStrip ρ',
      (∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * limFun z i) = 0 := fun z hz ↦ by
    let L : EuclideanSpace ℂ (Fin 2) → ℂ :=
      fun v ↦ vecConj (FSharpHolo (star z)) 0 * v 0 + vecConj (FSharpHolo (star z)) 1 * v 1
    have hL_cont : Continuous L :=
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℂ) 1).continuous)
    have hL_t := (hL_cont.tendsto _).comp (hlim_tendsto z hz)
    have hL_zero : (L ∘ fun k ↦ E k z) = fun _ ↦ (0 : ℂ) := funext fun k ↦ by
      simpa only [Function.comp_apply, L, Fin.sum_univ_two] using (E k).orth hz
    rw [hL_zero] at hL_t
    simpa only [L, Fin.sum_univ_two] using tendsto_nhds_unique hL_t tendsto_const_nhds
  have hUnifFund : TendstoUniformlyOn (fun k z ↦ E k z) limFun atTop (stripFundamental ρ') :=
    (hUnifSlice 2).mono (stripFundamental_subset_stripSlice_two ρ')
  have hlim_bdd : stripBounded ρ' limFun := by
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnifFund 1 one_pos)
    refine stripBounded_of_bound (M := ‖E N‖ + 1) fun z hz ↦ ?_
    have hdist : ‖limFun z - E N z‖ < 1 := by simpa only [dist_eq_norm] using hN N le_rfl z hz
    calc ‖limFun z‖ = ‖E N z + (limFun z - E N z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖E N z‖ + ‖limFun z - E N z‖ := norm_add_le _ _
      _ ≤ ‖E N‖ + 1 := add_le_add (norm_apply_le_stripNorm (E N) hz) hdist.le
  let E_inf : SectionKerSpace ρ' :=
    ⟨limFun, hlim_supp, hlim_diff, hlim_qp0, hlim_qp1, hlim_bdd, hlim_orth⟩
  refine ⟨E_inf, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnifFund (ε / 2) (half_pos hε))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, norm_eq_stripNorm]
  have hle : stripNorm ρ' (E k - E_inf) ≤ ε / 2 := stripNorm_le hρ' fun z hz ↦ by
    have hd : dist (limFun z) (E k z) < ε / 2 := hN k hk z hz
    rw [dist_eq_norm, norm_sub_rev] at hd; exact hd.le
  linarith

end SectionKerSpace

/-! ### Fixed-Point Operator and `lem_invariant_line` -/

section FixedPointOperator

private def constMF : ℝ := max (stripNorm rhoSharp FSharpHolo) 1
private def constCF (α ρ' : ℝ) : ℝ := Real.exp (Real.pi * (|α| + 2) * ρ')
private def constEMin (β ρ' : ℝ) : ℝ := Real.exp (-2 * Real.pi * |β| * ρ')

private lemma constMF_pos : 0 < constMF := by dsimp [constMF]; positivity
private lemma constCF_pos (α ρ' : ℝ) : 0 < constCF α ρ' := Real.exp_pos _
private lemma constEMin_pos (β ρ' : ℝ) : 0 < constEMin β ρ' := Real.exp_pos _

private def tauC (α β : ℝ) : Fin 2 → ℂ := realPt α (2 * β)

private def eFactor (β : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0)

private def pairF (z : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  ∑ i : Fin 2, vecConj (FSharpHolo (star z)) i * v i

private def QVec (z : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  v - pairF z v • FSharpHolo z

private lemma pairF_add (z : Fin 2 → ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    pairF z (u + v) = pairF z u + pairF z v := by simp [pairF, mul_add, Finset.sum_add_distrib]

private lemma pairF_sub (z : Fin 2 → ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    pairF z (u - v) = pairF z u - pairF z v := by simp [pairF, mul_sub, Finset.sum_sub_distrib]

private lemma pairF_smul (z : Fin 2 → ℂ) (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    pairF z (c • v) = c * pairF z v := by
  simp only [pairF, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma pairF_FSharpHolo {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) :
    pairF z (FSharpHolo z) = 1 := FSharpHolo_inner_eq_one hz

private lemma norm_pairF_le (z : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖pairF z v‖ ≤ ‖FSharpHolo (star z)‖ * ‖v‖ := by
  let u := FSharpHolo (star z)
  have h1 : ‖pairF z v‖ ≤ ‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖ := by
    dsimp only [pairF, u]; rw [Fin.sum_univ_two]
    exact (norm_add_le _ _).trans (by simp [vecConj_apply])
  refine h1.trans (le_of_sq_le_sq ?_ (by positivity))
  have hcs : (‖u 0‖ * ‖v 0‖ + ‖u 1‖ * ‖v 1‖) ^ 2 ≤
      (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u 0‖ * ‖v 1‖ - ‖u 1‖ * ‖v 0‖)]
  rw [show ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = ‖u‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two],
    show ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = ‖v‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]] at hcs
  simpa [mul_pow] using hcs

private lemma pairF_QVec {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp)
    (v : EuclideanSpace ℂ (Fin 2)) : pairF z (QVec z v) = 0 := by
  rw [QVec, pairF_sub, pairF_smul, pairF_FSharpHolo hz, mul_one, sub_self]

private lemma QVec_sub (z : Fin 2 → ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    QVec z u - QVec z v = QVec z (u - v) := by simp only [QVec, pairF_sub, sub_smul]; abel

private lemma QVec_add (z : Fin 2 → ℂ) (u v : EuclideanSpace ℂ (Fin 2)) :
    QVec z (u + v) = QVec z u + QVec z v := by simp only [QVec, pairF_add, add_smul]; abel

private lemma QVec_smul (z : Fin 2 → ℂ) (c : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    QVec z (c • v) = c • QVec z v := by simp only [QVec, pairF_smul, smul_sub, smul_smul]

private lemma QVec_FSharpHolo {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip rhoSharp) :
    QVec z (FSharpHolo z) = 0 := by rw [QVec, pairF_FSharpHolo hz, one_smul, sub_self]

private lemma decomp_pairF_QVec (z : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    v = pairF z v • FSharpHolo z + QVec z v := by simp only [QVec, add_sub_cancel]

private lemma star_pi_single (j : Fin 2) :
    star (Pi.single j (1 : ℂ) : Fin 2 → ℂ) = Pi.single j 1 := by
  ext i; fin_cases i <;> fin_cases j <;> simp

private lemma star_exp_pi_I_star' (w : ℂ) :
    (starRingEnd ℂ) (Complex.exp (Real.pi * Complex.I * (starRingEnd ℂ) w)) =
      Complex.exp (-(Real.pi * Complex.I * w)) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, Complex.conj_I]

private lemma pairF_add_single_zero (w : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    pairF (w + Pi.single 0 1) v =
      Complex.exp (-(Real.pi * Complex.I * w 1)) * pairF w (mulVec2 pauliZ v) := by
  dsimp only [pairF]
  rw [star_add, star_pi_single 0, FSharpHolo_add_single_zero, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [vecConj_apply, PiLp.smul_apply, smul_eq_mul, mulVec2_pauliZ_zero, mulVec2_pauliZ_one,
    Pi.star_apply, Complex.star_def, map_mul, map_neg, star_exp_pi_I_star']
  ring

private lemma pairF_add_single_one (w : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    pairF (w + Pi.single 1 1) v = pairF w (mulVec2 pauliX v) := by
  dsimp only [pairF]
  rw [star_add, star_pi_single 1, FSharpHolo_add_single_one, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [vecConj_apply, mulVec2_pauliX_zero, mulVec2_pauliX_one]; ring

private lemma QVec_add_single_zero_smul_pauliZ (w : Fin 2 → ℂ) (c : ℂ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    QVec (w + Pi.single 0 1) ((c * Complex.exp (Real.pi * Complex.I * w 1)) • mulVec2 pauliZ u) =
      (c * Complex.exp (Real.pi * Complex.I * w 1)) • mulVec2 pauliZ (QVec w u) := by
  rw [QVec_smul]; congr 1
  rw [QVec, pairF_add_single_zero, mulVec2_pauliZ_pauliZ, FSharpHolo_add_single_zero, smul_smul,
    show Complex.exp (-(Real.pi * Complex.I * w 1)) * pairF w u *
        Complex.exp (Real.pi * Complex.I * w 1) = pairF w u * (Complex.exp
        (-(Real.pi * Complex.I * w 1)) * Complex.exp (Real.pi * Complex.I * w 1)) by ring,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  ext i; fin_cases i <;> simp [QVec, sub_eq_add_neg, add_comm]

private lemma QVec_add_single_one_pauliX (w : Fin 2 → ℂ) (u : EuclideanSpace ℂ (Fin 2)) :
    QVec (w + Pi.single 1 1) (mulVec2 pauliX u) = mulVec2 pauliX (QVec w u) := by
  rw [QVec, pairF_add_single_one, mulVec2_pauliX_pauliX, FSharpHolo_add_single_one]
  ext i; fin_cases i <;> simp [QVec]

private lemma norm_eFactor_ge {β ρ' : ℝ} {z : Fin 2 → ℂ} (hz : z ∈ omegaStrip ρ') :
    constEMin β ρ' ≤ ‖eFactor β z‖ := by
  rw [constEMin, eFactor, Complex.norm_exp, Real.exp_le_exp]
  have hre : (2 * Real.pi * Complex.I * (β : ℂ) * z 0).re = -2 * Real.pi * β * (z 0).im := by
    simp [Complex.mul_re]
  have him : |(z 0).im| ≤ ρ' := (mem_omegaStrip_iff.mp hz).1.le
  have hab : -(-2 * Real.pi * β * (z 0).im) ≤ 2 * Real.pi * |β| * |(z 0).im| := by
    simpa [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (two_pos : (0 : ℝ) < 2)] using
      le_abs_self (2 * Real.pi * β * (z 0).im)
  have hbd : 2 * Real.pi * |β| * |(z 0).im| ≤ 2 * Real.pi * |β| * ρ' := by gcongr
  linarith

private lemma differentiable_eFactor (β : ℝ) : Differentiable ℂ (eFactor β) :=
  ((differentiable_const _).mul (differentiable_apply 0)).cexp

private lemma differentiableOn_pairF_comp {ρ' : ℝ} (hρ'Sharp : ρ' ≤ rhoSharp)
    {v : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)} (hv : DifferentiableOn ℂ v (omegaStrip ρ')) :
    DifferentiableOn ℂ (fun w ↦ pairF w (v w)) (omegaStrip ρ') :=
  DifferentiableOn.fun_sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn
      ((differentiableOn_vecConj_comp_star differentiableOn_FSharpHolo).mono
        (omegaStrip_mono hρ'Sharp))).mul
      ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable.comp_differentiableOn hv)

private lemma differentiableOn_QVec_comp {ρ' : ℝ} (hρ'Sharp : ρ' ≤ rhoSharp)
    {v : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)} (hv : DifferentiableOn ℂ v (omegaStrip ρ')) :
    DifferentiableOn ℂ (fun w ↦ QVec w (v w)) (omegaStrip ρ') :=
  hv.sub ((differentiableOn_pairF_comp hρ'Sharp hv).smul
    (differentiableOn_FSharpHolo.mono (omegaStrip_mono hρ'Sharp)))

private def phiPerturb (α β : ℝ) (diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (E : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)) (w : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2) :=
  mulVec2 (diffM (w + tauC α β)) (FSharpHolo (w + tauC α β) + E (w + tauC α β))

private def phiDenom (α β : ℝ) (diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (E : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)) (w : Fin 2 → ℂ) : ℂ :=
  eFactor β (w + tauC α β) + pairF w (phiPerturb α β diffM E w)

private def phiNum (α β : ℝ) (diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (E : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)) (w : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2) :=
  QVec w (phiPerturb α β diffM E w)

private lemma phiPerturb_add_single_zero {α β ρ' : ℝ}
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    {E : SectionKerSpace ρ'} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    phiPerturb α β diffM E (w + Pi.single 0 1) =
      (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          Complex.exp (Real.pi * Complex.I * w 1)) •
        mulVec2 pauliZ (phiPerturb α β diffM E w) := by
  have hwt : w + tauC α β ∈ omegaStrip ρ' := (add_realPt_mem_omegaStrip_iff w α (2 * β)).mpr hw
  have hsh : w + Pi.single 0 (1 : ℂ) + tauC α β = (w + tauC α β) + Pi.single 0 1 := by abel
  have hcoord1 : (w + tauC α β) 1 = w 1 + 2 * (β : ℂ) := by simp [tauC, realPt_one]
  have hexp : Complex.exp (Real.pi * Complex.I * (w 1 + 2 * (β : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
        Complex.exp (Real.pi * Complex.I * w 1) := by rw [← Complex.exp_add]; congr 1; ring
  dsimp only [phiPerturb]
  rw [hsh, hMqp1 _ hwt, FSharpHolo_add_single_zero, E.add_single_zero hwt, hcoord1, hexp,
    ← smul_add, ← mulVec2_add, mulVec2_smul, mulVec2_mul, mulVec2_mul, mulVec2_pauliZ_pauliZ]

private lemma phiPerturb_add_single_one {α β ρ' : ℝ}
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    {E : SectionKerSpace ρ'} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    phiPerturb α β diffM E (w + Pi.single 1 1) =
      mulVec2 pauliX (phiPerturb α β diffM E w) := by
  have hwt : w + tauC α β ∈ omegaStrip ρ' := (add_realPt_mem_omegaStrip_iff w α (2 * β)).mpr hw
  have hsh : w + Pi.single 1 (1 : ℂ) + tauC α β = (w + tauC α β) + Pi.single 1 1 := by abel
  dsimp only [phiPerturb]
  rw [hsh, hMqp2 _ hwt, FSharpHolo_add_single_one, E.add_single_one hwt, ← mulVec2_add,
    mulVec2_mul, mulVec2_mul, mulVec2_pauliX_pauliX]

private lemma pairF_phiPerturb_add_single_zero {α β ρ' : ℝ}
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    {E : SectionKerSpace ρ'} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    pairF (w + Pi.single 0 1) (phiPerturb α β diffM E (w + Pi.single 0 1)) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
        pairF w (phiPerturb α β diffM E w) := by
  rw [phiPerturb_add_single_zero hMqp1 hw, pairF_smul, pairF_add_single_zero,
    mulVec2_pauliZ_pauliZ, show (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
        Complex.exp (Real.pi * Complex.I * w 1)) * (Complex.exp (-(Real.pi * Complex.I * w 1)) *
        pairF w (phiPerturb α β diffM E w)) = Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
        (Complex.exp (Real.pi * Complex.I * w 1) * Complex.exp (-(Real.pi * Complex.I * w 1))) *
        pairF w (phiPerturb α β diffM E w) by ring,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

private lemma phiDenom_add_single_zero {α β ρ' : ℝ}
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    {E : SectionKerSpace ρ'} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    phiDenom α β diffM E (w + Pi.single 0 1) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) * phiDenom α β diffM E w := by
  have he : eFactor β (w + Pi.single 0 1 + tauC α β) =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) * eFactor β (w + tauC α β) := by
    dsimp only [eFactor]; rw [← Complex.exp_add]; congr 1; simp [tauC, realPt_zero]; ring
  dsimp only [phiDenom]; rw [he, pairF_phiPerturb_add_single_zero hMqp1 hw, mul_add]

private lemma phiDenom_add_single_one {α β ρ' : ℝ}
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    {E : SectionKerSpace ρ'} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    phiDenom α β diffM E (w + Pi.single 1 1) = phiDenom α β diffM E w := by
  have he : eFactor β (w + Pi.single 1 1 + tauC α β) = eFactor β (w + tauC α β) := by
    dsimp only [eFactor]; congr 1; simp [tauC]
  dsimp only [phiDenom]
  rw [he, phiPerturb_add_single_one hMqp2 hw, pairF_add_single_one, mulVec2_pauliX_pauliX]

private lemma phiNum_add_single_zero {α β ρ' : ℝ}
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    {E : SectionKerSpace ρ'} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    phiNum α β diffM E (w + Pi.single 0 1) =
      (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          Complex.exp (Real.pi * Complex.I * w 1)) •
        mulVec2 pauliZ (phiNum α β diffM E w) := by
  dsimp only [phiNum]; rw [phiPerturb_add_single_zero hMqp1 hw, QVec_add_single_zero_smul_pauliZ]

private lemma phiNum_add_single_one {α β ρ' : ℝ}
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    {E : SectionKerSpace ρ'} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    phiNum α β diffM E (w + Pi.single 1 1) = mulVec2 pauliX (phiNum α β diffM E w) := by
  dsimp only [phiNum]; rw [phiPerturb_add_single_one hMqp2 hw, QVec_add_single_one_pauliX]

private lemma norm_exp_two_pi_I_real (β : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (β : ℂ) = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_FSharpHolo_on_fund {ρ' : ℝ} (hρ'Sharp : ρ' < rhoSharp) {w : Fin 2 → ℂ}
    (hw : w ∈ stripFundamental ρ') : ‖FSharpHolo w‖ ≤ constMF := by
  rw [mem_stripFundamental_iff] at hw
  exact (norm_le_stripNorm stripBounded_FSharpHolo
    (mem_stripFundamental_iff.mpr ⟨omegaStrip_mono hρ'Sharp.le hw.1, hw.2⟩)).trans
    (le_max_left _ _)

private lemma norm_FSharpHolo_star_on_fund {ρ' : ℝ} (hρ'Sharp : ρ' < rhoSharp) {w : Fin 2 → ℂ}
    (hw : w ∈ stripFundamental ρ') : ‖FSharpHolo (star w)‖ ≤ constMF := by
  rw [mem_stripFundamental_iff] at hw
  exact (norm_le_stripNorm stripBounded_FSharpHolo (mem_stripFundamental_iff.mpr
    ⟨star_mem_omegaStrip (omegaStrip_mono hρ'Sharp.le hw.1),
      by simpa using hw.2.1, by simpa using hw.2.2⟩)).trans (le_max_left _ _)

private lemma exp_shift_tau_le (α : ℝ) {ρ' : ℝ} (hρ' : 0 < ρ') {w : Fin 2 → ℂ}
    (hw : w ∈ stripFundamental ρ') (β : ℝ) :
    Real.exp (Real.pi * (|((w + tauC α β) 0).re| + 1) * ρ') ≤ constCF α ρ' := by
  rw [mem_stripFundamental_iff] at hw; rw [constCF, Real.exp_le_exp]
  have h0 : ((w + tauC α β) 0).re = (w 0).re + α := by simp [tauC, realPt_zero]
  have hw0 : |(w 0).re| ≤ 1 := abs_le.mpr ⟨by linarith [hw.2.1.1], hw.2.1.2⟩
  have hre_le : |((w + tauC α β) 0).re| + 1 ≤ |α| + 2 := by
    rw [h0]; linarith [abs_add_le (w 0).re α]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le Real.pi_pos.le) hρ'.le

private lemma norm_phiPerturb_on_fund {α β ρ' : ℝ} [Fact (0 < ρ')] (hρ'Sharp : ρ' < rhoSharp)
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    (hMbdd : stripBounded ρ' diffM) (E : SectionKerSpace ρ')
    {w : Fin 2 → ℂ} (hw : w ∈ stripFundamental ρ') :
    ‖phiPerturb α β diffM E w‖ ≤ stripNorm ρ' diffM * constCF α ρ' * (constMF + ‖E‖) := by
  have hρ' : 0 < ρ' := Fact.out
  have hwt : w + tauC α β ∈ omegaStrip ρ' :=
    (add_realPt_mem_omegaStrip_iff w α (2 * β)).mpr (stripFundamental_subset_omegaStrip ρ' hw)
  have hexp_le := exp_shift_tau_le α hρ' hw β
  have hF_bdd := stripBounded_mono hρ'Sharp.le stripBounded_FSharpHolo
  have hF_norm : stripNorm ρ' FSharpHolo ≤ constMF :=
    (stripNorm_mono hρ' hρ'Sharp.le stripBounded_FSharpHolo).trans (le_max_left _ _)
  have hF_le : ‖FSharpHolo (w + tauC α β)‖ ≤ constCF α ρ' * constMF :=
    (norm_le_exp_mul_stripNorm_of_quasiPeriodic (fun z _ ↦ FSharpHolo_add_single_zero z)
      (fun z _ ↦ FSharpHolo_add_single_one z) hF_bdd hwt).trans
      (mul_le_mul hexp_le hF_norm (stripNorm_nonneg hρ' hF_bdd) (Real.exp_pos _).le)
  have hE_le : ‖E (w + tauC α β)‖ ≤ constCF α ρ' * ‖E‖ :=
    (norm_le_exp_mul_stripNorm_of_quasiPeriodic (fun z hz ↦ E.add_single_zero hz)
      (fun z hz ↦ E.add_single_one hz) E.stripBounded_coe hwt).trans
      (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg E))
  have hsum : ‖FSharpHolo (w + tauC α β) + E (w + tauC α β)‖ ≤
      constCF α ρ' * (constMF + ‖E‖) :=
    (norm_add_le _ _).trans ((add_le_add hF_le hE_le).trans_eq (by ring))
  exact (norm_mulVec2_le _ _).trans ((mul_le_mul
    (multiplier_norm_le_stripNorm hMqp1 hMqp2 hMbdd hwt) hsum (norm_nonneg _)
    (stripNorm_nonneg hρ' hMbdd)).trans_eq (by ring))

private lemma norm_pairF_phiPerturb_le_on_strip {α β ρ' : ℝ} [Fact (0 < ρ')]
    (hρ'Sharp : ρ' < rhoSharp) {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    (hMbdd : stripBounded ρ' diffM) {E : SectionKerSpace ρ'} (hE : ‖E‖ ≤ 1)
    {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    ‖pairF w (phiPerturb α β diffM E w)‖ ≤
      constMF * constCF α ρ' * (constMF + 1) * stripNorm ρ' diffM := by
  have hρ' : 0 < ρ' := Fact.out
  let f := fun z ↦ ‖pairF z (phiPerturb α β diffM E z)‖
  have hqp1 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 0 1) = f z := fun z hz ↦ by
    dsimp only [f]
    rw [pairF_phiPerturb_add_single_zero hMqp1 hz, norm_mul, norm_exp_two_pi_I_real, one_mul]
  have hqp2 : ∀ z ∈ omegaStrip ρ', f (z + Pi.single 1 1) = f z := fun z hz ↦ by
    dsimp only [f]
    rw [phiPerturb_add_single_one hMqp2 hz, pairF_add_single_one, mulVec2_pauliX_pauliX]
  rw [show ‖pairF w (phiPerturb α β diffM E w)‖ = f w from rfl,
    periodic_eq_stripSplit hqp1 hqp2 hw]
  have hsp := stripSplit_mem_stripFundamental hw
  have hM_nn := stripNorm_nonneg hρ' hMbdd; have hCF_nn := (constCF_pos α ρ').le
  have hMF_nn := constMF_pos.le
  have h1 : ‖FSharpHolo (star (stripSplit w))‖ * ‖phiPerturb α β diffM E (stripSplit w)‖ ≤
      constMF * (stripNorm ρ' diffM * constCF α ρ' * (constMF + 1)) := by
    refine mul_le_mul (norm_FSharpHolo_star_on_fund hρ'Sharp hsp) ?_ (norm_nonneg _) hMF_nn
    exact (norm_phiPerturb_on_fund hρ'Sharp hMqp1 hMqp2 hMbdd E hsp).trans (by gcongr)
  exact (norm_pairF_le _ _).trans (h1.trans_eq (by ring))

private lemma norm_phiDenom_ge {α β ρ' : ℝ} [Fact (0 < ρ')] (hρ'Sharp : ρ' < rhoSharp)
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    (hMbdd : stripBounded ρ' diffM)
    (hsmall : constMF * constCF α ρ' * (constMF + 1) * stripNorm ρ' diffM ≤ constEMin β ρ' / 2)
    {E : SectionKerSpace ρ'} (hE : ‖E‖ ≤ 1) {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    constEMin β ρ' / 2 ≤ ‖phiDenom α β diffM E w‖ := by
  have hwt : w + tauC α β ∈ omegaStrip ρ' := (add_realPt_mem_omegaStrip_iff w α (2 * β)).mpr hw
  have he := norm_eFactor_ge (β := β) hwt
  have hp := norm_pairF_phiPerturb_le_on_strip (α := α) (β := β) hρ'Sharp hMqp1 hMqp2 hMbdd hE hw
  have hrev := norm_sub_norm_le (eFactor β (w + tauC α β)) (-pairF w (phiPerturb α β diffM E w))
  rw [sub_neg_eq_add, norm_neg] at hrev
  change ‖eFactor β (w + tauC α β)‖ - ‖pairF w (phiPerturb α β diffM E w)‖ ≤
    ‖phiDenom α β diffM E w‖ at hrev
  linarith

private lemma differentiableOn_phiPerturb {α β ρ' : ℝ} (hρ'Sharp : ρ' < rhoSharp)
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMdiff : DifferentiableOn ℂ diffM (omegaStrip ρ')) (E : SectionKerSpace ρ') :
    DifferentiableOn ℂ (phiPerturb α β diffM E) (omegaStrip ρ') := by
  have hsh : DifferentiableOn ℂ (fun w : Fin 2 → ℂ ↦ w + tauC α β) (omegaStrip ρ') :=
    (differentiable_id.add (differentiable_const _)).differentiableOn
  have hmaps : MapsTo (fun w : Fin 2 → ℂ ↦ w + tauC α β) (omegaStrip ρ') (omegaStrip ρ') :=
    fun w hw ↦ (add_realPt_mem_omegaStrip_iff w α (2 * β)).mpr hw
  exact differentiableOn_mulVec2 (hMdiff.comp hsh hmaps)
    (((differentiableOn_FSharpHolo.mono (omegaStrip_mono hρ'Sharp.le)).comp hsh hmaps).add
      (E.differentiableOn.comp hsh hmaps))

private lemma differentiableOn_phiDenom {α β ρ' : ℝ} (hρ'Sharp : ρ' < rhoSharp)
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMdiff : DifferentiableOn ℂ diffM (omegaStrip ρ')) (E : SectionKerSpace ρ') :
    DifferentiableOn ℂ (phiDenom α β diffM E) (omegaStrip ρ') :=
  (((differentiable_eFactor β).differentiableOn.comp
    (differentiable_id.add (differentiable_const _)).differentiableOn (mapsTo_univ _ _))).add
    (differentiableOn_pairF_comp hρ'Sharp.le (differentiableOn_phiPerturb hρ'Sharp hMdiff E))

private lemma differentiableOn_phiNum {α β ρ' : ℝ} (hρ'Sharp : ρ' < rhoSharp)
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMdiff : DifferentiableOn ℂ diffM (omegaStrip ρ')) (E : SectionKerSpace ρ') :
    DifferentiableOn ℂ (phiNum α β diffM E) (omegaStrip ρ') :=
  differentiableOn_QVec_comp hρ'Sharp.le (differentiableOn_phiPerturb hρ'Sharp hMdiff E)

private def phiRaw (α β ρ' : ℝ) (diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (E : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)) (w : Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 2) :=
  @ite _ (w ∈ omegaStrip ρ') (Classical.propDecidable _)
    ((phiDenom α β diffM E w)⁻¹ • phiNum α β diffM E w) 0

private lemma phiRaw_of_mem {α β ρ' : ℝ} {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    {E : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)} {w : Fin 2 → ℂ} (hw : w ∈ omegaStrip ρ') :
    phiRaw α β ρ' diffM E w = (phiDenom α β diffM E w)⁻¹ • phiNum α β diffM E w := by
  dsimp only [phiRaw]; split_ifs; rfl

private lemma phiRaw_of_notMem {α β ρ' : ℝ} {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    {E : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)} {w : Fin 2 → ℂ} (hw : w ∉ omegaStrip ρ') :
    phiRaw α β ρ' diffM E w = 0 := by
  dsimp only [phiRaw]; split_ifs; rfl

private lemma norm_QVec_on_fund {ρ' : ℝ} (hρ'Sharp : ρ' < rhoSharp) {w : Fin 2 → ℂ}
    (hw : w ∈ stripFundamental ρ') (v : EuclideanSpace ℂ (Fin 2)) :
    ‖QVec w v‖ ≤ (1 + constMF ^ 2) * ‖v‖ := by
  have hF_le := norm_FSharpHolo_on_fund hρ'Sharp hw
  have hFstar_le := norm_FSharpHolo_star_on_fund hρ'Sharp hw
  have hMF_nn := constMF_pos.le
  calc ‖QVec w v‖ = ‖v - pairF w v • FSharpHolo w‖ := rfl
    _ ≤ ‖v‖ + ‖pairF w v‖ * ‖FSharpHolo w‖ := (norm_sub_le _ _).trans (by rw [norm_smul])
    _ ≤ ‖v‖ + (‖FSharpHolo (star w)‖ * ‖v‖) * ‖FSharpHolo w‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_pairF_le w v) (norm_nonneg _))
    _ ≤ ‖v‖ + (constMF * ‖v‖) * constMF := by gcongr
    _ = (1 + constMF ^ 2) * ‖v‖ := by ring

private lemma norm_phiNum_on_fund {α β ρ' : ℝ} [Fact (0 < ρ')] (hρ'Sharp : ρ' < rhoSharp)
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    (hMbdd : stripBounded ρ' diffM) {E : SectionKerSpace ρ'} (hE : ‖E‖ ≤ 1)
    {w : Fin 2 → ℂ} (hw : w ∈ stripFundamental ρ') :
    ‖phiNum α β diffM E w‖ ≤
      (1 + constMF ^ 2) * constCF α ρ' * (constMF + 1) * stripNorm ρ' diffM := by
  have hρ' : 0 < ρ' := Fact.out; have hM_nn := stripNorm_nonneg hρ' hMbdd
  have hCF_nn := (constCF_pos α ρ').le
  have h2 : ‖phiPerturb α β diffM E w‖ ≤ stripNorm ρ' diffM * constCF α ρ' * (constMF + 1) :=
    (norm_phiPerturb_on_fund hρ'Sharp hMqp1 hMqp2 hMbdd E hw).trans (by gcongr)
  exact (norm_QVec_on_fund hρ'Sharp hw _).trans
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))

private lemma phiSection_mem_closedBall {α β ρ' : ℝ} [Fact (0 < ρ')]
    (hρ'Sharp : ρ' < rhoSharp) {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMdiff : DifferentiableOn ℂ diffM (omegaStrip ρ'))
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    (hMbdd : stripBounded ρ' diffM)
    (hsmallDen : constMF * constCF α ρ' * (constMF + 1) * stripNorm ρ' diffM ≤ constEMin β ρ' / 2)
    (hsmallNum : (2 / constEMin β ρ') * ((1 + constMF ^ 2) * constCF α ρ' * (constMF + 1)) *
      stripNorm ρ' diffM ≤ 1)
    {E : SectionKerSpace ρ'} (hE : ‖E‖ ≤ 1) :
    ∃ E' : SectionKerSpace ρ', (∀ w, E' w = phiRaw α β ρ' diffM E w) ∧ ‖E'‖ ≤ 1 := by
  have hρ' : 0 < ρ' := Fact.out; have heMin_pos := constEMin_pos β ρ'
  have hDen_ge : ∀ w ∈ omegaStrip ρ', constEMin β ρ' / 2 ≤ ‖phiDenom α β diffM E w‖ :=
    fun w hw ↦ norm_phiDenom_ge hρ'Sharp hMqp1 hMqp2 hMbdd hsmallDen hE hw
  have hDen_ne : ∀ w ∈ omegaStrip ρ', phiDenom α β diffM E w ≠ 0 := fun w hw ↦
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos heMin_pos) (hDen_ge w hw))
  have hdiff : DifferentiableOn ℂ (phiRaw α β ρ' diffM E) (omegaStrip ρ') :=
    (((differentiableOn_phiDenom hρ'Sharp hMdiff E).inv hDen_ne).smul
      (differentiableOn_phiNum hρ'Sharp hMdiff E)).congr fun w hw ↦ phiRaw_of_mem hw
  have hqp0 : ∀ w ∈ omegaStrip ρ', phiRaw α β ρ' diffM E (w + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * w 1) • mulVec2 pauliZ (phiRaw α β ρ' diffM E w) :=
    fun w hw ↦ by
      have hw0 : w + Pi.single 0 (1 : ℂ) ∈ omegaStrip ρ' := by
        simpa using add_int_smul_single_mem_omegaStrip 0 hw 1
      rw [phiRaw_of_mem hw0, phiRaw_of_mem hw, phiDenom_add_single_zero hMqp1 hw,
        phiNum_add_single_zero hMqp1 hw, mul_inv, smul_smul, mulVec2_smul, smul_smul]
      congr 1; field_simp [Complex.exp_ne_zero _]
  have hqp1 : ∀ w ∈ omegaStrip ρ', phiRaw α β ρ' diffM E (w + Pi.single 1 1) =
      mulVec2 pauliX (phiRaw α β ρ' diffM E w) := fun w hw ↦ by
    have hw1 : w + Pi.single 1 (1 : ℂ) ∈ omegaStrip ρ' := by
      simpa using add_int_smul_single_mem_omegaStrip 1 hw 1
    rw [phiRaw_of_mem hw1, phiRaw_of_mem hw, phiDenom_add_single_one hMqp2 hw,
      phiNum_add_single_one hMqp2 hw, mulVec2_smul]
  have horth : ∀ w ∈ omegaStrip ρ',
      (∑ i : Fin 2, vecConj (FSharpHolo (star w)) i * phiRaw α β ρ' diffM E w i) = 0 :=
    fun w hw ↦ by
      rw [phiRaw_of_mem hw]
      change pairF w ((phiDenom α β diffM E w)⁻¹ • phiNum α β diffM E w) = 0
      rw [pairF_smul, phiNum, pairF_QVec (omegaStrip_mono hρ'Sharp.le hw), mul_zero]
  have hbd : ∀ w ∈ stripFundamental ρ', ‖phiRaw α β ρ' diffM E w‖ ≤ 1 := fun w hw ↦ by
    have hws := stripFundamental_subset_omegaStrip ρ' hw
    rw [phiRaw_of_mem hws, norm_smul, norm_inv]
    have hinv_le : ‖phiDenom α β diffM E w‖⁻¹ ≤ 2 / constEMin β ρ' := by
      simpa only [one_div, inv_div] using inv_anti₀ (half_pos heMin_pos) (hDen_ge w hws)
    exact (mul_le_mul hinv_le (norm_phiNum_on_fund hρ'Sharp hMqp1 hMqp2 hMbdd hE hw)
      (norm_nonneg _) (by positivity)).trans (le_of_eq_of_le (by ring) hsmallNum)
  exact ⟨⟨phiRaw α β ρ' diffM E, fun _ hw ↦ phiRaw_of_notMem hw, hdiff, hqp0, hqp1,
    stripBounded_of_bound hbd, horth⟩, fun _ ↦ rfl, by
      rw [SectionKerSpace.norm_eq_stripNorm]; exact stripNorm_le hρ' hbd⟩

private lemma smul_sub_smul_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b₁ b₂ : ℂ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (a₁ a₂ : E) :
    b₁⁻¹ • a₁ - b₂⁻¹ • a₂ = b₁⁻¹ • (a₁ - a₂) + ((b₂ - b₁) * (b₁ * b₂)⁻¹) • a₂ := by
  have heq : ((b₂ - b₁) * (b₁ * b₂)⁻¹) = b₁⁻¹ - b₂⁻¹ := by field_simp [hb₁, hb₂]
  rw [heq, smul_sub, sub_smul]; abel

private lemma dist_phiRaw_le_half {α β ρ' : ℝ} [Fact (0 < ρ')] (hρ'Sharp : ρ' < rhoSharp)
    {diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ)
    (hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX)
    (hMbdd : stripBounded ρ' diffM)
    (hsmallDen : constMF * constCF α ρ' * (constMF + 1) * stripNorm ρ' diffM ≤ constEMin β ρ' / 2)
    (hM_le_one : stripNorm ρ' diffM ≤ 1)
    (hsmallLip : ((2 / constEMin β ρ') * ((1 + constMF ^ 2) * constCF α ρ') +
        (4 / constEMin β ρ' ^ 2) *
          (constMF * constCF α ρ' * ((1 + constMF ^ 2) * constCF α ρ' * (constMF + 1)))) *
        stripNorm ρ' diffM ≤ 1 / 2)
    {E₁ E₂ : SectionKerSpace ρ'} (hE₁ : ‖E₁‖ ≤ 1) (hE₂ : ‖E₂‖ ≤ 1)
    {w : Fin 2 → ℂ} (hw : w ∈ stripFundamental ρ') :
    ‖phiRaw α β ρ' diffM E₁ w - phiRaw α β ρ' diffM E₂ w‖ ≤ (1 / 2) * ‖E₁ - E₂‖ := by
  have hρ' : 0 < ρ' := Fact.out; have hws := stripFundamental_subset_omegaStrip ρ' hw
  have hwt := (add_realPt_mem_omegaStrip_iff w α (2 * β)).mpr hws
  have heMin_pos := constEMin_pos β ρ'; have hCF_nn := (constCF_pos α ρ').le
  have hMF_nn := constMF_pos.le; have hM_nn := stripNorm_nonneg hρ' hMbdd
  have hb₁_ge := norm_phiDenom_ge (α := α) (β := β) hρ'Sharp hMqp1 hMqp2 hMbdd hsmallDen hE₁ hws
  have hb₂_ge := norm_phiDenom_ge (α := α) (β := β) hρ'Sharp hMqp1 hMqp2 hMbdd hsmallDen hE₂ hws
  have hb₁_ne : phiDenom α β diffM E₁ w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos heMin_pos) hb₁_ge)
  have hb₂_ne : phiDenom α β diffM E₂ w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos heMin_pos) hb₂_ge)
  rw [phiRaw_of_mem hws, phiRaw_of_mem hws, smul_sub_smul_inv hb₁_ne hb₂_ne]
  have hEdiff : ‖E₁ (w + tauC α β) - E₂ (w + tauC α β)‖ ≤ constCF α ρ' * ‖E₁ - E₂‖ := by
    change ‖(E₁ - E₂) (w + tauC α β)‖ ≤ constCF α ρ' * ‖E₁ - E₂‖
    rw [SectionKerSpace.norm_eq_stripNorm]
    exact (norm_le_exp_mul_stripNorm_of_quasiPeriodic (fun z hz ↦ (E₁ - E₂).add_single_zero hz)
      (fun z hz ↦ (E₁ - E₂).add_single_one hz) (E₁ - E₂).stripBounded_coe hwt).trans
      (mul_le_mul_of_nonneg_right (exp_shift_tau_le α hρ' hw β)
        (stripNorm_nonneg hρ' (E₁ - E₂).stripBounded_coe))
  have hpert_diff : phiPerturb α β diffM E₁ w - phiPerturb α β diffM E₂ w =
      mulVec2 (diffM (w + tauC α β)) (E₁ (w + tauC α β) - E₂ (w + tauC α β)) := by
    dsimp only [phiPerturb]; ext i
    simp only [PiLp.sub_apply, mulVec2_apply, PiLp.add_apply, mul_add, ← Finset.sum_sub_distrib,
      add_sub_add_left_eq_sub, mul_sub]
  have hpert_diff_le : ‖phiPerturb α β diffM E₁ w - phiPerturb α β diffM E₂ w‖ ≤
      stripNorm ρ' diffM * constCF α ρ' * ‖E₁ - E₂‖ := by
    rw [hpert_diff]
    exact (norm_mulVec2_le _ _).trans ((mul_le_mul
      (multiplier_norm_le_stripNorm hMqp1 hMqp2 hMbdd hwt) hEdiff
      (norm_nonneg _) hM_nn).trans_eq (by ring))
  have hnum_diff : ‖phiNum α β diffM E₁ w - phiNum α β diffM E₂ w‖ ≤
      (1 + constMF ^ 2) * constCF α ρ' * stripNorm ρ' diffM * ‖E₁ - E₂‖ := by
    dsimp only [phiNum]; rw [QVec_sub]
    exact (norm_QVec_on_fund hρ'Sharp hw _).trans
      ((mul_le_mul_of_nonneg_left hpert_diff_le (by positivity)).trans_eq (by ring))
  have hden_diff : ‖phiDenom α β diffM E₂ w - phiDenom α β diffM E₁ w‖ ≤
      constMF * constCF α ρ' * stripNorm ρ' diffM * ‖E₁ - E₂‖ := by
    have heq : phiDenom α β diffM E₂ w - phiDenom α β diffM E₁ w =
        -pairF w (phiPerturb α β diffM E₁ w - phiPerturb α β diffM E₂ w) := by
      dsimp only [phiDenom]; rw [pairF_sub]; ring
    rw [heq, norm_neg]
    exact (norm_pairF_le _ _).trans ((mul_le_mul (norm_FSharpHolo_star_on_fund hρ'Sharp hw)
      hpert_diff_le (norm_nonneg _) hMF_nn).trans_eq (by ring))
  have hnum₂ := norm_phiNum_on_fund (α := α) (β := β) hρ'Sharp hMqp1 hMqp2 hMbdd hE₂ hw
  have hb₁_inv : ‖(phiDenom α β diffM E₁ w)⁻¹‖ ≤ 2 / constEMin β ρ' := by
    rw [norm_inv]; simpa only [one_div, inv_div] using inv_anti₀ (half_pos heMin_pos) hb₁_ge
  have hb₁₂_inv : ‖(phiDenom α β diffM E₁ w * phiDenom α β diffM E₂ w)⁻¹‖ ≤
      4 / constEMin β ρ' ^ 2 := by
    rw [norm_inv, norm_mul]
    have hprod : constEMin β ρ' ^ 2 / 4 ≤
        ‖phiDenom α β diffM E₁ w‖ * ‖phiDenom α β diffM E₂ w‖ := by
      linarith [mul_le_mul hb₁_ge hb₂_ge (half_pos heMin_pos).le (norm_nonneg _)]
    simpa only [one_div, inv_div] using
      inv_anti₀ (by positivity : 0 < constEMin β ρ' ^ 2 / 4) hprod
  have hMsq : stripNorm ρ' diffM * stripNorm ρ' diffM ≤ stripNorm ρ' diffM :=
    mul_le_of_le_one_right hM_nn hM_le_one
  have hterm1 :
      ‖(phiDenom α β diffM E₁ w)⁻¹ • (phiNum α β diffM E₁ w - phiNum α β diffM E₂ w)‖ ≤
        (2 / constEMin β ρ') * ((1 + constMF ^ 2) * constCF α ρ') *
          stripNorm ρ' diffM * ‖E₁ - E₂‖ := by
    rw [norm_smul]
    exact (mul_le_mul hb₁_inv hnum_diff (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 :
      ‖((phiDenom α β diffM E₂ w - phiDenom α β diffM E₁ w) *
            (phiDenom α β diffM E₁ w * phiDenom α β diffM E₂ w)⁻¹) • phiNum α β diffM E₂ w‖ ≤
        (4 / constEMin β ρ' ^ 2) *
          (constMF * constCF α ρ' * ((1 + constMF ^ 2) * constCF α ρ' * (constMF + 1))) *
          stripNorm ρ' diffM * ‖E₁ - E₂‖ := by
    rw [norm_smul, norm_mul]
    have h1 := mul_le_mul (mul_le_mul hden_diff hb₁₂_inv (norm_nonneg _) (by positivity))
      hnum₂ (norm_nonneg _) (by positivity)
    have h2 : (constMF * constCF α ρ' * stripNorm ρ' diffM * ‖E₁ - E₂‖) *
        (4 / constEMin β ρ' ^ 2) *
        ((1 + constMF ^ 2) * constCF α ρ' * (constMF + 1) * stripNorm ρ' diffM) ≤
        (4 / constEMin β ρ' ^ 2) *
          (constMF * constCF α ρ' * ((1 + constMF ^ 2) * constCF α ρ' * (constMF + 1))) *
          stripNorm ρ' diffM * ‖E₁ - E₂‖ :=
      calc _ = (4 / constEMin β ρ' ^ 2) *
            (constMF * constCF α ρ' * ((1 + constMF ^ 2) * constCF α ρ' * (constMF + 1))) *
            (stripNorm ρ' diffM * stripNorm ρ' diffM) * ‖E₁ - E₂‖ := by ring
        _ ≤ _ := by gcongr
    exact h1.trans h2
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ((2 / constEMin β ρ') * ((1 + constMF ^ 2) * constCF α ρ') +
          (4 / constEMin β ρ' ^ 2) *
            (constMF * constCF α ρ' * ((1 + constMF ^ 2) * constCF α ρ' * (constMF + 1)))) *
          stripNorm ρ' diffM * ‖E₁ - E₂‖ := by linarith
    _ ≤ (1 / 2) * ‖E₁ - E₂‖ := by gcongr

/-- **Invariant-line fixed-point lemma**: for every `α, β ∈ ℝ`, `ρ' ∈ (0, ρ^#)`,
and `δ > 0`, any strip-holomorphic vector-Zak multiplier `Atilde` sufficiently close to
`ASharpHolo α β` in `‖·‖_{ρ'}` admits a nowhere-zero strip-holomorphic section `FFlatHolo` and
a `ℤ²`-periodic strip-holomorphic scalar `q` with `‖q - 1‖_{ρ'} < δ` (and `‖q z - 1‖ < δ`
everywhere on `omegaStrip ρ'`) solving `e^{2π i β z₀} F^♭(z - τ) = q(z) A(z) F^♭(z)`. -/
theorem lem_invariant_line (α β : ℝ) {ρ' : ℝ} (hρ' : 0 < ρ') (hρ'Sharp : ρ' < rhoSharp)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ Atilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ,
      DifferentiableOn ℂ Atilde (omegaStrip ρ') →
      (∀ z ∈ omegaStrip ρ', Atilde (z + Pi.single 0 1) = pauliZ * Atilde z * pauliZ) →
      (∀ z ∈ omegaStrip ρ', Atilde (z + Pi.single 1 1) = pauliX * Atilde z * pauliX) →
      stripBounded ρ' Atilde →
      stripNorm ρ' (fun z ↦ Atilde z - ASharpHolo α β z) < η →
      ∃ (FFlatHolo : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2)) (q : (Fin 2 → ℂ) → ℂ),
        IsStripHoloSection (fun x ω ↦ FFlatHolo (realPt x ω)) ∧
        DifferentiableOn ℂ FFlatHolo (omegaStrip ρ') ∧
        (∀ z ∈ omegaStrip ρ', FFlatHolo z ≠ 0) ∧
        (∀ z ∈ omegaStrip ρ', FFlatHolo (z + Pi.single 0 1) =
          Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (FFlatHolo z)) ∧
        (∀ z ∈ omegaStrip ρ', FFlatHolo (z + Pi.single 1 1) = mulVec2 pauliX (FFlatHolo z)) ∧
        DifferentiableOn ℂ q (omegaStrip ρ') ∧
        (∀ z ∈ omegaStrip ρ', q (z + Pi.single 0 1) = q z) ∧
        (∀ z ∈ omegaStrip ρ', q (z + Pi.single 1 1) = q z) ∧
        stripNorm ρ' (fun z ↦ q z - 1) < δ ∧
        (∀ z ∈ omegaStrip ρ', ‖q z - 1‖ < δ) ∧
        ∀ z ∈ omegaStrip ρ',
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) •
              FFlatHolo (z - realPt α (2 * β)) =
            q z • mulVec2 (Atilde z) (FFlatHolo z) := by
  have hρ'Fact : Fact (0 < ρ') := ⟨hρ'⟩
  let eMin := constEMin β ρ'; let MF := constMF; let CF := constCF α ρ'
  let CQ : ℝ := 1 + MF ^ 2; let Kden : ℝ := MF * CF * (MF + 1)
  let Knum : ℝ := CQ * CF * (MF + 1)
  let Clip : ℝ := (2 / eMin) * (CQ * CF) + (4 / eMin ^ 2) * (MF * CF * Knum)
  have heMin : 0 < eMin := constEMin_pos β ρ'
  have hMF : 0 < MF := constMF_pos; have hCF : 0 < CF := constCF_pos α ρ'
  have hCQ : 0 < CQ := by positivity
  have hKden : 0 < Kden := by positivity
  have hKnum : 0 < Knum := by positivity
  have hClip : 0 < Clip := by positivity
  let η : ℝ := min (min (eMin / (2 * Kden)) (eMin / (2 * Knum)))
    (min 1 (min (1 / (2 * Clip)) (δ * eMin / (2 * Kden))))
  have hη : 0 < η := lt_min (lt_min (div_pos heMin (by positivity)) (div_pos heMin (by positivity)))
    (lt_min one_pos (lt_min (div_pos one_pos (by positivity))
      (div_pos (mul_pos hδ heMin) (by positivity))))
  refine ⟨η, hη, fun Atilde hAdiff hAqp1 hAqp2 hAbdd hAclose ↦ ?_⟩
  let diffM : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦ Atilde z - ASharpHolo α β z
  have hMdiff : DifferentiableOn ℂ diffM (omegaStrip ρ') :=
    hAdiff.sub ((differentiableOn_ASharpHolo α β).mono (omegaStrip_mono hρ'Sharp.le))
  have hMqp1 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 0 1) = pauliZ * diffM z * pauliZ :=
    fun z hz ↦ by
      dsimp [diffM]; rw [hAqp1 z hz, ASharpHolo_add_single_zero α β z]; simp [mul_sub, sub_mul]
  have hMqp2 : ∀ z ∈ omegaStrip ρ', diffM (z + Pi.single 1 1) = pauliX * diffM z * pauliX :=
    fun z hz ↦ by
      dsimp [diffM]; rw [hAqp2 z hz, ASharpHolo_add_single_one α β z]; simp [mul_sub, sub_mul]
  have hMbdd := hAbdd.sub (stripBounded_mono hρ'Sharp.le (stripBounded_ASharpHolo α β))
  have hM_nn := stripNorm_nonneg hρ' hMbdd
  have hsmallDen : Kden * stripNorm ρ' diffM ≤ eMin / 2 :=
    (mul_le_mul_of_nonneg_left (hAclose.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      hKden.le).trans_eq (by field_simp [hKden.ne'])
  have hsmallNum : (2 / eMin) * Knum * stripNorm ρ' diffM ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hAclose.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (by positivity)).trans_eq (by field_simp [heMin.ne', hKnum.ne'])
  have hM_le_one : stripNorm ρ' diffM ≤ 1 :=
    hAclose.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmallLip : Clip * stripNorm ρ' diffM ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hAclose.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) hClip.le).trans_eq (by field_simp [hClip.ne'])
  have hsmallDelta : (2 * Kden / eMin) * stripNorm ρ' diffM < δ :=
    (mul_lt_mul_of_pos_left (hAclose.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))) (by positivity)).trans_eq (by field_simp [heMin.ne', hKden.ne'])
  let B : Set (SectionKerSpace ρ') := Metric.closedBall 0 1
  have : Nonempty ↥B := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  have : CompleteSpace ↥B := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have hstep : ∀ E : ↥B,
      ∃ E' : SectionKerSpace ρ', (∀ w, E' w = phiRaw α β ρ' diffM E.1 w) ∧ E' ∈ B := fun E ↦ by
    have hE_norm : ‖E.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp E.2
    obtain ⟨E', hE'_eq, hE'_norm⟩ := phiSection_mem_closedBall (α := α) (β := β) hρ'Sharp hMdiff
      hMqp1 hMqp2 hMbdd hsmallDen hsmallNum hE_norm
    exact ⟨E', hE'_eq, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hE'_norm)⟩
  let Φ : ↥B → ↥B := fun E ↦ ⟨Classical.choose (hstep E), (Classical.choose_spec (hstep E)).2⟩
  have hΦ_apply : ∀ (E : ↥B) (w : Fin 2 → ℂ), (Φ E).1 w = phiRaw α β ρ' diffM E.1 w :=
    fun E w ↦ (Classical.choose_spec (hstep E)).1 w
  have hContract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun E₁ E₂ ↦ ?_⟩
    have hE₁ : ‖E₁.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp E₁.2
    have hE₂ : ‖E₂.1‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp E₂.2
    change dist (Φ E₁).1 (Φ E₂).1 ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist E₁.1 E₂.1
    rw [dist_eq_norm, dist_eq_norm, SectionKerSpace.norm_eq_stripNorm]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine stripNorm_le hρ' fun w hw ↦ ?_
    change ‖(Φ E₁).1 w - (Φ E₂).1 w‖ ≤ (1 / 2 : ℝ) * ‖E₁.1 - E₂.1‖
    rw [hΦ_apply E₁ w, hΦ_apply E₂ w]
    exact dist_phiRaw_le_half (α := α) (β := β) hρ'Sharp hMqp1 hMqp2 hMbdd hsmallDen hM_le_one
      hsmallLip hE₁ hE₂ hw
  let EfixB : ↥B := hContract.fixedPoint Φ; let E : SectionKerSpace ρ' := EfixB.1
  have hE_norm : ‖E‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp EfixB.2
  have hE_eq : ∀ w, E w = phiRaw α β ρ' diffM E w := fun w ↦ by
    have heq := congrArg (fun x : ↥B ↦ x.1 w) hContract.fixedPoint_isFixedPt
    rw [hΦ_apply EfixB w] at heq; exact heq.symm
  let FFlatHolo : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2) := fun z ↦ FSharpHolo z + E z
  let q : (Fin 2 → ℂ) → ℂ := fun z ↦ eFactor β z / phiDenom α β diffM E (z - tauC α β)
  have hFFlat_diff : DifferentiableOn ℂ FFlatHolo (omegaStrip ρ') :=
    (differentiableOn_FSharpHolo.mono (omegaStrip_mono hρ'Sharp.le)).add E.differentiableOn
  have hFFlat_qp1 : ∀ z ∈ omegaStrip ρ', FFlatHolo (z + Pi.single 0 1) =
      Complex.exp (Real.pi * Complex.I * z 1) • mulVec2 pauliZ (FFlatHolo z) := fun z hz ↦ by
    dsimp only [FFlatHolo]; rw [FSharpHolo_add_single_zero z, E.add_single_zero hz, mulVec2_add,
      smul_add]
  have hFFlat_qp2 : ∀ z ∈ omegaStrip ρ', FFlatHolo (z + Pi.single 1 1) =
      mulVec2 pauliX (FFlatHolo z) := fun z hz ↦ by
    dsimp only [FFlatHolo]; rw [FSharpHolo_add_single_one z, E.add_single_one hz, mulVec2_add]
  have hFFlat_pair : ∀ z ∈ omegaStrip ρ', pairF z (FFlatHolo z) = 1 := fun z hz ↦ by
    change pairF z (FSharpHolo z + E z) = 1
    rw [pairF_add, pairF_FSharpHolo (omegaStrip_mono hρ'Sharp.le hz)]
    dsimp only [pairF]; rw [E.orth hz, add_zero]
  have hFFlat_ne : ∀ z ∈ omegaStrip ρ', FFlatHolo z ≠ 0 := fun z hz h0 ↦ by
    have h1 := hFFlat_pair z hz; rw [h0] at h1; simp [pairF] at h1
  have hDen_ge : ∀ w ∈ omegaStrip ρ', eMin / 2 ≤ ‖phiDenom α β diffM E w‖ := fun w hw ↦
    norm_phiDenom_ge hρ'Sharp hMqp1 hMqp2 hMbdd hsmallDen hE_norm hw
  have hDen_ne : ∀ w ∈ omegaStrip ρ', phiDenom α β diffM E w ≠ 0 := fun w hw ↦
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos heMin) (hDen_ge w hw))
  have hsub_maps : MapsTo (fun z : Fin 2 → ℂ ↦ z - tauC α β) (omegaStrip ρ') (omegaStrip ρ') :=
    fun z hz ↦ (sub_realPt_mem_omegaStrip_iff z α (2 * β)).mpr hz
  have hsub_diff : DifferentiableOn ℂ (fun z : Fin 2 → ℂ ↦ z - tauC α β) (omegaStrip ρ') :=
    fun z _ ↦ ((differentiableAt_id : DifferentiableAt ℂ (fun w : Fin 2 → ℂ ↦ w) z).sub
      (differentiableAt_const (tauC α β))).differentiableWithinAt
  have hq_diff : DifferentiableOn ℂ q (omegaStrip ρ') := by
    have hprod : DifferentiableOn ℂ
        (fun z ↦ eFactor β z * (phiDenom α β diffM E (z - tauC α β))⁻¹) (omegaStrip ρ') :=
      (differentiable_eFactor β).differentiableOn.mul
        (((differentiableOn_phiDenom hρ'Sharp hMdiff E).comp hsub_diff hsub_maps).inv
          fun z hz ↦ hDen_ne (z - tauC α β) (hsub_maps hz))
    simpa only [q, div_eq_mul_inv] using hprod
  have hq_qp1 : ∀ z ∈ omegaStrip ρ', q (z + Pi.single 0 1) = q z := fun z hz ↦ by
    have hsh1 : z + Pi.single 0 (1 : ℂ) - tauC α β = (z - tauC α β) + Pi.single 0 1 := by abel
    have he : eFactor β (z + Pi.single 0 1) =
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) * eFactor β z := by
      dsimp only [eFactor]; rw [← Complex.exp_add]; congr 1; simp; ring
    dsimp only [q]; rw [he, hsh1, phiDenom_add_single_zero hMqp1 (hsub_maps hz),
      mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have hq_qp2 : ∀ z ∈ omegaStrip ρ', q (z + Pi.single 1 1) = q z := fun z hz ↦ by
    have hsh2 : z + Pi.single 1 (1 : ℂ) - tauC α β = (z - tauC α β) + Pi.single 1 1 := by abel
    have he : eFactor β (z + Pi.single 1 1) = eFactor β z := by dsimp [eFactor]; congr 1; simp
    dsimp only [q]; rw [he, hsh2, phiDenom_add_single_one hMqp2 (hsub_maps hz)]
  have hq_sub_le : ∀ z ∈ omegaStrip ρ', ‖q z - 1‖ ≤ (2 * Kden / eMin) * stripNorm ρ' diffM :=
    fun z hz ↦ by
      have hw := hsub_maps hz
      have hden_eq : phiDenom α β diffM E (z - tauC α β) =
          eFactor β z + pairF (z - tauC α β) (phiPerturb α β diffM E (z - tauC α β)) := by
        dsimp only [phiDenom]; rw [sub_add_cancel]
      have hdiff_eq : q z - 1 = (-pairF (z - tauC α β) (phiPerturb α β diffM E (z - tauC α β))) /
          phiDenom α β diffM E (z - tauC α β) := by
        dsimp only [q]; rw [div_sub_one (hDen_ne _ hw), hden_eq]; ring
      rw [hdiff_eq, norm_div, norm_neg, div_eq_mul_inv]
      have hp := norm_pairF_phiPerturb_le_on_strip (α := α) (β := β) hρ'Sharp hMqp1 hMqp2 hMbdd
        hE_norm hw
      have hinv : ‖phiDenom α β diffM E (z - tauC α β)‖⁻¹ ≤ 2 / eMin := by
        simpa only [one_div, inv_div] using inv_anti₀ (half_pos heMin) (hDen_ge _ hw)
      exact (mul_le_mul hp hinv (inv_nonneg.mpr (norm_nonneg _))
        (mul_nonneg hKden.le hM_nn)).trans_eq (by ring)
  have heig : ∀ z ∈ omegaStrip ρ',
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) • FFlatHolo (z - tauC α β) =
        q z • mulVec2 (Atilde z) (FFlatHolo z) := fun z hz ↦ by
    let w := z - tauC α β; have hw := hsub_maps hz
    have hASharp : mulVec2 (ASharpHolo α β z) (FFlatHolo z) = eFactor β z • FSharpHolo w := by
      rw [mulVec2_ASharpHolo_eq, show (∑ j : Fin 2, vecConj (FSharpHolo (star z)) j *
          FFlatHolo z j) = pairF z (FFlatHolo z) from rfl, hFFlat_pair z hz, mul_one]; rfl
    have hmul : mulVec2 (Atilde z) (FFlatHolo z) =
        eFactor β z • FSharpHolo w + phiPerturb α β diffM E w := by
      rw [show Atilde z = ASharpHolo α β z + diffM z by dsimp [diffM]; abel, add_mulVec2, hASharp]
      dsimp only [phiPerturb, FFlatHolo, w]; rw [sub_add_cancel]
    have hpair_mul : pairF w (mulVec2 (Atilde z) (FFlatHolo z)) = phiDenom α β diffM E w := by
      rw [hmul, pairF_add, pairF_smul, pairF_FSharpHolo (omegaStrip_mono hρ'Sharp.le hw), mul_one]
      dsimp only [phiDenom, w]; rw [sub_add_cancel]
    have hQ_mul : QVec w (mulVec2 (Atilde z) (FFlatHolo z)) = phiDenom α β diffM E w • E w := by
      rw [hmul, QVec_add, QVec_smul, QVec_FSharpHolo (omegaStrip_mono hρ'Sharp.le hw),
        smul_zero, zero_add]
      have hEw := hE_eq w; rw [phiRaw_of_mem hw] at hEw; dsimp only at hEw
      calc QVec w (phiPerturb α β diffM E w)
          = (phiDenom α β diffM E w * (phiDenom α β diffM E w)⁻¹) • phiNum α β diffM E w := by
              rw [mul_inv_cancel₀ (hDen_ne w hw), one_smul]; rfl
        _ = phiDenom α β diffM E w • E w := by rw [mul_smul, ← hEw]
    have hdecomp : mulVec2 (Atilde z) (FFlatHolo z) = phiDenom α β diffM E w • FFlatHolo w := by
      rw [decomp_pairF_QVec w (mulVec2 (Atilde z) (FFlatHolo z)), hpair_mul, hQ_mul, ← smul_add]
    dsimp only [q, w]; rw [hdecomp, smul_smul, div_mul_cancel₀ _ (hDen_ne w hw)]; rfl
  exact ⟨FFlatHolo, q, isStripHoloSection_of_holoExt hρ' hFFlat_diff hFFlat_qp1 hFFlat_qp2,
    hFFlat_diff, hFFlat_ne, hFFlat_qp1, hFFlat_qp2, hq_diff, hq_qp1, hq_qp2,
    (stripNorm_le hρ' fun z hz ↦ hq_sub_le z (stripFundamental_subset_omegaStrip ρ' hz)).trans_lt
      hsmallDelta,
    fun z hz ↦ (hq_sub_le z hz).trans_lt hsmallDelta, heig⟩

end FixedPointOperator

end Papers.arxiv_2608_13539
