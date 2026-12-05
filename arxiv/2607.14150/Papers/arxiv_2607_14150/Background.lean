module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nahid Binandeh Dehaghani, Rafal Wisniewski,
   A. Pedro Aguiar, "Tensor Network Methods for Advection-Diffusion-Reaction Systems Using
   Quantum-Inspired Representations", arXiv:2607.14150, https://arxiv.org/abs/2607.14150v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nahid Binandeh Dehaghani, Rafal Wisniewski,
and A. Pedro Aguiar, "Tensor Network Methods for Advection-Diffusion-Reaction Systems Using
Quantum-Inspired Representations", arXiv:2607.14150 (v1), https://arxiv.org/abs/2607.14150v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY 4.0,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_14150/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Operator

/-!
# Tensor-Network State and Operator Foundations for Advection–Diffusion–Reaction Systems

Grid tensorization maps, quantum-inspired composite state-space isomorphisms, matrix product states
(`MPSState`), canonical core forms, mixed-canonical Schmidt spectra, matrix product operators
(`MPOOperator`), Kronecker operator-state contractions, and two-dimensional row-major directional
operator extensions for discretized advection–diffusion–reaction (ADR) equations.

## Main declarations

* `Papers.arxiv_2607_14150.baseDigitsToNat`,
  `Papers.arxiv_2607_14150.natToBaseDigits`,
  `Papers.arxiv_2607_14150.baseDigitEquiv`,
  `Papers.arxiv_2607_14150.rowMajorEquiv`,
  `Papers.arxiv_2607_14150.baseDigitEquiv_append`.
* `Papers.arxiv_2607_14150.ketBasis`,
  `Papers.arxiv_2607_14150.tensorizeEquiv`,
  `Papers.arxiv_2607_14150.encodeKet`, `Papers.arxiv_2607_14150.decodeKet`,
  `Papers.arxiv_2607_14150.norm_sq_eq_sum_baseDigit`.
* `Papers.arxiv_2607_14150.MPSState`, `MPSState.coreMat`, `MPSState.amplitude`,
  `MPSState.toGrid`, `MPSState.toKet`, `MPSState.maxBondDim`, `MPSState.paramCount`,
  `MPSState.bondProfile`, `MPSState.meanBondDim`, `MPSState.IsLeftCanonicalAt`,
  `MPSState.IsRightCanonicalAt`, `MPSState.posSingularValueSet_mixedCanonical`.
* `Papers.arxiv_2607_14150.MPOOperator`, `MPOOperator.coreMat`, `MPOOperator.coeff`,
  `MPOOperator.toGridLinearMap`, `MPOOperator.toKetLinearMap`, `MPOOperator.applyMPS`,
  `MPOOperator.reactionOp`, `MPOOperator.append`.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2607.14150v1`):
* Section `\label{sec:background}` (tensorization, MPS, canonical forms, MPOs, MPO–MPS contraction):
  `ketBasis`, `tensorizeEquiv`, `tensorizeEquiv_apply_eq_sum_ket`, `tensorizeEquiv_symm_ketBasis`,
  `MPSState`, `MPSState.coreMat`, `MPSState.amplitude`, `MPSState.toGrid`, `MPSState.toKet`,
  `MPSState.paramCount_le`, `MPSState.IsLeftCanonicalAt`, `MPSState.isLeftCanonicalAt_iff`,
  `MPSState.IsRightCanonicalAt`, `MPSState.transpose_leftBlockMat_mul_self`,
  `MPSState.rightBlockMat_mul_transpose_self`, `MPSState.posSingularValueSet_mixedCanonical`,
  `MPSState.sum_sq_mixedCanonical_sub_eq`, `MPOOperator`, `MPOOperator.toGridLinearMap`,
  `MPOOperator.toKetLinearMap`, `MPOOperator.applyMPS`, `MPOOperator.coreMat_applyMPS`,
  `MPOOperator.toGrid_applyMPS`, `MPOOperator.toKet_applyMPS`.
* Section `\label{sec:QTN}` (base-`d` spatial encoding, 2D row-major ordering, directional and
  reaction MPOs, grid decoding):
  `baseDigitsToNat`, `natToBaseDigits`, `baseDigitEquiv`, `rowMajorEquiv`,
  `baseDigitEquiv_append`, `decodeKet_encodeKet_apply`, `MPSState.append`,
  `MPSState.toGrid_append_rowMajorEquiv`, `MPOOperator.reactionOp`, `MPOOperator.append`,
  `MPOOperator.toGridLinearMap_append_idOp_rowMajorEquiv`,
  `MPOOperator.toGridLinearMap_idOp_append_rowMajorEquiv`.
* Section `\label{sec:experiments}` (spatial bond-dimension profile and mean bond dimension):
  `MPSState.bondProfile`, `MPSState.meanBondDim`, `MPSState.meanBondDim_le_maxBondDim`.

## Formalization Notes

None.
-/
@[expose] public section
open scoped Kronecker Matrix TensorProduct
namespace Papers.arxiv_2607_14150

/-! ### 1. Base-`d` little-endian grid indexing and 2D row-major ordering -/
/-- Little-endian base-`d` positional decoding mapping `s : Fin L → Fin d` to
`∑ k : Fin L, (s k).1 * d ^ k.1`. -/
def baseDigitsToNat (d : ℕ) : (L : ℕ) → (Fin L → Fin d) → ℕ
  | 0, _ => 0
  | L + 1, s => (s 0).1 + d * baseDigitsToNat d L (Fin.tail s)
@[simp, grind =] theorem baseDigitsToNat_zero (d : ℕ) (s : Fin 0 → Fin d) :
    baseDigitsToNat d 0 s = 0 := rfl
@[simp, grind =] theorem baseDigitsToNat_succ (d L : ℕ) (s : Fin (L + 1) → Fin d) :
    baseDigitsToNat d (L + 1) s = (s 0).1 + d * baseDigitsToNat d L (Fin.tail s) := rfl
/-- Explicit positional sum formula `baseDigitsToNat d L s = ∑ k : Fin L, (s k).1 * d ^ k.1`. -/
theorem baseDigitsToNat_eq_sum (d L : ℕ) (s : Fin L → Fin d) :
    baseDigitsToNat d L s = ∑ k : Fin L, (s k).1 * d ^ k.1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [baseDigitsToNat_succ, ih (Fin.tail s), Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      Finset.mul_sum]
    refine congr_arg ((s 0).1 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [Fin.tail, Fin.val_succ, pow_succ']; ring
/-- Every `L`-digit base-`d` tuple decodes strictly below `d ^ L`. -/
theorem baseDigitsToNat_lt (d L : ℕ) (s : Fin L → Fin d) : baseDigitsToNat d L s < d ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [baseDigitsToNat_succ, pow_succ']
    calc (s 0).1 + d * baseDigitsToNat d L (Fin.tail s)
      _ < d + d * baseDigitsToNat d L (Fin.tail s) := Nat.add_lt_add_right (s 0).2 _
      _ = d * (baseDigitsToNat d L (Fin.tail s) + 1) := by ring
      _ ≤ d * d ^ L := Nat.mul_le_mul_left d (ih (Fin.tail s))
/-- Little-endian base-`d` digit extraction for positive radix `0 < d`. -/
def natToBaseDigits (d : ℕ) (hd : 0 < d) : (L : ℕ) → ℕ → (Fin L → Fin d)
  | 0, _ => Fin.elim0
  | L + 1, n => Fin.cons ⟨n % d, Nat.mod_lt n hd⟩ (natToBaseDigits d hd L (n / d))
@[simp, grind =] theorem natToBaseDigits_zero (d : ℕ) (hd : 0 < d) (n : ℕ) :
    natToBaseDigits d hd 0 n = Fin.elim0 := rfl
@[simp, grind =] theorem natToBaseDigits_succ (d : ℕ) (hd : 0 < d) (L n : ℕ) :
    natToBaseDigits d hd (L + 1) n =
      Fin.cons ⟨n % d, Nat.mod_lt n hd⟩ (natToBaseDigits d hd L (n / d)) := rfl
@[simp, grind =] theorem natToBaseDigits_val (d : ℕ) (hd : 0 < d) (L n : ℕ) (k : Fin L) :
    (natToBaseDigits d hd L n k).1 = (n / d ^ k.1) % d := by
  induction L generalizing n with
  | zero => exact k.elim0
  | succ L ih =>
    refine Fin.cases (by simp) (fun j ↦ ?_) k
    rw [natToBaseDigits_succ, Fin.cons_succ, ih (n / d) j, Nat.div_div_eq_div_mul,
      Fin.val_succ, pow_succ']
@[simp] theorem natToBaseDigits_baseDigitsToNat (d : ℕ) (hd : 0 < d) (L : ℕ)
    (s : Fin L → Fin d) : natToBaseDigits d hd L (baseDigitsToNat d L s) = s := by
  induction L with
  | zero => funext k; exact k.elim0
  | succ L ih =>
    rw [baseDigitsToNat_succ, natToBaseDigits_succ]
    have hmod : ((s 0).1 + d * baseDigitsToNat d L (Fin.tail s)) % d = (s 0).1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s 0).2]
    have hdiv : ((s 0).1 + d * baseDigitsToNat d L (Fin.tail s)) / d =
        baseDigitsToNat d L (Fin.tail s) := by
      rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (s 0).2, zero_add]
    rw [show (⟨((s 0).1 + d * baseDigitsToNat d L (Fin.tail s)) % d, Nat.mod_lt _ hd⟩ : Fin d) =
      s 0 from Fin.ext hmod, hdiv, ih (Fin.tail s), Fin.cons_self_tail]
/-- Decoding `natToBaseDigits d hd L n` recovers any grid index `n < d ^ L`. -/
theorem baseDigitsToNat_natToBaseDigits (d : ℕ) (hd : 0 < d) (L n : ℕ) (hn : n < d ^ L) :
    baseDigitsToNat d L (natToBaseDigits d hd L n) = n := by
  induction L generalizing n with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hn; simp [hn]
  | succ L ih =>
    rw [natToBaseDigits_succ, baseDigitsToNat_succ, Fin.cons_zero, Fin.tail_cons,
      ih (n / d) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])), Nat.mod_add_div]
/-- Canonical bijection between base-`d` digit tuples `Fin L → Fin d` and spatial grid indices
`Fin (d ^ L)` under little-endian positional encoding. -/
def baseDigitEquiv (d L : ℕ) : (Fin L → Fin d) ≃ Fin (d ^ L) where
  toFun s := ⟨baseDigitsToNat d L s, baseDigitsToNat_lt d L s⟩
  invFun i :=
    if hd : 0 < d then natToBaseDigits d hd L i.1
    else fun k ↦ False.elim (by
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      have hL : L ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt k.2)
      have hi := i.2; simp [hd0, zero_pow hL] at hi)
  left_inv s := by
    by_cases hL : L = 0
    · subst hL; funext k; exact k.elim0
    · have hd : 0 < d := (s ⟨0, Nat.pos_of_ne_zero hL⟩).pos; simp [hd]
  right_inv i := by
    by_cases hd : 0 < d
    · exact Fin.ext (by simp [hd, baseDigitsToNat_natToBaseDigits d hd L i.1 i.2])
    · by_cases hL : L = 0
      · subst hL; have hi := i.2; simp at hi; exact hi.symm
      · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
        have hi := i.2; simp [hd0, zero_pow hL] at hi
@[simp, grind =] theorem baseDigitEquiv_apply_val (d L : ℕ) (s : Fin L → Fin d) :
    (baseDigitEquiv d L s).1 = ∑ k : Fin L, (s k).1 * d ^ k.1 := baseDigitsToNat_eq_sum d L s
@[simp, grind =] theorem baseDigitEquiv_symm_apply_val (d L : ℕ) (i : Fin (d ^ L)) (k : Fin L) :
    ((baseDigitEquiv d L).symm i k).1 = (i.1 / d ^ k.1) % d := by
  have hd : 0 < d := by
    by_contra h
    have hi := i.2
    simp [Nat.eq_zero_of_not_pos h, zero_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt k.2))] at hi
  change ((if h : 0 < d then natToBaseDigits d h L i.1 else _) k).1 = _
  rw [dite_eq_left hd, natToBaseDigits_val]
/-- Two-dimensional row-major grid bijection mapping `(ℓx, ℓy) ∈ Fin (d ^ Lx) × Fin (d ^ Ly)` to
`ℓx + d ^ Lx * ℓy ∈ Fin (d ^ (Lx + Ly))`. -/
def rowMajorEquiv (d Lx Ly : ℕ) : Fin (d ^ Lx) × Fin (d ^ Ly) ≃ Fin (d ^ (Lx + Ly)) where
  toFun p := ⟨p.1.1 + d ^ Lx * p.2.1, by
    calc p.1.1 + d ^ Lx * p.2.1
      _ < d ^ Lx + d ^ Lx * p.2.1 := Nat.add_lt_add_right p.1.2 _
      _ = d ^ Lx * (p.2.1 + 1) := by ring
      _ ≤ d ^ Lx * d ^ Ly := Nat.mul_le_mul_left _ p.2.2
      _ = d ^ (Lx + Ly) := (pow_add d Lx Ly).symm⟩
  invFun n :=
    have hmul : n.1 < d ^ Lx * d ^ Ly := pow_add d Lx Ly ▸ n.2
    have hpos : 0 < d ^ Lx := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul
    (⟨n.1 % d ^ Lx, Nat.mod_lt n.1 hpos⟩, ⟨n.1 / d ^ Lx, Nat.div_lt_of_lt_mul hmul⟩)
  left_inv := fun ⟨ℓx, ℓy⟩ ↦ by
    have hpos : 0 < d ^ Lx := Nat.zero_lt_of_lt ℓx.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ℓx.2]
    · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ℓx.2, zero_add]
  right_inv n := Fin.ext (Nat.mod_add_div n.1 (d ^ Lx))
@[simp, grind =] theorem rowMajorEquiv_apply_val (d Lx Ly : ℕ)
    (ℓx : Fin (d ^ Lx)) (ℓy : Fin (d ^ Ly)) :
    (rowMajorEquiv d Lx Ly (ℓx, ℓy)).1 = ℓx.1 + d ^ Lx * ℓy.1 := rfl
/-- Compatibility between little-endian digit concatenation on `Fin (Lx + Ly)` and two-dimensional
row-major grid indexing `rowMajorEquiv`. -/
theorem baseDigitEquiv_append (d Lx Ly : ℕ) (s : Fin (Lx + Ly) → Fin d) :
    baseDigitEquiv d (Lx + Ly) s =
      rowMajorEquiv d Lx Ly
        (baseDigitEquiv d Lx (fun i ↦ s (Fin.castAdd Ly i)),
         baseDigitEquiv d Ly (fun j ↦ s (Fin.natAdd Lx j))) := by
  ext
  rw [baseDigitEquiv_apply_val, rowMajorEquiv_apply_val, baseDigitEquiv_apply_val,
    baseDigitEquiv_apply_val, Fin.sum_univ_add, Finset.mul_sum]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Fin.val_natAdd, pow_add]; ring
private lemma baseDigitEquiv_symm_rowMajorEquiv_castAdd (d Lx Ly : ℕ)
    (ℓx : Fin (d ^ Lx)) (ℓy : Fin (d ^ Ly)) :
    (fun i : Fin Lx ↦
      (baseDigitEquiv d (Lx + Ly)).symm (rowMajorEquiv d Lx Ly (ℓx, ℓy)) (Fin.castAdd Ly i)) =
      (baseDigitEquiv d Lx).symm ℓx := by
  let s := Fin.append ((baseDigitEquiv d Lx).symm ℓx) ((baseDigitEquiv d Ly).symm ℓy)
  have hs : rowMajorEquiv d Lx Ly (ℓx, ℓy) = baseDigitEquiv d (Lx + Ly) s := by
    rw [baseDigitEquiv_append]; simp [s]
  rw [hs, Equiv.symm_apply_apply]; funext i; exact Fin.append_left _ _ i
private lemma baseDigitEquiv_symm_rowMajorEquiv_natAdd (d Lx Ly : ℕ)
    (ℓx : Fin (d ^ Lx)) (ℓy : Fin (d ^ Ly)) :
    (fun j : Fin Ly ↦
      (baseDigitEquiv d (Lx + Ly)).symm (rowMajorEquiv d Lx Ly (ℓx, ℓy)) (Fin.natAdd Lx j)) =
      (baseDigitEquiv d Ly).symm ℓy := by
  let s := Fin.append ((baseDigitEquiv d Lx).symm ℓx) ((baseDigitEquiv d Ly).symm ℓy)
  have hs : rowMajorEquiv d Lx Ly (ℓx, ℓy) = baseDigitEquiv d (Lx + Ly) s := by
    rw [baseDigitEquiv_append]; simp [s]
  rw [hs, Equiv.symm_apply_apply]; funext j; exact Fin.append_right _ _ j

/-! ### 2. Quantum-inspired state representation on `EuclideanSpace ℝ (Fin (d ^ L))` -/
/-- Computational basis ket `|s_1⟩ ⊗ ⋯ ⊗ |s_L⟩` in `⨂[ℝ] (_ : Fin L), (Fin d → ℝ)`. -/
def ketBasis (d L : ℕ) (s : Fin L → Fin d) : ⨂[ℝ] (_ : Fin L), (Fin d → ℝ) :=
  TensorTrain.piTensorKet (n := fun _ ↦ d) s
theorem ketBasis_def (d L : ℕ) (s : Fin L → Fin d) :
    ketBasis d L s = TensorTrain.piTensorKet (n := fun _ ↦ d) s := rfl
/-- Linear isomorphism identifying physical grid states `EuclideanSpace ℝ (Fin (d ^ L))` with
composite tensor-product states in `⨂[ℝ] (_ : Fin L), (Fin d → ℝ)` via `baseDigitEquiv`. -/
noncomputable def tensorizeEquiv (d L : ℕ) :
    EuclideanSpace ℝ (Fin (d ^ L)) ≃ₗ[ℝ] ⨂[ℝ] (_ : Fin L), (Fin d → ℝ) :=
  ((EuclideanSpace.equiv (Fin (d ^ L)) ℝ).toLinearEquiv.trans
    (LinearEquiv.funCongrLeft ℝ ℝ (baseDigitEquiv d L))).trans
    (TensorTrain.piTensorEquiv L (fun _ ↦ d) ℝ)
theorem tensorizeEquiv_def (d L : ℕ) : tensorizeEquiv d L =
    ((EuclideanSpace.equiv (Fin (d ^ L)) ℝ).toLinearEquiv.trans
      (LinearEquiv.funCongrLeft ℝ ℝ (baseDigitEquiv d L))).trans
      (TensorTrain.piTensorEquiv L (fun _ ↦ d) ℝ) := rfl
/-- Forward state-encoding linear map `EuclideanSpace ℝ (Fin (d ^ L)) →ₗ[ℝ] ⨂[ℝ]^L ℝ^d`. -/
noncomputable def encodeKet (d L : ℕ) :
    EuclideanSpace ℝ (Fin (d ^ L)) →ₗ[ℝ] ⨂[ℝ] (_ : Fin L), (Fin d → ℝ) :=
  (tensorizeEquiv d L).toLinearMap
theorem encodeKet_def (d L : ℕ) : encodeKet d L = (tensorizeEquiv d L).toLinearMap := rfl
@[simp, grind =] theorem encodeKet_apply (d L : ℕ) (u : EuclideanSpace ℝ (Fin (d ^ L))) :
    encodeKet d L u = tensorizeEquiv d L u := rfl
/-- Physical grid decoding linear map `(⨂[ℝ]^L ℝ^d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d ^ L))`. -/
noncomputable def decodeKet (d L : ℕ) :
    (⨂[ℝ] (_ : Fin L), (Fin d → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d ^ L)) :=
  (tensorizeEquiv d L).symm.toLinearMap
theorem decodeKet_def (d L : ℕ) : decodeKet d L = (tensorizeEquiv d L).symm.toLinearMap := rfl
@[simp, grind =] theorem decodeKet_apply (d L : ℕ) (Ψ : ⨂[ℝ] (_ : Fin L), (Fin d → ℝ)) :
    decodeKet d L Ψ = (tensorizeEquiv d L).symm Ψ := rfl
/-- Basis expansion `tensorizeEquiv d L u = ∑ s, u (baseDigitEquiv d L s) • ketBasis d L s`. -/
theorem tensorizeEquiv_apply_eq_sum_ket {d L : ℕ} (u : EuclideanSpace ℝ (Fin (d ^ L))) :
    tensorizeEquiv d L u = ∑ s : Fin L → Fin d, u (baseDigitEquiv d L s) • ketBasis d L s := by
  rw [tensorizeEquiv_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorTrain.piTensorEquiv_apply]; rfl
@[simp, grind =] theorem tensorizeEquiv_single (d L : ℕ) (s : Fin L → Fin d) (c : ℝ) :
    tensorizeEquiv d L (EuclideanSpace.single (baseDigitEquiv d L s) c) =
      c • ketBasis d L s := by
  rw [tensorizeEquiv_apply_eq_sum_ket, Finset.sum_eq_single s
    (fun t _ hts ↦ by simp [(baseDigitEquiv d L).injective.ne hts.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ s)))]; simp
/-- Decoding `ketBasis d L s` yields the unit grid impulse at `baseDigitEquiv d L s`. -/
@[simp, grind =] theorem tensorizeEquiv_symm_ketBasis (d L : ℕ) (s : Fin L → Fin d) :
    (tensorizeEquiv d L).symm (ketBasis d L s) =
      EuclideanSpace.single (baseDigitEquiv d L s) 1 :=
  (tensorizeEquiv d L).injective (by rw [LinearEquiv.apply_symm_apply, tensorizeEquiv_single,
    one_smul])
/-- Pointwise grid reconstruction `decode(|Ψ⟩)[i] = u[i]` for any encoded field `u`. -/
theorem decodeKet_encodeKet_apply {d L : ℕ} (u : EuclideanSpace ℝ (Fin (d ^ L)))
    (i : Fin (d ^ L)) : decodeKet d L (encodeKet d L u) i = u i := by simp
/-- Euclidean `L²` norm-squared identity across base-`d` tensorized amplitudes. -/
theorem norm_sq_eq_sum_baseDigit {d L : ℕ} (u : EuclideanSpace ℝ (Fin (d ^ L))) :
    ‖u‖ ^ 2 = ∑ s : Fin L → Fin d, (u (baseDigitEquiv d L s)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← (baseDigitEquiv d L).sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-! ### 3. Matrix product states (`MPSState`), complexity diagnostics, and canonical forms -/
private lemma appendRank_zero_eq {L₁ L₂ : ℕ} {r₁ : Fin (L₁ + 1) → ℕ} {r₂ : Fin (L₂ + 1) → ℕ}
    (h0 : r₁ 0 = 1) : TensorTrain.appendRank r₁ r₂ 0 = 1 := by
  rw [TensorTrain.appendRank_def, dite_eq_left (show (0 : Fin (L₁ + L₂ + 1)).1 ≤ L₁ by simp)]
  exact h0
private lemma appendRank_last_eq {L₁ L₂ : ℕ} {r₁ : Fin (L₁ + 1) → ℕ} {r₂ : Fin (L₂ + 1) → ℕ}
    (h₁ : r₁ (Fin.last L₁) = 1) (h₂ : r₂ (Fin.last L₂) = 1) :
    TensorTrain.appendRank r₁ r₂ (Fin.last (L₁ + L₂)) = 1 := by
  rw [TensorTrain.appendRank_def]; split_ifs with h
  · obtain rfl : L₂ = 0 := by dsimp [Fin.last] at h; omega
    exact h₁
  · rw [show (⟨(Fin.last (L₁ + L₂)).1 - L₁, by omega⟩ : Fin (L₂ + 1)) = Fin.last L₂ from
      Fin.ext (by simp)]; exact h₂

/-- A real `L`-site matrix product state (MPS) of uniform physical dimension `d`, carrying bond
dimensions `bondDim : Fin (L + 1) → ℕ` with unit boundary conditions `D_0 = D_L = 1` and site-local
cores in `TensorTrain.TTDecomposition L (fun _ ↦ d) bondDim ℝ`. -/
structure MPSState (d L : ℕ) where
  /-- Virtual bond dimensions `(D_0, D_1, …, D_L)`. -/
  bondDim : Fin (L + 1) → ℕ
  /-- Left boundary bond condition `D_0 = 1`. -/
  bondDim_zero : bondDim 0 = 1
  /-- Right boundary bond condition `D_L = 1`. -/
  bondDim_last : bondDim (Fin.last L) = 1
  /-- Underlying `L`-site tensor-train core decomposition. -/
  tt : TensorTrain.TTDecomposition L (fun _ ↦ d) bondDim ℝ

namespace MPSState
section Basic
variable {d L : ℕ}
/-- Left boundary bond dimension `D_0` of an `MPSState` is nonzero. -/
instance instNeZeroBondDimZero (ψ : MPSState d L) : NeZero (ψ.bondDim 0) :=
  ⟨by rw [ψ.bondDim_zero]; exact one_ne_zero⟩
/-- Right boundary bond dimension `D_L` of an `MPSState` is nonzero. -/
instance instNeZeroBondDimLast (ψ : MPSState d L) : NeZero (ψ.bondDim (Fin.last L)) :=
  ⟨by rw [ψ.bondDim_last]; exact one_ne_zero⟩
/-- Site-local `D_i × D_{i+1}` core matrix `A_i^{(s)}` of `ψ` at site `i` and physical state `s`.
-/
def coreMat (ψ : MPSState d L) (i : Fin L) (s : Fin d) :
    Matrix (Fin (ψ.bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩))
      (Fin (ψ.bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) ℝ := ψ.tt.slice i s
theorem coreMat_def (ψ : MPSState d L) (i : Fin L) (s : Fin d) : ψ.coreMat i s = ψ.tt.slice i s :=
  rfl
@[simp, grind =] theorem coreMat_apply (ψ : MPSState d L) (i : Fin L) (s : Fin d)
    (α : Fin (ψ.bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩))
    (β : Fin (ψ.bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    ψ.coreMat i s α β = ψ.tt.cores i α s β := ψ.tt.slice_apply i s α β
/-- Contracted tensor amplitude `ψ_{s_1 … s_L} = A_1^{(s_1)} ⋯ A_L^{(s_L)}` at multi-index `s`. -/
def amplitude (ψ : MPSState d L) (s : Fin L → Fin d) : ℝ := ψ.tt.eval s
theorem amplitude_def (ψ : MPSState d L) (s : Fin L → Fin d) : ψ.amplitude s = ψ.tt.eval s := rfl
/-- Physical grid state in `EuclideanSpace ℝ (Fin (d ^ L))` decoded from `ψ`. -/
def toGrid (ψ : MPSState d L) : EuclideanSpace ℝ (Fin (d ^ L)) :=
  WithLp.toLp 2 (fun i ↦ ψ.amplitude ((baseDigitEquiv d L).symm i))
theorem toGrid_def (ψ : MPSState d L) :
    ψ.toGrid = WithLp.toLp 2 (fun i ↦ ψ.amplitude ((baseDigitEquiv d L).symm i)) := rfl
@[simp, grind =] theorem toGrid_apply (ψ : MPSState d L) (i : Fin (d ^ L)) :
    ψ.toGrid i = ψ.amplitude ((baseDigitEquiv d L).symm i) := rfl
@[grind =] theorem toGrid_baseDigitEquiv (ψ : MPSState d L) (s : Fin L → Fin d) :
    ψ.toGrid (baseDigitEquiv d L s) = ψ.amplitude s := by simp
/-- Composite state `|Ψ⟩ ∈ ⨂[ℝ]^L ℝ^d` associated with `ψ`. -/
noncomputable def toKet (ψ : MPSState d L) : ⨂[ℝ] (_ : Fin L), (Fin d → ℝ) :=
  tensorizeEquiv d L ψ.toGrid
theorem toKet_def (ψ : MPSState d L) : ψ.toKet = tensorizeEquiv d L ψ.toGrid := rfl
/-- Expansion `|Ψ⟩ = ∑ s, ψ_{s_1 … s_L} • |s_1⟩ ⊗ ⋯ ⊗ |s_L⟩` of `ψ.toKet`. -/
theorem toKet_eq_sum_amplitude (ψ : MPSState d L) :
    ψ.toKet = ∑ s : Fin L → Fin d, ψ.amplitude s • ketBasis d L s := by
  rw [toKet_def, tensorizeEquiv_apply_eq_sum_ket]
  refine Finset.sum_congr rfl fun s _ ↦ by rw [toGrid_baseDigitEquiv]
@[simp, grind =] theorem tensorizeEquiv_symm_toKet (ψ : MPSState d L) :
    (tensorizeEquiv d L).symm ψ.toKet = ψ.toGrid :=
  (tensorizeEquiv d L).symm_apply_apply ψ.toGrid
/-- Euclidean `L²` norm-squared of `ψ.toGrid` as the sum of squared MPS amplitudes. -/
theorem norm_toGrid_sq (ψ : MPSState d L) :
    ‖ψ.toGrid‖ ^ 2 = ∑ s : Fin L → Fin d, (ψ.amplitude s) ^ 2 := by
  rw [norm_sq_eq_sum_baseDigit]
  refine Finset.sum_congr rfl fun s _ ↦ by rw [toGrid_baseDigitEquiv]
/-- Maximum bond dimension `χ = max_{0 ≤ k ≤ L} D_k` of `ψ`. -/
def maxBondDim (ψ : MPSState d L) : ℕ := Finset.sup Finset.univ ψ.bondDim
theorem maxBondDim_def (ψ : MPSState d L) : ψ.maxBondDim = Finset.sup Finset.univ ψ.bondDim := rfl
/-- Every bond dimension `D_k` is bounded above by `ψ.maxBondDim`. -/
theorem bondDim_le_maxBondDim (ψ : MPSState d L) (k : Fin (L + 1)) :
    ψ.bondDim k ≤ ψ.maxBondDim := Finset.le_sup (Finset.mem_univ k)
/-- Universal upper-bound characterization of `MPSState.maxBondDim`. -/
theorem maxBondDim_le_iff {ψ : MPSState d L} {M : ℕ} :
    ψ.maxBondDim ≤ M ↔ ∀ k : Fin (L + 1), ψ.bondDim k ≤ M :=
  ⟨fun h k ↦ (ψ.bondDim_le_maxBondDim k).trans h, fun h ↦ Finset.sup_le fun k _ ↦ h k⟩
/-- Every `MPSState` has `1 ≤ ψ.maxBondDim` since `D_0 = 1`. -/
theorem one_le_maxBondDim (ψ : MPSState d L) : 1 ≤ ψ.maxBondDim :=
  ψ.bondDim_zero ▸ ψ.bondDim_le_maxBondDim 0
/-- `ψ.maxBondDim` is strictly positive. -/
instance instNeZeroMaxBondDim (ψ : MPSState d L) : NeZero ψ.maxBondDim :=
  ⟨Nat.ne_of_gt ψ.one_le_maxBondDim⟩
/-- Total scalar parameter count `∑_{i=0}^{L-1} D_i * d * D_{i+1}` of `ψ`. -/
def paramCount (ψ : MPSState d L) : ℕ := TensorTrain.storageCount L (fun _ ↦ d) ψ.bondDim
theorem paramCount_def (ψ : MPSState d L) :
    ψ.paramCount = TensorTrain.storageCount L (fun _ ↦ d) ψ.bondDim := rfl
/-- Quadratic bond-dimension parameter bound `ψ.paramCount ≤ L * d * ψ.maxBondDim ^ 2`. -/
theorem paramCount_le (ψ : MPSState d L) : ψ.paramCount ≤ L * d * ψ.maxBondDim ^ 2 :=
  TensorTrain.storageCount_le_mul_sq (fun _ ↦ le_rfl) ψ.bondDim_le_maxBondDim
/-- Interior spatial bond-dimension profile `χ_i = D_{i+1}` across the `L - 1` inter-site bonds. -/
def bondProfile (ψ : MPSState d L) (i : Fin (L - 1)) : ℕ := ψ.bondDim ⟨i.1 + 1, by omega⟩
@[simp, grind =] theorem bondProfile_apply (ψ : MPSState d L) (i : Fin (L - 1)) :
    ψ.bondProfile i = ψ.bondDim ⟨i.1 + 1, by omega⟩ := rfl
/-- Mean interior bond dimension `χ̄ = (L - 1)⁻¹ ∑_{i=1}^{L-1} D_i` for `L ≥ 2` (and `1` when
`L ≤ 1` where there are no interior bonds). -/
noncomputable def meanBondDim (ψ : MPSState d L) : ℝ :=
  if L ≤ 1 then 1 else (∑ i : Fin (L - 1), (ψ.bondProfile i : ℝ)) / ((L - 1 : ℕ) : ℝ)
/-- Definitional expansion of `MPSState.meanBondDim`. -/
theorem meanBondDim_def (ψ : MPSState d L) :
    ψ.meanBondDim =
      if L ≤ 1 then 1 else (∑ i : Fin (L - 1), (ψ.bondProfile i : ℝ)) / ((L - 1 : ℕ) : ℝ) := rfl
/-- Strict positivity of `MPSState.meanBondDim` when all interior bond dimensions are positive. -/
theorem meanBondDim_pos (ψ : MPSState d L) (hpos : ∀ i : Fin (L - 1), 0 < ψ.bondProfile i) :
    0 < ψ.meanBondDim := by
  rw [meanBondDim_def]; split_ifs with hL
  · exact zero_lt_one
  · have hLm1 : 0 < L - 1 := by omega
    exact div_pos (Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr (hpos i))
      ⟨⟨0, hLm1⟩, Finset.mem_univ _⟩) (Nat.cast_pos.mpr hLm1)
/-- `MPSState.meanBondDim` never exceeds `MPSState.maxBondDim`. -/
theorem meanBondDim_le_maxBondDim (ψ : MPSState d L) :
    ψ.meanBondDim ≤ (ψ.maxBondDim : ℝ) := by
  rw [meanBondDim_def]; split_ifs with hL
  · exact_mod_cast ψ.one_le_maxBondDim
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < L - 1))]
    calc ∑ i : Fin (L - 1), (ψ.bondProfile i : ℝ)
      _ ≤ ∑ _i : Fin (L - 1), (ψ.maxBondDim : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (ψ.bondDim_le_maxBondDim ⟨i.1 + 1, by omega⟩)
      _ = (ψ.maxBondDim : ℝ) * ((L - 1 : ℕ) : ℝ) := by simp [mul_comm]
end Basic

section Algebra
variable {d L : ℕ}
/-- Rank-one separable product MPS representing `s ↦ ∏ i, u i (s i)`. -/
def ofProduct (u : Fin L → Fin d → ℝ) : MPSState d L :=
  ⟨fun _ ↦ 1, rfl, rfl, TensorTrain.TTDecomposition.ofOuterProd u⟩
@[simp, grind =] theorem bondDim_ofProduct (u : Fin L → Fin d → ℝ) (k : Fin (L + 1)) :
    (ofProduct u).bondDim k = 1 := rfl
@[simp, grind =] theorem maxBondDim_ofProduct (u : Fin L → Fin d → ℝ) :
    (ofProduct u).maxBondDim = 1 :=
  le_antisymm (maxBondDim_le_iff.mpr fun _ ↦ le_rfl) (ofProduct u).one_le_maxBondDim
@[simp, grind =] theorem meanBondDim_ofProduct (u : Fin L → Fin d → ℝ) :
    (ofProduct u).meanBondDim = 1 := by
  rw [meanBondDim_def]; split_ifs with hL; · rfl
  have hne : ((L - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [div_self hne]
@[simp, grind =] theorem amplitude_ofProduct (u : Fin L → Fin d → ℝ) (s : Fin L → Fin d) :
    (ofProduct u).amplitude s = ∏ i : Fin L, u i (s i) := by
  rw [amplitude_def, ofProduct, TensorTrain.TTDecomposition.eval_ofOuterProd,
    Matrix.outerProd_apply]
/-- Rank-one constant MPS whose amplitudes equal `c` at every grid point when `0 < L`. -/
def constState (d L : ℕ) (c : ℝ) : MPSState d L :=
  ofProduct (fun i _ ↦ if i.1 = 0 then c else 1)
@[simp, grind =] theorem maxBondDim_constState (d L : ℕ) (c : ℝ) :
    (constState d L c).maxBondDim = 1 := maxBondDim_ofProduct _
/-- Evaluating `MPSState.constState d L c` for `0 < L` gives `c` at every multi-index. -/
theorem amplitude_constState (d L : ℕ) (c : ℝ) (hL : 0 < L) (s : Fin L → Fin d) :
    (constState d L c).amplitude s = c := by
  rw [constState, amplitude_ofProduct,
    Finset.prod_eq_single ⟨0, hL⟩ (fun i _ hi ↦ ite_eq_right fun h0 ↦ hi (Fin.ext h0))
      (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left rfl]
/-- Decoding `MPSState.constState d L 0` for `0 < L` yields `0` in `EuclideanSpace ℝ (Fin (d ^ L))`.
-/
theorem toGrid_constState_zero (d L : ℕ) (hL : 0 < L) : (constState d L 0).toGrid = 0 := by
  ext i; rw [toGrid_apply, amplitude_constState d L 0 hL]; rfl
/-- Scalar multiplication of an `MPSState` by scaling its first site core, preserving bond
dimensions. -/
def smul (c : ℝ) (ψ : MPSState d L) : MPSState d L :=
  ⟨ψ.bondDim, ψ.bondDim_zero, ψ.bondDim_last, ψ.tt.smul c⟩
@[simp, grind =] theorem bondDim_smul (c : ℝ) (ψ : MPSState d L) :
    (ψ.smul c).bondDim = ψ.bondDim := rfl
@[simp, grind =] theorem maxBondDim_smul (c : ℝ) (ψ : MPSState d L) :
    (ψ.smul c).maxBondDim = ψ.maxBondDim := rfl
@[simp, grind =] theorem meanBondDim_smul (c : ℝ) (ψ : MPSState d L) :
    (ψ.smul c).meanBondDim = ψ.meanBondDim := rfl
/-- Amplitude scaling `(ψ.smul c).amplitude s = c * ψ.amplitude s` for `0 < L`. -/
theorem amplitude_smul (c : ℝ) (ψ : MPSState d L) (hL : 0 < L) (s : Fin L → Fin d) :
    (ψ.smul c).amplitude s = c * ψ.amplitude s := by
  simpa [amplitude_def, smul] using congr_fun (ψ.tt.eval_smul c hL) s
/-- Physical grid scaling `(ψ.smul c).toGrid = c • ψ.toGrid` for `0 < L`. -/
theorem toGrid_smul (c : ℝ) (ψ : MPSState d L) (hL : 0 < L) :
    (ψ.smul c).toGrid = c • ψ.toGrid := by ext i; simp [amplitude_smul c ψ hL]
/-- Direct-sum addition of two MPS states of length `L`, with interior bond dimensions
`D_{1,k} + D_{2,k}`. -/
def add (ψ₁ ψ₂ : MPSState d L) : MPSState d L :=
  ⟨TensorTrain.sumRank ψ₁.bondDim ψ₂.bondDim,
    TensorTrain.sumRank_zero ψ₁.bondDim ψ₂.bondDim,
    TensorTrain.sumRank_last ψ₁.bondDim ψ₂.bondDim,
    ψ₁.tt.add ψ₂.tt ψ₁.bondDim_zero ψ₁.bondDim_last ψ₂.bondDim_zero ψ₂.bondDim_last⟩
@[simp, grind =] theorem bondDim_add (ψ₁ ψ₂ : MPSState d L) :
    (ψ₁.add ψ₂).bondDim = TensorTrain.sumRank ψ₁.bondDim ψ₂.bondDim := rfl
/-- Subadditivity of `maxBondDim` under MPS direct-sum addition. -/
theorem maxBondDim_add_le (ψ₁ ψ₂ : MPSState d L) :
    (ψ₁.add ψ₂).maxBondDim ≤ ψ₁.maxBondDim + ψ₂.maxBondDim := by
  refine maxBondDim_le_iff.mpr fun k ↦ ?_
  rw [bondDim_add, TensorTrain.sumRank_def]; split_ifs
  · have h1 := ψ₁.one_le_maxBondDim; have h2 := ψ₂.one_le_maxBondDim; omega
  · exact Nat.add_le_add (ψ₁.bondDim_le_maxBondDim k) (ψ₂.bondDim_le_maxBondDim k)
/-- Amplitude additivity `(ψ₁.add ψ₂).amplitude s = ψ₁.amplitude s + ψ₂.amplitude s` for `0 < L`. -/
theorem amplitude_add (ψ₁ ψ₂ : MPSState d L) (hL : 0 < L) (s : Fin L → Fin d) :
    (ψ₁.add ψ₂).amplitude s = ψ₁.amplitude s + ψ₂.amplitude s := by
  simpa [amplitude_def, add] using congr_fun
    (ψ₁.tt.eval_add ψ₂.tt ψ₁.bondDim_zero ψ₁.bondDim_last ψ₂.bondDim_zero ψ₂.bondDim_last hL) s
/-- Physical grid additivity `(ψ₁.add ψ₂).toGrid = ψ₁.toGrid + ψ₂.toGrid` for `0 < L`. -/
theorem toGrid_add (ψ₁ ψ₂ : MPSState d L) (hL : 0 < L) :
    (ψ₁.add ψ₂).toGrid = ψ₁.toGrid + ψ₂.toGrid := by ext i; simp [amplitude_add ψ₁ ψ₂ hL]
private lemma const_appendMode_eq (d L₁ L₂ : ℕ) (p : Fin (L₁ + L₂)) :
    d = TensorTrain.appendMode (fun _ : Fin L₁ ↦ d) (fun _ : Fin L₂ ↦ d) p := by
  rw [TensorTrain.appendMode_def]; split_ifs <;> rfl
private lemma splitMode_cast_fst {d L₁ L₂ : ℕ} (s : Fin (L₁ + L₂) → Fin d) :
    (TensorTrain.splitModeEquiv (fun _ : Fin L₁ ↦ d) (fun _ : Fin L₂ ↦ d)
      (fun p ↦ Fin.cast (const_appendMode_eq d L₁ L₂ p) (s p))).1 =
      fun i ↦ s (Fin.castAdd L₂ i) := by funext i; ext; simp
private lemma splitMode_cast_snd {d L₁ L₂ : ℕ} (s : Fin (L₁ + L₂) → Fin d) :
    (TensorTrain.splitModeEquiv (fun _ : Fin L₁ ↦ d) (fun _ : Fin L₂ ↦ d)
      (fun p ↦ Fin.cast (const_appendMode_eq d L₁ L₂ p) (s p))).2 =
      fun j ↦ s (Fin.natAdd L₁ j) := by funext j; ext; simp
/-- Spatial concatenation of an `L₁`-site MPS and an `L₂`-site MPS into an `(L₁ + L₂)`-site MPS
representing their 2D row-major separable product. -/
def append {L₁ L₂ : ℕ} (ψ₁ : MPSState d L₁) (ψ₂ : MPSState d L₂) : MPSState d (L₁ + L₂) :=
  ⟨TensorTrain.appendRank ψ₁.bondDim ψ₂.bondDim, by exact appendRank_zero_eq ψ₁.bondDim_zero,
    by exact appendRank_last_eq ψ₁.bondDim_last ψ₂.bondDim_last,
    { cores p α s β := (ψ₁.tt.append ψ₂.tt ψ₁.bondDim_last ψ₂.bondDim_zero).cores p α
        (Fin.cast (by exact const_appendMode_eq d L₁ L₂ p) s) β }⟩
@[simp, grind =] theorem bondDim_append {L₁ L₂ : ℕ} (ψ₁ : MPSState d L₁) (ψ₂ : MPSState d L₂) :
    (ψ₁.append ψ₂).bondDim = TensorTrain.appendRank ψ₁.bondDim ψ₂.bondDim := rfl
/-- Spatial concatenation preserves the maximum bond dimension bound `max χ₁ χ₂`. -/
theorem maxBondDim_append_le {L₁ L₂ : ℕ} (ψ₁ : MPSState d L₁) (ψ₂ : MPSState d L₂) :
    (ψ₁.append ψ₂).maxBondDim ≤ max ψ₁.maxBondDim ψ₂.maxBondDim :=
  maxBondDim_le_iff.mpr
    (TensorTrain.appendRank_le_max ψ₁.bondDim_le_maxBondDim ψ₂.bondDim_le_maxBondDim)
/-- Multiplicative amplitude factorization of `ψ₁.append ψ₂` across `Fin.castAdd`/`Fin.natAdd`. -/
theorem amplitude_append {L₁ L₂ : ℕ} (ψ₁ : MPSState d L₁) (ψ₂ : MPSState d L₂)
    (s : Fin (L₁ + L₂) → Fin d) :
    (ψ₁.append ψ₂).amplitude s =
      ψ₁.amplitude (fun i ↦ s (Fin.castAdd L₂ i)) *
        ψ₂.amplitude (fun j ↦ s (Fin.natAdd L₁ j)) := by
  let s' := fun p ↦ Fin.cast (const_appendMode_eq d L₁ L₂ p) (s p)
  have hpref : ∀ (k : ℕ) (hk : k ≤ L₁ + L₂), (ψ₁.append ψ₂).tt.prefixMat k hk s =
      (ψ₁.tt.append ψ₂.tt ψ₁.bondDim_last ψ₂.bondDim_zero).prefixMat k hk s' := by
    intro k hk; induction k with
    | zero =>
      rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
      rfl
    | succ k ih =>
      rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
        ih (Nat.le_of_succ_le hk)]
      congr 1; dsimp only [append]; ext α β; simp [s']
  have heval : (ψ₁.append ψ₂).amplitude s =
      (ψ₁.tt.append ψ₂.tt ψ₁.bondDim_last ψ₂.bondDim_zero).eval s' := by
    rw [amplitude_def, TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.eval_def,
      hpref (L₁ + L₂) le_rfl]; rfl
  rw [heval, TensorTrain.TTDecomposition.eval_append, splitMode_cast_fst, splitMode_cast_snd,
    amplitude_def, amplitude_def]
/-- Row-major 2D grid evaluation of `ψ₁.append ψ₂` factors as `ψ₁.toGrid ℓx * ψ₂.toGrid ℓy`. -/
@[grind =] theorem toGrid_append_rowMajorEquiv {L₁ L₂ : ℕ}
    (ψ₁ : MPSState d L₁) (ψ₂ : MPSState d L₂) (ℓx : Fin (d ^ L₁)) (ℓy : Fin (d ^ L₂)) :
    (ψ₁.append ψ₂).toGrid (rowMajorEquiv d L₁ L₂ (ℓx, ℓy)) =
      ψ₁.toGrid ℓx * ψ₂.toGrid ℓy := by
  rw [toGrid_apply, amplitude_append, baseDigitEquiv_symm_rowMajorEquiv_castAdd,
    baseDigitEquiv_symm_rowMajorEquiv_natAdd, toGrid_apply, toGrid_apply]
end Algebra

section Canonical
variable {d L : ℕ}
/-- Left-canonical condition `∑ s, (A_i^{(s)})ᵀ * A_i^{(s)} = I_{D_{i+1}}` at site `i`. -/
def IsLeftCanonicalAt (ψ : MPSState d L) (i : Fin L) : Prop := ψ.tt.IsLeftCanonicalAt i
theorem isLeftCanonicalAt_def (ψ : MPSState d L) (i : Fin L) :
    ψ.IsLeftCanonicalAt i ↔ ψ.tt.IsLeftCanonicalAt i := Iff.rfl
/-- Matrix-sum characterization `∑ s, (ψ.coreMat i s)ᵀ * ψ.coreMat i s = 1` of left-canonicality. -/
@[simp, grind =] theorem isLeftCanonicalAt_iff {ψ : MPSState d L} {i : Fin L} :
    ψ.IsLeftCanonicalAt i ↔ ∑ s : Fin d, (ψ.coreMat i s)ᵀ * ψ.coreMat i s = 1 :=
  ψ.tt.isLeftCanonicalAt_iff
/-- Right-canonical condition `∑ s, A_i^{(s)} * (A_i^{(s)})ᵀ = I_{D_i}` at site `i`. -/
def IsRightCanonicalAt (ψ : MPSState d L) (i : Fin L) : Prop := ψ.tt.IsRightCanonicalAt i
theorem isRightCanonicalAt_def (ψ : MPSState d L) (i : Fin L) :
    ψ.IsRightCanonicalAt i ↔ ψ.tt.IsRightCanonicalAt i := Iff.rfl
@[simp, grind =] theorem isRightCanonicalAt_iff {ψ : MPSState d L} {i : Fin L} :
    ψ.IsRightCanonicalAt i ↔ ∑ s : Fin d, ψ.coreMat i s * (ψ.coreMat i s)ᵀ = 1 :=
  ψ.tt.isRightCanonicalAt_iff
/-- Left block matrix `L_{< k}` contracted from sites `< k` of `ψ`. -/
def leftBlockMat (ψ : MPSState d L) (k : ℕ) (hk : k ≤ L) :
    Matrix ((q : {q : Fin L // q.1 < k}) → Fin d) (Fin (ψ.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ :=
  ψ.tt.leftBlockMat k hk
theorem leftBlockMat_def (ψ : MPSState d L) (k : ℕ) (hk : k ≤ L) :
    ψ.leftBlockMat k hk = ψ.tt.leftBlockMat k hk := rfl
/-- Right block matrix `R_{\ge k}` contracted from sites `≥ k` of `ψ`. -/
def rightBlockMat (ψ : MPSState d L) (k : ℕ) (hk : k ≤ L) :
    Matrix (Fin (ψ.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)) ((q : {q : Fin L // k ≤ q.1}) → Fin d) ℝ :=
  ψ.tt.rightBlockMat k hk
theorem rightBlockMat_def (ψ : MPSState d L) (k : ℕ) (hk : k ≤ L) :
    ψ.rightBlockMat k hk = ψ.tt.rightBlockMat k hk := rfl
/-- Bipartition unfolding factorization `prefixUnfolding ψ.amplitude k = L_{< k} * R_{\ge k}`. -/
theorem prefixUnfolding_amplitude_eq_leftBlockMat_mul_rightBlockMat (ψ : MPSState d L)
    (k : ℕ) (hk : k ≤ L) :
    TensorTrain.prefixUnfolding ψ.amplitude k = ψ.leftBlockMat k hk * ψ.rightBlockMat k hk :=
  ψ.tt.prefixUnfolding_eval_eq_leftBlockMat_mul_rightBlockMat k hk
/-- Column orthonormality `(ψ.leftBlockMat k hk)ᵀ * ψ.leftBlockMat k hk = 1` when all prefix sites
`i < k` are left-canonical. -/
theorem transpose_leftBlockMat_mul_self (ψ : MPSState d L) (k : ℕ) (hk : k ≤ L)
    (hcanon : ∀ i : Fin L, i.1 < k → ψ.IsLeftCanonicalAt i) :
    (ψ.leftBlockMat k hk)ᵀ * ψ.leftBlockMat k hk = 1 :=
  ψ.tt.transpose_leftBlockMat_mul_self k hk ψ.bondDim_zero hcanon
/-- Row orthonormality `ψ.rightBlockMat k hk * (ψ.rightBlockMat k hk)ᵀ = 1` when all suffix sites
`k ≤ i` are right-canonical. -/
theorem rightBlockMat_mul_transpose_self (ψ : MPSState d L) (k : ℕ) (hk : k ≤ L)
    (hcanon : ∀ i : Fin L, k ≤ i.1 → ψ.IsRightCanonicalAt i) :
    ψ.rightBlockMat k hk * (ψ.rightBlockMat k hk)ᵀ = 1 :=
  ψ.tt.rightBlockMat_mul_transpose_self k hk ψ.bondDim_last hcanon
/-- Mixed-canonical Schmidt spectrum theorem: when prefix cores `< k₁` are left-canonical and
suffix cores `≥ k₂` are right-canonical, the positive singular values of `L_{< k₁} * C * R_{\ge k₂}`
coincide with those of the center tensor `C`. -/
theorem posSingularValueSet_mixedCanonical (ψ : MPSState d L)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L)
    (hL : ∀ i : Fin L, i.1 < k₁ → ψ.IsLeftCanonicalAt i)
    (hR : ∀ i : Fin L, k₂ ≤ i.1 → ψ.IsRightCanonicalAt i)
    (C : Matrix (Fin (ψ.bondDim ⟨k₁, Nat.lt_succ_of_le hk₁⟩))
      (Fin (ψ.bondDim ⟨k₂, Nat.lt_succ_of_le hk₂⟩)) ℝ) :
    (ψ.leftBlockMat k₁ hk₁ * C * ψ.rightBlockMat k₂ hk₂).posSingularValueSet =
      C.posSingularValueSet :=
  TensorTrain.posSingularValueSet_mul_center_mul
    (ψ.transpose_leftBlockMat_mul_self k₁ hk₁ hL)
    (ψ.rightBlockMat_mul_transpose_self k₂ hk₂ hR) C
/-- Mixed-canonical Frobenius truncation isometry: perturbing the center tensor `C` to `C'` between
orthonormal left and right MPS blocks preserves exact sum-of-squares error. -/
theorem sum_sq_mixedCanonical_sub_eq (ψ : MPSState d L)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L)
    (hL : ∀ i : Fin L, i.1 < k₁ → ψ.IsLeftCanonicalAt i)
    (hR : ∀ i : Fin L, k₂ ≤ i.1 → ψ.IsRightCanonicalAt i)
    (C C' : Matrix (Fin (ψ.bondDim ⟨k₁, Nat.lt_succ_of_le hk₁⟩))
      (Fin (ψ.bondDim ⟨k₂, Nat.lt_succ_of_le hk₂⟩)) ℝ) :
    ∑ u, ∑ v, ((ψ.leftBlockMat k₁ hk₁ * C * ψ.rightBlockMat k₂ hk₂ -
      ψ.leftBlockMat k₁ hk₁ * C' * ψ.rightBlockMat k₂ hk₂) u v) ^ 2 =
      ∑ α, ∑ β, ((C - C') α β) ^ 2 :=
  TensorTrain.sum_sq_mul_center_mul_sub_eq
    (ψ.transpose_leftBlockMat_mul_self k₁ hk₁ hL)
    (ψ.rightBlockMat_mul_transpose_self k₂ hk₂ hR) C C'
end Canonical
end MPSState

/-! ### 4. Matrix product operators (`MPOOperator`), MPO–MPS contraction, and 2D operators -/
/-- A real `L`-site matrix product operator (MPO) on uniform physical mode size `d`, carrying
operator bond dimensions `bondDim : Fin (L + 1) → ℕ` with unit boundary conditions `b_0 = b_L = 1`
and four-way site cores in `TensorTrain.TTOperator L (fun _ ↦ d) (fun _ ↦ d) bondDim ℝ`. -/
structure MPOOperator (d L : ℕ) where
  /-- Operator virtual bond dimensions `(b_0, b_1, …, b_L)`. -/
  bondDim : Fin (L + 1) → ℕ
  /-- Left boundary operator bond condition `b_0 = 1`. -/
  bondDim_zero : bondDim 0 = 1
  /-- Right boundary operator bond condition `b_L = 1`. -/
  bondDim_last : bondDim (Fin.last L) = 1
  /-- Underlying `L`-site tensor-train operator. -/
  op : TensorTrain.TTOperator L (fun _ ↦ d) (fun _ ↦ d) bondDim ℝ

namespace MPOOperator
section Basic
variable {d L : ℕ}
/-- Left boundary bond dimension `b_0` of an `MPOOperator` is nonzero. -/
instance instNeZeroBondDimZero (W : MPOOperator d L) : NeZero (W.bondDim 0) :=
  ⟨by rw [W.bondDim_zero]; exact one_ne_zero⟩
/-- Right boundary bond dimension `b_L` of an `MPOOperator` is nonzero. -/
instance instNeZeroBondDimLast (W : MPOOperator d L) : NeZero (W.bondDim (Fin.last L)) :=
  ⟨by rw [W.bondDim_last]; exact one_ne_zero⟩
/-- Site-local `b_i × b_{i+1}` core matrix `W_i^{(s, s')}` of `W` at site `i` and `(s, s')`. -/
def coreMat (W : MPOOperator d L) (i : Fin L) (s s' : Fin d) :
    Matrix (Fin (W.bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩))
      (Fin (W.bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) ℝ := W.op.slice i s s'
theorem coreMat_def (W : MPOOperator d L) (i : Fin L) (s s' : Fin d) :
    W.coreMat i s s' = W.op.slice i s s' := rfl
@[simp, grind =] theorem coreMat_apply (W : MPOOperator d L) (i : Fin L) (s s' : Fin d)
    (α : Fin (W.bondDim ⟨i.1, Nat.lt_succ_of_le i.2.le⟩))
    (β : Fin (W.bondDim ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    W.coreMat i s s' α β = W.op.cores i α s s' β := W.op.slice_apply i s s' α β
/-- Multi-index matrix element `O_{s_1 … s_L}^{s'_1 … s'_L}` contracted across the `L` MPO cores. -/
def coeff (W : MPOOperator d L) (s s' : Fin L → Fin d) : ℝ := W.op.eval s s'
theorem coeff_def (W : MPOOperator d L) (s t : Fin L → Fin d) : W.coeff s t = W.op.eval s t := rfl
/-- Maximum operator bond dimension `max_{0 ≤ k ≤ L} b_k` of `W`. -/
def maxBondDim (W : MPOOperator d L) : ℕ := Finset.univ.sup W.bondDim
theorem maxBondDim_def (W : MPOOperator d L) : W.maxBondDim = Finset.univ.sup W.bondDim := rfl
/-- Every operator bond dimension `b_k` is bounded above by `W.maxBondDim`. -/
theorem bondDim_le_maxBondDim (W : MPOOperator d L) (k : Fin (L + 1)) :
    W.bondDim k ≤ W.maxBondDim := Finset.le_sup (Finset.mem_univ k)
/-- Universal upper-bound characterization of `MPOOperator.maxBondDim`. -/
theorem maxBondDim_le_iff {W : MPOOperator d L} {B : ℕ} :
    W.maxBondDim ≤ B ↔ ∀ k : Fin (L + 1), W.bondDim k ≤ B :=
  ⟨fun h k ↦ (W.bondDim_le_maxBondDim k).trans h, fun h ↦ Finset.sup_le fun k _ ↦ h k⟩
/-- Every `MPOOperator` has `1 ≤ W.maxBondDim` since `b_0 = 1`. -/
theorem one_le_maxBondDim (W : MPOOperator d L) : 1 ≤ W.maxBondDim :=
  W.bondDim_zero ▸ W.bondDim_le_maxBondDim 0
/-- `W.maxBondDim` is strictly positive. -/
instance instNeZeroMaxBondDim (W : MPOOperator d L) : NeZero W.maxBondDim :=
  ⟨Nat.ne_of_gt W.one_le_maxBondDim⟩
/-- Linear operator on the physical grid `EuclideanSpace ℝ (Fin (d ^ L))` induced by `W`. -/
def toGridLinearMap (W : MPOOperator d L) :
    EuclideanSpace ℝ (Fin (d ^ L)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d ^ L)) where
  toFun u := WithLp.toLp 2 fun i ↦
    ∑ j : Fin (d ^ L), W.coeff ((baseDigitEquiv d L).symm i) ((baseDigitEquiv d L).symm j) * u j
  map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
@[simp, grind =] theorem toGridLinearMap_apply (W : MPOOperator d L)
    (u : EuclideanSpace ℝ (Fin (d ^ L))) (i : Fin (d ^ L)) :
    W.toGridLinearMap u i = ∑ j : Fin (d ^ L),
      W.coeff ((baseDigitEquiv d L).symm i) ((baseDigitEquiv d L).symm j) * u j := rfl
/-- Evaluating `W.toGridLinearMap u` at `baseDigitEquiv d L s` sums over input digit tuples `s'`. -/
theorem toGridLinearMap_baseDigitEquiv (W : MPOOperator d L)
    (u : EuclideanSpace ℝ (Fin (d ^ L))) (s : Fin L → Fin d) :
    W.toGridLinearMap u (baseDigitEquiv d L s) =
      ∑ s' : Fin L → Fin d, W.coeff s s' * u (baseDigitEquiv d L s') := by
  rw [toGridLinearMap_apply, Equiv.symm_apply_apply, ← (baseDigitEquiv d L).sum_comp]
  refine Finset.sum_congr rfl fun s' _ ↦ by rw [Equiv.symm_apply_apply]
/-- Linear operator on the composite state space `⨂[ℝ] (_ : Fin L), (Fin d → ℝ)` intertwined with
`W.toGridLinearMap` via `tensorizeEquiv`. -/
noncomputable def toKetLinearMap (W : MPOOperator d L) :
    (⨂[ℝ] (_ : Fin L), (Fin d → ℝ)) →ₗ[ℝ] (⨂[ℝ] (_ : Fin L), (Fin d → ℝ)) :=
  (tensorizeEquiv d L).toLinearMap ∘ₗ W.toGridLinearMap ∘ₗ (tensorizeEquiv d L).symm.toLinearMap
theorem toKetLinearMap_def (W : MPOOperator d L) : W.toKetLinearMap =
    (tensorizeEquiv d L).toLinearMap ∘ₗ W.toGridLinearMap ∘ₗ
      (tensorizeEquiv d L).symm.toLinearMap := rfl
@[simp, grind =] theorem toKetLinearMap_tensorizeEquiv (W : MPOOperator d L)
    (u : EuclideanSpace ℝ (Fin (d ^ L))) :
    W.toKetLinearMap (tensorizeEquiv d L u) = tensorizeEquiv d L (W.toGridLinearMap u) := by
  simp [toKetLinearMap_def]
@[simp, grind =] theorem toKetLinearMap_ketBasis (W : MPOOperator d L) (s' : Fin L → Fin d) :
    W.toKetLinearMap (ketBasis d L s') = ∑ s : Fin L → Fin d, W.coeff s s' • ketBasis d L s := by
  rw [toKetLinearMap_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, tensorizeEquiv_symm_ketBasis, tensorizeEquiv_apply_eq_sum_ket]
  refine Finset.sum_congr rfl fun s _ ↦ congr_arg (· • ketBasis d L s) ?_
  rw [toGridLinearMap_baseDigitEquiv, Finset.sum_eq_single s'
    (fun t _ hts' ↦ by simp [(baseDigitEquiv d L).injective.ne hts'.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ s')))]
  simp
/-- Exact MPO–MPS contraction producing a new `MPSState` with multiplied bond dimensions
`b_k * D_k` and Kronecker-summed site cores. -/
def applyMPS (W : MPOOperator d L) (ψ : MPSState d L) : MPSState d L :=
  ⟨fun k ↦ W.bondDim k * ψ.bondDim k, by rw [W.bondDim_zero, ψ.bondDim_zero, mul_one],
    by rw [W.bondDim_last, ψ.bondDim_last, mul_one], W.op.applyTT ψ.tt⟩
@[simp, grind =] theorem bondDim_applyMPS (W : MPOOperator d L) (ψ : MPSState d L)
    (k : Fin (L + 1)) : (W.applyMPS ψ).bondDim k = W.bondDim k * ψ.bondDim k := rfl
/-- Submultiplicativity of `maxBondDim` under MPO–MPS contraction. -/
theorem maxBondDim_applyMPS_le (W : MPOOperator d L) (ψ : MPSState d L) :
    (W.applyMPS ψ).maxBondDim ≤ W.maxBondDim * ψ.maxBondDim :=
  MPSState.maxBondDim_le_iff.mpr fun k ↦
    Nat.mul_le_mul (W.bondDim_le_maxBondDim k) (ψ.bondDim_le_maxBondDim k)
/-- Site-local Kronecker core formula `Ã_i^{(s)} = ∑_{s'} W_i^{(s, s')} ⊗ A_i^{(s')}`. -/
theorem coreMat_applyMPS (W : MPOOperator d L) (ψ : MPSState d L) (i : Fin L) (s : Fin d) :
    (W.applyMPS ψ).coreMat i s =
      Matrix.submatrix (∑ s' : Fin d, W.coreMat i s s' ⊗ₖ ψ.coreMat i s')
        finProdFinEquiv.symm finProdFinEquiv.symm := W.op.slice_applyTT ψ.tt i s
/-- Contracted amplitude expansion of `W.applyMPS ψ` against `W.coeff`. -/
theorem amplitude_applyMPS (W : MPOOperator d L) (ψ : MPSState d L) (s : Fin L → Fin d) :
    (W.applyMPS ψ).amplitude s = ∑ s' : Fin L → Fin d, W.coeff s s' * ψ.amplitude s' :=
  W.op.eval_applyTT ψ.tt s
/-- Exact physical grid action `(W.applyMPS ψ).toGrid = W.toGridLinearMap ψ.toGrid`. -/
@[simp, grind =] theorem toGrid_applyMPS (W : MPOOperator d L) (ψ : MPSState d L) :
    (W.applyMPS ψ).toGrid = W.toGridLinearMap ψ.toGrid := by
  ext i; rw [MPSState.toGrid_apply, amplitude_applyMPS, toGridLinearMap_apply,
    ← (baseDigitEquiv d L).sum_comp]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Equiv.symm_apply_apply, MPSState.toGrid_baseDigitEquiv]
/-- Exact composite ket action `(W.applyMPS ψ).toKet = W.toKetLinearMap ψ.toKet`. -/
@[simp, grind =] theorem toKet_applyMPS (W : MPOOperator d L) (ψ : MPSState d L) :
    (W.applyMPS ψ).toKet = W.toKetLinearMap ψ.toKet := by
  rw [MPSState.toKet_def, toGrid_applyMPS, MPSState.toKet_def, toKetLinearMap_tensorizeEquiv]
end Basic

section Algebra
variable {d L : ℕ}
/-- Rank-one identity MPO `I` on `L` sites of local dimension `d`. -/
def idOp (d L : ℕ) : MPOOperator d L :=
  ⟨fun _ ↦ 1, rfl, rfl, TensorTrain.TTOperator.idOp L (fun _ ↦ d) ℝ⟩
@[simp, grind =] theorem bondDim_idOp (d L : ℕ) (k : Fin (L + 1)) : (idOp d L).bondDim k = 1 := rfl
@[simp, grind =] theorem maxBondDim_idOp (d L : ℕ) : (idOp d L).maxBondDim = 1 :=
  le_antisymm (maxBondDim_le_iff.mpr fun _ ↦ le_rfl) (idOp d L).one_le_maxBondDim
@[simp, grind =] theorem coeff_idOp (d L : ℕ) (s s' : Fin L → Fin d) :
    (idOp d L).coeff s s' = if s = s' then 1 else 0 := TensorTrain.TTOperator.eval_idOp s s'
@[simp, grind =] theorem toGridLinearMap_idOp (d L : ℕ) :
    (idOp d L).toGridLinearMap = LinearMap.id := by
  ext u i
  rw [toGridLinearMap_apply, LinearMap.id_apply, Finset.sum_eq_single i
    (fun j _ hji ↦ by
      rw [coeff_idOp, ite_eq_right ((baseDigitEquiv d L).symm.injective.ne hji.symm), zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ i))),
    coeff_idOp, ite_eq_left rfl, one_mul]
/-- Scalar multiplication of an `MPOOperator` by scaling its first site core, preserving operator
bond dimensions. -/
def smul (c : ℝ) (W : MPOOperator d L) : MPOOperator d L :=
  ⟨W.bondDim, W.bondDim_zero, W.bondDim_last, W.op.smul c⟩
@[simp, grind =] theorem bondDim_smul (c : ℝ) (W : MPOOperator d L) :
    (W.smul c).bondDim = W.bondDim := rfl
@[simp, grind =] theorem maxBondDim_smul (c : ℝ) (W : MPOOperator d L) :
    (W.smul c).maxBondDim = W.maxBondDim := rfl
/-- Scaling `W` by `c` multiplies `W.coeff` by `c` when `0 < L`. -/
theorem coeff_smul (c : ℝ) (W : MPOOperator d L) (hL : 0 < L) (s s' : Fin L → Fin d) :
    (W.smul c).coeff s s' = c * W.coeff s s' := by
  simpa [coeff_def, smul] using congr_fun (congr_fun (W.op.eval_smul c hL) s) s'
/-- Scaling `W` by `c` induces `c • W.toGridLinearMap` on the physical grid when `0 < L`. -/
theorem toGridLinearMap_smul (c : ℝ) (W : MPOOperator d L) (hL : 0 < L) :
    (W.smul c).toGridLinearMap = c • W.toGridLinearMap := by
  ext u i
  simp only [toGridLinearMap_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, coeff_smul c W hL, mul_assoc]
/-- Diagonal rank-one linear reaction MPO `ℛ = λ I` on `L` sites of local dimension `d`. -/
def reactionOp (d L : ℕ) (lam : ℝ) : MPOOperator d L := (idOp d L).smul lam
theorem reactionOp_def (d L : ℕ) (lam : ℝ) : reactionOp d L lam = (idOp d L).smul lam := rfl
@[simp, grind =] theorem maxBondDim_reactionOp (d L : ℕ) (lam : ℝ) :
    (reactionOp d L lam).maxBondDim = 1 := maxBondDim_idOp d L
/-- Physical grid action `(reactionOp d L lam).toGridLinearMap = lam • LinearMap.id` for `0 < L`. -/
theorem toGridLinearMap_reactionOp (d L : ℕ) (lam : ℝ) (hL : 0 < L) :
    (reactionOp d L lam).toGridLinearMap = lam • LinearMap.id := by
  rw [reactionOp_def, toGridLinearMap_smul lam (idOp d L) hL, toGridLinearMap_idOp]
/-- Applying `reactionOp d L lam` to `ψ` scales `ψ.toGrid` pointwise by `lam` when `0 < L`. -/
theorem toGrid_applyMPS_reactionOp (lam : ℝ) (ψ : MPSState d L) (hL : 0 < L) :
    ((reactionOp d L lam).applyMPS ψ).toGrid = lam • ψ.toGrid := by
  rw [toGrid_applyMPS, toGridLinearMap_reactionOp d L lam hL, LinearMap.smul_apply,
    LinearMap.id_apply]
/-- Direct-sum addition of two `L`-site MPOs, with interior bond dimensions `b_{1,k} + b_{2,k}`. -/
def add (W₁ W₂ : MPOOperator d L) : MPOOperator d L :=
  ⟨TensorTrain.sumRank W₁.bondDim W₂.bondDim, TensorTrain.sumRank_zero W₁.bondDim W₂.bondDim,
    TensorTrain.sumRank_last W₁.bondDim W₂.bondDim,
    W₁.op.add W₂.op W₁.bondDim_zero W₁.bondDim_last W₂.bondDim_zero W₂.bondDim_last⟩
@[simp, grind =] theorem bondDim_add (W₁ W₂ : MPOOperator d L) :
    (W₁.add W₂).bondDim = TensorTrain.sumRank W₁.bondDim W₂.bondDim := rfl
/-- Subadditivity of `maxBondDim` under MPO direct-sum addition. -/
theorem maxBondDim_add_le (W₁ W₂ : MPOOperator d L) :
    (W₁.add W₂).maxBondDim ≤ W₁.maxBondDim + W₂.maxBondDim := by
  refine maxBondDim_le_iff.mpr fun k ↦ ?_
  rw [bondDim_add, TensorTrain.sumRank_def]; split_ifs
  · have h1 := W₁.one_le_maxBondDim; have h2 := W₂.one_le_maxBondDim; omega
  · exact Nat.add_le_add (W₁.bondDim_le_maxBondDim k) (W₂.bondDim_le_maxBondDim k)
/-- Matrix-element additivity `(W₁.add W₂).coeff s s' = W₁.coeff s s' + W₂.coeff s s'` (`0 < L`). -/
theorem coeff_add (W₁ W₂ : MPOOperator d L) (hL : 0 < L) (s s' : Fin L → Fin d) :
    (W₁.add W₂).coeff s s' = W₁.coeff s s' + W₂.coeff s s' :=
  W₁.op.eval_add W₂.op W₁.bondDim_zero W₁.bondDim_last W₂.bondDim_zero W₂.bondDim_last hL s s'
/-- Grid linearity `(W₁.add W₂).toGridLinearMap = W₁.toGridLinearMap + W₂.toGridLinearMap`. -/
theorem toGridLinearMap_add (W₁ W₂ : MPOOperator d L) (hL : 0 < L) :
    (W₁.add W₂).toGridLinearMap = W₁.toGridLinearMap + W₂.toGridLinearMap := by
  ext u i; simp [coeff_add W₁ W₂ hL, add_mul, Finset.sum_add_distrib]
/-- Kronecker composition of two `L`-site MPOs, with bond dimensions `b_{1,k} * b_{2,k}`. -/
def comp (W₁ W₂ : MPOOperator d L) : MPOOperator d L :=
  ⟨fun k ↦ W₁.bondDim k * W₂.bondDim k, by rw [W₁.bondDim_zero, W₂.bondDim_zero, mul_one],
    by rw [W₁.bondDim_last, W₂.bondDim_last, mul_one], W₁.op.comp W₂.op⟩
@[simp, grind =] theorem bondDim_comp (W₁ W₂ : MPOOperator d L) (k : Fin (L + 1)) :
    (W₁.comp W₂).bondDim k = W₁.bondDim k * W₂.bondDim k := rfl
/-- Submultiplicativity of `maxBondDim` under MPO composition. -/
theorem maxBondDim_comp_le (W₁ W₂ : MPOOperator d L) :
    (W₁.comp W₂).maxBondDim ≤ W₁.maxBondDim * W₂.maxBondDim :=
  maxBondDim_le_iff.mpr fun k ↦
    Nat.mul_le_mul (W₁.bondDim_le_maxBondDim k) (W₂.bondDim_le_maxBondDim k)
/-- Matrix-element convolution formula for `W₁.comp W₂`. -/
theorem coeff_comp (W₁ W₂ : MPOOperator d L) (s s'' : Fin L → Fin d) :
    (W₁.comp W₂).coeff s s'' = ∑ s' : Fin L → Fin d, W₁.coeff s s' * W₂.coeff s' s'' :=
  W₁.op.eval_comp W₂.op s s''
@[simp, grind =] theorem toGridLinearMap_comp (W₁ W₂ : MPOOperator d L) :
    (W₁.comp W₂).toGridLinearMap = W₁.toGridLinearMap.comp W₂.toGridLinearMap := by
  ext u i
  simp only [toGridLinearMap_apply, LinearMap.comp_apply, coeff_comp, Finset.sum_mul]
  rw [Finset.sum_comm]; symm; rw [← (baseDigitEquiv d L).sum_comp]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Equiv.symm_apply_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
/-- Spatial concatenation of an `Lx`-site MPO `Wx` and an `Ly`-site MPO `Wy` into an
`(Lx + Ly)`-site MPO representing their Kronecker operator product under 2D row-major ordering. -/
def append {Lx Ly : ℕ} (Wx : MPOOperator d Lx) (Wy : MPOOperator d Ly) :
    MPOOperator d (Lx + Ly) :=
  ⟨TensorTrain.appendRank Wx.bondDim Wy.bondDim, by exact appendRank_zero_eq Wx.bondDim_zero,
    by exact appendRank_last_eq Wx.bondDim_last Wy.bondDim_last,
    { cores p α s s' β := (Wx.op.append Wy.op Wx.bondDim_last Wy.bondDim_zero).cores p α
        (Fin.cast (by exact MPSState.const_appendMode_eq d Lx Ly p) s)
        (Fin.cast (by exact MPSState.const_appendMode_eq d Lx Ly p) s') β }⟩
@[simp, grind =] theorem bondDim_append {Lx Ly : ℕ}
    (Wx : MPOOperator d Lx) (Wy : MPOOperator d Ly) :
    (Wx.append Wy).bondDim = TensorTrain.appendRank Wx.bondDim Wy.bondDim := rfl
/-- Spatial MPO concatenation preserves the maximum bond dimension bound `max B_x B_y`. -/
theorem maxBondDim_append_le {Lx Ly : ℕ} (Wx : MPOOperator d Lx) (Wy : MPOOperator d Ly) :
    (Wx.append Wy).maxBondDim ≤ max Wx.maxBondDim Wy.maxBondDim :=
  maxBondDim_le_iff.mpr
    (TensorTrain.appendRank_le_max Wx.bondDim_le_maxBondDim Wy.bondDim_le_maxBondDim)
/-- Multiplicative matrix-element factorization of `Wx.append Wy` across `Fin.castAdd`/`Fin.natAdd`.
-/
theorem coeff_append {Lx Ly : ℕ} (Wx : MPOOperator d Lx) (Wy : MPOOperator d Ly)
    (s s' : Fin (Lx + Ly) → Fin d) :
    (Wx.append Wy).coeff s s' =
      Wx.coeff (fun i ↦ s (Fin.castAdd Ly i)) (fun i ↦ s' (Fin.castAdd Ly i)) *
        Wy.coeff (fun j ↦ s (Fin.natAdd Lx j)) (fun j ↦ s' (Fin.natAdd Lx j)) := by
  let u := fun p ↦ Fin.cast (MPSState.const_appendMode_eq d Lx Ly p) (s p)
  let u' := fun p ↦ Fin.cast (MPSState.const_appendMode_eq d Lx Ly p) (s' p)
  have hpref : ∀ (k : ℕ) (hk : k ≤ Lx + Ly), (Wx.append Wy).op.prefixMat k hk s s' =
      (Wx.op.append Wy.op Wx.bondDim_last Wy.bondDim_zero).prefixMat k hk u u' := by
    intro k hk; induction k with
    | zero =>
      rw [TensorTrain.TTOperator.prefixMat_zero, TensorTrain.TTOperator.prefixMat_zero]; rfl
    | succ k ih =>
      rw [TensorTrain.TTOperator.prefixMat_succ, TensorTrain.TTOperator.prefixMat_succ,
        ih (Nat.le_of_succ_le hk)]; congr 1
  have heval : (Wx.append Wy).coeff s s' =
      (Wx.op.append Wy.op Wx.bondDim_last Wy.bondDim_zero).eval u u' := by
    rw [coeff_def, TensorTrain.TTOperator.eval_def, TensorTrain.TTOperator.eval_def,
      hpref (Lx + Ly) le_rfl]; rfl
  rw [heval, TensorTrain.TTOperator.eval_append, MPSState.splitMode_cast_fst,
    MPSState.splitMode_cast_fst, MPSState.splitMode_cast_snd, MPSState.splitMode_cast_snd,
    coeff_def, coeff_def]
/-- Two-dimensional row-major Kronecker action of `Wx.append Wy` on any 2D grid state `u`. -/
theorem toGridLinearMap_append_rowMajorEquiv {Lx Ly : ℕ}
    (Wx : MPOOperator d Lx) (Wy : MPOOperator d Ly)
    (u : EuclideanSpace ℝ (Fin (d ^ (Lx + Ly)))) (ℓx : Fin (d ^ Lx)) (ℓy : Fin (d ^ Ly)) :
    (Wx.append Wy).toGridLinearMap u (rowMajorEquiv d Lx Ly (ℓx, ℓy)) =
      ∑ ℓx' : Fin (d ^ Lx), ∑ ℓy' : Fin (d ^ Ly),
        Wx.coeff ((baseDigitEquiv d Lx).symm ℓx) ((baseDigitEquiv d Lx).symm ℓx') *
          Wy.coeff ((baseDigitEquiv d Ly).symm ℓy) ((baseDigitEquiv d Ly).symm ℓy') *
          u (rowMajorEquiv d Lx Ly (ℓx', ℓy')) := by
  rw [toGridLinearMap_apply, ← (rowMajorEquiv d Lx Ly).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓx' _ ↦ Finset.sum_congr rfl fun ℓy' _ ↦ ?_
  rw [coeff_append, baseDigitEquiv_symm_rowMajorEquiv_castAdd,
    baseDigitEquiv_symm_rowMajorEquiv_castAdd, baseDigitEquiv_symm_rowMajorEquiv_natAdd,
    baseDigitEquiv_symm_rowMajorEquiv_natAdd]
/-- Separable 2D MPO–MPS contraction `(Wx.append Wy).applyMPS (ψx.append ψy)` factors across the
`x` and `y` grid directions under `rowMajorEquiv`. -/
theorem toGrid_applyMPS_append_rowMajorEquiv {Lx Ly : ℕ}
    (Wx : MPOOperator d Lx) (Wy : MPOOperator d Ly)
    (ψx : MPSState d Lx) (ψy : MPSState d Ly) (ℓx : Fin (d ^ Lx)) (ℓy : Fin (d ^ Ly)) :
    ((Wx.append Wy).applyMPS (ψx.append ψy)).toGrid (rowMajorEquiv d Lx Ly (ℓx, ℓy)) =
      Wx.toGridLinearMap ψx.toGrid ℓx * Wy.toGridLinearMap ψy.toGrid ℓy := by
  rw [toGrid_applyMPS, toGridLinearMap_append_rowMajorEquiv, toGridLinearMap_apply,
    toGridLinearMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓx' _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓy' _ ↦ ?_
  rw [MPSState.toGrid_append_rowMajorEquiv]; ring
@[simp, grind =] theorem maxBondDim_append_idOp {Lx : ℕ} (Wx : MPOOperator d Lx) (Ly : ℕ) :
    (Wx.append (idOp d Ly)).maxBondDim = Wx.maxBondDim := by
  refine le_antisymm ?_ (maxBondDim_le_iff.mpr fun k ↦ ?_)
  · calc (Wx.append (idOp d Ly)).maxBondDim
      _ ≤ max Wx.maxBondDim (idOp d Ly).maxBondDim := maxBondDim_append_le Wx (idOp d Ly)
      _ = Wx.maxBondDim := by rw [maxBondDim_idOp, max_eq_left Wx.one_le_maxBondDim]
  · have h := (Wx.append (idOp d Ly)).bondDim_le_maxBondDim ⟨k.1, by omega⟩
    rwa [bondDim_append, TensorTrain.appendRank_def, dite_eq_left (Nat.le_of_lt_succ k.2)] at h
@[simp, grind =] theorem maxBondDim_idOp_append (Lx : ℕ) {Ly : ℕ} (Wy : MPOOperator d Ly) :
    ((idOp d Lx).append Wy).maxBondDim = Wy.maxBondDim := by
  refine le_antisymm ?_ (maxBondDim_le_iff.mpr fun j ↦ ?_)
  · calc ((idOp d Lx).append Wy).maxBondDim
      _ ≤ max (idOp d Lx).maxBondDim Wy.maxBondDim := maxBondDim_append_le (idOp d Lx) Wy
      _ = Wy.maxBondDim := by rw [maxBondDim_idOp, max_eq_right Wy.one_le_maxBondDim]
  · have h := ((idOp d Lx).append Wy).bondDim_le_maxBondDim ⟨Lx + j.1, by omega⟩
    rw [bondDim_append, TensorTrain.appendRank_def] at h
    by_cases hj0 : j.1 = 0
    · have hle : (⟨Lx + j.1, by omega⟩ : Fin (Lx + Ly + 1)).1 ≤ Lx := by dsimp; omega
      have hj : j = 0 := Fin.ext hj0
      rw [dite_eq_left hle] at h; rwa [hj, Wy.bondDim_zero]
    · have hnot : ¬ (⟨Lx + j.1, by omega⟩ : Fin (Lx + Ly + 1)).1 ≤ Lx := by dsimp; omega
      rw [dite_eq_right hnot,
        show (⟨Lx + j.1 - Lx, by omega⟩ : Fin (Ly + 1)) = j from Fin.ext (by dsimp; omega)] at h
      exact h
/-- Under row-major ordering, `Wx.append (idOp d Ly)` acts purely along the `x`-slice at fixed `ℓy`.
-/
theorem toGridLinearMap_append_idOp_rowMajorEquiv {Lx : ℕ} (Wx : MPOOperator d Lx) (Ly : ℕ)
    (u : EuclideanSpace ℝ (Fin (d ^ (Lx + Ly)))) (ℓx : Fin (d ^ Lx)) (ℓy : Fin (d ^ Ly)) :
    (Wx.append (idOp d Ly)).toGridLinearMap u (rowMajorEquiv d Lx Ly (ℓx, ℓy)) =
      Wx.toGridLinearMap
        (WithLp.toLp 2 fun ℓx' ↦ u (rowMajorEquiv d Lx Ly (ℓx', ℓy))) ℓx := by
  rw [toGridLinearMap_append_rowMajorEquiv, toGridLinearMap_apply]
  refine Finset.sum_congr rfl fun ℓx' _ ↦ ?_
  rw [Finset.sum_eq_single ℓy
    (fun ℓy' _ hne ↦ by
      rw [coeff_idOp, ite_eq_right ((baseDigitEquiv d Ly).symm.injective.ne hne.symm), mul_zero,
        zero_mul])
    (fun h ↦ False.elim (h (Finset.mem_univ ℓy))),
    coeff_idOp, ite_eq_left rfl, mul_one, PiLp.toLp_apply]
/-- Under row-major ordering, `(idOp d Lx).append Wy` acts purely along the `y`-slice at fixed `ℓx`.
-/
theorem toGridLinearMap_idOp_append_rowMajorEquiv (Lx : ℕ) {Ly : ℕ} (Wy : MPOOperator d Ly)
    (u : EuclideanSpace ℝ (Fin (d ^ (Lx + Ly)))) (ℓx : Fin (d ^ Lx)) (ℓy : Fin (d ^ Ly)) :
    ((idOp d Lx).append Wy).toGridLinearMap u (rowMajorEquiv d Lx Ly (ℓx, ℓy)) =
      Wy.toGridLinearMap
        (WithLp.toLp 2 fun ℓy' ↦ u (rowMajorEquiv d Lx Ly (ℓx, ℓy'))) ℓy := by
  rw [toGridLinearMap_append_rowMajorEquiv, toGridLinearMap_apply,
    Finset.sum_eq_single ℓx
      (fun ℓx' _ hne ↦ Finset.sum_eq_zero fun ℓy' _ ↦ by
        rw [coeff_idOp, ite_eq_right ((baseDigitEquiv d Lx).symm.injective.ne hne.symm), zero_mul,
          zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ ℓx)))]
  refine Finset.sum_congr rfl fun ℓy' _ ↦ ?_
  rw [coeff_idOp, ite_eq_left rfl, one_mul, PiLp.toLp_apply]
end Algebra
end MPOOperator

/-- Concrete binary (`d = 2`, `Lx = 2`, `Ly = 2`) sanity check: non-zero left- and right-canonical
2D separable MPS state and reaction MPO contraction on the `4 × 4` row-major grid. -/
theorem exists_binary_2d_mps_mpo_witness :
    ∃ (ψ : MPSState 2 (2 + 2)) (R : MPOOperator 2 (2 + 2)),
      ψ.toGrid ≠ 0 ∧ ψ.maxBondDim = 1 ∧
      (∀ i, ψ.IsLeftCanonicalAt i) ∧ (∀ i, ψ.IsRightCanonicalAt i) ∧
      R.maxBondDim = 1 ∧ (R.applyMPS ψ).toGrid = (-2 : ℝ) • ψ.toGrid := by
  let ψ : MPSState 2 (2 + 2) := MPSState.ofProduct (fun _ s ↦ if s = 0 then (1 : ℝ) else 0)
  refine ⟨ψ, MPOOperator.reactionOp 2 (2 + 2) (-2), ?_, MPSState.maxBondDim_ofProduct _,
    fun i ↦ ?_, fun i ↦ ?_, MPOOperator.maxBondDim_reactionOp 2 (2 + 2) (-2),
    MPOOperator.toGrid_applyMPS_reactionOp (-2) ψ (by omega)⟩
  · intro h0
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin (2 ^ (2 + 2))) ↦
      v (baseDigitEquiv 2 (2 + 2) (fun _ ↦ 0))) h0
    simp [ψ] at hval
  · rw [MPSState.isLeftCanonicalAt_iff]; ext α β; fin_cases α; fin_cases β
    rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply]
    simp only [ψ, MPSState.coreMat_def, MPSState.ofProduct, Matrix.transpose_apply,
      TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.cores_ofOuterProd,
      Fin.isValue, ↓reduceIte, mul_one, Finset.sum_const, nsmul_eq_mul, one_ne_zero, mul_zero,
      add_zero, Matrix.one_apply_eq]; norm_cast
  · rw [MPSState.isRightCanonicalAt_iff]; ext α β; fin_cases α; fin_cases β
    rw [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply]
    simp only [ψ, MPSState.coreMat_def, MPSState.ofProduct, Matrix.transpose_apply,
      TensorTrain.TTDecomposition.slice_apply, TensorTrain.TTDecomposition.cores_ofOuterProd,
      Fin.isValue, ↓reduceIte, mul_one, Finset.sum_const, nsmul_eq_mul, one_ne_zero, mul_zero,
      add_zero, Matrix.one_apply_eq]; norm_cast

end Papers.arxiv_2607_14150
