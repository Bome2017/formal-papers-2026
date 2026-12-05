module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Dubey, "Quantum Entanglement Halves
   the Oblivious Update Bandwidth", arXiv:2605.19248, https://arxiv.org/abs/2605.19248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19248.QuditCSS

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.LinearAlgebra.Matrix.Rank


/-!
# CSS Codespace Density States, Depolarized Noise, and the `(3, 2)` Bell Protocol

Trace and dimension formulas for full-rank joint CSS stabilizer projectors, the canonical
maximally mixed CSS codespace state, noisy entanglement success probability under depolarizing
noise, and the Section 4 generalized Bell state `[[2, 0]]_q` update witness.

## Main declarations

- `Papers.arxiv_2605_19248.rank_add_rank_le_of_isCSSParityPair`,
  `Papers.arxiv_2605_19248.cssProjector_trace`: CSS rank bound `r_x + r_z ≤ n_q` and exact
  projector trace `q ^ (n_q - (r_x + r_z))`.
- `Papers.arxiv_2605_19248.cssCodespaceState`,
  `Papers.arxiv_2605_19248.isDensityMatrix_cssCodespaceState`,
  `Papers.arxiv_2605_19248.prob_cssCodespaceState_zero`: canonical CSS codespace density state.
- `Papers.arxiv_2605_19248.depolarizedState`, `Papers.arxiv_2605_19248.prob_depolarized_css`,
  `Papers.arxiv_2605_19248.prob_depolarized_two_stabilizers`: noisy entanglement analysis.
- `Papers.arxiv_2605_19248.bellHX`, `Papers.arxiv_2605_19248.bellHZ`,
  `Papers.arxiv_2605_19248.bellState`,
  `Papers.arxiv_2605_19248.prob_quditPauliChannel_bellState`:
  Section 4 `(3, 2)` generalized Bell CSS state and syndrome extraction.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19248v2`), Section 4
(`(n, k) = (3, 2)` illustrative example), Section 5 (pre-protocol codespace state), and Section 7
(Remark 7, "Noisy entanglement").
-/

public section

namespace Papers.arxiv_2605_19248

noncomputable section

open Matrix WeylHeisenberg QuantumInformation
open scoped ComplexOrder

/-! ### 1. Projector trace, canonical codespace state, and noisy entanglement -/

section TraceAndNoisyEntanglement

/-- Over prime `q`, full-row-rank CSS parity-check matrices satisfy `r_x + r_z ≤ n_q`. -/
theorem rank_add_rank_le_of_isCSSParityPair {q r_x r_z n_q : ℕ} [Fact (Nat.Prime q)]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (hRankX : H_X.rank = r_z) (hRankZ : H_Z.rank = r_x) :
    r_x + r_z ≤ n_q := by
  have hle : LinearMap.range H_Zᵀ.mulVecLin ≤ LinearMap.ker H_X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, (isCSSParityPair_iff H_X H_Z).mp hCSS, Matrix.zero_mulVec]
  have hr : r_x ≤ Module.finrank (ZMod q) (LinearMap.ker H_X.mulVecLin) := by
    calc r_x = H_Z.rank := hRankZ.symm
      _ = H_Zᵀ.rank := H_Z.rank_transpose.symm
      _ = Module.finrank (ZMod q) (LinearMap.range H_Zᵀ.mulVecLin) := rfl
      _ ≤ Module.finrank (ZMod q) (LinearMap.ker H_X.mulVecLin) := Submodule.finrank_mono hle
  have hdim := LinearMap.finrank_range_add_finrank_ker H_X.mulVecLin
  rw [← Matrix.rank, hRankX, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

/-- Exact trace of a full-rank joint CSS stabilizer projector:
`Tr(P(s)) = q ^ (n_q - (r_x + r_z))`. -/
theorem cssProjector_trace {q r_x r_z n_q : ℕ} [Fact (Nat.Prime q)]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (hRankX : H_X.rank = r_z) (hRankZ : H_Z.rank = r_x)
    (s : (Fin r_x → ZMod q) × (Fin r_z → ZMod q)) :
    (cssProjector H_X H_Z s).trace = ((q ^ (n_q - (r_x + r_z)) : ℕ) : ℂ) := by
  have hq0 : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hle : r_x + r_z ≤ n_q := rank_add_rank_le_of_isCSSParityPair hCSS hRankX hRankZ
  have hinjX : Function.Injective H_X.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective H_X).mp (by simpa using hRankX)
  have hinjZ : Function.Injective H_Z.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective H_Z).mp (by simpa using hRankZ)
  have hexp : cssProjector H_X H_Z s =
      (((q ^ r_x : ℕ) : ℂ)⁻¹ * ((q ^ r_z : ℕ) : ℂ)⁻¹) •
        ∑ β : Fin r_x → ZMod q, ∑ α : Fin r_z → ZMod q,
          WeylHeisenberg.rootOfUnity (-(β ⬝ᵥ s.1) + α ⬝ᵥ s.2) •
            quditPauliOp (α ᵥ* H_X) (β ᵥ* H_Z) := by
    rw [cssProjector_def, projZ_def, projX_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, quditPauliOp_mul, smul_smul,
      vecMul_dotProduct_vecMul_eq_zero hCSS α β, WeylHeisenberg.rootOfUnity_zero, mul_one,
      zero_add, add_zero, ← WeylHeisenberg.rootOfUnity_add]
  rw [hexp, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, trace_quditPauliOp, smul_eq_mul]
  have hsum : (∑ β : Fin r_x → ZMod q, ∑ α : Fin r_z → ZMod q,
      WeylHeisenberg.rootOfUnity (-(β ⬝ᵥ s.1) + α ⬝ᵥ s.2) *
        if α ᵥ* H_X = 0 ∧ β ᵥ* H_Z = 0 then ((q ^ n_q : ℕ) : ℂ) else 0) =
      ((q ^ n_q : ℕ) : ℂ) := by
    rw [Finset.sum_eq_single (0 : Fin r_x → ZMod q)]
    · rw [Finset.sum_eq_single (0 : Fin r_z → ZMod q)]
      · simp
      · intro α _ hα
        have hne : α ᵥ* H_X ≠ 0 := fun h ↦ hα (hinjX (h.trans (Matrix.zero_vecMul _).symm))
        simp [hne]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro β _ hβ
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      have hne : β ᵥ* H_Z ≠ 0 := fun h ↦ hβ (hinjZ (h.trans (Matrix.zero_vecMul _).symm))
      simp [hne]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  rw [hsum]
  have hpow : (q ^ n_q : ℕ) = q ^ r_x * q ^ r_z * q ^ (n_q - (r_x + r_z)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hle]
  have hqx : ((q ^ r_x : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r_x hq0)
  have hqz : ((q ^ r_z : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero r_z hq0)
  rw [hpow]
  push_cast
  field_simp [hqx, hqz]

/-- Canonical maximally mixed codespace state `P(0, 0) / q ^ (n_q - (r_x + r_z))`. -/
def cssCodespaceState {q r_x r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) :
    CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ :=
  ((q ^ (n_q - (r_x + r_z)) : ℕ) : ℂ)⁻¹ •
    CStarMatrix.ofMatrix (cssProjector H_X H_Z (0, 0))

/-- Definitional unfolding of `cssCodespaceState`. -/
theorem cssCodespaceState_def {q r_x r_z n_q : ℕ} [NeZero q]
    (H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q))
    (H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)) :
    cssCodespaceState H_X H_Z =
      ((q ^ (n_q - (r_x + r_z)) : ℕ) : ℂ)⁻¹ •
        CStarMatrix.ofMatrix (cssProjector H_X H_Z (0, 0)) := by
  rfl

/-- The canonical CSS codespace state is a genuine density matrix whenever `H_X`, `H_Z` have full
row rank and `H_X * H_Zᵀ = 0`. -/
theorem isDensityMatrix_cssCodespaceState {q r_x r_z n_q : ℕ} [Fact (Nat.Prime q)]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (hRankX : H_X.rank = r_z) (hRankZ : H_Z.rank = r_x) :
    CStarMatrix.IsDensityMatrix (cssCodespaceState H_X H_Z) := by
  have hq0 : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hd0 : ((q ^ (n_q - (r_x + r_z)) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ hq0)
  rw [CStarMatrix.isDensityMatrix_iff, cssCodespaceState_def]
  refine ⟨?_, ?_⟩
  · rw [CStarMatrix.smul_of, CStarMatrix.nonneg_iff_posSemidef]
    exact ((CStarMatrix.nonneg_iff_posSemidef.mp (cssProjector_nonneg hCSS (0, 0))).smul
      (by positivity : 0 ≤ ((q ^ (n_q - (r_x + r_z)) : ℕ) : ℂ)⁻¹))
  · rw [CStarMatrix.trace_smul, CStarMatrix.trace_ofMatrix,
      cssProjector_trace hCSS hRankX hRankZ (0, 0), smul_eq_mul, inv_mul_cancel₀ hd0]

/-- The canonical CSS codespace state has `(0, 0)` stabilizer syndrome probability `1`. -/
theorem prob_cssCodespaceState_zero {q r_x r_z n_q : ℕ} [Fact (Nat.Prime q)]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (hRankX : H_X.rank = r_z) (hRankZ : H_Z.rank = r_x) :
    (cssObservable hCSS).prob (cssCodespaceState H_X H_Z) (0, 0) = 1 := by
  have hproj : CStarMatrix.ofMatrix (cssProjector H_X H_Z (0, 0)) * cssCodespaceState H_X H_Z =
      cssCodespaceState H_X H_Z := by
    rw [cssCodespaceState_def, CStarMatrix.mul_smul]
    congr 1
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul]
    exact (cssProjector_mul hCSS (0, 0) (0, 0)).trans (by simp)
  exact prob_cssObservable_zero_of_proj_mul_eq_self hCSS
    (isDensityMatrix_cssCodespaceState hCSS hRankX hRankZ) hproj

/-- Depolarized quantum state `p • ρ + (1 - p) • (q ^ n_q)⁻¹ • 1` (Remark "Noisy entanglement").
-/
def depolarizedState {q n_q : ℕ} (p : ℝ)
    (ρ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ) :
    CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ :=
  (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • ((q ^ n_q : ℕ) : ℂ)⁻¹ • (1 : CStarMatrix _ _ ℂ)

/-- Definitional unfolding of `depolarizedState`. -/
theorem depolarizedState_def {q n_q : ℕ} (p : ℝ)
    (ρ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ) :
    depolarizedState p ρ =
      (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • ((q ^ n_q : ℕ) : ℂ)⁻¹ • (1 : CStarMatrix _ _ ℂ) := by
  rfl

/-- Convex depolarized mixture of a density matrix is a density matrix for `0 ≤ p ≤ 1`. -/
theorem isDensityMatrix_depolarizedState {q n_q : ℕ} [NeZero q] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ}
    (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (depolarizedState p ρ) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqpow : ((q ^ n_q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n_q hq0)
  have hcard : (Fintype.card (Fin n_q → ZMod q) : ℂ) = ((q ^ n_q : ℕ) : ℂ) := by
    simp [ZMod.card q]
  have hpC : (0 : ℂ) ≤ (p : ℂ) := by exact_mod_cast hp0
  have hqC : (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hp1
  have hone : (0 : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ) ≤ 1 := by
    rw [CStarMatrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one
  rw [CStarMatrix.isDensityMatrix_iff, depolarizedState_def]
  refine ⟨add_nonneg ?_ ?_, ?_⟩
  · rw [CStarMatrix.nonneg_iff_posSemidef]
    exact (CStarMatrix.nonneg_iff_posSemidef.mp hρ.nonneg).smul hpC
  · rw [CStarMatrix.nonneg_iff_posSemidef]
    exact ((CStarMatrix.nonneg_iff_posSemidef.mp hone).smul
      (by positivity : 0 ≤ ((q ^ n_q : ℕ) : ℂ)⁻¹)).smul hqC
  · rw [CStarMatrix.trace_add, CStarMatrix.trace_smul, CStarMatrix.trace_smul,
      CStarMatrix.trace_smul, CStarMatrix.trace_one, hcard, hρ.trace_eq_one,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hqpow, mul_one, mul_one,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring

/-- Syndrome extraction success probability under depolarized entanglement noise:
`prob = p + (1 - p) / q ^ (r_x + r_z)`. -/
theorem prob_depolarized_css {q r_x r_z n_q : ℕ} [Fact (Nat.Prime q)]
    {H_X : Matrix (Fin r_z) (Fin n_q) (ZMod q)}
    {H_Z : Matrix (Fin r_x) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z)
    (hRankX : H_X.rank = r_z) (hRankZ : H_Z.rank = r_x)
    (x z : Fin n_q → ZMod q) (p : ℝ)
    {ρ₀ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ}
    (hρ₀ : (cssObservable hCSS).prob ρ₀ (0, 0) = 1) :
    (cssObservable hCSS).prob (quditPauliChannel x z (depolarizedState p ρ₀))
        (H_Z *ᵥ x, H_X *ᵥ z) =
      (p : ℂ) + ((1 - p : ℝ) : ℂ) / ((q ^ (r_x + r_z) : ℕ) : ℂ) := by
  have hq0 : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hle : r_x + r_z ≤ n_q := rank_add_rank_le_of_isCSSParityPair hCSS hRankX hRankZ
  have htr0 : (ρ₀ * CStarMatrix.ofMatrix (cssProjector H_X H_Z (0, 0))).trace = 1 := by
    simpa [QuantumObservable.prob_apply, cssObservable_apply] using hρ₀
  rw [prob_quditPauliChannel_cssObservable, sub_self, sub_self, QuantumObservable.prob_apply,
    cssObservable_apply, depolarizedState_def, CStarMatrix.add_mul, CStarMatrix.smul_mul,
    CStarMatrix.smul_mul, CStarMatrix.smul_mul, CStarMatrix.trace_add, CStarMatrix.trace_smul,
    CStarMatrix.trace_smul, CStarMatrix.trace_smul, one_mul, CStarMatrix.trace_ofMatrix,
    cssProjector_trace hCSS hRankX hRankZ (0, 0), smul_eq_mul, smul_eq_mul, smul_eq_mul,
    htr0, mul_one]
  congr 1
  have hpow : (q ^ n_q : ℕ) = q ^ (r_x + r_z) * q ^ (n_q - (r_x + r_z)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  have hqr : ((q ^ (r_x + r_z) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq0)
  have hqd : ((q ^ (n_q - (r_x + r_z)) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq0)
  rw [hpow]
  push_cast
  field_simp [hqr, hqd]

/-- Specialization to two stabilizer generators (`r_x = 1, r_z = 1`, Remark "Noisy entanglement"):
success probability `p + (1 - p) / q²` and failure probability `(1 - p) * (q² - 1) / q²`. -/
theorem prob_depolarized_two_stabilizers {q n_q : ℕ} [Fact (Nat.Prime q)]
    {H_X H_Z : Matrix (Fin 1) (Fin n_q) (ZMod q)}
    (hCSS : IsCSSParityPair H_X H_Z) (hRankX : H_X.rank = 1) (hRankZ : H_Z.rank = 1)
    (x z : Fin n_q → ZMod q) (p : ℝ)
    {ρ₀ : CStarMatrix (Fin n_q → ZMod q) (Fin n_q → ZMod q) ℂ}
    (hρ₀ : (cssObservable hCSS).prob ρ₀ (0, 0) = 1) :
    (cssObservable hCSS).prob (quditPauliChannel x z (depolarizedState p ρ₀))
        (H_Z *ᵥ x, H_X *ᵥ z) =
      (p : ℂ) + ((1 - p : ℝ) : ℂ) / (q : ℂ) ^ 2 ∧
    1 - (cssObservable hCSS).prob (quditPauliChannel x z (depolarizedState p ρ₀))
        (H_Z *ᵥ x, H_X *ᵥ z) =
      ((1 - p : ℝ) : ℂ) * ((q : ℂ) ^ 2 - 1) / (q : ℂ) ^ 2 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  have hsucc := prob_depolarized_css hCSS hRankX hRankZ x z p hρ₀
  have htwo : ((q ^ (1 + 1) : ℕ) : ℂ) = (q : ℂ) ^ 2 := by push_cast; ring
  rw [htwo] at hsucc
  refine ⟨hsucc, ?_⟩
  rw [hsucc, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [hq0]
  ring

end TraceAndNoisyEntanglement

/-! ### 2. Illustrative `(3, 2)` Bell CSS codespace witness (Section 4) -/

section BellExample

/-- Section 4 `X` parity-check matrix `H_X = [1, a]` on `2` qudits. -/
def bellHX {q : ℕ} (a : ZMod q) : Matrix (Fin 1) (Fin 2) (ZMod q) :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else a

/-- Section 4 `Z` parity-check matrix `H_Z = [1, -a⁻¹]` on `2` qudits. -/
def bellHZ {q : ℕ} (a : ZMod q) : Matrix (Fin 1) (Fin 2) (ZMod q) :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else -a⁻¹

/-- Entrywise evaluation of `bellHX`. -/
@[simp, grind =]
theorem bellHX_apply {q : ℕ} (a : ZMod q) (i : Fin 1) (j : Fin 2) :
    bellHX a i j = if j = 0 then 1 else a := by
  rfl

/-- Entrywise evaluation of `bellHZ`. -/
@[simp, grind =]
theorem bellHZ_apply {q : ℕ} (a : ZMod q) (i : Fin 1) (j : Fin 2) :
    bellHZ a i j = if j = 0 then 1 else -a⁻¹ := by
  rfl

/-- For `a ≠ 0` in `ZMod q` (`q` prime), `(bellHX a, bellHZ a)` is a CSS parity-check pair. -/
theorem isCSSParityPair_bell {q : ℕ} [Fact (Nat.Prime q)] (a : ZMod q) (ha : a ≠ 0) :
    IsCSSParityPair (bellHX a) (bellHZ a) := by
  rw [isCSSParityPair_iff]
  ext i k
  fin_cases i; fin_cases k
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha]

/-- Generalized Bell state vector `q^{-1/2} ∑_{j : ZMod q} |j⟩ |a j⟩`. -/
def bellStateVec {q : ℕ} (a : ZMod q) : (Fin 2 → ZMod q) → ℂ :=
  fun σ ↦ if σ 1 = a * σ 0 then (Real.sqrt q : ℂ)⁻¹ else 0

/-- Entrywise evaluation of `bellStateVec`. -/
@[simp, grind =]
theorem bellStateVec_apply {q : ℕ} (a : ZMod q) (σ : Fin 2 → ZMod q) :
    bellStateVec a σ = if σ 1 = a * σ 0 then (Real.sqrt q : ℂ)⁻¹ else 0 := by
  rfl

/-- Generalized Bell density matrix `|ψ⟩⟨ψ|` for the `[[2, 0]]_q` CSS code. -/
def bellState {q : ℕ} (a : ZMod q) :
    CStarMatrix (Fin 2 → ZMod q) (Fin 2 → ZMod q) ℂ :=
  CStarMatrix.pureState (bellStateVec a)

/-- Definitional unfolding of `bellState`. -/
theorem bellState_def {q : ℕ} (a : ZMod q) :
    bellState a = CStarMatrix.pureState (bellStateVec a) := by
  rfl

/-- `bellState a` is a valid density matrix for any prime `q`. -/
theorem isDensityMatrix_bellState {q : ℕ} [Fact (Nat.Prime q)] (a : ZMod q) :
    CStarMatrix.IsDensityMatrix (bellState a) := by
  have hq0 : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hsqrt : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hstar_inv : star ((Real.sqrt q : ℂ)⁻¹) = (Real.sqrt q : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hnorm : ∀ σ : Fin 2 → ZMod q,
      bellStateVec a σ * star (bellStateVec a σ) =
        if σ 1 = a * σ 0 then (q : ℂ)⁻¹ else 0 := fun σ ↦ by
    by_cases h : σ 1 = a * σ 0
    · simp [bellStateVec_apply, h, hstar_inv, ← mul_inv, hsqrt]
    · simp [bellStateVec_apply, h]
  rw [bellState_def]
  refine CStarMatrix.isDensityMatrix_pureState ?_
  simp_rw [hnorm]
  refine (Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ ZMod q) _
    (fun p : ZMod q × ZMod q ↦ if p.2 = a * p.1 then (q : ℂ)⁻¹ else 0) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, ZMod.card q, nsmul_eq_mul, mul_inv_cancel₀ hqC]

/-- The generalized Bell state `bellState a` lies in the `(0, 0)` codespace of
`(bellHX a, bellHZ a)`. -/
theorem prob_bellState_zero {q : ℕ} [Fact (Nat.Prime q)] {a : ZMod q} (ha : a ≠ 0) :
    (cssObservable (isCSSParityPair_bell a ha)).prob (bellState a) (0, 0) = 1 := by
  have hq0 : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hvX : ∀ α : Fin 1 → ZMod q,
      quditPauliOp (α ᵥ* bellHX a) 0 *ᵥ bellStateVec a = bellStateVec a := fun α ↦ by
    ext σ
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ τ : Fin 2 → ZMod q,
        quditPauliOp (α ᵥ* bellHX a) 0 σ τ * bellStateVec a τ =
          if τ = σ - α ᵥ* bellHX a then bellStateVec a τ else 0 := fun τ ↦ by
      rw [quditPauliOp_apply, Fin.prod_univ_two]
      simp only [Matrix.weylHeisenberg_apply, Pi.zero_apply, zero_mul,
        WeylHeisenberg.rootOfUnity_zero, mul_ite, mul_one, mul_zero, ite_mul]
      by_cases hτ : τ = σ - α ᵥ* bellHX a
      · subst hτ; simp
      · have hne : ¬(σ 0 = τ 0 + (α ᵥ* bellHX a) 0 ∧ σ 1 = τ 1 + (α ᵥ* bellHX a) 1) := by
          intro ⟨h0, h1⟩
          apply hτ
          ext i; fin_cases i
          · exact eq_sub_of_add_eq h0.symm
          · exact eq_sub_of_add_eq h1.symm
        by_cases h0 : σ 0 = τ 0 + (α ᵥ* bellHX a) 0 <;>
          by_cases h1 : σ 1 = τ 1 + (α ᵥ* bellHX a) 1 <;>
          simp_all
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, bellStateVec_apply]
    have hiff : (σ - α ᵥ* bellHX a) 1 = a * (σ - α ᵥ* bellHX a) 0 ↔ σ 1 = a * σ 0 := by
      simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_one, bellHX_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, mul_one]
      constructor <;> intro h <;> linear_combination h
    rw [if_congr hiff rfl rfl]
  have hvZ : ∀ β : Fin 1 → ZMod q,
      quditPauliOp 0 (β ᵥ* bellHZ a) *ᵥ bellStateVec a = bellStateVec a := fun β ↦ by
    ext σ
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ τ : Fin 2 → ZMod q,
        quditPauliOp 0 (β ᵥ* bellHZ a) σ τ * bellStateVec a τ =
          if τ = σ then
            WeylHeisenberg.rootOfUnity ((β ᵥ* bellHZ a) ⬝ᵥ σ) * bellStateVec a σ
          else 0 := fun τ ↦ by
      rw [quditPauliOp_apply, Fin.prod_univ_two]
      simp only [Matrix.weylHeisenberg_apply, Pi.zero_apply, add_zero]
      by_cases hτ : τ = σ
      · subst hτ
        simp only [↓reduceIte, ← WeylHeisenberg.rootOfUnity_add]
        congr 1; simp [dotProduct, Fin.sum_univ_two]
      · have hne : ¬(σ 0 = τ 0 ∧ σ 1 = τ 1) := fun ⟨h0, h1⟩ ↦ hτ <| by
          ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
        by_cases h0 : σ 0 = τ 0 <;> by_cases h1 : σ 1 = τ 1 <;> simp_all
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h : σ 1 = a * σ 0
    · have hdot : (β ᵥ* bellHZ a) ⬝ᵥ σ = 0 := by
        simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two, Fin.sum_univ_one, bellHZ_apply,
          Fin.isValue, one_ne_zero, ↓reduceIte, h]
        calc β 0 * 1 * σ 0 + β 0 * -a⁻¹ * (a * σ 0)
            = β 0 * σ 0 * (1 - a⁻¹ * a) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ ha, sub_self, mul_zero]
      simp [hdot]
    · simp [bellStateVec_apply, h]
  have hpX : projX (bellHX a) 0 *ᵥ bellStateVec a = bellStateVec a := by
    rw [projX_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [pow_one, dotProduct_zero, rootOfUnity_zero, one_smul, hvX, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card q, nsmul_eq_mul]
    ext σ; simp [inv_mul_cancel_left₀ hqC]
  have hpZ : projZ (bellHZ a) 0 *ᵥ bellStateVec a = bellStateVec a := by
    rw [projZ_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [pow_one, dotProduct_zero, neg_zero, rootOfUnity_zero, one_smul, hvZ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card q,
      nsmul_eq_mul]
    ext σ; simp [inv_mul_cancel_left₀ hqC]
  have hpXZ : cssProjector (bellHX a) (bellHZ a) (0, 0) *ᵥ bellStateVec a = bellStateVec a := by
    rw [cssProjector_def, ← Matrix.mulVec_mulVec, hpX, hpZ]
  rw [QuantumObservable.prob_apply, cssObservable_apply, bellState_def, CStarMatrix.trace_def,
    CStarMatrix.ofMatrix_symm_mul]
  change (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState (bellStateVec a)) *
    cssProjector (bellHX a) (bellHZ a) (0, 0)).trace = 1
  have htr : (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState (bellStateVec a)) *
      cssProjector (bellHX a) (bellHZ a) (0, 0)).trace =
      ∑ σ : Fin 2 → ZMod q,
        bellStateVec a σ *
          star ((cssProjector (bellHX a) (bellHZ a) (0, 0) *ᵥ bellStateVec a) σ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, CStarMatrix.ofMatrix_symm_apply]
    change ∑ σ, ∑ τ, CStarMatrix.pureState (bellStateVec a) σ τ *
        cssProjector (bellHX a) (bellHZ a) (0, 0) τ σ = _
    simp_rw [CStarMatrix.pureState_apply, Matrix.mulVec, dotProduct, star_sum, star_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    have hHerm := congr_fun₂ (cssProjector_conjTranspose (isCSSParityPair_bell a ha) (0, 0)) σ τ
    rw [Matrix.conjTranspose_apply] at hHerm
    rw [← hHerm, star_star]
    ring
  rw [htr, hpXZ]
  exact (isDensityMatrix_bellState a).trace_eq_one

/-- Section 4 `(3, 2)` update protocol on the generalized Bell state: helper Pauli encodings
extract `(m₁' + m₃', m₂' + m₄')` with probability `1`. -/
theorem prob_quditPauliChannel_bellState {q : ℕ} [Fact (Nat.Prime q)]
    {a : ZMod q} (ha : a ≠ 0) (m₁' m₂' m₃' m₄' : ZMod q) :
    (cssObservable (isCSSParityPair_bell a ha)).prob
      (quditPauliChannel ![m₁', -a * m₃'] ![m₂', a⁻¹ * m₄'] (bellState a))
      (fun _ ↦ m₁' + m₃', fun _ ↦ m₂' + m₄') = 1 := by
  have hx : bellHZ a *ᵥ ![m₁', -a * m₃'] = fun _ ↦ m₁' + m₃' := by
    ext i; fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inv_mul_cancel_left₀ ha]
  have hz : bellHX a *ᵥ ![m₂', a⁻¹ * m₄'] = fun _ ↦ m₂' + m₄' := by
    ext i; fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_inv_cancel_left₀ ha]
  rw [← hx, ← hz]
  exact prob_quditPauliChannel_cssObservable_of_codespace (isCSSParityPair_bell a ha)
    ![m₁', -a * m₃'] ![m₂', a⁻¹ * m₄'] (prob_bellState_zero ha)

end BellExample

end

end Papers.arxiv_2605_19248
