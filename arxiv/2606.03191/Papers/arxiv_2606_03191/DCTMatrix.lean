module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung Hee Cheon, Daehyun Jang, Jaehee Kang,
   Hanee Rhee, "Private Embedding Lookup with Encrypted Compact Queries under Fully Homomorphic
   Encryption", arXiv:2606.03191, https://arxiv.org/abs/2606.03191. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DCT Matrix Orthogonality and IVE Vector Representation

Formalization of Appendix B ("Deferred Proof for DCT Matrix", `main.tex:552-734`) of
Cheon, Jang, Kang, and Rhee, *Private Embedding Lookup with Encrypted Compact Queries under
Fully Homomorphic Encryption* (`arXiv:2606.03191`).

## Main definitions

- `Papers.arxiv_2606_03191.dctFreq`: the signed odd angular frequency
  `ω_ℓ = (-1)^ℓ (2ℓ + 1) π / (2p)`.
- `Papers.arxiv_2606_03191.dctMatrix`: the `p × p` real DCT-type matrix `D`
  (`main.tex:560`).
- `Papers.arxiv_2606_03191.iveAngle` and `Papers.arxiv_2606_03191.iveRoot`:
  the index root `α_j = exp(2π i J)` with `J = (-1)^j (2j + 1) / (4p)` (`main.tex:665`).
- `Papers.arxiv_2606_03191.iveVec`: the IVE vector map
  `v(α) ∈ EuclideanSpace ℝ (Fin p)` (`main.tex:668-671`).

## Main results

- `Papers.arxiv_2606_03191.dctMatrix_mem_orthogonalGroup` (Lemma B.1, `lemmadeferredproofs`):
  for even `p`, `D` is an orthogonal matrix (`Dᵀ * D = 1`).
- `Papers.arxiv_2606_03191.dctMatrix_col_eq_iveVec` (Lemma B.2, `lemmaB2`):
  for even `p`, the `j`-th column of `D` equals `v(α_j)`.
- `Papers.arxiv_2606_03191.table_lookup_exact`:
  for `L = Dᵀ`, exact lookup satisfies `(M * L) *ᵥ v(α_j) = M_j`.
-/

public section

namespace Papers.arxiv_2606_03191

open scoped Matrix

/-- The signed odd integer `q_ℓ = (-1)^ℓ (2ℓ + 1)` indexing DCT frequencies (`main.tex:616`). -/
def dctSignedOdd (ℓ : ℕ) : ℤ :=
  (-1 : ℤ) ^ ℓ * (2 * (ℓ : ℤ) + 1)

/-- The angular frequency `ω_ℓ = (-1)^ℓ (2ℓ + 1) π / (2p)` (`main.tex:570`). -/
noncomputable def dctFreq (p : ℕ) (ℓ : ℕ) : ℝ :=
  ((-1 : ℝ) ^ ℓ * (2 * (ℓ : ℝ) + 1) * Real.pi) / (2 * (p : ℝ))

/-- The `p × p` real DCT-type matrix `D` from Lemma B.1 (`main.tex:560`). -/
noncomputable def dctMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun k ℓ ↦
    if k.val < p / 2 then
      Real.sqrt (2 / (p : ℝ)) * Real.cos (dctFreq p ℓ.val * ((k.val : ℝ) + 1))
    else if k.val < p - 1 then
      Real.sqrt (2 / (p : ℝ)) * Real.sin (dctFreq p ℓ.val * ((k.val - p / 2 : ℕ) + 1 : ℝ))
    else
      1 / Real.sqrt (p : ℝ)

/-- The rational angle `J_j = (-1)^j (2j + 1) / (4p)` in Lemma B.2 (`main.tex:665`). -/
noncomputable def iveAngle (p : ℕ) (j : Fin p) : ℝ :=
  ((-1 : ℝ) ^ j.val * (2 * (j.val : ℝ) + 1)) / (4 * (p : ℝ))

/-- The unit complex root `α_j = exp(J_j · 2πi)` in Lemma B.2 (`main.tex:665`). -/
noncomputable def iveRoot (p : ℕ) (j : Fin p) : ℂ :=
  Complex.exp ((iveAngle p j : ℂ) * (2 * Real.pi * Complex.I))

/-- The IVE vector map
`v(α) = √(2/p) (Re(α, …, α^{p/2}), Im(α, …, α^{p/2 - 1}), 1/√2)ᵀ` (`main.tex:668-671`). -/
noncomputable def iveVec (p : ℕ) (α : ℂ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun k : Fin p ↦
    if k.val < p / 2 then
      Real.sqrt (2 / (p : ℝ)) * (α ^ (k.val + 1)).re
    else if k.val < p - 1 then
      Real.sqrt (2 / (p : ℝ)) * (α ^ (k.val - p / 2 + 1)).im
    else
      Real.sqrt (2 / (p : ℝ)) * (1 / Real.sqrt 2)

/-- The `j`-th column of an embedding table `M ∈ ℝ^{d × p}` as a vector in `EuclideanSpace`. -/
noncomputable def tableCol {d p : ℕ} (M : Matrix (Fin d) (Fin p) ℝ) (j : Fin p) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d ↦ M r j

/-- Coordinate evaluation of `tableCol`. -/
theorem tableCol_apply {d p : ℕ} (M : Matrix (Fin d) (Fin p) ℝ) (j : Fin p) (r : Fin d) :
    tableCol M j r = M r j := by
  unfold tableCol
  rfl

/-- Cosine-block coordinate of `iveVec p α` for `0 ≤ k < p / 2`. -/
theorem iveVec_apply_of_lt_half {p : ℕ} (α : ℂ) {k : Fin p} (hk : k.val < p / 2) :
    iveVec p α k = Real.sqrt (2 / (p : ℝ)) * (α ^ (k.val + 1)).re := by
  change (if k.val < p / 2 then _ else _) = _
  simp only [hk, ↓reduceIte]

/-- Sine-block coordinate of `iveVec p α` for `p / 2 ≤ k < p - 1`. -/
theorem iveVec_apply_of_half_le {p : ℕ} (α : ℂ) {k : Fin p}
    (hk1 : p / 2 ≤ k.val) (hk2 : k.val < p - 1) :
    iveVec p α k = Real.sqrt (2 / (p : ℝ)) * (α ^ (k.val - p / 2 + 1)).im := by
  have hnot : ¬ k.val < p / 2 := Nat.not_lt.mpr hk1
  change (if k.val < p / 2 then _ else if k.val < p - 1 then _ else _) = _
  simp only [hnot, hk2, ↓reduceIte]

/-- Final constant coordinate of `iveVec p α` at `k = p - 1` for positive even `p`. -/
theorem iveVec_apply_last {p : ℕ} (hp : Even p) (α : ℂ) {k : Fin p} (hk : k.val = p - 1) :
    iveVec p α k = Real.sqrt (2 / (p : ℝ)) * (1 / Real.sqrt 2) := by
  obtain ⟨N, hpN⟩ := hp
  have hk1 : ¬ k.val < p / 2 := by omega
  have hk2 : ¬ k.val < p - 1 := by omega
  change (if k.val < p / 2 then _ else if k.val < p - 1 then _ else _) = _
  simp only [hk1, hk2, ↓reduceIte]

/-! ### Auxiliary arithmetic and trigonometric lemmas -/

private lemma dctSignedOdd_mod_four (ℓ : ℕ) : dctSignedOdd ℓ % 4 = 1 := by
  unfold dctSignedOdd
  rcases Nat.even_or_odd ℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (-1 : ℤ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow, one_mul]
    omega
  · have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow]
    omega

private lemma dctFreq_eq_signedOdd (p ℓ : ℕ) :
    dctFreq p ℓ = (dctSignedOdd ℓ : ℝ) * Real.pi / (2 * (p : ℝ)) := by
  unfold dctFreq dctSignedOdd
  push_cast
  ring

private lemma dctSignedOdd_inj : Function.Injective dctSignedOdd := by
  intro a b hab
  unfold dctSignedOdd at hab
  have hnat : (2 * a + 1 : ℤ) = 2 * b + 1 := by
    have h1 := congrArg Int.natAbs hab
    simp only [Int.natAbs_mul, Int.natAbs_pow] at h1
    norm_num at h1
    omega
  omega

private lemma dctSignedOdd_sub_abs_lt {p : ℕ} {ℓ ℓ' : Fin p} :
    |(dctSignedOdd ℓ.val - dctSignedOdd ℓ'.val : ℤ)| < 4 * (p : ℤ) := by
  have hbound : ∀ m : Fin p, |dctSignedOdd m.val| ≤ 2 * (p : ℤ) - 1 := by
    intro m
    unfold dctSignedOdd
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hm : (m.val : ℤ) ≤ (p : ℤ) - 1 := by omega
    rw [abs_of_nonneg (by omega)]
    omega
  have h1 := abs_le.mp (hbound ℓ)
  have h2 := abs_le.mp (hbound ℓ')
  exact abs_lt.mpr ⟨by omega, by omega⟩

private lemma cos_half_sum_freq_eq_zero {p : ℕ} (hp : Even p) (hp0 : 0 < p) (ℓ ℓ' : ℕ) :
    Real.cos (((p / 2 : ℕ) : ℝ) * (dctFreq p ℓ + dctFreq p ℓ')) = 0 := by
  obtain ⟨N, rfl⟩ := hp
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsum_mod : (dctSignedOdd ℓ + dctSignedOdd ℓ') % 4 = 2 := by
    have h1 := dctSignedOdd_mod_four ℓ
    have h2 := dctSignedOdd_mod_four ℓ'
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, dctSignedOdd ℓ + dctSignedOdd ℓ' = 4 * m + 2 :=
    ⟨(dctSignedOdd ℓ + dctSignedOdd ℓ') / 4, by omega⟩
  have harg : (((N + N) / 2 : ℕ) : ℝ) * (dctFreq (N + N) ℓ + dctFreq (N + N) ℓ') =
      (m : ℝ) * Real.pi + Real.pi / 2 := by
    have hdiv : (N + N) / 2 = N := by omega
    rw [hdiv, dctFreq_eq_signedOdd, dctFreq_eq_signedOdd]
    have hadd : (dctSignedOdd ℓ : ℝ) + (dctSignedOdd ℓ' : ℝ) = 4 * (m : ℝ) + 2 := by
      exact_mod_cast hm
    have htwo : ((N + N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [htwo]
    calc
      (N : ℝ) * ((dctSignedOdd ℓ : ℝ) * Real.pi / (2 * (2 * (N : ℝ))) +
          (dctSignedOdd ℓ' : ℝ) * Real.pi / (2 * (2 * (N : ℝ))))
          = ((dctSignedOdd ℓ : ℝ) + (dctSignedOdd ℓ' : ℝ)) * Real.pi / 4 := by
              field_simp
              ring
      _ = (4 * (m : ℝ) + 2) * Real.pi / 4 := by rw [hadd]
      _ = (m : ℝ) * Real.pi + Real.pi / 2 := by ring
  rw [harg, Real.cos_add_pi_div_two]
  exact Real.sin_int_mul_pi m |>.symm ▸ neg_zero

private lemma real_part_symm_geom_sum {N : ℕ} (hN : 0 < N) (Δ : ℝ) :
    (∑ s ∈ Finset.range (2 * N),
        Complex.exp ((((s : ℤ) - (N : ℤ) + 1 : ℤ) : ℂ) * (Δ : ℂ) * Complex.I)).re =
      1 + Real.cos ((N : ℝ) * Δ) +
        2 * ∑ r ∈ Finset.range (N - 1), Real.cos (((r + 1 : ℕ) : ℝ) * Δ) := by
  have hre : ∀ s : ℕ,
      (Complex.exp ((((s : ℤ) - (N : ℤ) + 1 : ℤ) : ℂ) * (Δ : ℂ) * Complex.I)).re =
        Real.cos ((((s : ℤ) - (N : ℤ) + 1 : ℤ) : ℝ) * Δ) := by
    intro s
    have hmul : ((((s : ℤ) - (N : ℤ) + 1 : ℤ) : ℂ) * (Δ : ℂ) * Complex.I) =
        (((((s : ℤ) - (N : ℤ) + 1 : ℤ) : ℝ) * Δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_ofReal_mul_I_re]
  rw [Complex.re_sum]
  simp_rw [hre]
  have hsplit : 2 * N = (N - 1) + (1 + ((N - 1) + 1)) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  simp only [Finset.sum_range_one]
  -- Left block: s ∈ [0, N-1) gives indices -(N-1), ..., -1; reverse to 1, ..., N-1.
  have hleft :
      ∑ x ∈ Finset.range (N - 1),
          Real.cos ((((x : ℤ) - (N : ℤ) + 1 : ℤ) : ℝ) * Δ) =
        ∑ r ∈ Finset.range (N - 1), Real.cos (((r + 1 : ℕ) : ℝ) * Δ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hidx : ((((N - 1 - 1 - r : ℕ) : ℤ) - (N : ℤ) + 1 : ℤ) : ℝ) =
        -(((r + 1 : ℕ) : ℝ)) := by
      have : ((N - 1 - 1 - r : ℕ) : ℤ) - (N : ℤ) + 1 = -((r + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast this
    rw [hidx, neg_mul, Real.cos_neg]
  -- Middle singleton: s = N - 1 gives index 0.
  have hzero : Real.cos (((((N - 1 + 0 : ℕ) : ℤ) - (N : ℤ) + 1 : ℤ) : ℝ) * Δ) = 1 := by
    have : (((N - 1 + 0 : ℕ) : ℤ) - (N : ℤ) + 1 : ℤ) = 0 := by omega
    rw [this]
    simp
  -- Right block: s = N + r for r ∈ [0, N-1) gives indices 1, ..., N-1.
  have hright :
      ∑ x ∈ Finset.range (N - 1),
          Real.cos (((((N - 1 + (1 + x) : ℕ) : ℤ) - (N : ℤ) + 1 : ℤ) : ℝ) * Δ) =
        ∑ r ∈ Finset.range (N - 1), Real.cos (((r + 1 : ℕ) : ℝ) * Δ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have : (((N - 1 + (1 + r) : ℕ) : ℤ) - (N : ℤ) + 1 : ℤ) = ((r + 1 : ℕ) : ℤ) := by omega
    rw [this]
    push_cast
    rfl
  -- Final singleton: s = 2N - 1 gives index N.
  have hlast :
      Real.cos (((((N - 1 + (1 + (N - 1 + 0)) : ℕ) : ℤ) - (N : ℤ) + 1 : ℤ) : ℝ) * Δ) =
        Real.cos ((N : ℝ) * Δ) := by
    have : (((N - 1 + (1 + (N - 1 + 0)) : ℕ) : ℤ) - (N : ℤ) + 1 : ℤ) = (N : ℤ) := by omega
    rw [this]
    push_cast
    rfl
  rw [hleft, hzero, hright, hlast]
  ring

private lemma dct_offdiag_cos_sum_zero {N : ℕ} (hN : 0 < N) {ℓ ℓ' : Fin (2 * N)} (hne : ℓ ≠ ℓ') :
    let Δ := dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val
    1 + Real.cos ((N : ℝ) * Δ) +
      2 * ∑ r ∈ Finset.range (N - 1), Real.cos (((r + 1 : ℕ) : ℝ) * Δ) = 0 := by
  intro Δ
  rw [← real_part_symm_geom_sum hN Δ]
  have hdiff_mod : (dctSignedOdd ℓ.val - dctSignedOdd ℓ'.val) % 4 = 0 := by
    have h1 := dctSignedOdd_mod_four ℓ.val
    have h2 := dctSignedOdd_mod_four ℓ'.val
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, dctSignedOdd ℓ.val - dctSignedOdd ℓ'.val = 4 * m :=
    ⟨(dctSignedOdd ℓ.val - dctSignedOdd ℓ'.val) / 4, by omega⟩
  have hm_ne : m ≠ 0 := by
    intro h0
    have hq : dctSignedOdd ℓ.val = dctSignedOdd ℓ'.val := by omega
    exact hne (Fin.ext (dctSignedOdd_inj hq))
  have hm_abs : |m| < (2 * N : ℤ) := by
    have habs := dctSignedOdd_sub_abs_lt (ℓ := ℓ) (ℓ' := ℓ')
    rw [hm] at habs
    have h4 : |(4 * m : ℤ)| = 4 * |m| := by
      rw [abs_mul]
      norm_num
    omega
  have hΔ : Δ = (2 * (m : ℝ) * Real.pi) / ((2 * N : ℕ) : ℝ) := by
    change dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val = _
    rw [dctFreq_eq_signedOdd, dctFreq_eq_signedOdd]
    have hsub : (dctSignedOdd ℓ.val : ℝ) - (dctSignedOdd ℓ'.val : ℝ) = 4 * (m : ℝ) := by
      exact_mod_cast hm
    calc
      (dctSignedOdd ℓ.val : ℝ) * Real.pi / (2 * ((2 * N : ℕ) : ℝ)) -
          (dctSignedOdd ℓ'.val : ℝ) * Real.pi / (2 * ((2 * N : ℕ) : ℝ))
          = ((dctSignedOdd ℓ.val : ℝ) - (dctSignedOdd ℓ'.val : ℝ)) * Real.pi /
              (2 * ((2 * N : ℕ) : ℝ)) := by ring
      _ = (4 * (m : ℝ)) * Real.pi / (2 * ((2 * N : ℕ) : ℝ)) := by rw [hsub]
      _ = (2 * (m : ℝ) * Real.pi) / ((2 * N : ℕ) : ℝ) := by ring
  set ζ : ℂ := Complex.exp ((Δ : ℂ) * Complex.I)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hre : Δ = (k : ℝ) * (2 * Real.pi) := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hk' : (Δ : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) := by
        apply mul_right_cancel₀ hI
        simpa [mul_assoc, mul_left_comm, mul_comm] using hk
      exact_mod_cast hk'
    rw [hΔ] at hre
    have h2N_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hm_eq : (m : ℝ) = (k : ℝ) * ((2 * N : ℕ) : ℝ) := by
      have hmul := congrArg (fun x ↦ x * ((2 * N : ℕ) : ℝ)) hre
      simp only [div_mul_cancel₀ _ h2N_pos.ne'] at hmul
      have : (2 * Real.pi) * (m : ℝ) = (2 * Real.pi) * ((k : ℝ) * ((2 * N : ℕ) : ℝ)) := by
        linarith
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi_ne) this
    have hm_int : m = k * (2 * N : ℤ) := by exact_mod_cast hm_eq
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_mul] at hm_int
      exact hm_ne hm_int
    · have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have hmul_abs : (2 * N : ℤ) ≤ |m| := by
        rw [hm_int, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * N)]
        nlinarith
      omega
  have hζ_pow : ζ ^ (2 * N) = 1 := by
    rw [← Complex.exp_nat_mul, hΔ]
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have harg : ((2 * N : ℕ) : ℂ) *
        ((((2 * (m : ℝ) * Real.pi) / ((2 * N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hN_ne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I m
  have hsum_zero :
      ∑ s ∈ Finset.range (2 * N),
          Complex.exp ((((s : ℤ) - (N : ℤ) + 1 : ℤ) : ℂ) * (Δ : ℂ) * Complex.I) = 0 := by
    have hfactor : ∀ s : ℕ,
        Complex.exp ((((s : ℤ) - (N : ℤ) + 1 : ℤ) : ℂ) * (Δ : ℂ) * Complex.I) =
          Complex.exp (((-(N : ℤ) + 1 : ℤ) : ℂ) * (Δ : ℂ) * Complex.I) * ζ ^ s := by
      intro s
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]
  rw [hsum_zero, Complex.zero_re]

private lemma dctMatrix_transpose_mul_self_entry {N : ℕ} (hN : 0 < N) (ℓ ℓ' : Fin (2 * N)) :
    ((dctMatrix (2 * N))ᵀ * dctMatrix (2 * N)) ℓ ℓ' =
      (1 / ((2 * N : ℕ) : ℝ)) *
        (1 + Real.cos ((N : ℝ) * (dctFreq (2 * N) ℓ.val + dctFreq (2 * N) ℓ'.val)) +
          Real.cos ((N : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val)) +
          2 * ∑ r ∈ Finset.range (N - 1),
            Real.cos (((r + 1 : ℕ) : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val))) := by
  have hp_pos : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have hsqrt_sq : Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) * Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) =
      2 / ((2 * N : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hlast_sq : (1 / Real.sqrt ((2 * N : ℕ) : ℝ)) * (1 / Real.sqrt ((2 * N : ℕ) : ℝ)) =
      1 / ((2 * N : ℕ) : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hp_pos.le]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have hsplit : 2 * N = N + ((N - 1) + 1) := by omega
  have hfin_eq :
      ∑ x : Fin (2 * N), dctMatrix (2 * N) x ℓ * dctMatrix (2 * N) x ℓ' =
        ∑ k ∈ Finset.range (2 * N),
          (if hk : k < 2 * N then
            dctMatrix (2 * N) ⟨k, hk⟩ ℓ * dctMatrix (2 * N) ⟨k, hk⟩ ℓ'
          else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      if hk : k < 2 * N then
        dctMatrix (2 * N) ⟨k, hk⟩ ℓ * dctMatrix (2 * N) ⟨k, hk⟩ ℓ'
      else 0)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [x.isLt]
  -- Rewrite the range sum as cosine block (0..N-1) + sine block (N..2N-2) + last entry (2N-1).
  have hsum_split :
      ∑ k ∈ Finset.range (2 * N),
          (if hk : k < 2 * N then
            dctMatrix (2 * N) ⟨k, hk⟩ ℓ * dctMatrix (2 * N) ⟨k, hk⟩ ℓ'
          else 0) =
        (∑ k ∈ Finset.range N,
          (2 / ((2 * N : ℕ) : ℝ)) *
            (Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
             Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))) +
        (∑ k ∈ Finset.range (N - 1),
          (2 / ((2 * N : ℕ) : ℝ)) *
            (Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
             Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))) +
        1 / ((2 * N : ℕ) : ℝ) := by
    conv_lhs => enter [1]; rw [hsplit]
    rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
    have hcos_blk :
        ∑ x ∈ Finset.range N,
          (if hx : x < 2 * N then
            dctMatrix (2 * N) ⟨x, hx⟩ ℓ * dctMatrix (2 * N) ⟨x, hx⟩ ℓ'
          else 0) =
        ∑ k ∈ Finset.range N,
          (2 / ((2 * N : ℕ) : ℝ)) *
            (Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
             Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : k < 2 * N := by omega
      have hk2 : k < (2 * N) / 2 := by omega
      simp only [hk1, ↓reduceDIte, dctMatrix, Matrix.of_apply, hk2, ↓reduceIte]
      calc
        Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) *
              Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
            (Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) *
              Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))
            = (Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) * Real.sqrt (2 / ((2 * N : ℕ) : ℝ))) *
                (Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
                 Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) := by ring
        _ = _ := by rw [hsqrt_sq]
    have hsin_blk :
        ∑ x ∈ Finset.range (N - 1),
          (if hx : N + x < 2 * N then
            dctMatrix (2 * N) ⟨N + x, hx⟩ ℓ * dctMatrix (2 * N) ⟨N + x, hx⟩ ℓ'
          else 0) =
        ∑ k ∈ Finset.range (N - 1),
          (2 / ((2 * N : ℕ) : ℝ)) *
            (Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
             Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : N + k < 2 * N := by omega
      have hk2 : ¬ N + k < (2 * N) / 2 := by omega
      have hk3 : N + k < 2 * N - 1 := by omega
      have hsub : N + k - (2 * N) / 2 = k := by omega
      simp only [hk1, ↓reduceDIte, dctMatrix, Matrix.of_apply, hk2, hk3, ↓reduceIte, hsub]
      calc
        Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) *
              Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
            (Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) *
              Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))
            = (Real.sqrt (2 / ((2 * N : ℕ) : ℝ)) * Real.sqrt (2 / ((2 * N : ℕ) : ℝ))) *
                (Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
                 Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) := by ring
        _ = _ := by rw [hsqrt_sq]
    have hlast_blk :
        (if hx : N + (N - 1 + 0) < 2 * N then
          dctMatrix (2 * N) ⟨N + (N - 1 + 0), hx⟩ ℓ *
            dctMatrix (2 * N) ⟨N + (N - 1 + 0), hx⟩ ℓ'
        else 0) = 1 / ((2 * N : ℕ) : ℝ) := by
      have hk1 : N + (N - 1 + 0) < 2 * N := by omega
      have hk2 : ¬ N + (N - 1 + 0) < (2 * N) / 2 := by omega
      have hk3 : ¬ N + (N - 1 + 0) < 2 * N - 1 := by omega
      simp only [hk1, ↓reduceDIte, dctMatrix, Matrix.of_apply, hk2, hk3, ↓reduceIte]
      exact hlast_sq
    rw [hcos_blk, hsin_blk, hlast_blk]
    ring
  have hmatch :
      ∑ k ∈ Finset.range (2 * N),
          (if h : k < 2 * N then dctMatrix (2 * N) ⟨k, h⟩ ℓ * dctMatrix (2 * N) ⟨k, h⟩ ℓ' else 0) =
        (2 / ((2 * N : ℕ) : ℝ)) *
          ((∑ k ∈ Finset.range N,
              Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
              Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) +
           (∑ k ∈ Finset.range (N - 1),
              Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
              Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))) +
        1 / ((2 * N : ℕ) : ℝ) := by
    rw [hsum_split, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  -- Split `range N` as `range (N - 1)` plus the last term `k = N - 1`.
  have hN_split : N = (N - 1) + 1 := by omega
  have hcos_split :
      ∑ k ∈ Finset.range N,
          Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
          Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)) =
        (∑ k ∈ Finset.range (N - 1),
          Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
          Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) +
        Real.cos (dctFreq (2 * N) ℓ.val * (N : ℝ)) *
        Real.cos (dctFreq (2 * N) ℓ'.val * (N : ℝ)) := by
    conv_lhs => enter [1]; rw [hN_split]
    rw [Finset.sum_range_succ]
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (by omega : (N - 1) + 1 = N)
    rw [hcast]
  have hpair_sum :
      2 * ((∑ k ∈ Finset.range (N - 1),
              Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
              Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) +
           (∑ k ∈ Finset.range (N - 1),
              Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
              Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))) =
        2 * ∑ r ∈ Finset.range (N - 1),
          Real.cos (((r + 1 : ℕ) : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val)) := by
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc := Real.two_mul_cos_mul_cos
      (dctFreq (2 * N) ℓ.val * ((r : ℝ) + 1)) (dctFreq (2 * N) ℓ'.val * ((r : ℝ) + 1))
    have hs := Real.two_mul_sin_mul_sin
      (dctFreq (2 * N) ℓ.val * ((r : ℝ) + 1)) (dctFreq (2 * N) ℓ'.val * ((r : ℝ) + 1))
    have harg : dctFreq (2 * N) ℓ.val * ((r : ℝ) + 1) - dctFreq (2 * N) ℓ'.val * ((r : ℝ) + 1) =
        ((r + 1 : ℕ) : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val) := by
      push_cast; ring
    rw [harg] at hc hs
    linarith
  have hlast_cos :
      2 * (Real.cos (dctFreq (2 * N) ℓ.val * (N : ℝ)) *
          Real.cos (dctFreq (2 * N) ℓ'.val * (N : ℝ))) =
        Real.cos ((N : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val)) +
        Real.cos ((N : ℝ) * (dctFreq (2 * N) ℓ.val + dctFreq (2 * N) ℓ'.val)) := by
    have hc := Real.two_mul_cos_mul_cos
      (dctFreq (2 * N) ℓ.val * (N : ℝ)) (dctFreq (2 * N) ℓ'.val * (N : ℝ))
    have h1 : dctFreq (2 * N) ℓ.val * (N : ℝ) - dctFreq (2 * N) ℓ'.val * (N : ℝ) =
        (N : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val) := by ring
    have h2 : dctFreq (2 * N) ℓ.val * (N : ℝ) + dctFreq (2 * N) ℓ'.val * (N : ℝ) =
        (N : ℝ) * (dctFreq (2 * N) ℓ.val + dctFreq (2 * N) ℓ'.val) := by ring
    rw [h1, h2] at hc
    linarith
  rw [hfin_eq, hmatch, hcos_split]
  have hmul :
      (2 / ((2 * N : ℕ) : ℝ)) *
        ((∑ k ∈ Finset.range (N - 1),
            Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
            Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) +
          Real.cos (dctFreq (2 * N) ℓ.val * (N : ℝ)) *
            Real.cos (dctFreq (2 * N) ℓ'.val * (N : ℝ)) +
         (∑ k ∈ Finset.range (N - 1),
            Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
            Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))) =
      (1 / ((2 * N : ℕ) : ℝ)) *
        (2 * ((∑ k ∈ Finset.range (N - 1),
            Real.cos (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
            Real.cos (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1))) +
         (∑ k ∈ Finset.range (N - 1),
            Real.sin (dctFreq (2 * N) ℓ.val * ((k : ℝ) + 1)) *
            Real.sin (dctFreq (2 * N) ℓ'.val * ((k : ℝ) + 1)))) +
         2 * (Real.cos (dctFreq (2 * N) ℓ.val * (N : ℝ)) *
            Real.cos (dctFreq (2 * N) ℓ'.val * (N : ℝ)))) := by ring
  rw [hmul, hpair_sum, hlast_cos]
  ring

/-! ### Main results of Appendix B -/

/-- **Lemma B.1 (`lemmadeferredproofs`, `main.tex:555-564`)**: for any even `p`, the DCT-type
matrix `D ∈ ℝ^{p × p}` satisfies `Dᵀ * D = 1`. -/
theorem dctMatrix_transpose_mul_self {p : ℕ} (hp : Even p) :
    (dctMatrix p)ᵀ * dctMatrix p = 1 := by
  obtain ⟨N, hpN⟩ := hp
  have hp2 : p = 2 * N := by omega
  subst hp2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i
    exact Fin.elim0 i
  · ext ℓ ℓ'
    rw [dctMatrix_transpose_mul_self_entry hN ℓ ℓ']
    have hcos_sum :
        Real.cos ((N : ℝ) * (dctFreq (2 * N) ℓ.val + dctFreq (2 * N) ℓ'.val)) = 0 := by
      have h := cos_half_sum_freq_eq_zero (p := 2 * N) ⟨N, by omega⟩ (by omega) ℓ.val ℓ'.val
      have hdiv : (2 * N) / 2 = N := by omega
      simpa [hdiv] using h
    by_cases heq : ℓ = ℓ'
    · subst heq
      simp only [Matrix.one_apply_eq, sub_self, mul_zero, Real.cos_zero, hcos_sum, add_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hcast]
      have h2N_ne : ((2 * N : ℕ) : ℝ) ≠ 0 := by positivity
      have h2N_eq : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [h2N_eq]
      field_simp
      ring
    · rw [Matrix.one_apply_ne heq, hcos_sum]
      have hoff := dct_offdiag_cos_sum_zero hN heq
      dsimp only at hoff
      have hzero :
          1 + 0 + Real.cos ((N : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val)) +
            2 * ∑ r ∈ Finset.range (N - 1),
              Real.cos (((r + 1 : ℕ) : ℝ) * (dctFreq (2 * N) ℓ.val - dctFreq (2 * N) ℓ'.val)) =
            0 := by
        linarith
      rw [hzero, mul_zero]

/-- **Lemma B.1 (`lemmadeferredproofs`, `main.tex:555-564`)**: for any even `p`, the DCT-type
matrix `D` lies in the orthogonal group `Matrix.orthogonalGroup (Fin p) ℝ`. -/
theorem dctMatrix_mem_orthogonalGroup {p : ℕ} (hp : Even p) :
    dctMatrix p ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  exact dctMatrix_transpose_mul_self hp

/-- The transpose `L = Dᵀ` is orthogonal for every even `p`. -/
theorem dctMatrix_transpose_mem_orthogonalGroup {p : ℕ} (hp : Even p) :
    (dctMatrix p)ᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact dctMatrix_transpose_mul_self hp

/-- Each IVE root `α_j` lies on the unit circle (`|α_j| = 1`). -/
theorem norm_iveRoot (p : ℕ) (j : Fin p) : ‖iveRoot p j‖ = 1 := by
  unfold iveRoot
  have h : ((iveAngle p j : ℂ) * (2 * Real.pi * Complex.I)) =
      (((iveAngle p j * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Explicit Euler form `α_j = exp(i ω_j)` (`main.tex:682-684`). -/
theorem iveRoot_eq_exp_freq (p : ℕ) (j : Fin p) :
    iveRoot p j = Complex.exp ((dctFreq p j.val : ℂ) * Complex.I) := by
  unfold iveRoot iveAngle dctFreq
  congr 1
  push_cast
  ring

/-- **Lemma B.2 (`lemmaB2`, `main.tex:663-674`)**: for any even `p` and column index `j : Fin p`,
the `j`-th column of `D` coincides with `v(α_j)` entrywise. -/
theorem dctMatrix_apply_eq_iveVec {p : ℕ} (j k : Fin p) :
    dctMatrix p k j = iveVec p (iveRoot p j) k := by
  have hpow : ∀ r : ℕ, iveRoot p j ^ r =
      Complex.exp (((dctFreq p j.val * (r : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro r
    rw [iveRoot_eq_exp_freq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold dctMatrix iveVec
  simp only [Matrix.of_apply]
  split_ifs with h1 h2
  · rw [hpow (k.val + 1), Complex.exp_ofReal_mul_I_re]
    push_cast
    rfl
  · rw [hpow (k.val - p / 2 + 1), Complex.exp_ofReal_mul_I_im]
    push_cast
    rfl
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact Fin.elim0 k
    · rw [Real.sqrt_div (by positivity)]
      field_simp

/-- **Lemma B.2 (`lemmaB2`, `main.tex:663-674`)**: the `j`-th column of `D` equals `v(α_j)`
as vectors in `EuclideanSpace ℝ (Fin p)`. -/
theorem dctMatrix_col_eq_iveVec {p : ℕ} (j : Fin p) :
    tableCol (dctMatrix p) j = iveVec p (iveRoot p j) := by
  ext k
  exact dctMatrix_apply_eq_iveVec j k

/-- Exact indicator-vector recovery: for even `p`, `Dᵀ *ᵥ v(α_j) = e_j`. -/
theorem dctMatrix_transpose_mulVec_iveVec {p : ℕ} (hp : Even p) (j : Fin p) :
    (dctMatrix p)ᵀ *ᵥ (iveVec p (iveRoot p j)).ofLp = Pi.single j 1 := by
  ext i
  have hcol : (iveVec p (iveRoot p j)).ofLp = fun k ↦ dctMatrix p k j := by
    funext k
    exact (dctMatrix_apply_eq_iveVec j k).symm
  rw [hcol]
  have hmul : ((dctMatrix p)ᵀ * dctMatrix p) i j = (1 : Matrix (Fin p) (Fin p) ℝ) i j := by
    rw [dctMatrix_transpose_mul_self hp]
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    using hmul

/-- Exact embedding lookup identity: for `L = Dᵀ` and any table `M ∈ ℝ^{d × p}`,
`(M * L) *ᵥ v(α_j) = M_j`. -/
theorem table_lookup_exact {d p : ℕ} (hp : Even p) (M : Matrix (Fin d) (Fin p) ℝ) (j : Fin p) :
    WithLp.toLp 2 ((M * (dctMatrix p)ᵀ) *ᵥ (iveVec p (iveRoot p j)).ofLp) = tableCol M j := by
  ext r
  change ((M * (dctMatrix p)ᵀ) *ᵥ (iveVec p (iveRoot p j)).ofLp) r = M r j
  rw [← Matrix.mulVec_mulVec, dctMatrix_transpose_mulVec_iveVec hp j, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul]
  rfl

/-- Scaling cancellation from Step 2 (`main.tex:829-830`): for `p > 0`, multiplying the scaled
table `(1 / √(2p)) • (M * L)` by the scaled IVE output `√(2p) • v` recovers `(M * L) *ᵥ v`. -/
theorem scaled_pcmm_cancel {d p : ℕ} (hp : 0 < p) (M : Matrix (Fin d) (Fin p) ℝ)
    (L : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    ((1 / Real.sqrt (2 * (p : ℝ))) • (M * L)) *ᵥ (Real.sqrt (2 * (p : ℝ)) • v) =
      (M * L) *ᵥ v := by
  have hne : Real.sqrt (2 * (p : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, one_div_mul_cancel hne, one_smul]

end Papers.arxiv_2606_03191
