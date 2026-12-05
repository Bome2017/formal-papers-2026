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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CKKS Algebraic Structure, Encoding, Ring Packing, and Strided Sparse Layout

Formalization of the algebraic foundations in Appendix A ("Details on CKKS", `main.tex:263-458`)
and the strided sparse packing layout of Appendix E (`main.tex:1230-1242`) of Cheon, Jang, Kang,
and Rhee, *Private Embedding Lookup with Encrypted Compact Queries under Fully Homomorphic
Encryption* (`arXiv:2606.03191`).

## Main definitions

- `Papers.arxiv_2606_03191.ckksRing`: the negacyclic polynomial ring `R[X] / (X^N + 1)`
  instantiated via `AdjoinRoot` (`R = ℤ`, `ℝ`, or `ZMod Q`).
- `Papers.arxiv_2606_03191.ckksRoot`: the primitive `2N`-th roots of unity
  `ζ_i = exp(5^i π √(-1) / N)` (`main.tex:276`).
- `Papers.arxiv_2606_03191.ckksDFT`, `ckksICoeff`, `ckksCoeff`, `ckksVandermonde`:
  the slot DFT algebra isomorphism, coefficient vector-space isomorphism, and Vandermonde matrix
  `V = (ζ_i^j)` (`main.tex:274-292`).
- `Papers.arxiv_2606_03191.ckksDcd` and `ckksRoundError`: decoding and coefficient rounding
  error (`main.tex:297-329`).
- `Papers.arxiv_2606_03191.ringEmbed`: the noise-free ring-degree embedding
  `ι : R_{N/2, Q} →+* R_{N, Q}`, `X ↦ X^2` (`main.tex:425`).
- `Papers.arxiv_2606_03191.stridedSlotEquiv` and `stridedSparsePack`: the Appendix E strided
  sparse packing layout (`main.tex:1230-1242`).

## Main results

- `Papers.arxiv_2606_03191.ckksDFT_eq_vandermonde_mulVec_ckksICoeff` (`main.tex:287`):
  `DFT(p) = V · iCoeff(p)`.
- `Papers.arxiv_2606_03191.ckksDFTEquiv` and `ckksIDFT_eq_ckksCoeff_mulVec_inv`
  (`main.tex:291`): `DFT` is a bijective `ℝ`-algebra isomorphism with `iDFT(z) = Coeff(V⁻¹ · z)`.
- `Papers.arxiv_2606_03191.ckksICoeff_not_mul` (`main.tex:283`): for `N = 2^k ≥ 4`, `iCoeff`
  is not multiplicative.
- `Papers.arxiv_2606_03191.ckksDcd_perturb_sub` (`main.tex:316-323`) and
  `ckksRoundError_abs_le_half` (`main.tex:329`).
- `Papers.arxiv_2606_03191.ringEmbed_ciphertext_eq` (`main.tex:430-433`),
  `ringPack_ciphertext_eq` (`main.tex:449-451`), and `ringPack_first_half_coeffs`
  (`main.tex:452-455`): exact coefficient concentration under `ι(m) - X^{N/2 + 1} ι(m)`.
-/

public section

namespace Papers.arxiv_2606_03191

open scoped Matrix Polynomial

/-! ### Negacyclic polynomial rings `R[X] / (X^N + 1)` -/

/-- The negacyclic polynomial `X^N + 1` over a commutative ring `R`. -/
noncomputable def negacyclicPoly (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  Polynomial.X ^ N + 1

/-- `X^N + 1` is monic whenever `0 < N`. -/
theorem negacyclicPoly_monic (R : Type*) [CommRing R] {N : ℕ} (hN : 0 < N) :
    (negacyclicPoly R N).Monic := by
  unfold negacyclicPoly
  simpa using Polynomial.monic_X_pow_add_C (1 : R) hN.ne'

/-- Degree of `X^N + 1` over any nontrivial commutative ring `R`. -/
theorem negacyclicPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    (negacyclicPoly R N).natDegree = N := by
  unfold negacyclicPoly
  simp

/-- The CKKS negacyclic quotient ring `R[X] / (X^N + 1)` (`main.tex:268, 336`). -/
abbrev ckksRing (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  AdjoinRoot (negacyclicPoly R N)

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-! ### CKKS roots of unity `ζ_i = exp(5^i π √(-1) / N)` -/

/-- The `i`-th CKKS root of unity `ζ_i = exp(5^i π i / N)` (`main.tex:276`). -/
noncomputable def ckksRoot (N : ℕ) (i : ℕ) : ℂ :=
  Complex.exp ((((5 : ℝ) ^ i * Real.pi) / (N : ℝ) : ℝ) * Complex.I)

private lemma five_pow_mod_four (i : ℕ) : 5 ^ i % 4 = 1 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ]
    omega

/-- For any power of two `N = 2^k` (`k ≥ 1`), `ζ_i^{N/2} = √(-1)` because `5^i ≡ 1 (mod 4)`. -/
theorem ckksRoot_pow_half {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ckksRoot (2 ^ k) i ^ (2 ^ (k - 1)) = Complex.I := by
  unfold ckksRoot
  rw [← Complex.exp_nat_mul]
  have h5 : 5 ^ i = 4 * (5 ^ i / 4) + 1 := by
    have hm := five_pow_mod_four i
    omega
  set m : ℕ := 5 ^ i / 4
  have hpow2 : (2 ^ k : ℕ) = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have h2k_ne : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have harg : ((2 ^ (k - 1) : ℕ) : ℂ) *
      ((((5 : ℝ) ^ i * Real.pi / ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) + (Real.pi / 2 : ℂ) * Complex.I := by
    have h5c : (5 : ℂ) ^ i = 4 * (m : ℂ) + 1 := by exact_mod_cast h5
    have h2c : (2 : ℂ) ^ k = 2 * (2 : ℂ) ^ (k - 1) := by exact_mod_cast hpow2
    push_cast
    rw [h2c, h5c]
    field_simp [h2k_ne]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
    Complex.exp_pi_div_two_mul_I]

/-- Each `ζ_i` is a root of `X^N + 1` for `N = 2^k` (`k ≥ 1`). -/
theorem ckksRoot_pow_eq_neg_one {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ckksRoot (2 ^ k) i ^ (2 ^ k) = -1 := by
  have hpow2 : (2 ^ k : ℕ) = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  conv_lhs => enter [2]; rw [hpow2]
  rw [pow_mul, ckksRoot_pow_half hk i, Complex.I_sq]

private lemma five_pow_two_pow_odd_quot (t : ℕ) :
    ∃ u : ℕ, u % 2 = 1 ∧ 5 ^ (2 ^ t) = 1 + 2 ^ (t + 2) * u := by
  induction t with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ t ih =>
    obtain ⟨u, hu_odd, hu_eq⟩ := ih
    refine ⟨u + 2 ^ (t + 1) * u ^ 2, ?_, ?_⟩
    · have hpow : 2 ^ (t + 1) * u ^ 2 = 2 * (2 ^ t * u ^ 2) := by rw [pow_succ]; ring
      rw [hpow, Nat.add_mul_mod_self_left, hu_odd]
    · have hpow : 2 ^ (t + 1) = 2 ^ t * 2 := by rw [pow_succ]
      rw [hpow, pow_mul, hu_eq]
      have hsq : 2 ^ (t + 2) * 2 ^ (t + 2) = 2 ^ (t + 3) * 2 ^ (t + 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hmul : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ]; ring
      have hexp : t + 1 + 2 = t + 3 := by omega
      rw [hexp]
      calc
        (1 + 2 ^ (t + 2) * u) ^ 2
            = 1 + 2 * 2 ^ (t + 2) * u + (2 ^ (t + 2) * 2 ^ (t + 2)) * u ^ 2 := by ring
        _ = 1 + 2 ^ (t + 3) * u + 2 ^ (t + 3) * 2 ^ (t + 1) * u ^ 2 := by rw [← hmul, hsq]
        _ = 1 + 2 ^ (t + 3) * (u + 2 ^ (t + 1) * u ^ 2) := by ring

private lemma two_pow_dvd_of_two_pow_add_two_dvd_five_pow_sub_one (t : ℕ) :
    ∀ d : ℕ, 2 ^ (t + 2) ∣ 5 ^ d - 1 → 2 ^ t ∣ d := by
  induction t with
  | zero =>
    intro d _
    simp
  | succ t ih =>
    intro d hdvd
    have hprev : 2 ^ (t + 2) ∣ 5 ^ d - 1 := by
      refine dvd_trans ?_ hdvd
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨q, rfl⟩ := ih d hprev
    rcases Nat.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨r, ?_⟩
      rw [pow_succ]
      ring
    · exfalso
      obtain ⟨u, hu_odd, hu_eq⟩ := five_pow_two_pow_odd_quot t
      have hge1 : 1 ≤ 5 ^ (2 ^ t * (2 * r + 1)) := Nat.one_le_pow _ _ (by norm_num)
      have hpow_mod :
          5 ^ (2 ^ t * (2 * r + 1)) % 2 ^ (t + 3) =
            (1 + 2 ^ (t + 2) * ((2 * r + 1) * u)) % 2 ^ (t + 3) := by
        rw [pow_mul, hu_eq]
        have hlin : ∀ n : ℕ,
            (1 + 2 ^ (t + 2) * u) ^ n % 2 ^ (t + 3) =
              (1 + 2 ^ (t + 2) * (n * u)) % 2 ^ (t + 3) := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ, Nat.mul_mod, ihn, ← Nat.mul_mod]
            have hmul_eq : (1 + 2 ^ (t + 2) * (n * u)) * (1 + 2 ^ (t + 2) * u) =
                1 + 2 ^ (t + 2) * ((n + 1) * u) +
                  2 ^ (t + 3) * (2 ^ (t + 1) * n * u ^ 2) := by
              have hsq : 2 ^ (t + 2) * 2 ^ (t + 2) = 2 ^ (t + 3) * 2 ^ (t + 1) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              calc
                (1 + 2 ^ (t + 2) * (n * u)) * (1 + 2 ^ (t + 2) * u)
                    = 1 + 2 ^ (t + 2) * ((n + 1) * u) +
                        (2 ^ (t + 2) * 2 ^ (t + 2)) * (n * u ^ 2) := by ring
                _ = 1 + 2 ^ (t + 2) * ((n + 1) * u) +
                      2 ^ (t + 3) * (2 ^ (t + 1) * n * u ^ 2) := by rw [hsq]; ring
            rw [hmul_eq, Nat.add_mul_mod_self_left]
        exact hlin (2 * r + 1)
      have hrem1 : 5 ^ (2 ^ t * (2 * r + 1)) % 2 ^ (t + 3) = 1 := by
        have hdvd' : 2 ^ (t + 3) ∣ 5 ^ (2 ^ t * (2 * r + 1)) - 1 := by
          simpa [show t + 1 + 2 = t + 3 by omega] using hdvd
        obtain ⟨c, hc⟩ := hdvd'
        have heq : 5 ^ (2 ^ t * (2 * r + 1)) = 2 ^ (t + 3) * c + 1 := by omega
        rw [heq, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by
          have : 2 ^ 3 ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega)
      rw [hpow_mod] at hrem1
      have hodd_prod : ((2 * r + 1) * u) % 2 = 1 := by
        rw [Nat.mul_mod, hu_odd]
        omega
      obtain ⟨w, hw⟩ : ∃ w, (2 * r + 1) * u = 2 * w + 1 := ⟨(2 * r + 1) * u / 2, by omega⟩
      rw [hw] at hrem1
      have hstep : 1 + 2 ^ (t + 2) * (2 * w + 1) = 2 ^ (t + 3) * w + (2 ^ (t + 2) + 1) := by
        have h2 : 2 ^ (t + 3) = 2 ^ (t + 2) * 2 := by rw [pow_succ]
        rw [h2]; ring
      rw [hstep, Nat.mul_add_mod] at hrem1
      have hlt : 2 ^ (t + 2) + 1 < 2 ^ (t + 3) := by
        have h2 : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [pow_succ]; ring
        have hpos : 2 ≤ 2 ^ (t + 2) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt] at hrem1
      have hpos : 1 ≤ 2 ^ (t + 2) := Nat.one_le_pow _ _ (by norm_num)
      omega

/-- The `N / 2` CKKS roots `ζ_0, …, ζ_{N/2 - 1}` are pairwise distinct for `N = 2^k` (`k ≥ 1`). -/
theorem ckksRoot_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun i : Fin (2 ^ (k - 1)) ↦ ckksRoot (2 ^ k) i.val) := by
  intro a b hab
  dsimp only at hab
  wlog hle : a.val ≤ b.val generalizing a b
  · exact (this hab.symm (by omega)).symm
  have hexp1 : Complex.exp (((((5 : ℝ) ^ b.val - (5 : ℝ) ^ a.val) * Real.pi) /
      ((2 ^ k : ℕ) : ℝ) : ℝ) * Complex.I) = 1 := by
    have hdiv : ckksRoot (2 ^ k) b.val / ckksRoot (2 ^ k) a.val = 1 := by
      rw [hab]
      exact div_self (Complex.exp_ne_zero _)
    unfold ckksRoot at hdiv
    rw [← Complex.exp_sub] at hdiv
    convert hdiv using 2
    push_cast
    ring
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have hreal : (((5 : ℝ) ^ b.val - (5 : ℝ) ^ a.val) * Real.pi) / ((2 ^ k : ℕ) : ℝ) =
      (m : ℝ) * (2 * Real.pi) := by
    have hm' : ((((5 : ℝ) ^ b.val - (5 : ℝ) ^ a.val) * Real.pi / ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc, mul_left_comm, mul_comm] using hm
    exact_mod_cast hm'
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hdiff_real : (5 : ℝ) ^ b.val - (5 : ℝ) ^ a.val = (m : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) := by
    have hmul := congrArg (fun x ↦ x * ((2 ^ k : ℕ) : ℝ)) hreal
    simp only [div_mul_cancel₀ _ h2k_pos.ne'] at hmul
    have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    rw [h2]
    have hpi : Real.pi * ((5 : ℝ) ^ b.val - (5 : ℝ) ^ a.val) =
        Real.pi * ((m : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ))) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero hpi
  have hpow_le : (5 : ℕ) ^ a.val ≤ 5 ^ b.val := Nat.pow_le_pow_right (by norm_num) hle
  have hm_nonneg : 0 ≤ m := by
    have hnonneg : (0 : ℝ) ≤ (5 : ℝ) ^ b.val - (5 : ℝ) ^ a.val := by
      have : ((5 ^ a.val : ℕ) : ℝ) ≤ ((5 ^ b.val : ℕ) : ℝ) := by exact_mod_cast hpow_le
      simpa using sub_nonneg.mpr this
    rw [hdiff_real] at hnonneg
    have hpos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have hm_r : (0 : ℝ) ≤ (m : ℝ) := nonneg_of_mul_nonneg_left hnonneg hpos
    exact_mod_cast hm_r
  have hdiff_nat : 5 ^ b.val - 5 ^ a.val = m.toNat * 2 ^ (k + 1) := by
    have h1 : ((5 ^ b.val - 5 ^ a.val : ℕ) : ℝ) = ((m.toNat * 2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpow_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        show (m.toNat : ℝ) = (m : ℝ) by exact_mod_cast Int.toNat_of_nonneg hm_nonneg]
      simpa using hdiff_real
    exact_mod_cast h1
  have hdvd_mul : 2 ^ (k + 1) ∣ 5 ^ a.val * (5 ^ (b.val - a.val) - 1) := by
    have hfac : 5 ^ b.val - 5 ^ a.val = 5 ^ a.val * (5 ^ (b.val - a.val) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hle]
    rw [← hfac, hdiff_nat]
    exact dvd_mul_left _ _
  have hcop : Nat.Coprime (2 ^ (k + 1)) (5 ^ a.val) :=
    (show Nat.Coprime 2 5 by norm_num).pow (k + 1) a.val
  have hdvd_sub : 2 ^ ((k - 1) + 2) ∣ 5 ^ (b.val - a.val) - 1 := by
    rw [show (k - 1) + 2 = k + 1 by omega]
    exact hcop.dvd_of_dvd_mul_left hdvd_mul
  have hdvd_diff : 2 ^ (k - 1) ∣ b.val - a.val :=
    two_pow_dvd_of_two_pow_add_two_dvd_five_pow_sub_one (k - 1) (b.val - a.val) hdvd_sub
  have hlt : b.val - a.val < 2 ^ (k - 1) := by omega
  have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt
  exact Fin.ext (by omega)

/-! ### CKKS `DFT`, `iCoeff`, `Coeff`, and Vandermonde factorization (`main.tex:271-292`) -/

/-- The CKKS Discrete Fourier Transform `DFT : R[X]/(X^N + 1) →ₐ[ℝ] (Fin (N/2) → ℂ)`
sending `p(X)` to `(p(ζ_i))_{i ∈ [N/2]}` (`main.tex:274`). -/
noncomputable def ckksDFT (k : ℕ) (hk : 1 ≤ k) :
    ckksRing ℝ (2 ^ k) →ₐ[ℝ] (Fin (2 ^ (k - 1)) → ℂ) :=
  AlgHom.pi fun i ↦
    AdjoinRoot.liftAlgHom (negacyclicPoly ℝ (2 ^ k)) (Algebra.ofId ℝ ℂ)
      (ckksRoot (2 ^ k) i.val) (by
        simp [negacyclicPoly, ckksRoot_pow_eq_neg_one hk i.val])

/-- The coefficient bijection `iCoeff : R[X]/(X^N + 1) →ₗ[ℝ] (Fin (N/2) → ℂ)` sending
`∑_{j < N} m_j X^j` to `(m_j + √(-1) m_{j + N/2})_{j < N/2}` (`main.tex:280`). -/
noncomputable def ckksICoeff (k : ℕ) :
    ckksRing ℝ (2 ^ k) →ₗ[ℝ] (Fin (2 ^ (k - 1)) → ℂ) where
  toFun p := fun j ↦
    let q := AdjoinRoot.modByMonicHom (negacyclicPoly_monic ℝ (by positivity : 0 < 2 ^ k)) p
    (q.coeff j.val : ℂ) + Complex.I * (q.coeff (j.val + 2 ^ (k - 1)) : ℂ)
  map_add' p₁ p₂ := by
    ext j
    simp only [map_add, Polynomial.coeff_add, Complex.ofReal_add, Pi.add_apply]
    ring
  map_smul' r p := by
    ext j
    simp only [map_smul, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Complex.ofReal_mul,
      RingHom.id_apply, Pi.smul_apply, Complex.real_smul]
    ring

/-- The inverse coefficient map `Coeff : (Fin (N/2) → ℂ) →ₗ[ℝ] R[X]/(X^N + 1)`
(`main.tex:282`). -/
noncomputable def ckksCoeff (k : ℕ) :
    (Fin (2 ^ (k - 1)) → ℂ) →ₗ[ℝ] ckksRing ℝ (2 ^ k) where
  toFun z := AdjoinRoot.mk (negacyclicPoly ℝ (2 ^ k))
    (∑ j : Fin (2 ^ (k - 1)),
      (Polynomial.monomial j.val (z j).re +
        Polynomial.monomial (j.val + 2 ^ (k - 1)) (z j).im))
  map_add' z w := by
    simp only [Pi.add_apply, Complex.add_re, Complex.add_im, map_add,
      add_add_add_comm, Finset.sum_add_distrib]
  map_smul' r z := by
    simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, RingHom.id_apply]
    have hsmul : ∀ j : Fin (2 ^ (k - 1)),
        Polynomial.monomial j.val (r * (z j).re) +
          Polynomial.monomial (j.val + 2 ^ (k - 1)) (r * (z j).im) =
        r • (Polynomial.monomial j.val (z j).re +
          Polynomial.monomial (j.val + 2 ^ (k - 1)) (z j).im) := by
      intro j
      rw [smul_add, Polynomial.smul_monomial, Polynomial.smul_monomial, smul_eq_mul, smul_eq_mul]
    simp_rw [hsmul, ← Finset.smul_sum]
    rw [Polynomial.smul_eq_C_mul, map_mul, AdjoinRoot.mk_C, Algebra.smul_def]
    rfl

private lemma ckksCoeff_poly_natDegree_lt {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 ^ (k - 1)) → ℂ) :
    (∑ j : Fin (2 ^ (k - 1)),
      (Polynomial.monomial j.val (z j).re +
        Polynomial.monomial (j.val + 2 ^ (k - 1)) (z j).im)).degree <
      (negacyclicPoly ℝ (2 ^ k)).degree := by
  have hdeg : (negacyclicPoly ℝ (2 ^ k)).degree = (2 ^ k : ℕ) := by
    rw [Polynomial.degree_eq_natDegree (negacyclicPoly_monic ℝ (by positivity)).ne_zero,
      negacyclicPoly_natDegree]
  rw [hdeg]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe (2 ^ k))]
  intro j _
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · refine (Polynomial.degree_monomial_le j.val _).trans_lt ?_
    exact_mod_cast (show j.val < 2 ^ k by
      have : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  · refine (Polynomial.degree_monomial_le (j.val + 2 ^ (k - 1)) _).trans_lt ?_
    exact_mod_cast (show j.val + 2 ^ (k - 1) < 2 ^ k by
      have : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      omega)

/-- Left inverse: `iCoeff (Coeff z) = z`. -/
theorem ckksICoeff_ckksCoeff {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 ^ (k - 1)) → ℂ) :
    ckksICoeff k (ckksCoeff k z) = z := by
  ext j
  unfold ckksICoeff ckksCoeff
  simp only [LinearMap.coe_mk, AddHom.coe_mk, AdjoinRoot.modByMonicHom_mk]
  rw [(Polynomial.modByMonic_eq_self_iff (negacyclicPoly_monic ℝ (by positivity))).mpr
    (ckksCoeff_poly_natDegree_lt hk z)]
  rw [coeff_finset_sum, coeff_finset_sum]
  simp only [Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
  have h1 : ∀ x : Fin (2 ^ (k - 1)), x.val + 2 ^ (k - 1) ≠ j.val := fun x ↦ by omega
  have h2 : ∀ x : Fin (2 ^ (k - 1)), x.val ≠ j.val + 2 ^ (k - 1) := fun x ↦ by omega
  have h3 : ∀ x : Fin (2 ^ (k - 1)), (x.val = j.val) ↔ x = j := fun x ↦ Fin.ext_iff.symm
  have h4 : ∀ x : Fin (2 ^ (k - 1)), (x.val + 2 ^ (k - 1) = j.val + 2 ^ (k - 1)) ↔ x = j :=
    fun x ↦ ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by rw [h]⟩
  simp only [h1, h2, ↓reduceIte, add_zero, zero_add, h3, h4, Finset.sum_ite_eq',
    Finset.mem_univ]
  have hre : ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j := by
    simpa [mul_comm] using Complex.re_add_im (z j)
  exact hre

/-- Right inverse: `Coeff (iCoeff p) = p`. -/
theorem ckksCoeff_ckksICoeff {k : ℕ} (hk : 1 ≤ k) (p : ckksRing ℝ (2 ^ k)) :
    ckksCoeff k (ckksICoeff k p) = p := by
  set hm := negacyclicPoly_monic ℝ (by positivity : 0 < 2 ^ k)
  set q := AdjoinRoot.modByMonicHom hm p
  have hq_mk : AdjoinRoot.mk (negacyclicPoly ℝ (2 ^ k)) q = p := by
    induction p using AdjoinRoot.induction_on with
    | ih f =>
      change AdjoinRoot.mk (negacyclicPoly ℝ (2 ^ k)) (f %ₘ negacyclicPoly ℝ (2 ^ k)) =
        AdjoinRoot.mk (negacyclicPoly ℝ (2 ^ k)) f
      have hdiv := Polynomial.modByMonic_add_div f (negacyclicPoly ℝ (2 ^ k))
      have hmk := congrArg (AdjoinRoot.mk (negacyclicPoly ℝ (2 ^ k))) hdiv
      simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at hmk
      exact hmk
  have hq_deg : q.natDegree < 2 ^ k ∨ q = 0 := by
    by_cases h0 : q = 0
    · exact Or.inr h0
    · left
      have hdeg := Polynomial.degree_modByMonic_lt
        (AdjoinRoot.modByMonicHom hm p) hm
      have hmod : q %ₘ negacyclicPoly ℝ (2 ^ k) = q := by
        induction p using AdjoinRoot.induction_on with
        | ih f =>
          change (f %ₘ negacyclicPoly ℝ (2 ^ k)) %ₘ negacyclicPoly ℝ (2 ^ k) =
            f %ₘ negacyclicPoly ℝ (2 ^ k)
          exact (Polynomial.modByMonic_eq_self_iff hm).mpr (Polynomial.degree_modByMonic_lt f hm)
      rw [hmod, Polynomial.degree_eq_natDegree h0,
        Polynomial.degree_eq_natDegree hm.ne_zero, negacyclicPoly_natDegree] at hdeg
      exact_mod_cast hdeg
  have hq_eq : (∑ j : Fin (2 ^ (k - 1)),
      (Polynomial.monomial j.val (q.coeff j.val) +
        Polynomial.monomial (j.val + 2 ^ (k - 1)) (q.coeff (j.val + 2 ^ (k - 1))))) = q := by
    ext n
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
    have h2k : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    by_cases hn1 : n < 2 ^ (k - 1)
    · have hright : ∀ j : Fin (2 ^ (k - 1)), j.val + 2 ^ (k - 1) ≠ n := fun j ↦ by omega
      simp only [hright, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single ⟨n, hn1⟩]
      · simp only [↓reduceIte]
      · intro b _ hb
        have : b.val ≠ n := fun h ↦ hb (Fin.ext h)
        simp only [this, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hn2 : n < 2 ^ k
      · have hleft : ∀ j : Fin (2 ^ (k - 1)), j.val ≠ n := fun j ↦ by omega
        simp only [hleft, ↓reduceIte, zero_add]
        have hsub : n - 2 ^ (k - 1) < 2 ^ (k - 1) := by omega
        rw [Finset.sum_eq_single ⟨n - 2 ^ (k - 1), hsub⟩]
        · have heq : n - 2 ^ (k - 1) + 2 ^ (k - 1) = n := by omega
          simp only [heq, ↓reduceIte]
        · intro b _ hb
          have : b.val + 2 ^ (k - 1) ≠ n := fun h ↦ hb (Fin.ext (by dsimp only; omega))
          simp only [this, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hleft : ∀ j : Fin (2 ^ (k - 1)), j.val ≠ n := fun j ↦ by omega
        have hright : ∀ j : Fin (2 ^ (k - 1)), j.val + 2 ^ (k - 1) ≠ n := fun j ↦ by omega
        simp only [hleft, hright, ↓reduceIte, add_zero, Finset.sum_const_zero]
        rcases hq_deg with hlt | h0
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · rw [h0, Polynomial.coeff_zero]
  unfold ckksCoeff ckksICoeff
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self,
    add_zero, Complex.add_im, Complex.mul_im, one_mul, zero_add]
  change AdjoinRoot.mk (negacyclicPoly ℝ (2 ^ k))
    (∑ j : Fin (2 ^ (k - 1)),
      (Polynomial.monomial j.val (q.coeff j.val) +
        Polynomial.monomial (j.val + 2 ^ (k - 1)) (q.coeff (j.val + 2 ^ (k - 1))))) = p
  rw [hq_eq, hq_mk]

/-- `iCoeff` as an `ℝ`-linear equivalence `R[X]/(X^N + 1) ≃ₗ[ℝ] (Fin (N/2) → ℂ)`
(`main.tex:280-283`). -/
noncomputable def ckksICoeffEquiv (k : ℕ) (hk : 1 ≤ k) :
    ckksRing ℝ (2 ^ k) ≃ₗ[ℝ] (Fin (2 ^ (k - 1)) → ℂ) :=
  LinearEquiv.ofLinearMap (ckksICoeff k) (ckksCoeff k)
    (LinearMap.ext fun z ↦ ckksICoeff_ckksCoeff hk z)
    (LinearMap.ext fun p ↦ ckksCoeff_ckksICoeff hk p)

/-- The Vandermonde matrix `V = (ζ_i^j)_{i, j ∈ [N/2]}` relating `DFT` and `iCoeff`
(`main.tex:285`). -/
noncomputable def ckksVandermonde (k : ℕ) :
    Matrix (Fin (2 ^ (k - 1))) (Fin (2 ^ (k - 1))) ℂ :=
  Matrix.vandermonde fun i ↦ ckksRoot (2 ^ k) i.val

/-- **Vandermonde factorization (`main.tex:287`)**: for every `p ∈ R[X]/(X^N + 1)`,
`DFT(p) = V · iCoeff(p)`. -/
theorem ckksDFT_eq_vandermonde_mulVec_ckksICoeff {k : ℕ} (hk : 1 ≤ k)
    (p : ckksRing ℝ (2 ^ k)) :
    ckksDFT k hk p = ckksVandermonde k *ᵥ ckksICoeff k p := by
  have hp := (ckksCoeff_ckksICoeff hk p).symm
  conv_lhs => rw [hp]
  ext i
  unfold ckksDFT ckksCoeff ckksVandermonde
  simp only [AlgHom.pi_apply, LinearMap.coe_mk, AddHom.coe_mk,
    AdjoinRoot.liftAlgHom_mk, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  change (Polynomial.eval₂RingHom (Algebra.ofId ℝ ℂ : ℝ →+* ℂ) (ckksRoot (2 ^ k) i.val))
      (∑ j : Fin (2 ^ (k - 1)),
        (Polynomial.monomial j.val (ckksICoeff k p j).re +
          Polynomial.monomial (j.val + 2 ^ (k - 1)) (ckksICoeff k p j).im)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, pow_add, ckksRoot_pow_half hk i.val]
  set z := ckksICoeff k p j
  change (z.re : ℂ) * ckksRoot (2 ^ k) i.val ^ j.val +
      (z.im : ℂ) * (ckksRoot (2 ^ k) i.val ^ j.val * Complex.I) =
    ckksRoot (2 ^ k) i.val ^ j.val * z
  have hre : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = z := by
    simpa [mul_comm] using Complex.re_add_im z
  calc
    (z.re : ℂ) * ckksRoot (2 ^ k) i.val ^ j.val +
        (z.im : ℂ) * (ckksRoot (2 ^ k) i.val ^ j.val * Complex.I)
        = ckksRoot (2 ^ k) i.val ^ j.val * ((z.re : ℂ) + Complex.I * (z.im : ℂ)) := by ring
    _ = ckksRoot (2 ^ k) i.val ^ j.val * z := by rw [hre]

/-- The Vandermonde matrix `V` is invertible for every `N = 2^k` (`k ≥ 1`). -/
theorem isUnit_det_ckksVandermonde {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (ckksVandermonde k).det := by
  rw [isUnit_iff_ne_zero]
  unfold ckksVandermonde
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (ckksRoot_injective hk)

/-- `DFT` is bijective for every power of two `N = 2^k` (`k ≥ 1`). -/
theorem ckksDFT_bijective {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (ckksDFT k hk) := by
  have hV : Function.Bijective (fun z ↦ ckksVandermonde k *ᵥ z) := by
    have hunit := isUnit_det_ckksVandermonde hk
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(ckksVandermonde k)⁻¹ *ᵥ y, ?_⟩⟩
    · have h1 := congrArg (fun v ↦ (ckksVandermonde k)⁻¹ *ᵥ v) hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1
    · dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hcomp : (ckksDFT k hk : ckksRing ℝ (2 ^ k) → _) =
      (fun z ↦ ckksVandermonde k *ᵥ z) ∘ (ckksICoeffEquiv k hk) := by
    funext p
    exact ckksDFT_eq_vandermonde_mulVec_ckksICoeff hk p
  rw [hcomp]
  exact hV.comp (ckksICoeffEquiv k hk).bijective

/-- `DFT` as an `ℝ`-algebra isomorphism `R[X]/(X^N + 1) ≃ₐ[ℝ] (Fin (N/2) → ℂ)`
(`main.tex:272-276`). -/
noncomputable def ckksDFTEquiv (k : ℕ) (hk : 1 ≤ k) :
    ckksRing ℝ (2 ^ k) ≃ₐ[ℝ] (Fin (2 ^ (k - 1)) → ℂ) :=
  AlgEquiv.ofBijective (ckksDFT k hk) (ckksDFT_bijective hk)

/-- **Inverse Vandermonde formula (`main.tex:291`)**: for every `z ∈ ℂ^{N/2}`,
`iDFT(z) = Coeff(V⁻¹ · z)`. -/
theorem ckksIDFT_eq_ckksCoeff_mulVec_inv {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 ^ (k - 1)) → ℂ) :
    (ckksDFTEquiv k hk).symm z = ckksCoeff k ((ckksVandermonde k)⁻¹ *ᵥ z) := by
  apply (ckksDFTEquiv k hk).injective
  rw [AlgEquiv.apply_symm_apply]
  symm
  change ckksDFT k hk (ckksCoeff k ((ckksVandermonde k)⁻¹ *ᵥ z)) = z
  rw [ckksDFT_eq_vandermonde_mulVec_ckksICoeff hk, ckksICoeff_ckksCoeff hk,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_ckksVandermonde hk),
    Matrix.one_mulVec]

/-- **Non-multiplicativity of `iCoeff` (`main.tex:283`)**: for `N = 2^k ≥ 4`, `iCoeff` is not a
ring homomorphism (it does not preserve multiplication). -/
theorem ckksICoeff_not_mul {k : ℕ} (hk : 2 ≤ k) :
    ∃ p q : ckksRing ℝ (2 ^ k),
      ckksICoeff k (p * q) ≠ ckksICoeff k p * ckksICoeff k q := by
  have h1lt : 1 < 2 ^ (k - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2lt : 2 < 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  let x : ckksRing ℝ (2 ^ k) := AdjoinRoot.root (negacyclicPoly ℝ (2 ^ k))
  refine ⟨x, x, ?_⟩
  intro heq
  have hcoord := congrFun heq ⟨1, h1lt⟩
  have hx : ckksICoeff k x ⟨1, h1lt⟩ = 1 := by
    unfold ckksICoeff x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AdjoinRoot.root, AdjoinRoot.modByMonicHom_mk]
    have hdeg : (Polynomial.X : ℝ[X]).degree < (negacyclicPoly ℝ (2 ^ k)).degree := by
      rw [Polynomial.degree_X,
        Polynomial.degree_eq_natDegree (negacyclicPoly_monic ℝ (by positivity)).ne_zero,
        negacyclicPoly_natDegree]
      exact_mod_cast (by omega : 1 < 2 ^ k)
    rw [(Polynomial.modByMonic_eq_self_iff (negacyclicPoly_monic ℝ (by positivity))).mpr hdeg,
      Polynomial.coeff_X, Polynomial.coeff_X]
    have hne : (1 : ℕ) ≠ 1 + 2 ^ (k - 1) := by omega
    simp only [↓reduceIte, hne, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero]
  have hx2 : ckksICoeff k (x * x) ⟨1, h1lt⟩ = 0 := by
    unfold ckksICoeff x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AdjoinRoot.root, ← map_mul,
      AdjoinRoot.modByMonicHom_mk]
    have hdeg : ((Polynomial.X : ℝ[X]) * Polynomial.X).degree <
        (negacyclicPoly ℝ (2 ^ k)).degree := by
      rw [← sq, Polynomial.degree_X_pow,
        Polynomial.degree_eq_natDegree (negacyclicPoly_monic ℝ (by positivity)).ne_zero,
        negacyclicPoly_natDegree]
      exact_mod_cast h2lt
    rw [(Polynomial.modByMonic_eq_self_iff (negacyclicPoly_monic ℝ (by positivity))).mpr hdeg,
      ← sq, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    have hne1 : (1 : ℕ) ≠ 2 := by omega
    have hne2 : 1 + 2 ^ (k - 1) ≠ 2 := by omega
    simp [hne1, hne2]
  rw [hx2, Pi.mul_apply, hx] at hcoord
  norm_num at hcoord

/-! ### CKKS Encoding, Decoding, and Error Amplification (`main.tex:293-330`) -/

/-- Coefficientwise rounding error `δ_Ecd(i) = x_i - ⌈x_i⌋` (`main.tex:301`). -/
noncomputable def ckksRoundError {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i - (round (x i) : ℝ)

/-- **Encoding rounding bound (`main.tex:329`)**: `|δ_Ecd(i)| ≤ 0.5` for every coefficient. -/
theorem ckksRoundError_abs_le_half {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |ckksRoundError x i| ≤ 1 / 2 :=
  abs_sub_round (x i)

/-- CKKS decoding map `Dcd(m) = f⁻¹(Δ⁻¹ m)` for an `ℝ`-linear encoding bijection `f`
(`main.tex:309`). -/
noncomputable def ckksDcd {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (f : V ≃ₗ[ℝ] E) (Δ : ℝ) (m : E) : V :=
  f.symm (Δ⁻¹ • m)

/-- **Linear error amplification identity (`main.tex:316-323`)**: for any `ℝ`-linear bijection
`f : V ≃ₗ[ℝ] E` and scaling factor `Δ`, perturbing `Δ f(z)` by `e` shifts `Dcd` by
`Δ⁻¹ f⁻¹(e)`. -/
theorem ckksDcd_perturb_sub {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (f : V ≃ₗ[ℝ] E) (Δ : ℝ) (z : V) (e : E) :
    ckksDcd f Δ (Δ • f z + e) - ckksDcd f Δ (Δ • f z) = Δ⁻¹ • f.symm e := by
  unfold ckksDcd
  rw [smul_add, map_add, add_sub_cancel_left, map_smul]

/-- Exact round-trip decoding of an unperturbed scaled encoding (`Δ ≠ 0`). -/
theorem ckksDcd_scale_eq {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (f : V ≃ₗ[ℝ] E) {Δ : ℝ} (hΔ : Δ ≠ 0) (z : V) :
    ckksDcd f Δ (Δ • f z) = z := by
  unfold ckksDcd
  rw [smul_smul, inv_mul_cancel₀ hΔ, one_smul, LinearEquiv.symm_apply_apply]

/-! ### Appendix A.6: Ring Packing (`main.tex:419-455`) -/

/-- The noise-free ring-degree embedding `ι : R[X]/(X^M + 1) →+* R[X]/(X^{2M} + 1)` sending
`1 ↦ 1`, `X ↦ X^2` (`main.tex:425`). -/
noncomputable def ringEmbed (R : Type*) [CommRing R] (M : ℕ) :
    ckksRing R M →+* ckksRing R (2 * M) :=
  AdjoinRoot.lift (AdjoinRoot.of (negacyclicPoly R (2 * M)))
    (AdjoinRoot.root (negacyclicPoly R (2 * M)) ^ 2) (by
      have hroot :
          AdjoinRoot.root (negacyclicPoly R (2 * M)) ^ (2 * M) + 1 = 0 := by
        have h := AdjoinRoot.eval₂_root (negacyclicPoly R (2 * M))
        change Polynomial.eval₂ (AdjoinRoot.of (negacyclicPoly R (2 * M)))
          (AdjoinRoot.root (negacyclicPoly R (2 * M))) (Polynomial.X ^ (2 * M) + 1) = 0 at h
        rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
        exact h
      change Polynomial.eval₂ (AdjoinRoot.of (negacyclicPoly R (2 * M)))
        (AdjoinRoot.root (negacyclicPoly R (2 * M)) ^ 2) (Polynomial.X ^ M + 1) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, ← pow_mul]
      exact hroot)

/-- **Noise-free ring-degree embedding (`main.tex:430-433`)**: if `a s + b = m` in
`R_{N/2, Q}`, then `ι(a) ι(s) + ι(b) = ι(m)` in `R_{N, Q}`. -/
theorem ringEmbed_ciphertext_eq {R : Type*} [CommRing R] {M : ℕ}
    {a s b m : ckksRing R M} (h : a * s + b = m) :
    ringEmbed R M a * ringEmbed R M s + ringEmbed R M b = ringEmbed R M m := by
  rw [← map_mul, ← map_add, h]

/-- **Ring-packing ciphertext identity (`main.tex:449-451`)**: multiplying by `1 - X^{M+1}`
in `R_{2M, Q}` preserves the RLWE decryption relation without additional error. -/
theorem ringPack_ciphertext_eq {R : Type*} [CommRing R] {M : ℕ}
    {a s b m : ckksRing R M} (h : a * s + b = m) :
    let xShift : ckksRing R (2 * M) := AdjoinRoot.root (negacyclicPoly R (2 * M)) ^ (M + 1)
    (ringEmbed R M a - xShift * ringEmbed R M a) * ringEmbed R M s +
        (ringEmbed R M b - xShift * ringEmbed R M b) =
      ringEmbed R M m - xShift * ringEmbed R M m := by
  intro xShift
  calc
    (ringEmbed R M a - xShift * ringEmbed R M a) * ringEmbed R M s +
        (ringEmbed R M b - xShift * ringEmbed R M b)
        = (ringEmbed R M a * ringEmbed R M s + ringEmbed R M b) -
            xShift * (ringEmbed R M a * ringEmbed R M s + ringEmbed R M b) := by ring
    _ = ringEmbed R M m - xShift * ringEmbed R M m := by rw [ringEmbed_ciphertext_eq h]

/-- **Exact coefficient concentration for real bootstrapping + `EvalExp` (`main.tex:452-455`)**:
for `N = 4K` (`K > 0`, so `M = N / 2 = 2K`), packing `m = ∑_{j < 2K} c_j X^j ∈ R_{2K}` via
`ι(m) - X^{2K + 1} ι(m) ∈ R_{4K}` places all `2K` coefficients of `m` into the first `2K`
coefficients: `c_t` at even index `2t` and `c_{t + K}` at odd index `2t + 1` (`0 ≤ t < K`). -/
theorem ringPack_first_half_coeffs {R : Type*} [CommRing R] [Nontrivial R] {K : ℕ} (hK : 0 < K)
    (c : Fin (2 * K) → R) :
    let m : ckksRing R (2 * K) :=
      AdjoinRoot.mk (negacyclicPoly R (2 * K))
        (∑ j : Fin (2 * K), Polynomial.monomial j.val (c j))
    let xShift : ckksRing R (2 * (2 * K)) :=
      AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 1)
    let packed : R[X] :=
      AdjoinRoot.modByMonicHom (negacyclicPoly_monic R (by positivity : 0 < 2 * (2 * K)))
        (ringEmbed R (2 * K) m - xShift * ringEmbed R (2 * K) m)
    ∀ t : Fin K,
      packed.coeff (2 * t.val) = c ⟨t.val, by omega⟩ ∧
      packed.coeff (2 * t.val + 1) = c ⟨t.val + K, by omega⟩ := by
  intro m xShift packed t
  set target : R[X] :=
    ∑ s : Fin K,
      (Polynomial.monomial (2 * s.val) (c ⟨s.val, by omega⟩) +
       Polynomial.monomial (2 * s.val + 1) (c ⟨s.val + K, by omega⟩) +
       Polynomial.monomial (2 * K + 2 * s.val) (c ⟨s.val + K, by omega⟩) -
       Polynomial.monomial (2 * K + 2 * s.val + 1) (c ⟨s.val, by omega⟩))
  have htarget_deg : target.degree < (negacyclicPoly R (2 * (2 * K))).degree := by
    rw [Polynomial.degree_eq_natDegree (negacyclicPoly_monic R (by positivity)).ne_zero,
      negacyclicPoly_natDegree]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * (2 * K)))).mpr fun s _ ↦ ?_
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact (Polynomial.degree_monomial_le _ _).trans_lt
            (WithBot.coe_lt_coe.mpr (by omega : 2 * s.val < 2 * (2 * K)))
        · exact (Polynomial.degree_monomial_le _ _).trans_lt
            (WithBot.coe_lt_coe.mpr (by omega : 2 * s.val + 1 < 2 * (2 * K)))
      · exact (Polynomial.degree_monomial_le _ _).trans_lt
          (WithBot.coe_lt_coe.mpr (by omega : 2 * K + 2 * s.val < 2 * (2 * K)))
    · exact (Polynomial.degree_monomial_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (by omega : 2 * K + 2 * s.val + 1 < 2 * (2 * K)))
  have hroot_pow : AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * (2 * K)) = -1 := by
    have h0 : AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * (2 * K)) + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root (negacyclicPoly R (2 * (2 * K)))
      change Polynomial.eval₂ (AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))))
        (AdjoinRoot.root (negacyclicPoly R (2 * (2 * K)))) (Polynomial.X ^ (2 * (2 * K)) + 1) = 0
        at h
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
      exact h
    exact eq_neg_of_add_eq_zero_left h0
  have hmk_eq : ringEmbed R (2 * K) m - xShift * ringEmbed R (2 * K) m =
      AdjoinRoot.mk (negacyclicPoly R (2 * (2 * K))) target := by
    set Xr : ckksRing R (2 * (2 * K)) := AdjoinRoot.root (negacyclicPoly R (2 * (2 * K)))
    have hιm : ringEmbed R (2 * K) m =
        ∑ j : Fin (2 * K),
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c j) * Xr ^ (2 * j.val) := by
      unfold ringEmbed m
      rw [AdjoinRoot.lift_mk]
      change (Polynomial.eval₂RingHom (AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))))
          (Xr ^ 2)) (∑ j : Fin (2 * K), Polynomial.monomial j.val (c j)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, ← pow_mul]
    have hsplit_sum :
        (∑ j : Fin (2 * K),
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c j) * Xr ^ (2 * j.val)) =
        (∑ s : Fin K,
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) * Xr ^ (2 * s.val)) +
        (∑ s : Fin K,
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
            Xr ^ (2 * K + 2 * s.val)) := by
      have h2K : 2 * K = K + K := by omega
      have hL :
          (∑ j : Fin (2 * K),
            AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c j) * Xr ^ (2 * j.val)) =
          ∑ n ∈ Finset.range (2 * K),
            if hn : n < 2 * K then
              AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨n, hn⟩) * Xr ^ (2 * n)
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun n ↦
          if hn : n < 2 * K then
            AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨n, hn⟩) * Xr ^ (2 * n)
          else 0)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.isLt]
      have hR1 :
          (∑ s : Fin K,
            AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) *
              Xr ^ (2 * s.val)) =
          ∑ n ∈ Finset.range K,
            if hn : n < 2 * K then
              AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨n, hn⟩) * Xr ^ (2 * n)
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun n ↦
          if hn : n < 2 * K then
            AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨n, hn⟩) * Xr ^ (2 * n)
          else 0)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : s.val < 2 * K := by omega
        simp [hs]
      have hR2 :
          (∑ s : Fin K,
            AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
              Xr ^ (2 * K + 2 * s.val)) =
          ∑ n ∈ Finset.range K,
            if hn : K + n < 2 * K then
              AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨K + n, hn⟩) * Xr ^ (2 * (K + n))
            else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun n ↦
          if hn : K + n < 2 * K then
            AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨K + n, hn⟩) * Xr ^ (2 * (K + n))
          else 0)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : K + s.val < 2 * K := by omega
        have hmul : 2 * (K + s.val) = 2 * K + 2 * s.val := by omega
        simp only [hs, ↓reduceDIte, hmul]
        have hidx : (⟨s.val + K, by omega⟩ : Fin (2 * K)) = ⟨K + s.val, hs⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
      rw [hL, hR1, hR2]
      conv_lhs => enter [1]; rw [h2K]
      rw [Finset.sum_range_add]
    rw [hιm, hsplit_sum, mul_add]
    have hshift1 :
        xShift * (∑ s : Fin K,
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) *
            Xr ^ (2 * s.val)) =
        ∑ s : Fin K,
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) *
            Xr ^ (2 * K + 2 * s.val + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [xShift, Xr]
      have hexp : (2 * K + 1) + 2 * s.val = 2 * K + 2 * s.val + 1 := by omega
      calc
        AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 1) *
            (AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) *
              AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * s.val))
            = AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) *
                (AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 1) *
                  AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * s.val)) := by ring
        _ = AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) *
              AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 2 * s.val + 1) := by
            rw [← pow_add, hexp]
    have hshift2 :
        xShift * (∑ s : Fin K,
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
            Xr ^ (2 * K + 2 * s.val)) =
        -(∑ s : Fin K,
          AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
            Xr ^ (2 * s.val + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [xShift, Xr]
      have hexp : (2 * K + 1) + (2 * K + 2 * s.val) = 2 * (2 * K) + (2 * s.val + 1) := by omega
      calc
        AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 1) *
            (AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
              AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 2 * s.val))
            = AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
                (AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 1) *
                  AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * K + 2 * s.val)) := by
              ring
        _ = AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
              (AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * (2 * K)) *
                AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * s.val + 1)) := by
            rw [← pow_add, hexp, pow_add]
        _ = -(AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
              AdjoinRoot.root (negacyclicPoly R (2 * (2 * K))) ^ (2 * s.val + 1)) := by
            rw [hroot_pow]; ring
    rw [hshift1, hshift2]
    have htarget_mk : AdjoinRoot.mk (negacyclicPoly R (2 * (2 * K))) target =
        ∑ s : Fin K,
          (AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) * Xr ^ (2 * s.val) +
           AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
             Xr ^ (2 * s.val + 1) +
           AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val + K, by omega⟩) *
             Xr ^ (2 * K + 2 * s.val) -
           AdjoinRoot.of (negacyclicPoly R (2 * (2 * K))) (c ⟨s.val, by omega⟩) *
             Xr ^ (2 * K + 2 * s.val + 1)) := by
      dsimp only [target]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [map_sub, map_add, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
    rw [htarget_mk]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  have hpacked_eq : packed = target := by
    dsimp only [packed]
    rw [hmk_eq, AdjoinRoot.modByMonicHom_mk]
    exact (Polynomial.modByMonic_eq_self_iff (negacyclicPoly_monic R (by positivity))).mpr
      htarget_deg
  rw [hpacked_eq]
  dsimp only [target]
  constructor
  · rw [coeff_finset_sum]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
    have h1 : ∀ s : Fin K, 2 * s.val + 1 ≠ 2 * t.val := fun s ↦ by omega
    have h2 : ∀ s : Fin K, 2 * K + 2 * s.val ≠ 2 * t.val := fun s ↦ by omega
    have h3 : ∀ s : Fin K, 2 * K + 2 * s.val + 1 ≠ 2 * t.val := fun s ↦ by omega
    have h0 : ∀ s : Fin K, (2 * s.val = 2 * t.val) ↔ s = t :=
      fun s ↦ ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by rw [h]⟩
    simp only [h1, h2, h3, h0, ↓reduceIte, add_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ]
  · rw [coeff_finset_sum]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
    have h0 : ∀ s : Fin K, 2 * s.val ≠ 2 * t.val + 1 := fun s ↦ by omega
    have h2 : ∀ s : Fin K, 2 * K + 2 * s.val ≠ 2 * t.val + 1 := fun s ↦ by omega
    have h3 : ∀ s : Fin K, 2 * K + 2 * s.val + 1 ≠ 2 * t.val + 1 := fun s ↦ by omega
    have h1 : ∀ s : Fin K, (2 * s.val + 1 = 2 * t.val + 1) ↔ s = t :=
      fun s ↦ ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by rw [h]⟩
    simp only [h0, h1, h2, h3, ↓reduceIte, zero_add, add_zero, sub_zero, Finset.sum_ite_eq',
      Finset.mem_univ]

/-! ### Appendix E: Strided Sparse Packing Layout (`main.tex:1230-1242`) -/

/-- Bijection `Fin paddedDim × Fin batchSize ≃ Fin (paddedDim * batchSize)` realizing the
strided slot addressing `(j, b) ↦ batchSize * j + b` (`main.tex:1236`). -/
def stridedSlotEquiv (paddedDim batchSize : ℕ) :
    Fin paddedDim × Fin batchSize ≃ Fin (paddedDim * batchSize) :=
  finProdFinEquiv

/-- Strided sparse packing of `batchSize` embedding vectors of dimension `embDim` into
`paddedDim * batchSize` CKKS slots, zero-padded for `embDim ≤ j < paddedDim`
(`main.tex:1236-1240`). -/
def stridedSparsePack {embDim paddedDim batchSize : ℕ}
    (v : Fin batchSize → Fin embDim → ℝ) : Fin (paddedDim * batchSize) → ℝ :=
  fun slot ↦
    let jb := (stridedSlotEquiv paddedDim batchSize).symm slot
    if hj : jb.1.val < embDim then v jb.2 ⟨jb.1.val, hj⟩ else 0

/-- Exact slot-index formula: `(stridedSlotEquiv paddedDim batchSize (j, b)).val` equals
`batchSize * j + b`. -/
theorem stridedSlotEquiv_val {paddedDim batchSize : ℕ}
    (j : Fin paddedDim) (b : Fin batchSize) :
    (stridedSlotEquiv paddedDim batchSize (j, b)).val = batchSize * j.val + b.val := by
  simp only [stridedSlotEquiv, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-- Active embedding entries are recovered without collision at slot `batchSize * j + b`
for `0 ≤ j < embDim` (`main.tex:1238`). -/
theorem stridedSparsePack_apply_lt {embDim paddedDim batchSize : ℕ}
    (v : Fin batchSize → Fin embDim → ℝ)
    (j : Fin paddedDim) (b : Fin batchSize) (hj : j.val < embDim) :
    stridedSparsePack v (stridedSlotEquiv paddedDim batchSize (j, b)) = v b ⟨j.val, hj⟩ := by
  unfold stridedSparsePack
  simp [hj]

/-- Padded coordinates `embDim ≤ j < paddedDim` map to `0` (`main.tex:1239`). -/
theorem stridedSparsePack_apply_ge {embDim paddedDim batchSize : ℕ}
    (v : Fin batchSize → Fin embDim → ℝ)
    (j : Fin paddedDim) (b : Fin batchSize) (hj : embDim ≤ j.val) :
    stridedSparsePack v (stridedSlotEquiv paddedDim batchSize (j, b)) = 0 := by
  unfold stridedSparsePack
  have hnot : ¬ j.val < embDim := Nat.not_lt.mpr hj
  simp [hnot]

/-- Concrete Appendix E instantiation (`main.tex:1230-1242`): GloVe-300d padded to `512`
coordinates packs `128` queried tokens bijectively into `2^16 = 65536` CKKS slots. -/
theorem glove300_strided_capacity : 512 * 128 = 2 ^ 16 := by
  norm_num

end Papers.arxiv_2606_03191
