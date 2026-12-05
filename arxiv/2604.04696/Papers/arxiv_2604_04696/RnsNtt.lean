module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyesung Ji, Hyunah Yu, Jongmin Kim, Wonseok
   Choi, G. Edward Suh, Jung Ho Ahn, "GPIR: Enabling Practical Private Information Retrieval
   with GPUs", arXiv:2604.04696, https://arxiv.org/abs/2604.04696, DOI:
   https://doi.org/10.1145/3797905.3807844. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.DFT
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
public import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# RNS and Negacyclic NTT Ring Isomorphisms for GPIR

Formalizes the Residue Number System (RNS) decomposition and negacyclic Number-Theoretic
Transform (NTT) algebraic backbone of `arXiv:2604.04696` (*"GPIR: Enabling Practical Private
Information Retrieval with GPUs"*, Section 2.2 `main.tex:247-250`, Section 2.4
`main.tex:313-326`, Section 2.5 `main.tex:353-355`, and Section 6 `main.tex:726-728`), built on
canonical `Cslib.Negacyclic`, `Cslib.dft`, `IsPrincipalRoot`, and `ZMod.prodEquivPi` carriers
under standard Lean axioms.

## Main definitions

- `negacyclicMap` / `negacyclicMapEquiv`: functorial coefficient-wise ring homomorphism and
  ring equivalence on `Cslib.Negacyclic R N`.
- `negacyclicPiEquiv`: canonical isomorphism `Cslib.Negacyclic (∀ r, R r) N ≃+* ∀ r,
  Cslib.Negacyclic (R r) N`.
- `rnsPolyEquiv`: RNS ring isomorphism `Cslib.Negacyclic (ZMod (∏ r, q r)) N ≃+*
  ∀ r, Cslib.Negacyclic (ZMod (q r)) N` for pairwise coprime moduli `q` (specializing to
  `Fin 4`, `Q = q₀ q₁ q₂ q₃` in `main.tex:318`).
- `negacyclicNTT` / `negacyclicINTT` / `negacyclicNTTEquiv`: forward and inverse negacyclic
  NTT via twisted `Cslib.dft`, forming a ring isomorphism
  `Cslib.Negacyclic R N ≃+* (Fin N → R)`.
- `rnsNTTEquiv`: combined RNS-NTT ring isomorphism mapping polynomials in
  `Cslib.Negacyclic (ZMod (∏ r, q r)) N` to point-wise vectors in `∀ r, Fin N → ZMod (q r)`.

## Main results

- `negacyclicNTT_mul`: exact negacyclic convolution theorem
  `NTT(a * b) = NTT(a) ⊙ NTT(b)` (`main.tex:325`).
- `negacyclicINTT_negacyclicNTT` / `negacyclicNTT_negacyclicINTT`: exact forward/inverse NTT
  round-trip identities (`main.tex:353-355`).
- `negacyclicNTTEquivTwoPow`: power-of-two (`N = 2 ^ (k + 1)`) NTT ring isomorphism
  requiring only `ψ ^ (2 ^ (k + 1)) = -1` and an inverse of `2 ^ (k + 1)`.
- `rnsNTTEquiv_add` / `rnsNTTEquiv_mul`: polynomial addition and multiplication reduce to
  point-wise limb operations across all `|ι| * N` (specifically `4N`) points (`main.tex:249,323`).
- `rns_storage_overhead_four_limbs` / `rns_storage_concrete_4096`: exact `4×` RNS storage
  overhead (64 KiB vs. 16 KiB for `N = 2¹²`, `P = 2³²`, `main.tex:726-728`).
- `rnsNTTEquiv_nonvacuity_witness`: concrete non-degenerate `4`-limb, `N = 4` witness over
  `q = ![17, 41, 73, 89]` (`Q = 4,528,409`).
-/

public section

namespace Papers.arxiv_2604_04696

open Finset

/-! ### Functoriality and RNS Decomposition on `Cslib.Negacyclic` -/

section NegacyclicRNS

/-- Coefficient-wise ring homomorphism on `Cslib.Negacyclic` induced by `f : R →+* S`. -/
def negacyclicMap {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) :
    Cslib.Negacyclic R N →+* Cslib.Negacyclic S N where
  toFun a := Cslib.Negacyclic.ofCoeffs (f ∘ a.coeffs)
  map_one' := by
    ext i
    simp only [Function.comp_apply, Cslib.Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    ext i
    simp only [Cslib.Negacyclic.coeffs_mul, Function.comp_apply]
    exact congrFun (Cslib.map_negacyclicMul f a.coeffs b.coeffs) i
  map_zero' := by
    ext i
    simp only [Function.comp_apply, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply, map_zero]
  map_add' a b := by
    ext i
    simp only [Function.comp_apply, Cslib.Negacyclic.coeffs_add, Pi.add_apply, map_add]

/-- Coefficient formula for `negacyclicMap`. -/
@[simp] theorem negacyclicMap_coeffs {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (a : Cslib.Negacyclic R N) (i : Fin N) :
    (negacyclicMap f a).coeffs i = f (a.coeffs i) := by
  rfl

/-- Coefficient-wise ring equivalence on `Cslib.Negacyclic` induced by `e : R ≃+* S`. -/
def negacyclicMapEquiv {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (e : R ≃+* S) :
    Cslib.Negacyclic R N ≃+* Cslib.Negacyclic S N where
  toFun := negacyclicMap e.toRingHom
  invFun := negacyclicMap e.symm.toRingHom
  left_inv a := by
    ext i
    simp only [negacyclicMap_coeffs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  right_inv b := by
    ext i
    simp only [negacyclicMap_coeffs, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  map_mul' a b := map_mul (negacyclicMap e.toRingHom) a b
  map_add' a b := map_add (negacyclicMap e.toRingHom) a b

/-- Coefficient formula for `negacyclicMapEquiv`. -/
@[simp] theorem negacyclicMapEquiv_coeffs {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (e : R ≃+* S) (a : Cslib.Negacyclic R N) (i : Fin N) :
    (negacyclicMapEquiv e a).coeffs i = e (a.coeffs i) := by
  rfl

/-- Coefficient formula for `(negacyclicMapEquiv e).symm`. -/
@[simp] theorem negacyclicMapEquiv_symm_coeffs {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (e : R ≃+* S) (a : Cslib.Negacyclic S N) (i : Fin N) :
    ((negacyclicMapEquiv e).symm a).coeffs i = e.symm (a.coeffs i) := by
  rfl

/-- Canonical ring equivalence splitting a negacyclic polynomial over a product ring into a
product of limb-wise negacyclic polynomials. -/
def negacyclicPiEquiv {ι : Type*} {R : ι → Type*} [∀ r, CommRing (R r)] (N : ℕ) :
    Cslib.Negacyclic (∀ r, R r) N ≃+* (∀ r, Cslib.Negacyclic (R r) N) where
  toFun a r := Cslib.Negacyclic.ofCoeffs fun i ↦ a.coeffs i r
  invFun f := Cslib.Negacyclic.ofCoeffs fun i r ↦ (f r).coeffs i
  left_inv a := by
    ext i r
    rfl
  right_inv f := by
    funext r
    ext i
    rfl
  map_mul' a b := by
    funext r
    ext i
    have h := congrFun (Cslib.map_negacyclicMul (Pi.evalRingHom R r) a.coeffs b.coeffs) i
    exact h
  map_add' a b := by
    funext r
    ext i
    rfl

/-- Coefficient formula for `negacyclicPiEquiv`. -/
@[simp] theorem negacyclicPiEquiv_apply_coeffs {ι : Type*} {R : ι → Type*}
    [∀ r, CommRing (R r)] {N : ℕ} (a : Cslib.Negacyclic (∀ r, R r) N) (r : ι) (i : Fin N) :
    (negacyclicPiEquiv N a r).coeffs i = a.coeffs i r := by
  rfl

/-- Coefficient formula for `(negacyclicPiEquiv N).symm`. -/
@[simp] theorem negacyclicPiEquiv_symm_coeffs {ι : Type*} {R : ι → Type*}
    [∀ r, CommRing (R r)] {N : ℕ} (f : ∀ r, Cslib.Negacyclic (R r) N) (i : Fin N) (r : ι) :
    ((negacyclicPiEquiv N).symm f).coeffs i r = (f r).coeffs i := by
  rfl

/-- Residue Number System (RNS) ring isomorphism for negacyclic polynomials (`main.tex:316-323`):
for pairwise coprime moduli `q : ι → ℕ` with product `Q = ∏ r, q r`, reduction modulo each `q r`
is a ring isomorphism from `R_Q = (ZMod Q)[X] / (X^N + 1)` onto the product of limbs
`∀ r, (ZMod (q r))[X] / (X^N + 1)`. -/
noncomputable def rnsPolyEquiv {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) (N : ℕ) :
    Cslib.Negacyclic (ZMod (∏ r, q r)) N ≃+* (∀ r, Cslib.Negacyclic (ZMod (q r)) N) :=
  (negacyclicMapEquiv (ZMod.prodEquivPi q hcop)).trans (negacyclicPiEquiv N)

/-- Each limb `r` of `rnsPolyEquiv` reduces the coefficients of `a` modulo `q r`. -/
@[simp] theorem rnsPolyEquiv_apply_coeffs {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (hcop : Pairwise (Function.onFun Nat.Coprime q)) {N : ℕ}
    (a : Cslib.Negacyclic (ZMod (∏ r, q r)) N) (r : ι) (i : Fin N) :
    (rnsPolyEquiv q hcop N a r).coeffs i =
      ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ r)) (ZMod (q r)) (a.coeffs i) := by
  simp only [rnsPolyEquiv, RingEquiv.trans_apply, negacyclicPiEquiv_apply_coeffs,
    negacyclicMapEquiv_coeffs, ZMod.prodEquivPi_apply]

/-- Four-limb RNS storage overhead (`main.tex:726-728`): storing `L = 4` limbs of `N` words of
width `w` bits versus plaintext density `N * w` bits incurs an exact `4×` storage expansion. -/
theorem rns_storage_overhead_four_limbs (N w : ℕ) :
    4 * N * w = 4 * (N * w) := by
  ring

/-- Concrete OnionPIRv2 RNS storage calculation (`main.tex:463,726-728`): for `N = 2¹²` and
32-bit words (`4` bytes), a single RNS polynomial occupies `65,536` bytes (`64 KiB`) while a
plaintext polynomial with modulus `P = 2³²` holds `16,384` bytes (`16 KiB`), a `4×` factor. -/
theorem rns_storage_concrete_4096 :
    4 * 2 ^ 12 * 4 = 64 * 1024 ∧ 2 ^ 12 * 4 = 16 * 1024 ∧ 64 * 1024 = 4 * (16 * 1024) := by
  norm_num

end NegacyclicRNS

/-! ### Negacyclic NTT Ring Isomorphism -/

section NegacyclicNTT

variable {R : Type*} [CommRing R]

/-- Forward negacyclic NTT (`main.tex:248-250,324-326`): twists the coefficient vector of
`a : Cslib.Negacyclic R N` by powers of a `2N`-th root `ψ` (with `ψ ^ N = -1`) and applies
`Cslib.dft (ψ ^ 2)`, evaluating `a(X)` at the odd powers `ψ ^ (2 * j + 1)`. -/
def negacyclicNTT {N : ℕ} (ψ : R) (a : Cslib.Negacyclic R N) (j : Fin N) : R :=
  Cslib.dft (ψ ^ 2) (fun i : Fin N ↦ a.coeffs i * ψ ^ (i : ℕ)) j

/-- Explicit evaluation formula for `negacyclicNTT`:
`negacyclicNTT ψ a j = ∑ i : Fin N, a.coeffs i * ψ ^ ((i : ℕ) * (2 * (j : ℕ) + 1))`. -/
theorem negacyclicNTT_eq_sum {N : ℕ} (ψ : R) (a : Cslib.Negacyclic R N) (j : Fin N) :
    negacyclicNTT ψ a j = ∑ i : Fin N, a.coeffs i * ψ ^ ((i : ℕ) * (2 * (j : ℕ) + 1)) := by
  simp only [negacyclicNTT, Cslib.dft]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  ring

private theorem fin_sub_val_ite {N : ℕ} (k j : Fin N) :
    ((k - j : Fin N) : ℕ) = if j.val ≤ k.val then k.val - j.val else N + k.val - j.val := by
  rw [Fin.val_sub]
  split_ifs with h
  · have h1 : N - j.val + k.val = (k.val - j.val) + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hlt : N - j.val + k.val < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Twisting by `ψ ^ i` (with `ψ ^ N = -1`) turns `Cslib.negacyclicMul` into
`Cslib.cyclicConv`. -/
theorem twist_negacyclicMul_eq_cyclicConv {N : ℕ} {ψ : R} (hψ : ψ ^ N = -1)
    (a b : Fin N → R) (k : Fin N) :
    Cslib.negacyclicMul a b k * ψ ^ (k : ℕ) =
      Cslib.cyclicConv (fun i ↦ b i * ψ ^ (i : ℕ)) (fun i ↦ a i * ψ ^ (i : ℕ)) k := by
  simp only [Cslib.negacyclicMul, Matrix.mulVec, dotProduct, Cslib.rotMatrix, Matrix.of_apply,
    Cslib.cyclicConv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · have hsub : (⟨k.val - j.val, by omega⟩ : Fin N) = k - j :=
      Fin.ext (by simp only [fin_sub_val_ite, h, ↓reduceIte])
    have hk : (k : ℕ) = (k - j : Fin N).val + j.val := by
      simp only [fin_sub_val_ite, h, ↓reduceIte]; omega
    rw [hsub, hk, pow_add]
    ring
  · have hsub : (⟨N + k.val - j.val, by omega⟩ : Fin N) = k - j :=
      Fin.ext (by simp only [fin_sub_val_ite, h, ↓reduceIte])
    have hpow : ψ ^ ((k - j : Fin N).val + j.val) = -ψ ^ (k : ℕ) := by
      have hsum : (k - j : Fin N).val + j.val = N + k.val := by
        simp only [fin_sub_val_ite, h, ↓reduceIte]; omega
      rw [hsum, pow_add, hψ, neg_one_mul]
    rw [hsub]
    calc
      -a (k - j) * b j * ψ ^ (k : ℕ) = b j * a (k - j) * (-ψ ^ (k : ℕ)) := by ring
      _ = b j * a (k - j) * ψ ^ ((k - j : Fin N).val + j.val) := by rw [hpow]
      _ = b j * ψ ^ (j : ℕ) * (a (k - j) * ψ ^ (k - j : Fin N).val) := by
        rw [pow_add]; ring

/-- Negacyclic NTT preserves addition point-wise (`main.tex:249,323`). -/
@[simp] theorem negacyclicNTT_add {N : ℕ} (ψ : R) (a b : Cslib.Negacyclic R N) (j : Fin N) :
    negacyclicNTT ψ (a + b) j = negacyclicNTT ψ a j + negacyclicNTT ψ b j := by
  simp only [negacyclicNTT, Cslib.dft, Cslib.Negacyclic.coeffs_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

/-- Negacyclic NTT maps zero to zero. -/
@[simp] theorem negacyclicNTT_zero {N : ℕ} (ψ : R) (j : Fin N) :
    negacyclicNTT ψ (0 : Cslib.Negacyclic R N) j = 0 := by
  simp only [negacyclicNTT, Cslib.dft, Cslib.Negacyclic.coeffs_zero, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero]

/-- Negacyclic NTT maps `1` to the all-ones vector when `N ≠ 0`. -/
@[simp] theorem negacyclicNTT_one {N : ℕ} [NeZero N] (ψ : R) (j : Fin N) :
    negacyclicNTT ψ (1 : Cslib.Negacyclic R N) j = 1 := by
  simp only [negacyclicNTT, Cslib.dft, Cslib.Negacyclic.coeffs_one]
  rw [Finset.sum_eq_single (0 : Fin N)]
  · simp
  · intro i _ hi
    have h0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [h0]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **Negacyclic Convolution Theorem (`main.tex:325`)**: whenever `ψ ^ N = -1`, the forward NTT
turns negacyclic polynomial multiplication (`*`) into point-wise multiplication (`⊙`):
`NTT(a * b) = NTT(a) ⊙ NTT(b)`. -/
theorem negacyclicNTT_mul {N : ℕ} {ψ : R} (hψ : ψ ^ N = -1)
    (a b : Cslib.Negacyclic R N) (j : Fin N) :
    negacyclicNTT ψ (a * b) j = negacyclicNTT ψ a j * negacyclicNTT ψ b j := by
  have hsq : (ψ ^ 2) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hψ, neg_one_sq]
  have htwist : (fun k : Fin N ↦ (a * b).coeffs k * ψ ^ (k : ℕ)) =
      Cslib.cyclicConv (fun i ↦ b.coeffs i * ψ ^ (i : ℕ))
        (fun i ↦ a.coeffs i * ψ ^ (i : ℕ)) := by
    funext k
    rw [Cslib.Negacyclic.coeffs_mul]
    exact twist_negacyclicMul_eq_cyclicConv hψ a.coeffs b.coeffs k
  calc
    negacyclicNTT ψ (a * b) j
      = Cslib.dft (ψ ^ 2) (Cslib.cyclicConv (fun i ↦ b.coeffs i * ψ ^ (i : ℕ))
          (fun i ↦ a.coeffs i * ψ ^ (i : ℕ))) j := by
        simp only [negacyclicNTT, htwist]
    _ = Cslib.dft (ψ ^ 2) (fun i ↦ b.coeffs i * ψ ^ (i : ℕ)) j *
          Cslib.dft (ψ ^ 2) (fun i ↦ a.coeffs i * ψ ^ (i : ℕ)) j :=
        Cslib.dft_cyclicConv hsq _ _ j
    _ = negacyclicNTT ψ a j * negacyclicNTT ψ b j := by
        rw [mul_comm]; rfl

/-- The forward negacyclic NTT as a ring homomorphism `Cslib.Negacyclic R N →+* (Fin N → R)`. -/
def negacyclicNTTHom {N : ℕ} [NeZero N] {ψ : R} (hψ : ψ ^ N = -1) :
    Cslib.Negacyclic R N →+* (Fin N → R) where
  toFun := negacyclicNTT ψ
  map_one' := funext fun j ↦ negacyclicNTT_one ψ j
  map_mul' a b := funext fun j ↦ negacyclicNTT_mul hψ a b j
  map_zero' := funext fun j ↦ negacyclicNTT_zero ψ j
  map_add' a b := funext fun j ↦ negacyclicNTT_add ψ a b j

/-- Evaluation of `negacyclicNTTHom`. -/
@[simp] theorem negacyclicNTTHom_apply {N : ℕ} [NeZero N] {ψ : R} (hψ : ψ ^ N = -1)
    (a : Cslib.Negacyclic R N) (j : Fin N) :
    negacyclicNTTHom hψ a j = negacyclicNTT ψ a j := by
  rfl

/-- Inverse negacyclic NTT (`main.tex:353`): applies `Cslib.dft (ψ ^ 2)` at negated indices,
untwists by `(-ψ ^ (N - 1)) ^ k` (the exact inverse of `ψ ^ k` when `ψ ^ N = -1`), and scales
by `invN` (the inverse of `N` in `R`). -/
def negacyclicINTT {N : ℕ} (ψ invN : R) (v : Fin N → R) : Cslib.Negacyclic R N :=
  Cslib.Negacyclic.ofCoeffs fun k ↦
    invN * ((-(ψ ^ (N - 1))) ^ (k : ℕ) * Cslib.dft (ψ ^ 2) v (-k))

private theorem neg_pow_pred_mul_self {N : ℕ} [NeZero N] {ψ : R} (hψ : ψ ^ N = -1) :
    -(ψ ^ (N - 1)) * ψ = 1 := by
  have hN : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N))
  calc
    -(ψ ^ (N - 1)) * ψ = -(ψ ^ (N - 1 + 1)) := by rw [pow_succ]; ring
    _ = -(ψ ^ N) := by rw [hN]
    _ = 1 := by rw [hψ, neg_neg]

/-- Left-inverse identity (`main.tex:353-355`): `INTT (NTT a) = a`. -/
theorem negacyclicINTT_negacyclicNTT {N : ℕ} [NeZero N] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hpr : IsPrincipalRoot (ψ ^ 2) N)
    (hinvN : invN * (N : R) = 1) (a : Cslib.Negacyclic R N) :
    negacyclicINTT ψ invN (negacyclicNTT ψ a) = a := by
  ext k
  simp only [negacyclicINTT, Cslib.Negacyclic.coeffs_ofCoeffs]
  change invN * ((-(ψ ^ (N - 1))) ^ (k : ℕ) *
    Cslib.dft (ψ ^ 2) (Cslib.dft (ψ ^ 2) (fun i : Fin N ↦ a.coeffs i * ψ ^ (i : ℕ))) (-k)) =
    a.coeffs k
  rw [Cslib.dft_dft_neg hpr]
  have hu : (-(ψ ^ (N - 1))) ^ (k : ℕ) * ψ ^ (k : ℕ) = 1 := by
    rw [← mul_pow, neg_pow_pred_mul_self hψ, one_pow]
  calc
    invN * ((-(ψ ^ (N - 1))) ^ (k : ℕ) * ((N : R) * (a.coeffs k * ψ ^ (k : ℕ))))
      = (invN * (N : R)) * (((-(ψ ^ (N - 1))) ^ (k : ℕ) * ψ ^ (k : ℕ)) * a.coeffs k) := by ring
    _ = a.coeffs k := by rw [hinvN, hu, one_mul, one_mul]

private theorem pow_neg_fin_mul_eq {N : ℕ} {ω : R} (hω : ω ^ N = 1) (k j : Fin N) :
    ω ^ (((-k : Fin N) : ℕ) * (j : ℕ)) = ω ^ ((k : ℕ) * ((-j : Fin N) : ℕ)) := by
  have hmod : ((-k : Fin N) : ℕ) * (j : ℕ) % N = (k : ℕ) * ((-j : Fin N) : ℕ) % N := by
    have h1 : ((((-k : Fin N) * j : Fin N) : ℕ)) = ((-k : Fin N) : ℕ) * (j : ℕ) % N :=
      Fin.val_mul (-k) j
    have h2 : (((k * (-j : Fin N) : Fin N) : ℕ)) = (k : ℕ) * ((-j : Fin N) : ℕ) % N :=
      Fin.val_mul k (-j)
    rw [← h1, ← h2]
    congr 1
    rw [neg_mul, mul_neg]
  rw [pow_eq_pow_mod _ hω, hmod, ← pow_eq_pow_mod _ hω]

/-- Right-inverse identity (`main.tex:353-355`): `NTT (INTT v) = v`. -/
theorem negacyclicNTT_negacyclicINTT {N : ℕ} [NeZero N] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hpr : IsPrincipalRoot (ψ ^ 2) N)
    (hinvN : invN * (N : R) = 1) (v : Fin N → R) :
    negacyclicNTT ψ (negacyclicINTT ψ invN v) = v := by
  funext j
  have hu : ∀ k : Fin N, (-(ψ ^ (N - 1))) ^ (k : ℕ) * ψ ^ (k : ℕ) = 1 := fun k ↦ by
    rw [← mul_pow, neg_pow_pred_mul_self hψ, one_pow]
  have hinner : ∀ k : Fin N,
      (negacyclicINTT ψ invN v).coeffs k * ψ ^ (k : ℕ) = invN * Cslib.dft (ψ ^ 2) v (-k) := by
    intro k
    simp only [negacyclicINTT, Cslib.Negacyclic.coeffs_ofCoeffs]
    calc
      invN * ((-(ψ ^ (N - 1))) ^ (k : ℕ) * Cslib.dft (ψ ^ 2) v (-k)) * ψ ^ (k : ℕ)
        = invN * (Cslib.dft (ψ ^ 2) v (-k) * ((-(ψ ^ (N - 1))) ^ (k : ℕ) * ψ ^ (k : ℕ))) := by
          ring
      _ = invN * Cslib.dft (ψ ^ 2) v (-k) := by rw [hu k, mul_one]
  have hsum :
      ∑ k : Fin N, Cslib.dft (ψ ^ 2) v (-k) * (ψ ^ 2) ^ ((k : ℕ) * (j : ℕ)) =
        Cslib.dft (ψ ^ 2) (Cslib.dft (ψ ^ 2) v) (-j) := by
    refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun k ↦ ?_
    simp only [Equiv.neg_apply]
    congr 1
    simpa only [neg_neg] using pow_neg_fin_mul_eq hpr.pow_eq_one (-k) j
  rw [negacyclicNTT, Cslib.dft]
  simp only [hinner, mul_assoc, ← Finset.mul_sum]
  rw [hsum, Cslib.dft_dft_neg hpr, ← mul_assoc, hinvN, one_mul]

/-- Complete negacyclic NTT ring isomorphism (`main.tex:248-250,324-326`):
`Cslib.Negacyclic R N ≃+* (Fin N → R)` over any commutative ring `R` possessing a `2N`-th root
`ψ` with `ψ ^ N = -1`, `IsPrincipalRoot (ψ ^ 2) N`, and an inverse `invN` of `N`. -/
def negacyclicNTTEquiv {N : ℕ} [NeZero N] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hpr : IsPrincipalRoot (ψ ^ 2) N)
    (hinvN : invN * (N : R) = 1) :
    Cslib.Negacyclic R N ≃+* (Fin N → R) where
  toFun := negacyclicNTT ψ
  invFun := negacyclicINTT ψ invN
  left_inv := negacyclicINTT_negacyclicNTT hψ hpr hinvN
  right_inv := negacyclicNTT_negacyclicINTT hψ hpr hinvN
  map_mul' a b := funext fun j ↦ negacyclicNTT_mul hψ a b j
  map_add' a b := funext fun j ↦ negacyclicNTT_add ψ a b j

/-- Forward evaluation of `negacyclicNTTEquiv`. -/
@[simp] theorem negacyclicNTTEquiv_apply {N : ℕ} [NeZero N] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hpr : IsPrincipalRoot (ψ ^ 2) N)
    (hinvN : invN * (N : R) = 1) (a : Cslib.Negacyclic R N) :
    negacyclicNTTEquiv hψ hpr hinvN a = negacyclicNTT ψ a := by
  rfl

/-- Inverse evaluation of `negacyclicNTTEquiv`. -/
@[simp] theorem negacyclicNTTEquiv_symm_apply {N : ℕ} [NeZero N] {ψ invN : R}
    (hψ : ψ ^ N = -1) (hpr : IsPrincipalRoot (ψ ^ 2) N)
    (hinvN : invN * (N : R) = 1) (v : Fin N → R) :
    (negacyclicNTTEquiv hψ hpr hinvN).symm v = negacyclicINTT ψ invN v := by
  rfl

/-- Power-of-two negacyclic NTT ring isomorphism (`main.tex:248`, e.g., `N = 2¹²`):
for `N = 2 ^ (k + 1)`, the single condition `ψ ^ (2 ^ (k + 1)) = -1` automatically ensures
`IsPrincipalRoot (ψ ^ 2) (2 ^ (k + 1))` via `IsPrincipalRoot.of_pow_two_pow_eq_neg_one`. -/
def negacyclicNTTEquivTwoPow {k : ℕ} {ψ invN : R}
    (hψ : ψ ^ (2 ^ (k + 1)) = -1)
    (hinvN : invN * ((2 ^ (k + 1) : ℕ) : R) = 1) :
    Cslib.Negacyclic R (2 ^ (k + 1)) ≃+* (Fin (2 ^ (k + 1)) → R) :=
  negacyclicNTTEquiv hψ
    (IsPrincipalRoot.of_pow_two_pow_eq_neg_one
      (by
        rw [← pow_mul, ← pow_succ', hψ]))
    hinvN

end NegacyclicNTT

/-! ### Combined RNS-NTT Ring Isomorphism -/

section CombinedRnsNTT

/-- Combined RNS-NTT ring isomorphism (`main.tex:248-250,318-325`): maps each polynomial in
`Cslib.Negacyclic (ZMod (∏ r, q r)) N` to its `|ι| * N` (specifically `4N`) limb-wise NTT
evaluation points `∀ r : ι, Fin N → ZMod (q r)`. -/
noncomputable def rnsNTTEquiv {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1) :
    Cslib.Negacyclic (ZMod (∏ r, q r)) N ≃+* (∀ r : ι, Fin N → ZMod (q r)) :=
  (rnsPolyEquiv q hcop N).trans
    (RingEquiv.piCongrRight fun r ↦ negacyclicNTTEquiv (hψ r) (hpr r) (hinvN r))

/-- Explicit limb-and-point formula for `rnsNTTEquiv`. -/
@[simp] theorem rnsNTTEquiv_apply {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (a : Cslib.Negacyclic (ZMod (∏ r, q r)) N) (r : ι) (j : Fin N) :
    rnsNTTEquiv q hcop ψ invN hψ hpr hinvN a r j =
      negacyclicNTT (ψ r) (rnsPolyEquiv q hcop N a r) j := by
  rfl

/-- Point-wise addition under RNS-NTT (`main.tex:249,323`). -/
theorem rnsNTTEquiv_add {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (a b : Cslib.Negacyclic (ZMod (∏ r, q r)) N) (r : ι) (j : Fin N) :
    rnsNTTEquiv q hcop ψ invN hψ hpr hinvN (a + b) r j =
      rnsNTTEquiv q hcop ψ invN hψ hpr hinvN a r j +
        rnsNTTEquiv q hcop ψ invN hψ hpr hinvN b r j := by
  simp only [map_add, Pi.add_apply]

/-- Point-wise multiplication under RNS-NTT (`main.tex:249,325`). -/
theorem rnsNTTEquiv_mul {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (q : ι → ℕ) (hcop : Pairwise (Function.onFun Nat.Coprime q))
    (ψ invN : ∀ r, ZMod (q r))
    (hψ : ∀ r, (ψ r) ^ N = -1)
    (hpr : ∀ r, IsPrincipalRoot ((ψ r) ^ 2) N)
    (hinvN : ∀ r, invN r * (N : ZMod (q r)) = 1)
    (a b : Cslib.Negacyclic (ZMod (∏ r, q r)) N) (r : ι) (j : Fin N) :
    rnsNTTEquiv q hcop ψ invN hψ hpr hinvN (a * b) r j =
      rnsNTTEquiv q hcop ψ invN hψ hpr hinvN a r j *
        rnsNTTEquiv q hcop ψ invN hψ hpr hinvN b r j := by
  simp only [map_mul, Pi.mul_apply]

end CombinedRnsNTT

/-! ### Non-Degenerate Intended-Domain Witness (4 RNS Primes, `N = 4`) -/

section GroundWitness

/-- Concrete 4-limb RNS prime moduli `q = (17, 41, 73, 89)` (`Q = 4,528,409`), each satisfying
`8 ∣ (q r - 1)` so `N = 4` admits exact negacyclic NTT roots in every limb. -/
def witnessModuli : Fin 4 → ℕ := ![17, 41, 73, 89]

/-- Concrete primitive 8th roots of unity `ψ r` in `ZMod (witnessModuli r)` with `ψ r ^ 4 = -1`. -/
def witnessRoots : ∀ r : Fin 4, ZMod (witnessModuli r)
  | 0 => (2 : ZMod 17)
  | 1 => (3 : ZMod 41)
  | 2 => (10 : ZMod 73)
  | 3 => (12 : ZMod 89)

/-- Concrete inverses of `4` modulo each prime in `witnessModuli`. -/
def witnessInv4 : ∀ r : Fin 4, ZMod (witnessModuli r)
  | 0 => (13 : ZMod 17)
  | 1 => (31 : ZMod 41)
  | 2 => (55 : ZMod 73)
  | 3 => (67 : ZMod 89)

/-- Non-vacuity witness: the four concrete primes `![17, 41, 73, 89]` jointly satisfy pairwise
coprimality, `ψ r ^ 4 = -1`, `IsPrincipalRoot (ψ r ^ 2) 4`, and invertibility of `4`, yielding a
non-trivial `4 × 4 = 16`-point RNS-NTT ring isomorphism on `ZMod 4528409`. -/
theorem rnsNTTEquiv_nonvacuity_witness :
    Pairwise (Function.onFun Nat.Coprime witnessModuli) ∧
    (∀ r : Fin 4, (witnessRoots r) ^ 4 = -1) ∧
    (∀ r : Fin 4, IsPrincipalRoot ((witnessRoots r) ^ 2) 4) ∧
    (∀ r : Fin 4, witnessInv4 r * (4 : ZMod (witnessModuli r)) = 1) ∧
    ∏ r : Fin 4, witnessModuli r = 4528409 := by
  have hcop : Pairwise (Function.onFun Nat.Coprime witnessModuli) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hψ : ∀ r : Fin 4, (witnessRoots r) ^ 4 = -1 := by
    intro r
    fin_cases r <;> decide
  have hpr : ∀ r : Fin 4, IsPrincipalRoot ((witnessRoots r) ^ 2) 4 := by
    intro r
    have h2 : ((witnessRoots r) ^ 2) ^ (2 ^ 1) = -1 := by
      rw [← pow_mul]
      exact hψ r
    exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one h2
  have hinv : ∀ r : Fin 4, witnessInv4 r * (4 : ZMod (witnessModuli r)) = 1 := by
    intro r
    fin_cases r <;> decide
  have hprod : ∏ r : Fin 4, witnessModuli r = 4528409 := by
    decide
  exact ⟨hcop, hψ, hpr, hinv, hprod⟩

end GroundWitness

end Papers.arxiv_2604_04696
