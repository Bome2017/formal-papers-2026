module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Multi-Input Ciphertext Multiplication for Homomorphic Encryption", arXiv:2601.15401,
   https://arxiv.org/abs/2601.15401, DOI: https://doi.org/10.1109/TCSI.2026.3674689. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.DFT
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Ring

/-!
# RNS, Negacyclic NTT, Fast Basis Conversion, and Single Rescaling

This module formalizes the Section 2 and Section 4 algebraic foundations of
*Multi-Input Ciphertext Multiplication for Homomorphic Encryption* (`arXiv:2601.15401`,
`main.tex:114-292`):

* Pairwise-coprime RNS modulus chains `RnsModuli L` with total modulus `Q = ∏ j, q j`,
  punctured products `qHat j = Q / q j`, and Chinese Remainder Theorem ring isomorphisms
  `rnsScalarEquiv` and `rnsRingEquiv` on the negacyclic polynomial ring
  `Cslib.Negacyclic (ZMod Q) N ≃ₐ AdjoinRoot (X ^ N + 1)`.
* The genuine negacyclic Number Theoretic Transform
  `negacyclicNTT : Negacyclic R N ≃ₐ[R] (Fin N → R)` built directly from `Cslib.dft`,
  `Cslib.dft_cyclicConv`, `Cslib.dft_dft_neg`, and `IsPrincipalRoot`, together with an
  existence theorem for NTT-friendly prime moduli `2 ^ (k + 1) ∣ q - 1`.
* Fast basis conversion `bconvScalar` / `bconvPoly` (`eq: basis conversion`), its exact CRT
  congruence and overflow characterization, `ModDown` (`eq: moddown operation`), and the
  scaled basis conversion identity `inv_modulus_mul_bconvScalar_eq_scBconvScalar` (`eq: scBconv`).
* Single rescaling `singleRescale` (`eq: 1-rs`), NTT-domain single rescaling
  `singleRescaleNtt` (`eq: 1 rs NTT`), their commutation under NTT, and exact integer
  Euclidean division semantics.

## Main definitions

* `Papers.arxiv_2601_15401.RnsModuli`: pairwise-coprime positive RNS modulus chain.
* `Papers.arxiv_2601_15401.rnsScalarEquiv`, `Papers.arxiv_2601_15401.rnsRingEquiv`:
  CRT/RNS ring isomorphisms for scalars and negacyclic polynomials.
* `Papers.arxiv_2601_15401.NegacyclicNttRoot`, `Papers.arxiv_2601_15401.negacyclicNTT`:
  negacyclic NTT algebra isomorphism built on `Cslib.dft`.
* `Papers.arxiv_2601_15401.bconvScalar`, `Papers.arxiv_2601_15401.scBconvScalar`,
  `Papers.arxiv_2601_15401.modDownPoly`: fast basis conversion, scaled basis conversion,
  and ModDown.
* `Papers.arxiv_2601_15401.singleRescale`, `Papers.arxiv_2601_15401.singleRescaleNtt`:
  coefficient-domain and NTT-domain single rescaling.

## Main results

* `Papers.arxiv_2601_15401.bconvInt_modEq`,
  `Papers.arxiv_2601_15401.bconvInt_eq_canonical_add_mul`: exact CRT congruence and
  bounded overflow of fast basis conversion (`eq: basis conversion`).
* `Papers.arxiv_2601_15401.inv_modulus_mul_bconvScalar_eq_scBconvScalar`,
  `Papers.arxiv_2601_15401.inv_modulus_smul_bconvPoly_eq_scBconvPoly`: exact equivalence
  of `P⁻¹ · BConv` with `scBConv` (`eq: scBconv`).
* `Papers.arxiv_2601_15401.singleRescaleNtt_eq_ntt_singleRescale`: commutation of
  NTT-domain rescaling (`eq: 1 rs NTT`) with coefficient-domain rescaling (`eq: 1-rs`).
* `Papers.arxiv_2601_15401.singleRescale_rnsInt`: exact Euclidean division semantics of
  single rescaling over `ℤ`.
-/

public section

namespace Papers.arxiv_2601_15401

open Cslib Finset

/-! ### Pairwise-coprime RNS modulus chains -/

/-- A chain of `L` positive, pairwise-coprime RNS moduli `q₀, …, q_{L-1}` as in Section 2
(`main.tex:159`). -/
@[ext]
structure RnsModuli (L : ℕ) where
  /-- The `j`-th RNS modulus `q_j`. -/
  q : Fin L → ℕ
  /-- Every RNS modulus is positive. -/
  pos : ∀ j, 0 < q j
  /-- Distinct RNS moduli are pairwise coprime. -/
  coprime : Pairwise fun i j ↦ Nat.Coprime (q i) (q j)

namespace RnsModuli

variable {L : ℕ} (M : RnsModuli L)

/-- The composite modulus `Q = ∏ j, q_j`. -/
@[expose] def modulus : ℕ :=
  ∏ j : Fin L, M.q j

/-- Each individual RNS modulus is nonzero. -/
theorem q_ne_zero (j : Fin L) : M.q j ≠ 0 :=
  (M.pos j).ne'

/-- The composite modulus `Q = ∏ j, q_j` is positive. -/
theorem modulus_pos : 0 < M.modulus :=
  Finset.prod_pos fun j _ ↦ M.pos j

/-- The composite modulus `Q = ∏ j, q_j` is nonzero. -/
theorem modulus_ne_zero : M.modulus ≠ 0 :=
  M.modulus_pos.ne'

/-- Each RNS modulus divides the composite modulus `Q`. -/
theorem q_dvd_modulus (j : Fin L) : M.q j ∣ M.modulus :=
  Finset.dvd_prod_of_mem M.q (Finset.mem_univ j)

/-- The punctured product `q̂_j = ∏_{k ≠ j} q_k = Q / q_j` (`main.tex:208`). -/
def qHat (j : Fin L) : ℕ :=
  ∏ k ∈ Finset.univ.erase j, M.q k

/-- Multiplying the punctured product `q̂_j` by `q_j` recovers the composite modulus `Q`. -/
theorem qHat_mul_self (j : Fin L) : M.qHat j * M.q j = M.modulus := by
  rw [qHat, modulus, mul_comm]
  exact Finset.mul_prod_erase Finset.univ M.q (Finset.mem_univ j)

/-- The punctured product equals the exact quotient `Q / q_j`. -/
theorem qHat_eq_div (j : Fin L) : M.qHat j = M.modulus / M.q j := by
  rw [← M.qHat_mul_self j, Nat.mul_div_cancel _ (M.pos j)]

/-- Every modulus `q_i` with `i ≠ j` divides `q̂_j`. -/
theorem q_dvd_qHat_of_ne {i j : Fin L} (h : i ≠ j) : M.q i ∣ M.qHat j :=
  Finset.dvd_prod_of_mem M.q (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)

/-- The punctured product `q̂_j` is coprime to `q_j`. -/
theorem coprime_qHat_self (j : Fin L) : Nat.Coprime (M.qHat j) (M.q j) :=
  Nat.Coprime.prod_left fun _ hk ↦ M.coprime (Finset.mem_erase.mp hk).1

/-- The punctured product `q̂_j` is a unit modulo `q_j`. -/
theorem isUnit_qHat_cast (j : Fin L) : IsUnit (M.qHat j : ZMod (M.q j)) :=
  (ZMod.isUnit_iff_coprime (M.qHat j) (M.q j)).mpr (M.coprime_qHat_self j)

/-- In `ZMod (q_j)`, `q̂_j * q̂_j⁻¹ = 1`. -/
theorem qHat_mul_inv (j : Fin L) :
    (M.qHat j : ZMod (M.q j)) * (M.qHat j : ZMod (M.q j))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (M.isUnit_qHat_cast j)

/-- In `ZMod (q_j)`, `q̂_j⁻¹ * q̂_j = 1`. -/
theorem inv_mul_qHat (j : Fin L) :
    (M.qHat j : ZMod (M.q j))⁻¹ * (M.qHat j : ZMod (M.q j)) = 1 := by
  rw [mul_comm, M.qHat_mul_inv j]

/-- Prefix of the first `k ≤ L` moduli `q₀, …, q_{k-1}`. -/
@[expose] def take (k : ℕ) (hk : k ≤ L) : RnsModuli k where
  q j := M.q ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  pos j := M.pos ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  coprime _ _ hij := M.coprime fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := L)) h))

@[simp]
theorem take_q (k : ℕ) (hk : k ≤ L) (j : Fin k) :
    (M.take k hk).q j = M.q ⟨j.1, lt_of_lt_of_le j.2 hk⟩ :=
  rfl

/-- For `L + 1` moduli, `Q = (M.take L).modulus * q_L`. -/
theorem modulus_succ {L : ℕ} (M : RnsModuli (L + 1)) :
    M.modulus = (M.take L (Nat.le_succ L)).modulus * M.q (Fin.last L) := by
  unfold modulus
  rw [Fin.prod_univ_castSucc]
  rfl

/-- For `L + 1` moduli, `(M.take L).modulus` is coprime to `q_L`. -/
theorem coprime_take_last {L : ℕ} (M : RnsModuli (L + 1)) :
    Nat.Coprime (M.take L (Nat.le_succ L)).modulus (M.q (Fin.last L)) := by
  unfold modulus
  refine Nat.Coprime.prod_left fun i _ ↦ M.coprime ?_
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_last] at hval
  omega

/-- Concatenation of two coprime RNS modulus chains `P` (of length `K`) and `Q` (of length `L`),
modeling the extended evaluation-key modulus `P * Q` (`main.tex:190-196`). -/
@[expose] def append {K L : ℕ} (P : RnsModuli K) (Q : RnsModuli L)
    (hPQ : Nat.Coprime P.modulus Q.modulus) : RnsModuli (K + L) where
  q := Fin.append P.q Q.q
  pos j := by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [Fin.append_left] using P.pos i
    · simpa [Fin.append_right] using Q.pos i
  coprime i j := by
    revert i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ _ ↦ ?_))
      (fun i₂ ↦ Fin.addCases (fun j₁ _ ↦ ?_) (fun j₂ hij ↦ ?_))
    · simp only [Fin.append_left]
      exact P.coprime fun h ↦ hij (congrArg (Fin.castAdd L) h)
    · simp only [Fin.append_left, Fin.append_right]
      exact (hPQ.coprime_dvd_left (P.q_dvd_modulus i₁)).coprime_dvd_right (Q.q_dvd_modulus j₂)
    · simp only [Fin.append_left, Fin.append_right]
      exact ((hPQ.coprime_dvd_left (P.q_dvd_modulus j₁)).coprime_dvd_right
        (Q.q_dvd_modulus i₂)).symm
    · simp only [Fin.append_right]
      exact Q.coprime fun h ↦ hij (congrArg (Fin.natAdd K) h)

/-- The modulus of `P.append Q hPQ` is `P.modulus * Q.modulus`. -/
theorem modulus_append {K L : ℕ} (P : RnsModuli K) (Q : RnsModuli L)
    (hPQ : Nat.Coprime P.modulus Q.modulus) :
    (P.append Q hPQ).modulus = P.modulus * Q.modulus := by
  simp only [modulus, append, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

end RnsModuli

/-! ### Chinese Remainder Theorem / RNS ring isomorphisms -/

/-- Ring isomorphism between `((i : Fin L) → A i.castSucc) × A (Fin.last L)` and
`(j : Fin (L + 1)) → A j`. -/
private def piFinSuccRingEquiv {L : ℕ} (A : Fin (L + 1) → Type*) [∀ j, CommRing (A j)] :
    ((∀ i : Fin L, A i.castSucc) × A (Fin.last L)) ≃+* (∀ j : Fin (L + 1), A j) where
  toFun p j := Fin.lastCases p.2 p.1 j
  invFun f := (fun i ↦ f i.castSucc, f (Fin.last L))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv f := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_mul' p q := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_add' p q := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- Scalar RNS/CRT ring isomorphism `ZMod Q ≃+* ∀ j : Fin L, ZMod (q_j)` (`main.tex:159`). -/
noncomputable def rnsScalarEquiv : ∀ {L : ℕ} (M : RnsModuli L),
    ZMod M.modulus ≃+* (∀ j : Fin L, ZMod (M.q j))
  | 0, M =>
    have h1 : M.modulus = 1 := by simp [RnsModuli.modulus]
    { toFun := fun _ j ↦ j.elim0
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ by
        have : Subsingleton (ZMod M.modulus) := h1 ▸ inferInstance
        exact Subsingleton.elim _ _
      right_inv := fun f ↦ funext fun j ↦ j.elim0
      map_mul' := fun _ _ ↦ funext fun j ↦ j.elim0
      map_add' := fun _ _ ↦ funext fun j ↦ j.elim0 }
  | L + 1, M =>
    let M' := M.take L (Nat.le_succ L)
    let eMod : ZMod M.modulus ≃+* ZMod (M'.modulus * M.q (Fin.last L)) :=
      ZMod.ringEquivCongr M.modulus_succ
    let eCrt : ZMod (M'.modulus * M.q (Fin.last L)) ≃+*
        ZMod M'.modulus × ZMod (M.q (Fin.last L)) :=
      ZMod.chineseRemainder M.coprime_take_last
    let eProd : ZMod M'.modulus × ZMod (M.q (Fin.last L)) ≃+*
        (∀ i : Fin L, ZMod (M.q i.castSucc)) × ZMod (M.q (Fin.last L)) :=
      RingEquiv.prodCongr (rnsScalarEquiv M') (RingEquiv.refl _)
    eMod.trans (eCrt.trans (eProd.trans (piFinSuccRingEquiv fun j ↦ ZMod (M.q j))))

/-- The `j`-th coordinate of `rnsScalarEquiv M x` is canonical reduction modulo `q_j`. -/
theorem rnsScalarEquiv_apply : ∀ {L : ℕ} (M : RnsModuli L) (x : ZMod M.modulus) (j : Fin L),
    rnsScalarEquiv M x j = ZMod.castHom (M.q_dvd_modulus j) (ZMod (M.q j)) x
  | 0, _, _, j => j.elim0
  | L + 1, M, x, j => by
    let M' := M.take L (Nat.le_succ L)
    have hcast : ∀ (n : ℕ) (hdvd : n ∣ M.modulus) (y : ZMod M.modulus),
        ZMod.castHom hdvd (ZMod n) y =
          ZMod.castHom (M.modulus_succ ▸ hdvd) (ZMod n)
            (ZMod.ringEquivCongr M.modulus_succ y) := by
      intro n hdvd y
      have : NeZero M.modulus := ⟨M.modulus_ne_zero⟩
      rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_zmod_val y]
      simp only [map_natCast, ZMod.cast_natCast hdvd,
        ZMod.cast_natCast (M.modulus_succ ▸ hdvd)]
    have hcrt1 : ∀ y : ZMod (M'.modulus * M.q (Fin.last L)),
        (ZMod.chineseRemainder M.coprime_take_last y).1 =
          ZMod.castHom (dvd_mul_right M'.modulus (M.q (Fin.last L))) (ZMod M'.modulus) y := by
      intro y
      have : NeZero (M'.modulus * M.q (Fin.last L)) := ⟨M.modulus_succ ▸ M.modulus_ne_zero⟩
      rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, Prod.fst_natCast]
    have hcrt2 : ∀ y : ZMod (M'.modulus * M.q (Fin.last L)),
        (ZMod.chineseRemainder M.coprime_take_last y).2 =
          ZMod.castHom (dvd_mul_left (M.q (Fin.last L)) M'.modulus)
            (ZMod (M.q (Fin.last L))) y := by
      intro y
      have : NeZero (M'.modulus * M.q (Fin.last L)) := ⟨M.modulus_succ ▸ M.modulus_ne_zero⟩
      rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, Prod.snd_natCast]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [rnsScalarEquiv]
      simp only [RingEquiv.trans_apply, piFinSuccRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk,
        Fin.lastCases_last]
      change (ZMod.chineseRemainder M.coprime_take_last
        (ZMod.ringEquivCongr M.modulus_succ x)).2 = _
      rw [hcrt2, hcast (M.q (Fin.last L)) (M.q_dvd_modulus (Fin.last L)) x]
    · rw [rnsScalarEquiv]
      simp only [RingEquiv.trans_apply, piFinSuccRingEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk,
        Fin.lastCases_castSucc]
      change rnsScalarEquiv M' (ZMod.chineseRemainder M.coprime_take_last
        (ZMod.ringEquivCongr M.modulus_succ x)).1 i = _
      rw [rnsScalarEquiv_apply M' _ i, hcrt1]
      have hcomp := RingHom.congr_fun
        (ZMod.castHom_comp (M'.q_dvd_modulus i)
          (dvd_mul_right M'.modulus (M.q (Fin.last L))))
        (ZMod.ringEquivCongr M.modulus_succ x)
      rw [hcast (M.q i.castSucc) (M.q_dvd_modulus i.castSucc) x]
      exact hcomp

/-- Coefficientwise ring homomorphism on `Cslib.Negacyclic` induced by a scalar ring hom `f`. -/
def negacyclicMapHom {N : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Negacyclic R N →+* Negacyclic S N where
  toFun a := Negacyclic.ofCoeffs (f ∘ a.coeffs)
  map_one' := by
    ext i
    simp only [Function.comp_apply, Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' a b := by
    ext i
    simp only [Negacyclic.coeffs_mul, Function.comp_apply]
    exact congrFun (Cslib.map_negacyclicMul f a.coeffs b.coeffs) i
  map_zero' := by
    ext i
    simp
  map_add' a b := by
    ext i
    simp

@[simp]
theorem coeffs_negacyclicMapHom {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Negacyclic R N) (i : Fin N) :
    (negacyclicMapHom f a).coeffs i = f (a.coeffs i) := by
  rfl

/-- Polynomial RNS/CRT ring isomorphism
`Negacyclic (ZMod Q) N ≃+* ∀ j : Fin L, Negacyclic (ZMod (q_j)) N` (`main.tex:159`). -/
noncomputable def rnsRingEquiv {L : ℕ} (M : RnsModuli L) (N : ℕ) :
    Negacyclic (ZMod M.modulus) N ≃+* (∀ j : Fin L, Negacyclic (ZMod (M.q j)) N) where
  toFun a j := negacyclicMapHom (ZMod.castHom (M.q_dvd_modulus j) (ZMod (M.q j))) a
  invFun f := Negacyclic.ofCoeffs fun k ↦ (rnsScalarEquiv M).symm fun j ↦ (f j).coeffs k
  left_inv a := by
    ext k
    simp only [coeffs_negacyclicMapHom]
    have h : (fun j ↦ ZMod.castHom (M.q_dvd_modulus j) (ZMod (M.q j)) (a.coeffs k)) =
        rnsScalarEquiv M (a.coeffs k) := funext fun j ↦ (rnsScalarEquiv_apply M _ j).symm
    rw [h, RingEquiv.symm_apply_apply]
  right_inv f := by
    funext j
    ext k
    simp only [coeffs_negacyclicMapHom]
    rw [← rnsScalarEquiv_apply M _ j, RingEquiv.apply_symm_apply]
  map_mul' a b := by
    funext j
    exact map_mul (negacyclicMapHom (ZMod.castHom (M.q_dvd_modulus j) (ZMod (M.q j)))) a b
  map_add' a b := by
    funext j
    exact map_add (negacyclicMapHom (ZMod.castHom (M.q_dvd_modulus j) (ZMod (M.q j)))) a b

@[simp]
theorem rnsRingEquiv_apply {L : ℕ} (M : RnsModuli L) (N : ℕ)
    (a : Negacyclic (ZMod M.modulus) N) (j : Fin L) :
    rnsRingEquiv M N a j =
      negacyclicMapHom (ZMod.castHom (M.q_dvd_modulus j) (ZMod (M.q j))) a := by
  rfl

/-- Two-basis RNS/CRT ring isomorphism for the extended key-switching modulus `P * Q`
(`main.tex:190-196`): splits `Negacyclic (ZMod (P * Q)) N` into the `P` and `Q` RNS channels. -/
noncomputable def rnsPQEquiv {K L : ℕ} (P : RnsModuli K) (Q : RnsModuli L)
    (hPQ : Nat.Coprime P.modulus Q.modulus) (N : ℕ) :
    Negacyclic (ZMod (P.modulus * Q.modulus)) N ≃+*
      ((∀ i : Fin K, Negacyclic (ZMod (P.q i)) N) ×
        (∀ j : Fin L, Negacyclic (ZMod (Q.q j)) N)) where
  toFun a :=
    (fun i ↦ negacyclicMapHom
        (ZMod.castHom (dvd_mul_of_dvd_left (P.q_dvd_modulus i) Q.modulus) (ZMod (P.q i))) a,
     fun j ↦ negacyclicMapHom
        (ZMod.castHom (dvd_mul_of_dvd_right (Q.q_dvd_modulus j) P.modulus) (ZMod (Q.q j))) a)
  invFun fg := Negacyclic.ofCoeffs fun k ↦
    (ZMod.chineseRemainder hPQ).symm
      ((rnsScalarEquiv P).symm fun i ↦ (fg.1 i).coeffs k,
       (rnsScalarEquiv Q).symm fun j ↦ (fg.2 j).coeffs k)
  left_inv a := by
    have hcrt1 : ∀ y : ZMod (P.modulus * Q.modulus),
        (ZMod.chineseRemainder hPQ y).1 =
          ZMod.castHom (dvd_mul_right P.modulus Q.modulus) (ZMod P.modulus) y := by
      intro y
      have : NeZero (P.modulus * Q.modulus) := ⟨Nat.mul_ne_zero P.modulus_ne_zero Q.modulus_ne_zero⟩
      rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, Prod.fst_natCast]
    have hcrt2 : ∀ y : ZMod (P.modulus * Q.modulus),
        (ZMod.chineseRemainder hPQ y).2 =
          ZMod.castHom (dvd_mul_left Q.modulus P.modulus) (ZMod Q.modulus) y := by
      intro y
      have : NeZero (P.modulus * Q.modulus) := ⟨Nat.mul_ne_zero P.modulus_ne_zero Q.modulus_ne_zero⟩
      rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, Prod.snd_natCast]
    ext k
    simp only [coeffs_negacyclicMapHom]
    apply (ZMod.chineseRemainder hPQ).injective
    rw [RingEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · apply (rnsScalarEquiv P).injective
      rw [RingEquiv.apply_symm_apply]
      funext i
      rw [rnsScalarEquiv_apply, hcrt1]
      exact (RingHom.congr_fun
        (ZMod.castHom_comp (P.q_dvd_modulus i) (dvd_mul_right P.modulus Q.modulus))
        (a.coeffs k)).symm
    · apply (rnsScalarEquiv Q).injective
      rw [RingEquiv.apply_symm_apply]
      funext j
      rw [rnsScalarEquiv_apply, hcrt2]
      exact (RingHom.congr_fun
        (ZMod.castHom_comp (Q.q_dvd_modulus j) (dvd_mul_left Q.modulus P.modulus))
        (a.coeffs k)).symm
  right_inv fg := by
    have hcrt1 : ∀ y : ZMod (P.modulus * Q.modulus),
        (ZMod.chineseRemainder hPQ y).1 =
          ZMod.castHom (dvd_mul_right P.modulus Q.modulus) (ZMod P.modulus) y := by
      intro y
      have : NeZero (P.modulus * Q.modulus) := ⟨Nat.mul_ne_zero P.modulus_ne_zero Q.modulus_ne_zero⟩
      rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, Prod.fst_natCast]
    have hcrt2 : ∀ y : ZMod (P.modulus * Q.modulus),
        (ZMod.chineseRemainder hPQ y).2 =
          ZMod.castHom (dvd_mul_left Q.modulus P.modulus) (ZMod Q.modulus) y := by
      intro y
      have : NeZero (P.modulus * Q.modulus) := ⟨Nat.mul_ne_zero P.modulus_ne_zero Q.modulus_ne_zero⟩
      rw [← ZMod.natCast_zmod_val y, map_natCast, map_natCast, Prod.snd_natCast]
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · ext k
      simp only [coeffs_negacyclicMapHom]
      have hcomp := RingHom.congr_fun
        (ZMod.castHom_comp (P.q_dvd_modulus i) (dvd_mul_right P.modulus Q.modulus))
        ((ZMod.chineseRemainder hPQ).symm
          ((rnsScalarEquiv P).symm fun i ↦ (fg.1 i).coeffs k,
           (rnsScalarEquiv Q).symm fun j ↦ (fg.2 j).coeffs k))
      rw [← hcomp, RingHom.comp_apply, ← hcrt1, RingEquiv.apply_symm_apply,
        ← rnsScalarEquiv_apply, RingEquiv.apply_symm_apply]
    · ext k
      simp only [coeffs_negacyclicMapHom]
      have hcomp := RingHom.congr_fun
        (ZMod.castHom_comp (Q.q_dvd_modulus j) (dvd_mul_left Q.modulus P.modulus))
        ((ZMod.chineseRemainder hPQ).symm
          ((rnsScalarEquiv P).symm fun i ↦ (fg.1 i).coeffs k,
           (rnsScalarEquiv Q).symm fun j ↦ (fg.2 j).coeffs k))
      rw [← hcomp, RingHom.comp_apply, ← hcrt2, RingEquiv.apply_symm_apply,
        ← rnsScalarEquiv_apply, RingEquiv.apply_symm_apply]
  map_mul' a b := Prod.ext
    (funext fun i ↦ map_mul (negacyclicMapHom _) a b)
    (funext fun j ↦ map_mul (negacyclicMapHom _) a b)
  map_add' a b := Prod.ext
    (funext fun i ↦ map_add (negacyclicMapHom _) a b)
    (funext fun j ↦ map_add (negacyclicMapHom _) a b)

/-- First projection of `rnsPQEquiv` reduces modulo `p_i`. -/
@[simp]
theorem rnsPQEquiv_fst {K L : ℕ} (P : RnsModuli K) (Q : RnsModuli L)
    (hPQ : Nat.Coprime P.modulus Q.modulus) (N : ℕ)
    (a : Negacyclic (ZMod (P.modulus * Q.modulus)) N) (i : Fin K) :
    (rnsPQEquiv P Q hPQ N a).1 i =
      negacyclicMapHom
        (ZMod.castHom (dvd_mul_of_dvd_left (P.q_dvd_modulus i) Q.modulus) (ZMod (P.q i))) a := by
  rfl

/-- Second projection of `rnsPQEquiv` reduces modulo `q_j`. -/
@[simp]
theorem rnsPQEquiv_snd {K L : ℕ} (P : RnsModuli K) (Q : RnsModuli L)
    (hPQ : Nat.Coprime P.modulus Q.modulus) (N : ℕ)
    (a : Negacyclic (ZMod (P.modulus * Q.modulus)) N) (j : Fin L) :
    (rnsPQEquiv P Q hPQ N a).2 j =
      negacyclicMapHom
        (ZMod.castHom (dvd_mul_of_dvd_right (Q.q_dvd_modulus j) P.modulus) (ZMod (Q.q j))) a := by
  rfl

/-- Bridge from `rnsRingEquiv` to `AdjoinRoot (X ^ N + 1)` via `Cslib.Crypto.negacyclicEquiv`,
for nontrivial RNS channels (`1 < q_j` and `0 < L`). -/
noncomputable def rnsAdjoinRootEquiv {L N : ℕ} (M : RnsModuli L) (hL : 0 < L)
    (hgt : ∀ j, 1 < M.q j) (hN : N ≠ 0) :
    AdjoinRoot ((Polynomial.X : Polynomial (ZMod M.modulus)) ^ N + 1) ≃+*
      (∀ j : Fin L, AdjoinRoot ((Polynomial.X : Polynomial (ZMod (M.q j))) ^ N + 1)) :=
  have hQgt : 1 < M.modulus := by
    have j0 : Fin L := ⟨0, hL⟩
    have hdvd : M.q j0 ∣ M.modulus := M.q_dvd_modulus j0
    exact lt_of_lt_of_le (hgt j0) (Nat.le_of_dvd M.modulus_pos hdvd)
  have : Fact (1 < M.modulus) := ⟨hQgt⟩
  have : ∀ j, Fact (1 < M.q j) := fun j ↦ ⟨hgt j⟩
  (Cslib.Crypto.negacyclicEquiv hN).symm.toRingEquiv.trans <|
    (rnsRingEquiv M N).trans <|
      RingEquiv.piCongrRight fun _ ↦ (Cslib.Crypto.negacyclicEquiv hN).toRingEquiv

/-! ### Negacyclic Number Theoretic Transform (NTT / INTT) -/

/-- Parameters defining a negacyclic NTT of degree `N` over a commutative ring `R`:
a `2N`-th root of unity `ψ` with `ψ ^ N = -1`, `IsPrincipalRoot (ψ ^ 2) N`, and `N` a unit in `R`.
For power-of-two `N = 2 ^ k`, `NegacyclicNttRoot.ofPowTwo` derives `IsPrincipalRoot (ψ ^ 2) N`
automatically from `ψ ^ N = -1`. -/
structure NegacyclicNttRoot (R : Type*) [CommRing R] (N : ℕ) where
  /-- Primitive `2N`-th root of unity `ψ`. -/
  psi : R
  /-- Ring dimension `N` is positive. -/
  pos : 0 < N
  /-- Negacyclic root equation `ψ ^ N = -1`. -/
  pow_eq_neg_one : psi ^ N = -1
  /-- `ω = ψ ^ 2` is a principal `N`-th root of unity (enabling DFT inversion). -/
  isPrincipalRoot_sq : IsPrincipalRoot (psi ^ 2) N
  /-- `N` is invertible in `R`. -/
  isUnit_natCast : IsUnit (N : R)

namespace NegacyclicNttRoot

variable {R : Type*} [CommRing R] {N : ℕ} (r : NegacyclicNttRoot R N)

/-- Power-of-two constructor: for `N = 2 ^ k`, `ψ ^ (2 ^ k) = -1` and `IsUnit (2 ^ k : R)`
automatically make `ψ ^ 2` a principal `2 ^ k`-th root of unity. -/
def ofPowTwo {k : ℕ} (psi : R) (hpow : psi ^ (2 ^ k) = -1)
    (hunit : IsUnit ((2 ^ k : ℕ) : R)) : NegacyclicNttRoot R (2 ^ k) where
  psi := psi
  pos := pow_pos two_pos k
  pow_eq_neg_one := hpow
  isPrincipalRoot_sq := by
    cases k with
    | zero =>
      refine ⟨?_, fun l hl hlt ↦ by omega⟩
      simp only [pow_zero, pow_one] at hpow ⊢
      rw [sq, hpow, neg_one_mul, neg_neg]
    | succ m =>
      have hsq : (psi ^ 2) ^ (2 ^ m) = -1 := by
        rw [← pow_mul, mul_comm, ← pow_succ, hpow]
      exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one hsq
  isUnit_natCast := hunit

/-- Multiplicative inverse of `ψ`, given explicitly by `-ψ ^ (N - 1)`. -/
def psiInv : R :=
  -r.psi ^ (N - 1)

/-- `ψ * ψ⁻¹ = 1`. -/
theorem psi_mul_psiInv : r.psi * r.psiInv = 1 := by
  rw [psiInv, mul_neg, ← pow_succ', Nat.sub_add_cancel r.pos, r.pow_eq_neg_one, neg_neg]

/-- `ψ⁻¹ * ψ = 1`. -/
theorem psiInv_mul_psi : r.psiInv * r.psi = 1 := by
  rw [mul_comm, r.psi_mul_psiInv]

/-- Explicit inverse of `(N : R)` extracted from `r.isUnit_natCast`. -/
noncomputable def natInv : R :=
  (r.isUnit_natCast.unit⁻¹ : Rˣ)

/-- `N⁻¹ * N = 1` in `R`. -/
theorem natInv_mul_natCast : r.natInv * (N : R) = 1 := by
  simp [natInv]

/-- `N * N⁻¹ = 1` in `R`. -/
theorem natCast_mul_natInv : (N : R) * r.natInv = 1 := by
  rw [mul_comm, r.natInv_mul_natCast]

/-- Existence of a `NegacyclicNttRoot (ZMod q) (2 ^ k)` for every prime `q` with
`2 ^ (k + 1) ∣ q - 1`. -/
theorem exists_of_prime_dvd {q k : ℕ} (hq : q.Prime) (hdvd : 2 ^ (k + 1) ∣ q - 1) :
    Nonempty (NegacyclicNttRoot (ZMod q) (2 ^ k)) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  rw [hcard] at hg
  obtain ⟨m, hm⟩ := hdvd
  let ψu : (ZMod q)ˣ := g ^ m
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hq2 := hq.two_le
    rw [hm0, mul_zero] at hm
    omega
  have hord : orderOf ψu = 2 ^ (k + 1) := by
    rw [orderOf_pow, hg, hm, Nat.gcd_eq_right (dvd_mul_left m _),
      Nat.mul_div_cancel _ hm_pos]
  have hpow2 : (ψu : ZMod q) ^ (2 ^ k) = -1 := by
    have hsq : ((ψu : ZMod q) ^ (2 ^ k)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← hord, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
        Units.val_one]
    have hne : (ψu : ZMod q) ^ (2 ^ k) ≠ 1 := by
      intro h1
      have h1u : ψu ^ (2 ^ k) = 1 := Units.ext (by simpa using h1)
      have hdvd' : 2 ^ (k + 1) ∣ 2 ^ k := hord ▸ orderOf_dvd_of_pow_eq_one h1u
      have hle := Nat.le_of_dvd (pow_pos two_pos k) hdvd'
      have hlt : 2 ^ k < 2 ^ (k + 1) := by
        rw [pow_succ]
        have : 0 < 2 ^ k := pow_pos two_pos k
        omega
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne
  have hunit : IsUnit ((2 ^ k : ℕ) : ZMod q) := by
    refine (ZMod.isUnit_iff_coprime (2 ^ k) q).mpr ?_
    have hodd : q ≠ 2 := by
      intro h2
      subst h2
      have h1 : 2 ^ (k + 1) ∣ 1 := by
        have h21 : 2 - 1 = 1 := rfl
        rw [h21] at hm
        exact ⟨m, hm⟩
      have hle := Nat.le_of_dvd one_pos h1
      have : 2 ≤ 2 ^ (k + 1) := by
        rw [pow_succ]
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 two_pos
        omega
      omega
    exact ((hq.coprime_iff_not_dvd).mpr fun h ↦
      hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)).symm.pow_left k
  exact ⟨NegacyclicNttRoot.ofPowTwo (ψu : ZMod q) hpow2 hunit⟩

end NegacyclicNttRoot

/-- Twisting a coefficient vector by powers `ψ ^ i`. -/
private def nttTwist {R : Type*} [CommRing R] {N : ℕ} (psi : R) (a : Fin N → R) : Fin N → R :=
  fun i ↦ psi ^ (i : ℕ) * a i

/-- Twisting converts negacyclic multiplication into cyclic convolution (`Cslib.cyclicConv`). -/
private theorem nttTwist_negacyclicMul {R : Type*} [CommRing R] {N : ℕ} {psi : R}
    (hpsi : psi ^ N = -1) (a b : Fin N → R) :
    nttTwist psi (negacyclicMul a b) = cyclicConv (nttTwist psi a) (nttTwist psi b) := by
  rcases N with _ | N
  · funext k; exact k.elim0
  funext k
  simp only [nttTwist, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply,
    cyclicConv, Finset.mul_sum]
  rw [← (Equiv.subLeft k).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.subLeft_apply]
  by_cases hjk : j.val ≤ k.val
  · have hsub : ((k - j : Fin (N + 1)) : ℕ) = k.val - j.val := by
      rw [Fin.val_sub, show N + 1 - j.val + k.val = (k.val - j.val) + (N + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hle : ((k - j : Fin (N + 1)) : ℕ) ≤ k.val := by omega
    rw [dite_eq_left hle]
    have hidx : (⟨k.val - ((k - j : Fin (N + 1)) : ℕ), by omega⟩ : Fin (N + 1)) = j := by
      ext; dsimp only; omega
    rw [hidx, hsub]
    have hpow : psi ^ j.val * psi ^ (k.val - j.val) = psi ^ k.val := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    calc psi ^ (k : ℕ) * (a j * b (k - j))
        = (psi ^ j.val * psi ^ (k.val - j.val)) * (a j * b (k - j)) := by rw [hpow]
      _ = psi ^ (j : ℕ) * a j * (psi ^ (k.val - j.val) * b (k - j)) := by ring
  · have hsub : ((k - j : Fin (N + 1)) : ℕ) = N + 1 + k.val - j.val := by
      rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
      omega
    have hgt : ¬ ((k - j : Fin (N + 1)) : ℕ) ≤ k.val := by omega
    rw [dite_eq_right hgt]
    have hidx : (⟨N + 1 + k.val - ((k - j : Fin (N + 1)) : ℕ), by omega⟩ : Fin (N + 1)) = j := by
      ext; dsimp only; omega
    rw [hidx, hsub]
    have hpow : psi ^ j.val * psi ^ (N + 1 + k.val - j.val) = -psi ^ k.val := by
      rw [← pow_add, show j.val + (N + 1 + k.val - j.val) = (N + 1) + k.val by omega,
        pow_add, hpsi, neg_one_mul]
    calc psi ^ (k : ℕ) * (-a j * b (k - j))
        = (-psi ^ k.val) * (a j * b (k - j)) := by ring
      _ = (psi ^ j.val * psi ^ (N + 1 + k.val - j.val)) * (a j * b (k - j)) := by rw [hpow]
      _ = psi ^ (j : ℕ) * a j * (psi ^ (N + 1 + k.val - j.val) * b (k - j)) := by ring

/-- Symmetry of the DFT kernel under negating the input vs output index. -/
private theorem dft_comp_neg_eq {R : Type*} [CommRing R] {N : ℕ} {ω : R}
    (hω : ω ^ N = 1) (A : Fin N → R) (k : Fin N) :
    dft ω (fun j ↦ dft ω A (-j)) k = dft ω (dft ω A) (-k) := by
  simp only [dft]
  refine Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun j ↦ ?_
  simp only [Equiv.neg_apply]
  congr 1
  have hnegCast : ∀ x : Fin N, (((-x : Fin N) : ℕ) : ZMod N) = -(x : ZMod N) := by
    intro x
    rw [Fin.val_neg']
    by_cases hx : (x : ℕ) = 0
    · simp [hx]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub (le_of_lt x.2), ZMod.natCast_self, zero_sub]
  have hmod : ((j : ℕ) * (k : ℕ)) % N = (((-j : Fin N) : ℕ) * ((-k : Fin N) : ℕ)) % N := by
    have hz : (((j : ℕ) * (k : ℕ) : ℕ) : ZMod N) =
        (((((-j : Fin N) : ℕ) * ((-k : Fin N) : ℕ)) : ℕ) : ZMod N) := by
      simp only [Nat.cast_mul, hnegCast, neg_mul_neg]
    have hval := congrArg ZMod.val hz
    simpa only [ZMod.val_natCast] using hval
  rw [pow_eq_pow_mod _ hω, hmod, ← pow_eq_pow_mod _ hω]

/-- Forward negacyclic NTT of a polynomial `a ∈ R[X]/(X^N + 1)`:
`NTT(a)(k) = ∑_{i=0}^{N-1} a_i ψ^{(2k+1)i} = dft (ψ ^ 2) (fun i ↦ ψ ^ i * a_i) k`. -/
def negacyclicNTTFun {R : Type*} [CommRing R] {N : ℕ} (r : NegacyclicNttRoot R N)
    (a : Negacyclic R N) : Fin N → R :=
  dft (r.psi ^ 2) (nttTwist r.psi a.coeffs)

/-- Inverse negacyclic NTT (INTT) mapping evaluation vectors back to `Negacyclic R N`. -/
noncomputable def negacyclicINTTFun {R : Type*} [CommRing R] {N : ℕ}
    (r : NegacyclicNttRoot R N) (A : Fin N → R) : Negacyclic R N :=
  Negacyclic.ofCoeffs fun j ↦
    r.natInv * r.psiInv ^ (j : ℕ) * dft (r.psi ^ 2) A (-j)

/-- The negacyclic NTT as an `R`-algebra isomorphism `Negacyclic R N ≃ₐ[R] (Fin N → R)`
(`main.tex:157, 216, 222-226`). -/
noncomputable def negacyclicNTT {R : Type*} [CommRing R] {N : ℕ}
    (r : NegacyclicNttRoot R N) : Negacyclic R N ≃ₐ[R] (Fin N → R) where
  toFun := negacyclicNTTFun r
  invFun := negacyclicINTTFun r
  left_inv a := by
    have : NeZero N := ⟨r.pos.ne'⟩
    ext j
    simp only [negacyclicINTTFun, negacyclicNTTFun, Negacyclic.coeffs_ofCoeffs]
    rw [Cslib.dft_dft_neg r.isPrincipalRoot_sq]
    simp only [nttTwist]
    calc r.natInv * r.psiInv ^ (j : ℕ) * ((N : R) * (r.psi ^ (j : ℕ) * a.coeffs j))
        = (r.natInv * (N : R)) * (r.psiInv * r.psi) ^ (j : ℕ) * a.coeffs j := by
            rw [mul_pow]; ring
      _ = a.coeffs j := by rw [r.natInv_mul_natCast, r.psiInv_mul_psi, one_pow, mul_one, one_mul]
  right_inv A := by
    have : NeZero N := ⟨r.pos.ne'⟩
    funext k
    simp only [negacyclicNTTFun, negacyclicINTTFun, Negacyclic.coeffs_ofCoeffs]
    have hsimp : nttTwist r.psi (fun j ↦ r.natInv * r.psiInv ^ (j : ℕ) * dft (r.psi ^ 2) A (-j)) =
        fun i : Fin N ↦ r.natInv * dft (r.psi ^ 2) A (-i) := by
      funext i
      simp only [nttTwist]
      calc r.psi ^ (i : ℕ) * (r.natInv * r.psiInv ^ (i : ℕ) * dft (r.psi ^ 2) A (-i))
          = r.natInv * (r.psi * r.psiInv) ^ (i : ℕ) * dft (r.psi ^ 2) A (-i) := by
              rw [mul_pow]; ring
        _ = r.natInv * dft (r.psi ^ 2) A (-i) := by rw [r.psi_mul_psiInv, one_pow, mul_one]
    rw [hsimp]
    have hpull : dft (r.psi ^ 2) (fun i ↦ r.natInv * dft (r.psi ^ 2) A (-i)) k =
        r.natInv * dft (r.psi ^ 2) (fun i ↦ dft (r.psi ^ 2) A (-i)) k := by
      change (∑ i : Fin N, (r.natInv * dft (r.psi ^ 2) A (-i)) * (r.psi ^ 2) ^ ((i : ℕ) * k)) =
        r.natInv * ∑ i : Fin N, dft (r.psi ^ 2) A (-i) * (r.psi ^ 2) ^ ((i : ℕ) * k)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpull, dft_comp_neg_eq r.isPrincipalRoot_sq.pow_eq_one,
      Cslib.dft_dft_neg r.isPrincipalRoot_sq, ← mul_assoc, r.natInv_mul_natCast, one_mul]
  map_mul' a b := by
    funext k
    simp only [negacyclicNTTFun, Negacyclic.coeffs_mul, Pi.mul_apply]
    rw [nttTwist_negacyclicMul r.pow_eq_neg_one,
      Cslib.dft_cyclicConv r.isPrincipalRoot_sq.pow_eq_one]
  map_add' a b := by
    funext k
    simp only [negacyclicNTTFun, Negacyclic.coeffs_add, Pi.add_apply, dft, nttTwist,
      mul_add, add_mul, Finset.sum_add_distrib]
  commutes' c := by
    funext k
    simp only [negacyclicNTTFun, dft, nttTwist, Negacyclic.coeffs_algebraMap, Pi.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : (⟨0, r.pos⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, r.pos⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd h0 h

/-- Explicit evaluation formula for the negacyclic NTT:
`negacyclicNTT r a k = ∑ i : Fin N, a.coeffs i * ψ ^ ((2 * k + 1) * i)`. -/
theorem negacyclicNTT_apply {R : Type*} [CommRing R] {N : ℕ} (r : NegacyclicNttRoot R N)
    (a : Negacyclic R N) (k : Fin N) :
    negacyclicNTT r a k = ∑ i : Fin N, a.coeffs i * r.psi ^ ((2 * (k : ℕ) + 1) * (i : ℕ)) := by
  change dft (r.psi ^ 2) (nttTwist r.psi a.coeffs) k = _
  simp only [dft, nttTwist]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_right_comm, ← pow_add]
  have hexp : (i : ℕ) + 2 * ((i : ℕ) * (k : ℕ)) = (2 * (k : ℕ) + 1) * (i : ℕ) := by ring
  rw [hexp, mul_comm (r.psi ^ _)]

/-- A family of negacyclic NTT roots across every channel `q_j` of an RNS modulus chain `M`. -/
structure RnsNttSystem {L : ℕ} (M : RnsModuli L) (N : ℕ) where
  /-- The negacyclic NTT root for the `j`-th RNS modulus `q_j`. -/
  root : ∀ j : Fin L, NegacyclicNttRoot (ZMod (M.q j)) N

namespace RnsNttSystem

variable {L N : ℕ} {M : RnsModuli L} (sys : RnsNttSystem M N)

/-- The negacyclic NTT algebra equivalence on the `j`-th RNS channel `q_j`. -/
noncomputable def ntt (j : Fin L) :
    Negacyclic (ZMod (M.q j)) N ≃ₐ[ZMod (M.q j)] (Fin N → ZMod (M.q j)) :=
  negacyclicNTT (sys.root j)

/-- Restrict an `RnsNttSystem` to the first `k ≤ L` moduli. -/
@[expose] def take (k : ℕ) (hk : k ≤ L) : RnsNttSystem (M.take k hk) N where
  root j := sys.root ⟨j.1, lt_of_lt_of_le j.2 hk⟩

@[simp]
theorem take_ntt (k : ℕ) (hk : k ≤ L) (j : Fin k) :
    (sys.take k hk).ntt j = sys.ntt ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  rfl

end RnsNttSystem

/-! ### Fast Basis Conversion (`BConv`), `ModDown`, and Scaled Basis Conversion (`scBConv`) -/

/-- Exact integer reconstruction computed by fast basis conversion (`eq: basis conversion`,
`main.tex:206-208`): `∑_{j=0}^{L-1} [q̂_j⁻¹ x_j]_{q_j} · q̂_j`. -/
def bconvInt {L : ℕ} (M : RnsModuli L) (x : ∀ j : Fin L, ZMod (M.q j)) : ℕ :=
  ∑ j : Fin L, (((M.qHat j : ZMod (M.q j))⁻¹ * x j).val) * M.qHat j

/-- Scalar fast basis conversion `BConv(x, q, p)` (`eq: basis conversion`, `main.tex:206-208`). -/
def bconvScalar {L : ℕ} (M : RnsModuli L) (x : ∀ j : Fin L, ZMod (M.q j)) (p : ℕ) : ZMod p :=
  (bconvInt M x : ZMod p)

/-- Polynomial fast basis conversion applied coefficientwise on `Negacyclic`. -/
def bconvPoly {L N : ℕ} (M : RnsModuli L)
    (a : ∀ j : Fin L, Negacyclic (ZMod (M.q j)) N) (p : ℕ) : Negacyclic (ZMod p) N :=
  Negacyclic.ofCoeffs fun k ↦ bconvScalar M (fun j ↦ (a j).coeffs k) p

/-- **Exact CRT congruence of `BConv`**: `bconvInt M x ≡ x j [MOD q_j]` for every channel `j`. -/
theorem bconvInt_modEq {L : ℕ} (M : RnsModuli L) (x : ∀ j : Fin L, ZMod (M.q j)) (j : Fin L) :
    (bconvInt M x : ZMod (M.q j)) = x j := by
  have : NeZero (M.q j) := ⟨M.q_ne_zero j⟩
  unfold bconvInt
  rw [Nat.cast_sum, Finset.sum_eq_single j]
  · rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, M.qHat_mul_inv j, one_mul]
  · intro i _ hij
    rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff (M.qHat i) (M.q j)).mpr
      (M.q_dvd_qHat_of_ne hij.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Upper bound on the fast basis conversion lift: `bconvInt M x < L * Q` for `L > 0`. -/
theorem bconvInt_lt {L : ℕ} (M : RnsModuli L) (x : ∀ j : Fin L, ZMod (M.q j)) (hL : 0 < L) :
    bconvInt M x < L * M.modulus := by
  have hterm : ∀ j : Fin L, (((M.qHat j : ZMod (M.q j))⁻¹ * x j).val) * M.qHat j < M.modulus := by
    intro j
    have : NeZero (M.q j) := ⟨M.q_ne_zero j⟩
    have hlt : (((M.qHat j : ZMod (M.q j))⁻¹ * x j).val) < M.q j := ZMod.val_lt _
    have hpos : 0 < M.qHat j := Finset.prod_pos fun k _ ↦ M.pos k
    calc (((M.qHat j : ZMod (M.q j))⁻¹ * x j).val) * M.qHat j
        < M.q j * M.qHat j := Nat.mul_lt_mul_of_pos_right hlt hpos
      _ = M.modulus := by rw [mul_comm, M.qHat_mul_self j]
  calc bconvInt M x
      < ∑ _j : Fin L, M.modulus :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hL))
          fun j _ ↦ hterm j
    _ = L * M.modulus := by simp

/-- **Fast basis conversion overflow theorem** (`[FV-RNS]`, `main.tex:204-209`):
`bconvInt M x` differs from the canonical CRT representative in `[0, Q)` by an integer multiple
`v * Q` with `0 ≤ v < L` (when `0 < L`). -/
theorem bconvInt_eq_canonical_add_mul {L : ℕ} (M : RnsModuli L)
    (x : ∀ j : Fin L, ZMod (M.q j)) :
    ∃ v : ℕ, (0 < L → v < L) ∧ bconvInt M x = ((rnsScalarEquiv M).symm x).val + v * M.modulus := by
  have : NeZero M.modulus := ⟨M.modulus_ne_zero⟩
  have hmod : (bconvInt M x : ZMod M.modulus) = (rnsScalarEquiv M).symm x := by
    apply (rnsScalarEquiv M).injective
    funext j
    rw [RingEquiv.apply_symm_apply, rnsScalarEquiv_apply, map_natCast, bconvInt_modEq]
  have hval : bconvInt M x % M.modulus = ((rnsScalarEquiv M).symm x).val := by
    rw [← hmod, ZMod.val_natCast]
  refine ⟨bconvInt M x / M.modulus, fun hL ↦ ?_, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact bconvInt_lt M x hL)
  · rw [← hval, mul_comm, Nat.mod_add_div]

/-- Scaled basis conversion `scBConv(y, p, q)` (`eq: scBconv`, `main.tex:285-290`):
`∑_{i=0}^{K-1} [p̂_i⁻¹ y_i]_{p_i} · p_i⁻¹ (mod q)`. -/
def scBconvScalar {K : ℕ} (P : RnsModuli K) (y : ∀ i : Fin K, ZMod (P.q i)) (q : ℕ) : ZMod q :=
  ∑ i : Fin K, ((((P.qHat i : ZMod (P.q i))⁻¹ * y i).val : ℕ) : ZMod q) * (P.q i : ZMod q)⁻¹

/-- Polynomial scaled basis conversion applied coefficientwise on `Negacyclic`. -/
def scBconvPoly {K N : ℕ} (P : RnsModuli K)
    (a : ∀ i : Fin K, Negacyclic (ZMod (P.q i)) N) (q : ℕ) : Negacyclic (ZMod q) N :=
  Negacyclic.ofCoeffs fun k ↦ scBconvScalar P (fun i ↦ (a i).coeffs k) q

/-- **Scaled basis conversion identity** (`eq: scBconv`, `main.tex:285-290`):
When `gcd(P, q) = 1`, pre-multiplying `BConv` by `P⁻¹ mod q` collapses `P⁻¹ · p̂_i` to `p_i⁻¹`
in `ZMod q`. -/
theorem inv_modulus_mul_bconvScalar_eq_scBconvScalar {K : ℕ} (P : RnsModuli K)
    (y : ∀ i : Fin K, ZMod (P.q i)) (q : ℕ) (hcop : Nat.Coprime P.modulus q) :
    (P.modulus : ZMod q)⁻¹ * bconvScalar P y q = scBconvScalar P y q := by
  unfold bconvScalar bconvInt scBconvScalar
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul]
  have hunitP : IsUnit (P.modulus : ZMod q) := (ZMod.isUnit_iff_coprime P.modulus q).mpr hcop
  have hunitQi : IsUnit (P.q i : ZMod q) :=
    (ZMod.isUnit_iff_coprime (P.q i) q).mpr (hcop.coprime_dvd_left (P.q_dvd_modulus i))
  have hPinv : (P.modulus : ZMod q)⁻¹ * (P.qHat i : ZMod q) = (P.q i : ZMod q)⁻¹ := by
    have hmul : (P.q i : ZMod q) * ((P.modulus : ZMod q)⁻¹ * (P.qHat i : ZMod q)) = 1 := by
      calc (P.q i : ZMod q) * ((P.modulus : ZMod q)⁻¹ * (P.qHat i : ZMod q))
          = (P.modulus : ZMod q)⁻¹ * ((P.qHat i : ZMod q) * (P.q i : ZMod q)) := by ring
        _ = (P.modulus : ZMod q)⁻¹ * (P.modulus : ZMod q) := by
            rw [← Nat.cast_mul, P.qHat_mul_self i]
        _ = 1 := by rw [mul_comm, ZMod.mul_inv_of_unit _ hunitP]
    calc (P.modulus : ZMod q)⁻¹ * (P.qHat i : ZMod q)
        = (P.q i : ZMod q)⁻¹ *
            ((P.q i : ZMod q) * ((P.modulus : ZMod q)⁻¹ * (P.qHat i : ZMod q))) := by
            rw [← mul_assoc, mul_comm ((P.q i : ZMod q)⁻¹), ZMod.mul_inv_of_unit _ hunitQi,
              one_mul]
      _ = (P.q i : ZMod q)⁻¹ := by rw [hmul, mul_one]
  calc (P.modulus : ZMod q)⁻¹ *
        (((((P.qHat i : ZMod (P.q i))⁻¹ * y i).val : ℕ) : ZMod q) * (P.qHat i : ZMod q))
      = ((((P.qHat i : ZMod (P.q i))⁻¹ * y i).val : ℕ) : ZMod q) *
          ((P.modulus : ZMod q)⁻¹ * (P.qHat i : ZMod q)) := by ring
    _ = ((((P.qHat i : ZMod (P.q i))⁻¹ * y i).val : ℕ) : ZMod q) * (P.q i : ZMod q)⁻¹ := by
        rw [hPinv]

/-- Polynomial version of the scaled basis conversion identity
(`eq: scBconv`, `main.tex:285-290`). -/
theorem inv_modulus_smul_bconvPoly_eq_scBconvPoly {K N : ℕ} (P : RnsModuli K)
    (a : ∀ i : Fin K, Negacyclic (ZMod (P.q i)) N) (q : ℕ) (hcop : Nat.Coprime P.modulus q) :
    (P.modulus : ZMod q)⁻¹ • bconvPoly P a q = scBconvPoly P a q := by
  ext k
  simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, bconvPoly, scBconvPoly,
    Negacyclic.coeffs_ofCoeffs] using
    inv_modulus_mul_bconvScalar_eq_scBconvScalar P (fun i ↦ (a i).coeffs k) q hcop

/-- Scalar ModDown operation (`eq: moddown operation`, `main.tex:210-214`):
`[P⁻¹ (c_Q - BConv(c_P, P, q))]_q`. -/
def modDownScalar {K : ℕ} (P : RnsModuli K) (q : ℕ)
    (cP : ∀ i : Fin K, ZMod (P.q i)) (cQ : ZMod q) : ZMod q :=
  (P.modulus : ZMod q)⁻¹ * (cQ - bconvScalar P cP q)

/-- Polynomial ModDown operation (`eq: moddown operation`, `main.tex:210-214`). -/
def modDownPoly {K N : ℕ} (P : RnsModuli K) (q : ℕ)
    (cP : ∀ i : Fin K, Negacyclic (ZMod (P.q i)) N) (cQ : Negacyclic (ZMod q) N) :
    Negacyclic (ZMod q) N :=
  (P.modulus : ZMod q)⁻¹ • (cQ - bconvPoly P cP q)

/-- Rewriting `modDownPoly` in terms of `scBconvPoly` (`eq: moddown operation` + `eq: scBconv`). -/
theorem modDownPoly_eq_sub_scBconvPoly {K N : ℕ} (P : RnsModuli K) (q : ℕ)
    (hcop : Nat.Coprime P.modulus q)
    (cP : ∀ i : Fin K, Negacyclic (ZMod (P.q i)) N) (cQ : Negacyclic (ZMod q) N) :
    modDownPoly P q cP cQ = (P.modulus : ZMod q)⁻¹ • cQ - scBconvPoly P cP q := by
  rw [modDownPoly, smul_sub, inv_modulus_smul_bconvPoly_eq_scBconvPoly P cP q hcop]

/-- **Exact CRT divisibility and quotient theorem for ModDown** (`eq: moddown operation`):
For any integer `c` and `cbar = bconvInt P (c mod P)`, `P` divides `c - cbar` exactly, and
`((c - cbar) / P : ℤ) mod q` equals `modDownScalar P q (c mod P) (c mod q)`. -/
theorem modDownScalar_exact {K : ℕ} (P : RnsModuli K) (q : ℕ) (hcop : Nat.Coprime P.modulus q)
    (c : ℤ) :
    ((P.modulus : ℤ) ∣ (c - (bconvInt P (fun i ↦ (c : ZMod (P.q i))) : ℤ))) ∧
      (((c - (bconvInt P (fun i ↦ (c : ZMod (P.q i))) : ℤ)) / (P.modulus : ℤ) : ℤ) : ZMod q) =
        modDownScalar P q (fun i ↦ (c : ZMod (P.q i))) (c : ZMod q) := by
  let cbar : ℕ := bconvInt P fun i ↦ (c : ZMod (P.q i))
  have hmodP : ((c - (cbar : ℤ) : ℤ) : ZMod P.modulus) = 0 := by
    apply (rnsScalarEquiv P).injective
    funext i
    rw [map_zero, rnsScalarEquiv_apply, map_intCast]
    change ((c - (cbar : ℤ) : ℤ) : ZMod (P.q i)) = 0
    rw [Int.cast_sub, Int.cast_natCast, bconvInt_modEq, sub_self]
  have hdvd : (P.modulus : ℤ) ∣ (c - (cbar : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (c - (cbar : ℤ)) P.modulus).mp hmodP
  refine ⟨hdvd, ?_⟩
  have hunitP : IsUnit (P.modulus : ZMod q) := (ZMod.isUnit_iff_coprime P.modulus q).mpr hcop
  have hmul : (P.modulus : ZMod q) *
      (((c - (cbar : ℤ)) / (P.modulus : ℤ) : ℤ) : ZMod q) =
      (c : ZMod q) - bconvScalar P (fun i ↦ (c : ZMod (P.q i))) q := by
    have hmulZ : (P.modulus : ℤ) * ((c - (cbar : ℤ)) / (P.modulus : ℤ)) = c - (cbar : ℤ) :=
      Int.mul_ediv_cancel' hdvd
    have hcast := congrArg (Int.cast (R := ZMod q)) hmulZ
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, bconvScalar] using hcast
  unfold modDownScalar
  rw [← hmul, ← mul_assoc, mul_comm ((P.modulus : ZMod q)⁻¹), ZMod.mul_inv_of_unit _ hunitP,
    one_mul]

/-! ### Single Rescaling (`rs` and NTT-domain `RS`) -/

/-- Lift each coefficient of a polynomial in `Negacyclic (ZMod p) N` to its canonical residue in
`[0, p)` and reduce modulo `q`. -/
def liftCastPoly (p q N : ℕ) (a : Negacyclic (ZMod p) N) : Negacyclic (ZMod q) N :=
  Negacyclic.ofCoeffs fun k ↦ ((a.coeffs k).val : ZMod q)

@[simp]
theorem coeffs_liftCastPoly (p q N : ℕ) (a : Negacyclic (ZMod p) N) (k : Fin N) :
    (liftCastPoly p q N a).coeffs k = ((a.coeffs k).val : ZMod q) := by
  rfl

/-- Coefficient-domain single rescaling `rs` (`eq: 1-rs`, `main.tex:219-221`), eliminating the
last modulus `q_L` from an `(L + 1)`-channel RNS polynomial. -/
def singleRescale {L N : ℕ} (M : RnsModuli (L + 1))
    (a : ∀ j : Fin (L + 1), Negacyclic (ZMod (M.q j)) N) (j : Fin L) :
    Negacyclic (ZMod (M.q j.castSucc)) N :=
  (M.q (Fin.last L) : ZMod (M.q j.castSucc))⁻¹ •
    (a j.castSucc - liftCastPoly (M.q (Fin.last L)) (M.q j.castSucc) N (a (Fin.last L)))

/-- Explicit formula for `singleRescale`. -/
theorem singleRescale_eq {L N : ℕ} (M : RnsModuli (L + 1))
    (a : ∀ j : Fin (L + 1), Negacyclic (ZMod (M.q j)) N) (j : Fin L) :
    singleRescale M a j = (M.q (Fin.last L) : ZMod (M.q j.castSucc))⁻¹ •
      (a j.castSucc - liftCastPoly (M.q (Fin.last L)) (M.q j.castSucc) N (a (Fin.last L))) := by
  rfl

/-- NTT-domain single rescaling `RS` (`eq: 1 rs NTT`, `main.tex:223-225`). -/
noncomputable def singleRescaleNtt {L N : ℕ} {M : RnsModuli (L + 1)}
    (sys : RnsNttSystem M N) (A : ∀ j : Fin (L + 1), Fin N → ZMod (M.q j)) (j : Fin L) :
    Fin N → ZMod (M.q j.castSucc) :=
  (M.q (Fin.last L) : ZMod (M.q j.castSucc))⁻¹ •
    (A j.castSucc -
      sys.ntt j.castSucc
        (liftCastPoly (M.q (Fin.last L)) (M.q j.castSucc) N
          ((sys.ntt (Fin.last L)).symm (A (Fin.last L)))))

/-- **Commutation of `RS` with `NTT`** (`eq: 1 rs NTT` vs `eq: 1-rs`, `main.tex:219-225`):
Applying NTT-domain single rescaling to `NTT(a)` yields `NTT(rs(a))`. -/
theorem singleRescaleNtt_eq_ntt_singleRescale {L N : ℕ} {M : RnsModuli (L + 1)}
    (sys : RnsNttSystem M N) (a : ∀ j : Fin (L + 1), Negacyclic (ZMod (M.q j)) N) (j : Fin L) :
    singleRescaleNtt sys (fun i ↦ sys.ntt i (a i)) j =
      sys.ntt j.castSucc (singleRescale M a j) := by
  simp only [singleRescaleNtt, singleRescale, AlgEquiv.symm_apply_apply, map_smul, map_sub]

/-- Reduce an integer polynomial `p ∈ ℤ[X]/(X^N + 1)` into RNS representation modulo `M`. -/
def rnsInt {L N : ℕ} (M : RnsModuli L) (p : Negacyclic ℤ N) (j : Fin L) :
    Negacyclic (ZMod (M.q j)) N :=
  negacyclicMapHom (Int.castRingHom (ZMod (M.q j))) p

@[simp]
theorem coeffs_rnsInt {L N : ℕ} (M : RnsModuli L) (p : Negacyclic ℤ N) (j : Fin L) (k : Fin N) :
    (rnsInt M p j).coeffs k = (p.coeffs k : ZMod (M.q j)) := by
  rfl

/-- Coefficientwise Euclidean division of an integer polynomial by a positive modulus `q`. -/
def polyEdiv {N : ℕ} (p : Negacyclic ℤ N) (q : ℕ) : Negacyclic ℤ N :=
  Negacyclic.ofCoeffs fun k ↦ p.coeffs k / (q : ℤ)

@[simp]
theorem coeffs_polyEdiv {N : ℕ} (p : Negacyclic ℤ N) (q : ℕ) (k : Fin N) :
    (polyEdiv p q).coeffs k = p.coeffs k / (q : ℤ) := by
  rfl

/-- Exact single-step integer Euclidean division identity on arbitrary pair of distinct channels
`j ≠ k` in `M`. -/
theorem rescaleStep_rnsInt {L N : ℕ} (M : RnsModuli L) (p : Negacyclic ℤ N)
    {j k : Fin L} (hjk : j ≠ k) :
    (M.q k : ZMod (M.q j))⁻¹ •
        (rnsInt M p j - liftCastPoly (M.q k) (M.q j) N (rnsInt M p k)) =
      rnsInt M (polyEdiv p (M.q k)) j := by
  have : NeZero (M.q k) := ⟨M.q_ne_zero k⟩
  have hunit : IsUnit (M.q k : ZMod (M.q j)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (M.coprime hjk.symm)
  ext c
  simp only [Negacyclic.coeffs_smul, Negacyclic.coeffs_sub, coeffs_rnsInt, coeffs_liftCastPoly,
    coeffs_polyEdiv, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hediv : (M.q k : ℤ) * (p.coeffs c / (M.q k : ℤ)) =
      p.coeffs c - p.coeffs c % (M.q k : ℤ) := by
    have h := Int.mul_ediv_add_emod (p.coeffs c) (M.q k : ℤ)
    omega
  have hval : (((p.coeffs c : ZMod (M.q k)).val : ℕ) : ℤ) = p.coeffs c % (M.q k : ℤ) :=
    ZMod.val_intCast (p.coeffs c)
  have hcast : (M.q k : ZMod (M.q j)) * ((p.coeffs c / (M.q k : ℤ) : ℤ) : ZMod (M.q j)) =
      (p.coeffs c : ZMod (M.q j)) - ((p.coeffs c : ZMod (M.q k)).val : ZMod (M.q j)) := by
    have hc := congrArg (Int.cast (R := ZMod (M.q j))) hediv
    rw [← hval] at hc
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub] using hc
  rw [← hcast, ← mul_assoc, mul_comm ((M.q k : ZMod (M.q j))⁻¹),
    ZMod.mul_inv_of_unit _ hunit, one_mul]

/-- **Exact integer Euclidean division semantics of single rescaling** (`eq: 1-rs`):
Applying `singleRescale` to the RNS representation of any integer polynomial `p` yields the
exact RNS representation of `⌊p / q_L⌋` modulo `q₀, …, q_{L-1}`. -/
theorem singleRescale_rnsInt {L N : ℕ} (M : RnsModuli (L + 1)) (p : Negacyclic ℤ N) (j : Fin L) :
    singleRescale M (rnsInt M p) j =
      rnsInt (M.take L (Nat.le_succ L)) (polyEdiv p (M.q (Fin.last L))) j := by
  have : NeZero (M.q (Fin.last L)) := ⟨M.q_ne_zero (Fin.last L)⟩
  have hcop : Nat.Coprime (M.q (Fin.last L)) (M.q j.castSucc) :=
    M.coprime (Fin.ne_of_gt (Fin.castSucc_lt_last j))
  have hunit : IsUnit (M.q (Fin.last L) : ZMod (M.q j.castSucc)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  ext k
  change (M.q (Fin.last L) : ZMod (M.q j.castSucc))⁻¹ *
      ((p.coeffs k : ZMod (M.q j.castSucc)) -
        ((p.coeffs k : ZMod (M.q (Fin.last L))).val : ZMod (M.q j.castSucc))) =
      ((p.coeffs k / (M.q (Fin.last L) : ℤ) : ℤ) : ZMod (M.q j.castSucc))
  have hediv : (M.q (Fin.last L) : ℤ) * (p.coeffs k / (M.q (Fin.last L) : ℤ)) =
      p.coeffs k - p.coeffs k % (M.q (Fin.last L) : ℤ) := by
    have h := Int.mul_ediv_add_emod (p.coeffs k) (M.q (Fin.last L) : ℤ)
    omega
  have hval : (((p.coeffs k : ZMod (M.q (Fin.last L))).val : ℕ) : ℤ) =
      p.coeffs k % (M.q (Fin.last L) : ℤ) :=
    ZMod.val_intCast (p.coeffs k)
  have hcast : ((M.q (Fin.last L) : ZMod (M.q j.castSucc))) *
      ((p.coeffs k / (M.q (Fin.last L) : ℤ) : ℤ) : ZMod (M.q j.castSucc)) =
      (p.coeffs k : ZMod (M.q j.castSucc)) -
        ((p.coeffs k : ZMod (M.q (Fin.last L))).val : ZMod (M.q j.castSucc)) := by
    have hc := congrArg (Int.cast (R := ZMod (M.q j.castSucc))) hediv
    rw [← hval] at hc
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub] using hc
  rw [← hcast, ← mul_assoc, mul_comm ((M.q (Fin.last L) : ZMod (M.q j.castSucc))⁻¹),
    ZMod.mul_inv_of_unit _ hunit, one_mul]

end Papers.arxiv_2601_15401
