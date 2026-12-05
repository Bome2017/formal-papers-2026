module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Sai Mineesh Reddy, Navin Kashyap,
   "Asymptotically good CSS codes that realize the logical transversal Clifford group
   fault-tolerantly", arXiv:2601.08568 (v2), https://arxiv.org/abs/2601.08568. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08568.Preliminaries
public import Papers.arxiv_2601_08568.SignedCSS
public import Papers.arxiv_2601_08568.DivisibleCSS
public import Papers.arxiv_2601_08568.CSSTCharacterization
public import Papers.arxiv_2601_08568.DivisibleRepetition

import PaperLib.InformationTheory.Coding.TypeIIAsymptotic
import Mathlib.Tactic.FinCases

/-!
# Logical Action of Transversal $T$ on CSS-T Codes (`arXiv:2601.08568v2`, §4.1–§4.3, Appendix D)

Formalizes Sections 4.1–4.3 and Appendix D of Reddy–Kashyap (`arXiv:2601.08568v2`) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers using standard Lean axioms:

1. **Appendix D Lemma 24 (`lemma_6`)**: explicit logical action of physical transversal
   $T^{\otimes n}$ on every encoded computational basis ket $|a\rangle_L$ of a signed CSS-T code.
2. **Gap in Rengaswamy et al. (`rcnp2020_gap_counterexample`)**: explicit $[[24, 2]]$ CSS-T code
   $\mathrm{CSS}(C_1^{(2)}, C_2^{(2)}, 0, 0)$ satisfying the unsigned RCNP2020 criterion while
   transversal $T$ realizes logical $Z^{\otimes 2}$ rather than the logical identity.
3. **Revised logical identity and transversal-$T$ characterizations (Theorem 17: `theorem_19`,
   `theorem_19_quotient`; Theorem 18: `theorem_20`)**: exact congruence criteria modulo $8$
   accounting for the $Z$-signature $s_Z$.
4. **Doubled CSS-T comparison (Lemma 19: `lemma_19`; Remark 20: `sZ_contrast_remark`)**: every
   doubled CSS code with $Z$-signature $s_Z = (1, 0)$ is CSS-T and realizes the logical identity
   under transversal $T$, contrasting with $s_Z = 0$ where doubled Step 1 codes realize logical
   $(S^\dagger)^{\otimes t}$.
-/

public section

namespace Papers.arxiv_2601_08568

open scoped Matrix MatrixGroups InnerProductSpace
open QuantumInformation TauCeti

section Helpers

private lemma exp_I_ofReal_mem_unitary (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have hstar : star (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    change starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) = _
    rw [← Complex.exp_conj]
    simp
  rw [hstar, ← Complex.exp_add, ← Complex.exp_add]
  constructor <;> simp

private lemma unitary_coe_ne_zero (γ : unitary ℂ) : (γ : ℂ) ≠ 0 := by
  intro h0
  have h1 := Unitary.coe_star_mul_self γ
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

private lemma eq_of_smul_eq_smul_of_ne_zero {n : ℕ} {c₁ c₂ : ℂ} {ψ : QubitSpace n}
    (hψ : ψ ≠ 0) (h : c₁ • ψ = c₂ • ψ) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • ψ = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hψ)

private lemma zmod8_hammingNorm_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    (hammingNorm (u + v) : ZMod 8) =
      (hammingNorm u : ZMod 8) + (hammingNorm v : ZMod 8) -
        2 * (hammingNorm (u * v) : ZMod 8) := by
  have hz : (hammingNorm (u + v) : ℤ) =
      (hammingNorm u : ℤ) + (hammingNorm v : ℤ) - 2 * (hammingNorm (u * v) : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (hammingNorm_add_add_two_mul_hammingNorm_mul u v)
    push_cast at h
    omega
  have h8 := congrArg (Int.cast (R := ZMod 8)) hz
  simpa using h8

private lemma mul_self_zmod2_vec {ι : Type*} (x : ι → ZMod 2) : x * x = x :=
  funext fun i ↦ (by decide : ∀ a : ZMod 2, a * a = a) (x i)

private lemma dotProduct_repPowTwoVec {m : ℕ} (p : ℕ) (u v : Fin m → ZMod 2) :
    repPowTwoVec p u ⬝ᵥ repPowTwoVec p v = (2 ^ p : ZMod 2) * (u ⬝ᵥ v) := by
  rw [dotProduct, dotProduct]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin (2 ^ p) × Fin m ↦ u q.2 * v q.2)
    (fun i : Fin (2 ^ p * m) ↦ repPowTwoVec p u i * repPowTwoVec p v i)
    fun ⟨j, r⟩ ↦ by rw [repPowTwoVec_finProdFinEquiv, repPowTwoVec_finProdFinEquiv]]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  rfl

private lemma not_realizesLogicalUnitary_one_of_rzPowTwo_inv {n k : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} {sX sZ : Fin n → ZMod 2}
    {y : Fin k → (Fin n → ZMod 2)} {U_phys : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hk : 0 < k) {m : ℕ} (hphase : Complex.exp (-Complex.I * Real.pi / 2 ^ m) ≠ 1)
    (hrot : RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys
      (transversalU (n := k) (rzPowTwoU m))⁻¹) :
    ¬ RealizesLogicalUnitary C₁ C₂ sX sZ y U_phys 1 := by
  intro hid
  obtain ⟨_, γ, hγ⟩ := (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp hrot
  obtain ⟨_, δ, hδ⟩ := (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp hid
  have h0rot := hγ (ket (fun i ↦ decide ((0 : Fin k → ZMod 2) i = 1)))
  have h0id := hδ (ket (fun i ↦ decide ((0 : Fin k → ZMod 2) i = 1)))
  rw [encodeLinearMap_ket, applyUnitary_transversalU_rzPowTwoU_inv_ket, hammingNorm_zero,
    Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_smul, encodeLinearMap_ket] at h0rot
  simp only [encodeLinearMap_ket, applyUnitary_one, LinearIsometryEquiv.coe_refl, id_eq] at h0id
  have hγδ : (γ : ℂ) = (δ : ℂ) :=
    eq_of_smul_eq_smul_of_ne_zero (encodedKet_ne_zero C₂ sX sZ y 0) (h0rot.symm.trans h0id)
  let e₀ : Fin k → ZMod 2 := Pi.single ⟨0, hk⟩ 1
  have he₀_wt : hammingNorm e₀ = 1 := by
    rw [hammingNorm, Finset.card_eq_one]
    exact ⟨⟨0, hk⟩, by ext j; simp [e₀, Pi.single_apply]⟩
  have h1rot := hγ (ket (fun i ↦ decide (e₀ i = 1)))
  have h1id := hδ (ket (fun i ↦ decide (e₀ i = 1)))
  rw [encodeLinearMap_ket, applyUnitary_transversalU_rzPowTwoU_inv_ket, he₀_wt, Nat.cast_one,
    mul_one, map_smul, encodeLinearMap_ket, smul_smul] at h1rot
  simp only [encodeLinearMap_ket, applyUnitary_one, LinearIsometryEquiv.coe_refl, id_eq] at h1id
  have hmul := eq_of_smul_eq_smul_of_ne_zero (encodedKet_ne_zero C₂ sX sZ y e₀)
    (h1rot.symm.trans h1id)
  rw [← hγδ] at hmul
  have heq : (γ : ℂ) * Complex.exp (-Complex.I * Real.pi / 2 ^ m) = (γ : ℂ) * 1 := by
    simpa only [mul_one] using hmul
  exact hphase (mul_left_cancel₀ (unitary_coe_ne_zero γ) heq)

end Helpers

section LogicalActionAndTheorem19And20

variable {n k : ℕ}

/-- **Lemma 24** (Appendix D): on a CSS-T code $\mathrm{CSS}(C_1, C_2, s_X, s_Z)$, physical
transversal $T^{\otimes n}$ acts on the encoded basis state $|a\rangle_L$ by
$e^{i \frac{\pi}{4} w_H(s_Z)} e^{i \frac{\pi}{4} (w_H(y_a) - 2 w_H(y_a * s_Z))} |a\rangle_L$. -/
theorem lemma_6 {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {sX sZ : Fin n → ZMod 2} (hT : IsCSST C₁ C₂ sX sZ)
    {y : Fin k → (Fin n → ZMod 2)} (hy : ∀ i : Fin k, y i ∈ C₁) (a : Fin k → ZMod 2) :
    applyUnitary (transversalU (n := n) tGateU) (encodedKet C₂ sX sZ y a) =
      (Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) *
        Complex.exp (Complex.I * Real.pi *
          (((hammingNorm (cosetRep y a) : ℤ) -
            2 * (hammingNorm (cosetRep y a * sZ) : ℤ) : ℤ) : ℂ) / 4)) •
        encodedKet C₂ sX sZ y a := by
  rw [applyUnitary_transversalU_tGateU_encodedKet hy sX sZ
    ((theorem_3_cssT_iff hOrth sX sZ).mp hT) a]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  have hz := congrArg (Nat.cast (R := ℤ))
    (hammingNorm_add_add_two_mul_hammingNorm_mul (cosetRep y a) sZ)
  have hc : (hammingNorm (cosetRep y a + sZ) : ℂ) =
      (hammingNorm sZ : ℂ) +
        (((hammingNorm (cosetRep y a) : ℤ) -
          2 * (hammingNorm (cosetRep y a * sZ) : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (by push_cast at hz; linarith :
      (hammingNorm (cosetRep y a + sZ) : ℤ) =
        (hammingNorm sZ : ℤ) +
          ((hammingNorm (cosetRep y a) : ℤ) - 2 * (hammingNorm (cosetRep y a * sZ) : ℤ)))
  rw [hc]
  ring

/-- **Theorem 17** (§4.1, Eq. (16)):
a CSS-T code realizes the logical identity under transversal $T^{\otimes n}$ if and only if
$w_H(y_a) - 2 w_H(y_a * s_Z) \equiv 0 \pmod{8}$ for every $a \in \mathbb{F}_2^k$. -/
theorem theorem_19 {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y)
    {sX sZ : Fin n → ZMod 2} (hT : IsCSST C₁ C₂ sX sZ) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y (transversalU (n := n) tGateU) 1 ↔
      ∀ a : Fin k → ZMod 2,
        (hammingNorm (cosetRep y a) : ZMod 8) -
          2 * (hammingNorm (cosetRep y a * sZ) : ZMod 8) = 0 := by
  constructor
  · intro hreal
    obtain ⟨_, γ, hγ⟩ := (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp hreal
    have h0 := hγ (ket (fun i ↦ decide ((0 : Fin k → ZMod 2) i = 1)))
    simp only [encodeLinearMap_ket, applyUnitary_one, LinearIsometryEquiv.coe_refl, id_eq] at h0
    rw [lemma_6 hOrth hT hy.mem 0, cosetRep_zero, hammingNorm_zero, zero_mul, hammingNorm_zero]
      at h0
    have h0' : Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) •
        encodedKet C₂ sX sZ y 0 = (γ : ℂ) • encodedKet C₂ sX sZ y 0 := by
      simpa using h0
    have hγ_eq : (γ : ℂ) = Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) :=
      (eq_of_smul_eq_smul_of_ne_zero (encodedKet_ne_zero C₂ sX sZ y 0) h0').symm
    intro a
    have ha := hγ (ket (fun i ↦ decide (a i = 1)))
    simp only [encodeLinearMap_ket, applyUnitary_one, LinearIsometryEquiv.coe_refl, id_eq] at ha
    rw [lemma_6 hOrth hT hy.mem a, hγ_eq] at ha
    let d : ℤ := (hammingNorm (cosetRep y a) : ℤ) - 2 * (hammingNorm (cosetRep y a * sZ) : ℤ)
    have hmul : Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) *
        Complex.exp (Complex.I * Real.pi * (d : ℂ) / 4) =
        Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) * 1 := by
      simpa only [mul_one] using eq_of_smul_eq_smul_of_ne_zero (encodedKet_ne_zero C₂ sX sZ y a) ha
    have hexp : Complex.exp (Complex.I * Real.pi * (d : ℂ) / 4) = 1 :=
      mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
    have hz := (cexp_I_pi_div_four_mul_eq_one_iff d).mp hexp
    dsimp only [d] at hz
    push_cast at hz
    exact hz
  · intro hcond
    let θ : ℝ := Real.pi * (hammingNorm sZ : ℝ) / 4
    have hθ : Complex.I * (θ : ℂ) = Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4 := by
      dsimp only [θ]
      push_cast
      ring
    let γ : unitary ℂ :=
      ⟨Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4),
        hθ ▸ exp_I_ofReal_mem_unitary θ⟩
    refine realizesLogicalUnitary_of_basis hOrth sX sZ hy γ fun a ↦ ?_
    simp only [applyUnitary_one, LinearIsometryEquiv.coe_refl, id_eq, encodeLinearMap_ket]
    rw [lemma_6 hOrth hT hy.mem a]
    let d : ℤ := (hammingNorm (cosetRep y a) : ℤ) - 2 * (hammingNorm (cosetRep y a * sZ) : ℤ)
    have hd : (d : ZMod 8) = 0 := by
      dsimp only [d]
      push_cast
      exact hcond a
    have hexp : Complex.exp (Complex.I * Real.pi * (d : ℂ) / 4) = 1 :=
      (cexp_I_pi_div_four_mul_eq_one_iff d).mpr hd
    change (Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) *
        Complex.exp (Complex.I * Real.pi * (d : ℂ) / 4)) • encodedKet C₂ sX sZ y a =
      (γ : ℂ) • encodedKet C₂ sX sZ y a
    rw [hexp, mul_one]

/-- Quotient/coset-representative formulation of **Theorem 17** (§4.1, Eq. (16)):
transversal $T^{\otimes n}$ realizes the logical identity iff
$w_H(w) - 2 w_H(w * s_Z) \equiv 0 \pmod{8}$ for every $w \in C_1$. -/
theorem theorem_19_quotient {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y)
    {sX sZ : Fin n → ZMod 2} (hT : IsCSST C₁ C₂ sX sZ) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y (transversalU (n := n) tGateU) 1 ↔
      ∀ w ∈ C₁, (hammingNorm w : ZMod 8) - 2 * (hammingNorm (w * sZ) : ZMod 8) = 0 := by
  rw [theorem_19 hOrth hy hT]
  refine ⟨fun h a ha ↦ ?_, fun h a ↦ h _ (hy.cosetRep_mem a)⟩
  obtain ⟨⟨b, ⟨x, hx⟩⟩, rfl, _⟩ := hy.existsUnique_decomp ha
  let v := cosetRep y b
  have hT_cond := (theorem_3_cssT_iff hOrth sX sZ).mp hT x hx v (hy.cosetRep_mem b)
  have h1 : (hammingNorm (v + x) : ZMod 8) - 2 * (hammingNorm ((v + x) * sZ) : ZMod 8) =
      ((hammingNorm v : ZMod 8) - 2 * (hammingNorm (v * sZ) : ZMod 8)) +
        ((hammingNorm x : ZMod 8) - 2 * (hammingNorm (x * (v + sZ)) : ZMod 8)) := by
    rw [zmod8_hammingNorm_add v x, add_mul, zmod8_hammingNorm_add (v * sZ) (x * sZ),
      mul_add x v sZ, zmod8_hammingNorm_add (x * v) (x * sZ)]
    have hp1 : (v * sZ) * (x * sZ) = v * x * sZ := by
      calc (v * sZ) * (x * sZ) = v * x * (sZ * sZ) := by ring
        _ = v * x * sZ := by rw [mul_self_zmod2_vec]
    have hp2 : (x * v) * (x * sZ) = v * x * sZ := by
      calc (x * v) * (x * sZ) = v * (x * x) * sZ := by ring
        _ = v * x * sZ := by rw [mul_self_zmod2_vec]
    rw [hp1, hp2, mul_comm x v]
    ring
  rw [h1, h b, hT_cond, add_zero]

/-- **Theorem 18** (§4.2, Eq. (17)):
a CSS-T code realizes the logical transversal $T^{\otimes k}$ under physical transversal
$T^{\otimes n}$ if and only if $w_H(y_a) - 2 w_H(y_a * s_Z) \equiv w_H(a) \pmod{8}$ for every
$a \in \mathbb{F}_2^k$. -/
theorem theorem_20 {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hOrth : C₂ ≤ C₁)
    {y : Fin k → (Fin n → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y)
    {sX sZ : Fin n → ZMod 2} (hT : IsCSST C₁ C₂ sX sZ) :
    RealizesLogicalUnitary C₁ C₂ sX sZ y (transversalU (n := n) tGateU)
        (transversalU (n := k) tGateU) ↔
      ∀ a : Fin k → ZMod 2,
        (hammingNorm (cosetRep y a) : ZMod 8) -
          2 * (hammingNorm (cosetRep y a * sZ) : ZMod 8) = (hammingNorm a : ZMod 8) := by
  constructor
  · intro hreal
    obtain ⟨_, γ, hγ⟩ := (realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp hreal
    have h0 := hγ (ket (fun i ↦ decide ((0 : Fin k → ZMod 2) i = 1)))
    rw [encodeLinearMap_ket, applyUnitary_transversalU_tGateU_ket, hammingNorm_zero, Nat.cast_zero,
      mul_zero, zero_div, Complex.exp_zero, one_smul, encodeLinearMap_ket,
      lemma_6 hOrth hT hy.mem 0, cosetRep_zero, hammingNorm_zero, zero_mul, hammingNorm_zero] at h0
    have h0' : Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) •
        encodedKet C₂ sX sZ y 0 = (γ : ℂ) • encodedKet C₂ sX sZ y 0 := by
      simpa using h0
    have hγ_eq : (γ : ℂ) = Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) :=
      (eq_of_smul_eq_smul_of_ne_zero (encodedKet_ne_zero C₂ sX sZ y 0) h0').symm
    intro a
    have ha := hγ (ket (fun i ↦ decide (a i = 1)))
    rw [encodeLinearMap_ket, applyUnitary_transversalU_tGateU_ket, map_smul, encodeLinearMap_ket,
      smul_smul, lemma_6 hOrth hT hy.mem a, hγ_eq] at ha
    have hmul : Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) *
        Complex.exp (Complex.I * Real.pi *
          (((hammingNorm (cosetRep y a) : ℤ) -
            2 * (hammingNorm (cosetRep y a * sZ) : ℤ) : ℤ) : ℂ) / 4) =
        Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4) *
          Complex.exp (Complex.I * Real.pi * (hammingNorm a : ℂ) / 4) := by
      simpa only [mul_comm (Complex.exp (Complex.I * Real.pi * (hammingNorm a : ℂ) / 4))] using
        eq_of_smul_eq_smul_of_ne_zero (encodedKet_ne_zero C₂ sX sZ y a) ha
    have hexp_eq : Complex.exp (Complex.I * Real.pi *
          (((hammingNorm (cosetRep y a) : ℤ) -
            2 * (hammingNorm (cosetRep y a * sZ) : ℤ) : ℤ) : ℂ) / 4) =
        Complex.exp (Complex.I * Real.pi * (hammingNorm a : ℂ) / 4) :=
      mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
    have hquot := congrArg
      (· * Complex.exp (-(Complex.I * Real.pi * (hammingNorm a : ℂ) / 4))) hexp_eq
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hquot
    let d : ℤ := (hammingNorm (cosetRep y a) : ℤ) -
      2 * (hammingNorm (cosetRep y a * sZ) : ℤ) - (hammingNorm a : ℤ)
    have harg : Complex.I * Real.pi *
          (((hammingNorm (cosetRep y a) : ℤ) -
            2 * (hammingNorm (cosetRep y a * sZ) : ℤ) : ℤ) : ℂ) / 4 +
        -(Complex.I * Real.pi * (hammingNorm a : ℂ) / 4) =
        Complex.I * Real.pi * (d : ℂ) / 4 := by
      dsimp only [d]
      push_cast
      ring
    rw [harg] at hquot
    have hz := (cexp_I_pi_div_four_mul_eq_one_iff d).mp hquot
    dsimp only [d] at hz
    push_cast at hz
    exact sub_eq_zero.mp hz
  · intro hcond
    let θ : ℝ := Real.pi * (hammingNorm sZ : ℝ) / 4
    have hθ : Complex.I * (θ : ℂ) = Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4 := by
      dsimp only [θ]
      push_cast
      ring
    let γ : unitary ℂ :=
      ⟨Complex.exp (Complex.I * Real.pi * (hammingNorm sZ : ℂ) / 4),
        hθ ▸ exp_I_ofReal_mem_unitary θ⟩
    refine realizesLogicalUnitary_of_basis hOrth sX sZ hy γ fun a ↦ ?_
    rw [applyUnitary_transversalU_tGateU_ket, map_smul, encodeLinearMap_ket, smul_smul,
      lemma_6 hOrth hT hy.mem a]
    let d : ℤ := (hammingNorm (cosetRep y a) : ℤ) -
      2 * (hammingNorm (cosetRep y a * sZ) : ℤ) - (hammingNorm a : ℤ)
    have hd : (d : ZMod 8) = 0 := by
      dsimp only [d]
      push_cast
      exact sub_eq_zero.mpr (hcond a)
    have hexp1 : Complex.exp (Complex.I * Real.pi * (d : ℂ) / 4) = 1 :=
      (cexp_I_pi_div_four_mul_eq_one_iff d).mpr hd
    have hphase : Complex.exp (Complex.I * Real.pi *
          (((hammingNorm (cosetRep y a) : ℤ) -
            2 * (hammingNorm (cosetRep y a * sZ) : ℤ) : ℤ) : ℂ) / 4) =
        Complex.exp (Complex.I * Real.pi * (hammingNorm a : ℂ) / 4) := by
      have hsum : Complex.I * Real.pi *
            (((hammingNorm (cosetRep y a) : ℤ) -
              2 * (hammingNorm (cosetRep y a * sZ) : ℤ) : ℤ) : ℂ) / 4 =
          Complex.I * Real.pi * (hammingNorm a : ℂ) / 4 +
            Complex.I * Real.pi * (d : ℂ) / 4 := by
        dsimp only [d]
        push_cast
        ring
      rw [hsum, Complex.exp_add, hexp1, mul_one]
    rw [hphase]

end LogicalActionAndTheorem19And20

section RCNPGapCounterexample

/-- Counterexample refuting the unsigned RCNP2020 logical-identity characterization
(`main.tex:458-463`): there exists a $[[24, 2]]$ CSS-T code $\mathrm{CSS}(C_1, C_2, 0, 0)$
satisfying $i^{w_H(u_1 * u_2)} E(0, u_1 * u_2) = \mathrm{signedPauliZ}(0, u_1 * u_2) \in
\mathcal{S}$ for all $u_1, u_2 \in C_1$, yet physical transversal $T^{\otimes 24}$ realizes
logical $Z^{\otimes 2}$ and not the logical identity. -/
theorem rcnp2020_gap_counterexample :
    ∃ (C₁ C₂ : LinearCode (ZMod 2) (Fin 24)) (y : Fin 2 → (Fin 24 → ZMod 2)),
      C₂ ≤ C₁ ∧
      IsCosetBasis C₁ C₂ y ∧
      IsCSST C₁ C₂ 0 0 ∧
      (∀ u₁ ∈ C₁, ∀ u₂ ∈ C₁,
        (Complex.I ^ hammingNorm (u₁ * u₂)) •
            (pauliE 0 (u₁ * u₂) : Matrix (Fin 24 → Bool) (Fin 24 → Bool) ℂ) =
          (signedPauliZ 0 (u₁ * u₂) : Matrix (Fin 24 → Bool) (Fin 24 → Bool) ℂ) ∧
        signedPauliZ 0 (u₁ * u₂) ∈ signedCSSStabilizerGroup C₁ C₂ 0 0) ∧
      RealizesLogicalUnitary C₁ C₂ 0 0 y
        (transversalU (n := 24) tGateU) (transversalU (n := 2) (rzPowTwoU 0))⁻¹ ∧
      ¬ RealizesLogicalUnitary C₁ C₂ 0 0 y (transversalU (n := 24) tGateU) 1 := by
  let A : Matrix (Fin 4) (Fin 4) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  let G : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
    Matrix.of fun i j ↦
      if j.val < 4 then (if i.val = j.val then 1 else 0)
      else (if i.val + 4 = j.val then 0 else 1)
  have hG : systematicGenMatrix (by decide : 4 ≤ 8) A = G := by
    ext i j
    rcases Nat.lt_or_ge j.1 4 with hj | hj
    · rw [systematicGenMatrix_apply_lt _ A i hj]
      simp [G, hj, Matrix.one_apply, Fin.ext_iff]
    · rw [systematicGenMatrix_apply_le _ A i hj]
      simp only [G, ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr hj)), Matrix.of_apply, A]
      by_cases h1 : i = ⟨j.1 - 4, by omega⟩ <;> by_cases h2 : i.1 + 4 = j.1 <;>
        simp_all [Fin.ext_iff]; omega
  have htypeII := InformationTheory.typeII_gilbert_varshamov_witness_eight.1
  have hdiv4 : (systematicCode (by decide : 4 ≤ 8) A).IsDivisible (2 ^ 2) := by
    rw [show (2 ^ 2 : ℕ) = 4 by decide, LinearCode.isDivisible_four_iff_isDoublyEven,
      systematicCode_def, hG]
    exact htypeII.isDoublyEven
  let C₁ : LinearCode (ZMod 2) (Fin 24) :=
    repPowTwoCode 2 (step1Code₁ (by decide : 2 ≤ 4) (by decide : 4 ≤ 8) A)
  let C₂ : LinearCode (ZMod 2) (Fin 24) :=
    repPowTwoCode 2 (step1Code₂ (by decide : 2 ≤ 4) (by decide : 4 ≤ 8) A)
  let y : Fin 2 → (Fin 24 → ZMod 2) :=
    fun i ↦ repPowTwoVec 2 (step1CosetBasis (by decide : 2 ≤ 4) (by decide : 4 ≤ 8) A i)
  have hOrth : C₂ ≤ C₁ :=
    repPowTwoCode_mono 2 (step1Code₂_le_step1Code₁ (by decide : 2 ≤ 4) (by decide : 4 ≤ 8) A)
  have hbasis : IsCosetBasis C₁ C₂ y :=
    repPowTwo_isCosetBasis 2
      (isCosetBasis_step1 (by decide : 2 ≤ 4) (by decide : 4 ≤ 8) (by decide : 2 ≤ 2) hdiv4)
  have hrot : RealizesLogicalUnitary C₁ C₂ 0 0 y
      (transversalU (n := 24) tGateU) (transversalU (n := 2) (rzPowTwoU 0))⁻¹ := by
    simpa [tGateU_def] using lemma_16_rotation (by decide : 2 ≤ 4) (by decide : 4 ≤ 8)
      (by decide : 2 ≤ 2) hdiv4 (p := 2) (l := 2) (by decide) (by decide)
  have hcsst : IsCSST C₁ C₂ 0 0 :=
    (isCSST_iff C₁ C₂ 0 0).mpr ((realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp hrot).1
  have hrcnp : ∀ u₁ ∈ C₁, ∀ u₂ ∈ C₁,
      (Complex.I ^ hammingNorm (u₁ * u₂)) •
          (pauliE 0 (u₁ * u₂) : Matrix (Fin 24 → Bool) (Fin 24 → Bool) ℂ) =
        (signedPauliZ 0 (u₁ * u₂) : Matrix (Fin 24 → Bool) (Fin 24 → Bool) ℂ) ∧
      signedPauliZ 0 (u₁ * u₂) ∈ signedCSSStabilizerGroup C₁ C₂ 0 0 := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨v₁, _, rfl⟩ := (mem_repPowTwoCode 2 _).mp hu₁
    obtain ⟨v₂, _, rfl⟩ := (mem_repPowTwoCode 2 _).mp hu₂
    rw [← repPowTwoVec_mul]
    have hwt : hammingNorm (repPowTwoVec 2 (v₁ * v₂)) = 4 * hammingNorm (v₁ * v₂) := by
      rw [hammingNorm_repPowTwoVec]
      norm_num
    have hIpow : Complex.I ^ hammingNorm (repPowTwoVec 2 (v₁ * v₂)) = 1 := by
      rw [hwt, pow_mul, Complex.I_pow_four, one_pow]
    have hdual : repPowTwoVec 2 (v₁ * v₂) ∈ C₁.euclideanDual := by
      rw [Submodule.mem_euclideanDual']
      intro w hw
      obtain ⟨v₃, _, rfl⟩ := (mem_repPowTwoCode 2 _).mp hw
      rw [dotProduct_repPowTwoVec, show (2 ^ 2 : ZMod 2) = 0 by decide, zero_mul]
    refine ⟨?_, signedPauliZ_mem_signedCSSStabilizerGroup C₁ C₂ 0 0 hdual⟩
    rw [hIpow, one_smul, signedPauliZ_zero_sig, pauliE_zero_left]
  have hnot_id : ¬ RealizesLogicalUnitary C₁ C₂ 0 0 y (transversalU (n := 24) tGateU) 1 := by
    refine not_realizesLogicalUnitary_one_of_rzPowTwo_inv (m := 0) (by decide : 0 < 2) ?_ hrot
    have hexp : Complex.exp (-Complex.I * Real.pi / 2 ^ 0) = -1 := by
      rw [pow_zero, div_one, neg_mul, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num
    rw [hexp]
    norm_num
  exact ⟨C₁, C₂, y, hOrth, hbasis, hcsst, hrcnp, hrot, hnot_id⟩

end RCNPGapCounterexample

section Lemma19AndContrastRemark

private lemma repPowTwoVec_one_mul_blockZeroEmbed_one_add {m : ℕ} (x w : Fin m → ZMod 2) :
    hammingNorm (repPowTwoVec 1 x * (repPowTwoVec 1 w + blockZeroEmbed 1 (1 : Fin m → ZMod 2))) =
      hammingNorm x := by
  have hnorm : ∀ v : Fin (2 ^ 1 * m) → ZMod 2,
      hammingNorm v = ∑ i : Fin (2 ^ 1 * m), if v i ≠ 0 then 1 else 0 := fun v ↦ by
    classical
    rw [hammingNorm, Finset.card_filter]
  have hnorm_m : ∀ v : Fin m → ZMod 2,
      hammingNorm v = ∑ r : Fin m, if v r ≠ 0 then 1 else 0 := fun v ↦ by
    classical
    rw [hammingNorm, Finset.card_filter]
  rw [hnorm, hnorm_m]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin (2 ^ 1) × Fin m ↦
      if (x q.2 * (w q.2 + (if q.1 = ⟨0, Nat.two_pow_pos 1⟩ then 1 else 0))) ≠ 0 then 1 else 0)
    (fun i : Fin (2 ^ 1 * m) ↦
      if (repPowTwoVec 1 x *
        (repPowTwoVec 1 w + blockZeroEmbed 1 (1 : Fin m → ZMod 2))) i ≠ 0 then 1 else 0)
    fun ⟨j, r⟩ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply, repPowTwoVec_finProdFinEquiv,
        blockZeroEmbed_finProdFinEquiv, Pi.one_apply]]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib.symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hz0 : (⟨0, Nat.two_pow_pos 1⟩ : Fin (2 ^ 1)) = 0 := rfl
  have hne : (1 : Fin (2 ^ 1)) ≠ 0 := by decide
  simp only [hz0, ↓reduceIte, hne]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x r) with hx | hx <;>
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (w r) with hw | hw <;>
    simp [hx, hw, show (1 + 1 : ZMod 2) = 0 by decide]

private lemma repPowTwoVec_mul_blockZeroEmbed {m : ℕ} (p : ℕ) (u z : Fin m → ZMod 2) :
    repPowTwoVec p u * blockZeroEmbed p z = blockZeroEmbed p (u * z) := by
  ext i
  simp only [Pi.mul_apply, repPowTwoVec_apply, blockZeroEmbed_apply]
  split_ifs <;> simp

/-- **Lemma 19** (§4.3): for any CSS pair $C_2 \le C_1$ in $\mathbb{F}_2^m$, the doubled CSS code
$\mathrm{CSS}(C_1^{(1)}, C_2^{(1)}, s_X, s_Z = (1, 0))$ is a CSS-T code wherein transversal
$T^{\otimes 2m}$ realizes the logical identity. -/
theorem lemma_19 {m k : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin m)} (hOrth : C₂ ≤ C₁)
    {y : Fin k → (Fin m → ZMod 2)} (hy : IsCosetBasis C₁ C₂ y)
    (sX : Fin (2 ^ 1 * m) → ZMod 2) :
    let sZ₁₀ : Fin (2 ^ 1 * m) → ZMod 2 := blockZeroEmbed 1 (1 : Fin m → ZMod 2)
    IsCSST (repPowTwoCode 1 C₁) (repPowTwoCode 1 C₂) sX sZ₁₀ ∧
      RealizesLogicalUnitary (repPowTwoCode 1 C₁) (repPowTwoCode 1 C₂) sX sZ₁₀
        (fun i ↦ repPowTwoVec 1 (y i)) (transversalU (n := 2 ^ 1 * m) tGateU) 1 := by
  intro sZ₁₀
  have hOrth1 : repPowTwoCode 1 C₂ ≤ repPowTwoCode 1 C₁ := repPowTwoCode_mono 1 hOrth
  have hcsst : IsCSST (repPowTwoCode 1 C₁) (repPowTwoCode 1 C₂) sX sZ₁₀ := by
    rw [theorem_3_cssT_iff hOrth1 sX sZ₁₀]
    intro x' hx' w' hw'
    obtain ⟨x, _, rfl⟩ := (mem_repPowTwoCode 1 C₂).mp hx'
    obtain ⟨w, _, rfl⟩ := (mem_repPowTwoCode 1 C₁).mp hw'
    rw [hammingNorm_repPowTwoVec, repPowTwoVec_one_mul_blockZeroEmbed_one_add]
    simp
  refine ⟨hcsst, ?_⟩
  have hbasis1 : IsCosetBasis (repPowTwoCode 1 C₁) (repPowTwoCode 1 C₂)
      (fun i ↦ repPowTwoVec 1 (y i)) := repPowTwo_isCosetBasis 1 hy
  rw [theorem_19 hOrth1 hbasis1 hcsst]
  intro a
  rw [cosetRep_repPowTwo, hammingNorm_repPowTwoVec, repPowTwoVec_mul_blockZeroEmbed,
    hammingNorm_blockZeroEmbed, mul_one]
  simp

/-- **Remark 20** (§4.3): for doubled Step 1 CSS codes ($p = 1$) built from a
$2^m$-divisible systematic code ($m \ge 2$), both $s_Z = 0$ and $s_Z = (1, 0)$ yield valid CSS-T
codes, but transversal $T$ realizes logical $(S^\dagger)^{\otimes t}$ when $s_Z = 0$ (which
differs from the logical identity whenever $t > 0$) and the logical identity when $s_Z = (1, 0)$. -/
theorem sZ_contrast_remark {t k n m : ℕ} (htk : t ≤ k) (hkn : k ≤ n) (hm : 2 ≤ m)
    {A : Matrix (Fin k) (Fin (n - k)) (ZMod 2)}
    (hdiv : (systematicCode hkn A).IsDivisible (2 ^ m)) :
    let C₁p := repPowTwoCode 1 (step1Code₁ htk hkn A)
    let C₂p := repPowTwoCode 1 (step1Code₂ htk hkn A)
    let yp := fun i : Fin t ↦ repPowTwoVec 1 (step1CosetBasis htk hkn A i)
    (IsCSST C₁p C₂p 0 0 ∧
      RealizesLogicalUnitary C₁p C₂p 0 0 yp
        (transversalU (n := 2 ^ 1 * (n - t)) tGateU) (transversalU (n := t) phaseSU)⁻¹) ∧
    (IsCSST C₁p C₂p 0 (blockZeroEmbed 1 (1 : Fin (n - t) → ZMod 2)) ∧
      RealizesLogicalUnitary C₁p C₂p 0 (blockZeroEmbed 1 (1 : Fin (n - t) → ZMod 2)) yp
        (transversalU (n := 2 ^ 1 * (n - t)) tGateU) 1) ∧
    (0 < t → ¬ RealizesLogicalUnitary C₁p C₂p 0 0 yp
        (transversalU (n := 2 ^ 1 * (n - t)) tGateU) 1) := by
  intro C₁p C₂p yp
  have hrot : RealizesLogicalUnitary C₁p C₂p 0 0 yp
      (transversalU (n := 2 ^ 1 * (n - t)) tGateU) (transversalU (n := t) phaseSU)⁻¹ := by
    simpa [tGateU_def, rzPowTwo_one_eq_phaseS] using
      lemma_16_rotation htk hkn hm hdiv (p := 1) (l := 2) (by decide) (by omega)
  have hcsst0 : IsCSST C₁p C₂p 0 0 :=
    (isCSST_iff C₁p C₂p 0 0).mpr ((realizesLogicalUnitary_iff _ _ _ _ _ _ _).mp hrot).1
  have h19 := lemma_19 (step1Code₂_le_step1Code₁ htk hkn A) (isCosetBasis_step1 htk hkn hm hdiv) 0
  refine ⟨⟨hcsst0, hrot⟩, h19, fun ht ↦ ?_⟩
  have hrot' : RealizesLogicalUnitary C₁p C₂p 0 0 yp
      (transversalU (n := 2 ^ 1 * (n - t)) tGateU) (transversalU (n := t) (rzPowTwoU 1))⁻¹ := by
    rwa [rzPowTwo_one_eq_phaseS]
  refine not_realizesLogicalUnitary_one_of_rzPowTwo_inv (m := 1) ht ?_ hrot'
  have hexp : Complex.exp (-Complex.I * Real.pi / 2 ^ 1) = -Complex.I := by
    rw [show -Complex.I * Real.pi / 2 ^ 1 = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp]
  intro heq
  have him := congrArg Complex.im heq
  norm_num at him

end Lemma19AndContrastRemark

end Papers.arxiv_2601_08568
