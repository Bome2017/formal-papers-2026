module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.PauliOps

/-!
# Explicit 24-Element Parameterization of the One-Qubit Projective Clifford Group

This module constructs the explicit 24-element bijection `Fin 24 ≃ ProjectiveClifford1`
between $\{I, R, R^2, H, HR, HR^2\} \times \{I, X, Y, Z\}$ and the one-qubit projective
Clifford group $\mathcal{C}_1 / U(1)$, equipping `ProjectiveClifford1` with a canonical
`Fintype` instance of cardinality $24$, for Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and
Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.singleCosetRep`: the 6 coset representatives
  $\{I, R, R^2, H, HR, HR^2\}$ realizing $S_3$ on $\{X, Y, Z\}$ up to sign.
* `Papers.arxiv_2608_18536.singleCliffordMat`: the 24 single-qubit Clifford matrices
  `singleCosetRep p * singlePauli b`.
* `Papers.arxiv_2608_18536.singleCliffordRep`: indexed 24-element family in
  `ProjectiveClifford1`.
* `Papers.arxiv_2608_18536.singleCliffordEquiv`,
  `Papers.arxiv_2608_18536.instFintypeProjectiveClifford1`,
  `Papers.arxiv_2608_18536.card_projectiveClifford1`: equivalence
  `Fin 24 ≃ ProjectiveClifford1` and $|\mathcal{C}_1 / U(1)| = 24$.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 1.1 (line 127): `singleCliffordEquiv`, `card_projectiveClifford1`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix

namespace Papers.arxiv_2608_18536

/-- The six coset representatives $\{I, R, R^2, H, H R, H R^2\}$ realizing $S_3$ on
$\{X, Y, Z\}$ up to sign. -/
def singleCosetRep : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => cyclicTwirlMat
  | 2 => cyclicTwirlMat ^ 2
  | 3 => hadamardMat
  | 4 => hadamardMat * cyclicTwirlMat
  | 5 => hadamardMat * cyclicTwirlMat ^ 2

private lemma isCliffordSingle_one : IsCliffordSingle (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨by simp, fun a ↦ ⟨false, a, by simp⟩⟩

private lemma isCliffordSingle_cyclicTwirlMat' : IsCliffordSingle cyclicTwirlMat := by
  refine ⟨cyclicTwirlMat_mem_unitaryGroup, fun a ↦ ?_⟩; fin_cases a
  · exact ⟨false, 0, by simp⟩
  · exact ⟨true, 2, by simp⟩
  · exact ⟨true, 3, by simp⟩
  · exact ⟨false, 1, by simp⟩

private lemma isCliffordSingle_hadamardMat' : IsCliffordSingle hadamardMat := by
  refine ⟨hadamardMat_mem_unitaryGroup, fun a ↦ ?_⟩; fin_cases a
  · exact ⟨false, 0, by simp⟩
  · exact ⟨false, 3, by simp [hadamardMat_conj_pauliX, -hadamardMat_conjTranspose]⟩
  · exact ⟨true, 2, by simp [hadamardMat_conj_pauliY, -hadamardMat_conjTranspose]⟩
  · exact ⟨false, 1, by simp [hadamardMat_conj_pauliZ, -hadamardMat_conjTranspose]⟩

private lemma isCliffordSingle_singlePauli' (a : Fin 4) : IsCliffordSingle (singlePauli a) :=
  ⟨singlePauli_mem_unitaryGroup a, fun b ↦
    ⟨decide (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b), b, singlePauli_conj_singlePauli a b⟩⟩

lemma isCliffordSingle_singleCosetRep (p : Fin 6) : IsCliffordSingle (singleCosetRep p) := by
  fin_cases p
  · exact isCliffordSingle_one
  · exact isCliffordSingle_cyclicTwirlMat'
  · change IsCliffordSingle (cyclicTwirlMat ^ 2); rw [sq]
    exact isCliffordSingle_mul isCliffordSingle_cyclicTwirlMat' isCliffordSingle_cyclicTwirlMat'
  · exact isCliffordSingle_hadamardMat'
  · exact isCliffordSingle_mul isCliffordSingle_hadamardMat' isCliffordSingle_cyclicTwirlMat'
  · change IsCliffordSingle (hadamardMat * cyclicTwirlMat ^ 2); rw [sq]
    exact isCliffordSingle_mul isCliffordSingle_hadamardMat'
      (isCliffordSingle_mul isCliffordSingle_cyclicTwirlMat' isCliffordSingle_cyclicTwirlMat')

private def cosetPauliMap : Fin 6 → Fin 4 → Fin 4
  | 0, a => a
  | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 1
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 2
  | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 1
  | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 3
  | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 3 | 5, 3 => 2

private lemma cosetPauliMap_injective : Function.Injective cosetPauliMap := by decide

private lemma cosetPauliMap_zero (p : Fin 6) : cosetPauliMap p 0 = 0 := by
  fin_cases p <;> rfl

private lemma singleCosetRep_conj_singlePauli (p : Fin 6) (a : Fin 4) :
    ∃ s : Bool, singleCosetRep p * singlePauli a * (singleCosetRep p)ᴴ =
      (if s then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap p a) := by
  have hp_mul : singleCosetRep p * (singleCosetRep p)ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using
      (isCliffordSingle_singleCosetRep p).1
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨false, by simp [singlePauli_zero, hp_mul, cosetPauliMap_zero]⟩
  fin_cases p <;> fin_cases a
  all_goals try contradiction
  · exact ⟨false, by simp [singleCosetRep, cosetPauliMap]⟩
  · exact ⟨false, by simp [singleCosetRep, cosetPauliMap]⟩
  · exact ⟨false, by simp [singleCosetRep, cosetPauliMap]⟩
  · exact ⟨true, by simp [singleCosetRep, cosetPauliMap]⟩
  · exact ⟨true, by simp [singleCosetRep, cosetPauliMap]⟩
  · exact ⟨false, by simp [singleCosetRep, cosetPauliMap]⟩
  · exact ⟨false, by simpa [singleCosetRep, cosetPauliMap] using cyclicTwirlMat_sq_conj_pauliX⟩
  · exact ⟨true, by simpa [singleCosetRep, cosetPauliMap] using cyclicTwirlMat_sq_conj_pauliY⟩
  · exact ⟨true, by simpa [singleCosetRep, cosetPauliMap] using cyclicTwirlMat_sq_conj_pauliZ⟩
  · exact ⟨false, by simpa [singleCosetRep, cosetPauliMap] using hadamardMat_conj_pauliX⟩
  · exact ⟨true, by simpa [singleCosetRep, cosetPauliMap] using hadamardMat_conj_pauliY⟩
  · exact ⟨false, by simpa [singleCosetRep, cosetPauliMap] using hadamardMat_conj_pauliZ⟩
  · refine ⟨false, ?_⟩
    calc (hadamardMat * cyclicTwirlMat) * singlePauli 1 * (hadamardMat * cyclicTwirlMat)ᴴ
      _ = hadamardMat * (cyclicTwirlMat * singlePauli 1 * cyclicTwirlMatᴴ) * hadamardMatᴴ := by
          simp [Matrix.mul_assoc]
      _ = singlePauli 2 := by
          rw [cyclicTwirlMat_conj_pauliX, Matrix.mul_neg, Matrix.neg_mul,
            hadamardMat_conj_pauliY, neg_neg]
      _ = (if false then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap 4 1) := by
          simp [cosetPauliMap]
  · refine ⟨true, ?_⟩
    calc (hadamardMat * cyclicTwirlMat) * singlePauli 2 * (hadamardMat * cyclicTwirlMat)ᴴ
      _ = hadamardMat * (cyclicTwirlMat * singlePauli 2 * cyclicTwirlMatᴴ) * hadamardMatᴴ := by
          simp [Matrix.mul_assoc]
      _ = -singlePauli 1 := by
          rw [cyclicTwirlMat_conj_pauliY, Matrix.mul_neg, Matrix.neg_mul, hadamardMat_conj_pauliZ]
      _ = (if true then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap 4 2) := by
          simp [cosetPauliMap]
  · refine ⟨false, ?_⟩
    calc (hadamardMat * cyclicTwirlMat) * singlePauli 3 * (hadamardMat * cyclicTwirlMat)ᴴ
      _ = hadamardMat * (cyclicTwirlMat * singlePauli 3 * cyclicTwirlMatᴴ) * hadamardMatᴴ := by
          simp [Matrix.mul_assoc]
      _ = singlePauli 3 := by rw [cyclicTwirlMat_conj_pauliZ, hadamardMat_conj_pauliX]
      _ = (if false then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap 4 3) := by
          simp [cosetPauliMap]
  · refine ⟨false, ?_⟩
    calc (hadamardMat * cyclicTwirlMat ^ 2) * singlePauli 1 * (hadamardMat * cyclicTwirlMat ^ 2)ᴴ
      _ = hadamardMat * (cyclicTwirlMat ^ 2 * singlePauli 1 * (cyclicTwirlMat ^ 2)ᴴ) *
            hadamardMatᴴ := by simp [Matrix.mul_assoc]
      _ = singlePauli 1 := by rw [cyclicTwirlMat_sq_conj_pauliX, hadamardMat_conj_pauliZ]
      _ = (if false then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap 5 1) := by
          simp [cosetPauliMap]
  · refine ⟨true, ?_⟩
    calc (hadamardMat * cyclicTwirlMat ^ 2) * singlePauli 2 * (hadamardMat * cyclicTwirlMat ^ 2)ᴴ
      _ = hadamardMat * (cyclicTwirlMat ^ 2 * singlePauli 2 * (cyclicTwirlMat ^ 2)ᴴ) *
            hadamardMatᴴ := by simp [Matrix.mul_assoc]
      _ = -singlePauli 3 := by
          rw [cyclicTwirlMat_sq_conj_pauliY, Matrix.mul_neg, Matrix.neg_mul,
            hadamardMat_conj_pauliX]
      _ = (if true then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap 5 2) := by
          simp [cosetPauliMap]
  · refine ⟨false, ?_⟩
    calc (hadamardMat * cyclicTwirlMat ^ 2) * singlePauli 3 *
          (hadamardMat * cyclicTwirlMat ^ 2)ᴴ
      _ = hadamardMat * (cyclicTwirlMat ^ 2 * singlePauli 3 * (cyclicTwirlMat ^ 2)ᴴ) *
            hadamardMatᴴ := by simp [Matrix.mul_assoc]
      _ = singlePauli 2 := by
          rw [cyclicTwirlMat_sq_conj_pauliZ, Matrix.mul_neg, Matrix.neg_mul,
            hadamardMat_conj_pauliY, neg_neg]
      _ = (if false then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap 5 3) := by
          simp [cosetPauliMap]

/-- Canonical $24$ single-qubit Clifford representatives `singleCosetRep p * singlePauli b`. -/
def singleCliffordMat (p : Fin 6) (b : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  singleCosetRep p * singlePauli b

lemma isCliffordSingle_singleCliffordMat (p : Fin 6) (b : Fin 4) :
    IsCliffordSingle (singleCliffordMat p b) :=
  isCliffordSingle_mul (isCliffordSingle_singleCosetRep p) (isCliffordSingle_singlePauli' b)

/-- Indexed $24$-element parameterization of `ProjectiveClifford1`. -/
def singleCliffordRep (i : Fin 24) : ProjectiveClifford1 :=
  let pb := finProdFinEquiv.symm i
  mkProjClifford1 (isCliffordSingle_singleCliffordMat pb.1 pb.2)

lemma singleCliffordMat_bijective :
    Function.Bijective (fun pb : Fin 6 × Fin 4 ↦
      mkProjClifford1 (isCliffordSingle_singleCliffordMat pb.1 pb.2)) := by
  constructor
  · rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h
    have hm := congrArg (fun x : ProjectiveClifford1 ↦ projectiveUnitaryToMatrix x.1) h
    change toProjMatrix (singleCliffordMat p₁ b₁) = toProjMatrix (singleCliffordMat p₂ b₂) at hm
    rcases toProjMatrix_eq_iff.mp hm with ⟨z, hz, hmat⟩
    have hzz : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
        Complex.ofReal_one]
    have hp : p₁ = p₂ := by
      apply cosetPauliMap_injective; funext a
      have hc (p : Fin 6) (b : Fin 4) : ∃ s : Bool,
          singleCliffordMat p b * singlePauli a * (singleCliffordMat p b)ᴴ =
            (if s then (-1 : ℂ) else 1) • singlePauli (cosetPauliMap p a) := by
        obtain ⟨s₂, hs₂⟩ := singleCosetRep_conj_singlePauli p a
        refine ⟨xor (decide (b ≠ 0 ∧ a ≠ 0 ∧ b ≠ a)) s₂, ?_⟩
        calc
          (singleCosetRep p * singlePauli b) * singlePauli a * (singleCosetRep p * singlePauli b)ᴴ
            = singleCosetRep p * (singlePauli b * singlePauli a * (singlePauli b)ᴴ) *
                (singleCosetRep p)ᴴ := by simp [Matrix.mul_assoc]
          _ = (if decide (b ≠ 0 ∧ a ≠ 0 ∧ b ≠ a) then (-1 : ℂ) else 1) •
                (singleCosetRep p * singlePauli a * (singleCosetRep p)ᴴ) := by
              rw [singlePauli_conj_singlePauli, Matrix.mul_smul, Matrix.smul_mul]
          _ = _ := by
              rw [hs₂, smul_smul]; congr 1
              cases decide (b ≠ 0 ∧ a ≠ 0 ∧ b ≠ a) <;> cases s₂ <;> simp
      obtain ⟨s₁, hs₁⟩ := hc p₁ b₁
      obtain ⟨s₂, hs₂⟩ := hc p₂ b₂
      have heq :
          singleCliffordMat p₁ b₁ * singlePauli a * (singleCliffordMat p₁ b₁)ᴴ =
            singleCliffordMat p₂ b₂ * singlePauli a * (singleCliffordMat p₂ b₂)ᴴ := by
        rw [hmat, conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
          hzz, one_smul]
      have htr := congrArg (fun M ↦ (M * singlePauli (cosetPauliMap p₂ a)).trace)
        (hs₁.symm.trans (heq.trans hs₂))
      simp only [smul_mul_assoc, trace_smul, trace_singlePauli_mul_singlePauli, ↓reduceIte,
        smul_eq_mul] at htr
      by_contra hne
      simp [hne] at htr
      cases s₂ <;> norm_num at htr
    subst hp
    have hunit := (isCliffordSingle_singleCosetRep p₁).1
    have hunitL : (singleCosetRep p₁)ᴴ * singleCosetRep p₁ = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hunit
    have hb_eq : singlePauli b₁ = z • singlePauli b₂ := by
      have h' := congrArg (fun M ↦ (singleCosetRep p₁)ᴴ * M) hmat
      dsimp [singleCliffordMat] at h'
      rwa [← Matrix.mul_assoc, hunitL, Matrix.one_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, hunitL, Matrix.one_mul] at h'
    have htr := congrArg (fun M ↦ (M * singlePauli b₂).trace) hb_eq
    simp only [smul_mul_assoc, trace_smul, trace_singlePauli_mul_singlePauli, ↓reduceIte,
      smul_eq_mul] at htr
    have hb : b₁ = b₂ := by
      by_contra hne
      simp only [hne, ↓reduceIte] at htr
      have hz0 : z = 0 := (mul_eq_zero.mp htr.symm).resolve_right two_ne_zero
      rw [hz0, norm_zero] at hz; norm_num at hz
    rw [hb]
  · rintro ⟨u, hu⟩
    revert hu
    refine Quotient.inductionOn u fun ⟨U, hU⟩ hu ↦ ?_
    change IsCliffordSingle U at hu
    have hU_mul : U * Uᴴ = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU
    have hU_conj : Uᴴ * U = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
    choose s f hf using hu.2
    have hf_inj : Function.Injective f := by
      intro a₁ a₂ hfa
      have h1 : singlePauli (f a₁) =
          (if s a₁ then (-1 : ℂ) else 1) • (U * singlePauli a₁ * Uᴴ) := by
        rw [hf a₁, smul_smul]; cases s a₁ <;> simp
      have h2 : singlePauli (f a₁) =
          (if s a₂ then (-1 : ℂ) else 1) • (U * singlePauli a₂ * Uᴴ) := by
        rw [hfa, hf a₂, smul_smul]; cases s a₂ <;> simp
      have heq := congrArg (fun M ↦ Uᴴ * M * U) (h1.symm.trans h2)
      have hcancel (a : Fin 4) : Uᴴ * (U * singlePauli a * Uᴴ) * U = singlePauli a := by
        calc Uᴴ * (U * singlePauli a * Uᴴ) * U
          _ = (Uᴴ * U) * singlePauli a * (Uᴴ * U) := by simp [Matrix.mul_assoc]
          _ = singlePauli a := by simp [hU_conj]
      simp only [Matrix.mul_smul, Matrix.smul_mul, hcancel] at heq
      have htr := congrArg (fun M ↦ (M * singlePauli a₂).trace) heq
      simp only [smul_mul_assoc, trace_smul, trace_singlePauli_mul_singlePauli, ↓reduceIte,
        smul_eq_mul] at htr
      by_contra hne
      simp [hne] at htr
      split_ifs at htr <;> norm_num at htr
    have hf0 : f 0 = 0 := by
      have h0 := hf 0; rw [singlePauli_zero, Matrix.mul_one, hU_mul] at h0
      have htr := congrArg Matrix.trace h0
      rw [trace_one, trace_smul, trace_singlePauli, smul_eq_mul] at htr
      by_contra hne
      simp [hne] at htr
    have hf10 : f 1 ≠ 0 := hf0 ▸ hf_inj.ne (by decide)
    have hf20 : f 2 ≠ 0 := hf0 ▸ hf_inj.ne (by decide)
    have hf30 : f 3 ≠ 0 := hf0 ▸ hf_inj.ne (by decide)
    have hf12 : f 1 ≠ f 2 := hf_inj.ne (by decide)
    have hf13 : f 1 ≠ f 3 := hf_inj.ne (by decide)
    have hf23 : f 2 ≠ f 3 := hf_inj.ne (by decide)
    have hcoset : ∀ x y z : Fin 4,
        x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
        ∃ p : Fin 6, cosetPauliMap p 1 = x ∧ cosetPauliMap p 2 = y ∧
          cosetPauliMap p 3 = z := by
      decide
    obtain ⟨p, hp1, hp2, hp3⟩ := hcoset (f 1) (f 2) (f 3) hf10 hf20 hf30 hf12 hf13 hf23
    let Cp := singleCosetRep p
    have hCp_unit := (isCliffordSingle_singleCosetRep p).1
    have hCp_mul : Cp * Cpᴴ = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hCp_unit
    have hCp_conj : Cpᴴ * Cp = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hCp_unit
    let V := Cpᴴ * U
    have hV_conj (a : Fin 4) (hpa : cosetPauliMap p a = f a) :
        ∃ t : Bool, V * singlePauli a * Vᴴ = (if t then (-1 : ℂ) else 1) • singlePauli a := by
      obtain ⟨sc, hsc⟩ := singleCosetRep_conj_singlePauli p a
      have hsc' : Cpᴴ * singlePauli (cosetPauliMap p a) * Cp =
          (if sc then (-1 : ℂ) else 1) • singlePauli a := by
        have h1 := congrArg (fun M ↦ Cpᴴ * M * Cp) hsc
        have hcancel : Cpᴴ * (Cp * singlePauli a * Cpᴴ) * Cp = singlePauli a := by
          calc Cpᴴ * (Cp * singlePauli a * Cpᴴ) * Cp
            _ = (Cpᴴ * Cp) * singlePauli a * (Cpᴴ * Cp) := by simp [Matrix.mul_assoc]
            _ = singlePauli a := by simp [hCp_conj]
        rw [hcancel, Matrix.mul_smul, Matrix.smul_mul] at h1
        rw [h1, smul_smul]; cases sc <;> simp
      refine ⟨xor (s a) sc, ?_⟩
      calc
        V * singlePauli a * Vᴴ
          = Cpᴴ * (U * singlePauli a * Uᴴ) * Cp := by simp [V, Matrix.mul_assoc]
        _ = (if s a then (-1 : ℂ) else 1) • (Cpᴴ * singlePauli (f a) * Cp) := by
            rw [hf a, Matrix.mul_smul, Matrix.smul_mul]
        _ = (if xor (s a) sc then (-1 : ℂ) else 1) • singlePauli a := by
            rw [← hpa, hsc', smul_smul]; congr 1; cases s a <;> cases sc <;> simp
    obtain ⟨t₁, ht₁⟩ := hV_conj 1 hp1
    obtain ⟨t₃, ht₃⟩ := hV_conj 3 hp3
    let b : Fin 4 := match t₁, t₃ with
      | false, false => 0 | false, true => 1 | true, true => 2 | true, false => 3
    let W := singlePauli b * V
    have hCpH_unit : Cpᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact hCp_conj
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Submonoid.mul_mem _ hCpH_unit hU
    have hW_unit : W ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Submonoid.mul_mem _ (singlePauli_mem_unitaryGroup b) hV_unit
    have hW_mul : W * Wᴴ = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hW_unit
    have hW_conj : Wᴴ * W = 1 := by
      simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hW_unit
    have hW1 : W * singlePauli 1 = singlePauli 1 * W := by
      have hconj1 : W * singlePauli 1 * Wᴴ = singlePauli 1 := by
        calc
          W * singlePauli 1 * Wᴴ
            = singlePauli b * (V * singlePauli 1 * Vᴴ) * (singlePauli b)ᴴ := by
              simp [W, Matrix.mul_assoc]
          _ = (if t₁ then (-1 : ℂ) else 1) •
                (singlePauli b * singlePauli 1 * (singlePauli b)ᴴ) := by
              rw [ht₁, Matrix.mul_smul, Matrix.smul_mul]
          _ = singlePauli 1 := by
              rw [singlePauli_conj_singlePauli, smul_smul]
              cases t₁ <;> cases t₃ <;> simp [b]
      calc W * singlePauli 1 = (W * singlePauli 1 * Wᴴ) * W := by
            simp [Matrix.mul_assoc, hW_conj]
        _ = singlePauli 1 * W := by rw [hconj1]
    have hW3 : W * singlePauli 3 = singlePauli 3 * W := by
      have hconj3 : W * singlePauli 3 * Wᴴ = singlePauli 3 := by
        calc
          W * singlePauli 3 * Wᴴ
            = singlePauli b * (V * singlePauli 3 * Vᴴ) * (singlePauli b)ᴴ := by
              simp [W, Matrix.mul_assoc]
          _ = (if t₃ then (-1 : ℂ) else 1) •
                (singlePauli b * singlePauli 3 * (singlePauli b)ᴴ) := by
              rw [ht₃, Matrix.mul_smul, Matrix.smul_mul]
          _ = singlePauli 3 := by
              rw [singlePauli_conj_singlePauli, smul_smul]
              cases t₁ <;> cases t₃ <;> simp [b]
      calc W * singlePauli 3 = (W * singlePauli 3 * Wᴴ) * W := by
            simp [Matrix.mul_assoc, hW_conj]
        _ = singlePauli 3 * W := by rw [hconj3]
    obtain ⟨z, hzW⟩ := eq_smul_one_of_commute_singlePauli hW1 hW3
    have hz1 : ‖z‖ = 1 := by
      rw [hzW, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.mul_one] at hW_mul
      have h00 := congr_fun₂ hW_mul 0 0
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
        Complex.star_def, Complex.mul_conj] at h00
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        exact_mod_cast h00
      nlinarith [norm_nonneg z]
    refine ⟨(p, b), Subtype.ext (Quotient.sound ⟨z⁻¹, by simp [hz1], ?_⟩)⟩
    have hU_eq : U = z • singleCliffordMat p b := by
      have hU_fac : singleCliffordMat p b * W = U := by
        dsimp [singleCliffordMat, W, V, Cp]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (singlePauli b), singlePauli_mul_self,
          Matrix.one_mul, ← Matrix.mul_assoc, hCp_mul, Matrix.one_mul]
      rw [← hU_fac, hzW, Matrix.mul_smul, Matrix.mul_one]
    change singleCliffordMat p b = z⁻¹ • U
    rw [hU_eq, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)),
      one_smul]

/-- Explicit $24$-element equivalence `Fin 24 ≃ ProjectiveClifford1`. -/
def singleCliffordEquiv : Fin 24 ≃ ProjectiveClifford1 :=
  finProdFinEquiv.symm.trans (Equiv.ofBijective _ singleCliffordMat_bijective)

/-- Canonical `Fintype` instance on the $24$-element group `ProjectiveClifford1`. -/
instance instFintypeProjectiveClifford1 : Fintype ProjectiveClifford1 :=
  Fintype.ofEquiv (Fin 24) singleCliffordEquiv

/-- The one-qubit projective Clifford group $\mathcal{C}_1 / U(1)$ has order $24$. -/
theorem card_projectiveClifford1 : Fintype.card ProjectiveClifford1 = 24 := by
  rw [Fintype.card_congr singleCliffordEquiv.symm, Fintype.card_fin]

end Papers.arxiv_2608_18536
