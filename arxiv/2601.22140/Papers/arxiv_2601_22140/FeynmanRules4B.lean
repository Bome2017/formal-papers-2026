module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FeynmanRulesCore

/-!
# Four-Point Feynman Rules (Part II: Remaining Twelve Rules)

Formalizes the remaining twelve four-point Fourier vertex rules of `arXiv:2601.22140v1` from
Appendix A (`eq (2198–2243)`), including the Appendix A repair on `EaarEr` (`main.tex:2203`).

## Main declarations

* `vertex4_arErEr`, `vertex4_EaarEr`, `vertex4_aaErEr`, `vertex4_EaEaar`, `vertex4_EaaaEr`,
  `vertex4_EaEaaa`, `vertex4_EarErEr`, `vertex4_aErErEr`, `vertex4_EaEaEar`, `vertex4_EaEaaEr`,
  `vertex4_EaErErEr`, `vertex4_EaEaEaEr`: remaining twelve Appendix A four-point rules
  (`eq (2198–2243)`).
-/

namespace Papers.arxiv_2601_22140

open Complex
open scoped Nat

public section

/-! ### Momentum-conservation and $S_4$ sum helpers -/

private noncomputable def freqDRegDen (hb ω : ℂ) : ℂ :=
  if hb * ω = 0 then 1 else Complex.sinh (hb * ω / 2)

private lemma freqDRegDen_ne_zero {hb ω : ℂ}
    (hsh : hb * ω ≠ 0 → Complex.sinh (hb * ω / 2) ≠ 0) :
    freqDRegDen hb ω ≠ 0 := by
  unfold freqDRegDen
  split_ifs with h0
  · exact one_ne_zero
  · exact hsh h0

private lemma freqD_eq_div_regDen (hb ω : ℂ) :
    freqD hb ω =
      (if hb * ω = 0 then 1 else (hb * ω / 2) * Complex.cosh (hb * ω / 2)) /
        freqDRegDen hb ω := by
  by_cases h0 : hb * ω = 0
  · simp [freqD_def, freqDRegDen, h0]
  · have hz : hb * ω / 2 ≠ 0 := div_ne_zero h0 two_ne_zero
    simp only [freqD_def, freqDRegDen, h0, ↓reduceIte, Complex.mulCoth_of_ne_zero hz,
      Complex.coth_def]
    ring

private lemma kDot_comm {d : ℕ} (p q : FourMomentum d) : kDot p q = kDot q p := by
  simp only [kDot_def, real_inner_comm]
private lemma kDot_neg_right {d : ℕ} (p q : FourMomentum d) : kDot p (-q) = -kDot p q := by
  simp only [kDot_def, Prod.snd_neg, inner_neg_right, Complex.ofReal_neg]
private lemma kDot_neg_left {d : ℕ} (p q : FourMomentum d) : kDot (-p) q = -kDot p q := by
  simp only [kDot_def, Prod.snd_neg, inner_neg_left, Complex.ofReal_neg]
private lemma kDot_add_right {d : ℕ} (p q r : FourMomentum d) :
    kDot p (q + r) = kDot p q + kDot p r := by
  simp only [kDot_def, Prod.snd_add, inner_add_right, Complex.ofReal_add]
private lemma kDot_add_left {d : ℕ} (p q r : FourMomentum d) :
    kDot (p + q) r = kDot p r + kDot q r := by
  simp only [kDot_def, Prod.snd_add, inner_add_left, Complex.ofReal_add]
private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
@[local simp] private lemma I_pow_2 : Complex.I ^ 2 = -1 := Complex.I_sq
@[local simp] private lemma I_pow_3 : Complex.I ^ 3 = -Complex.I := by simp
@[local simp] private lemma I_pow_4 : Complex.I ^ 4 = 1 := by simp
@[local simp] private lemma I_pow_5 : Complex.I ^ 5 = Complex.I := by
  rw [pow_succ, I_pow_4, one_mul]
@[local simp] private lemma I_pow_6 : Complex.I ^ 6 = -1 := by
  rw [pow_succ, I_pow_5, ← sq, Complex.I_sq]
private lemma symFactor_eq {n : ℕ} (t : Fin n → SKLegType) (k : ℕ) (hk : symFactorNat t = k) :
    symFactor t = (k : ℂ) := by rw [symFactor_def, hk]

private lemma sum_perm_succ {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℂ) :
    (∑ σ : Equiv.Perm (Fin (n + 1)), f σ) = ∑ p : Fin (n + 1),
      ∑ e : Equiv.Perm (Fin n), f (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
private lemma perm_apply_1 {n : ℕ} (p : Fin (n + 2)) (e : Equiv.Perm (Fin (n + 1))) :
    (Equiv.Perm.decomposeFin.symm (p, e)) 1 = Equiv.swap 0 p (e 0).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 0
private lemma perm_apply_2 {n : ℕ} (p : Fin (n + 3)) (e : Equiv.Perm (Fin (n + 2))) :
    (Equiv.Perm.decomposeFin.symm (p, e)) 2 = Equiv.swap 0 p (e 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 1
private lemma perm_apply_3 {n : ℕ} (p : Fin (n + 4)) (e : Equiv.Perm (Fin (n + 3))) :
    (Equiv.Perm.decomposeFin.symm (p, e)) 3 = Equiv.swap 0 p (e 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ e p 2

private lemma sum_perm_fin2 (g : Fin 2 → Fin 2 → ℂ) :
    (∑ σ : Equiv.Perm (Fin 2), g (σ 0) (σ 1)) = g 0 1 + g 1 0 := by
  have h1 : (default : Equiv.Perm (Fin 1)) 0 = 0 := Fin.eq_zero _
  rw [sum_perm_succ, Fin.sum_univ_two]
  simp only [Fintype.sum_unique, Equiv.Perm.decomposeFin_symm_apply_zero, perm_apply_1, h1,
    Fin.reduceSucc, Equiv.swap_apply_def, Fin.isValue]; norm_num [Fin.ext_iff]

private lemma sum_perm_fin3 (g : Fin 3 → Fin 3 → Fin 3 → ℂ) :
    (∑ σ : Equiv.Perm (Fin 3), g (σ 0) (σ 1) (σ 2)) =
      g 0 1 2 + g 0 2 1 + g 1 0 2 + g 1 2 0 + g 2 0 1 + g 2 1 0 := by
  rw [sum_perm_succ, Fin.sum_univ_three]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, perm_apply_1, perm_apply_2]
  rw [sum_perm_fin2 (fun a b ↦ g 0 (Equiv.swap 0 0 a.succ) (Equiv.swap 0 0 b.succ)),
    sum_perm_fin2 (fun a b ↦ g 1 (Equiv.swap 0 1 a.succ) (Equiv.swap 0 1 b.succ)),
    sum_perm_fin2 (fun a b ↦ g 2 (Equiv.swap 0 2 a.succ) (Equiv.swap 0 2 b.succ))]
  simp only [Fin.reduceSucc, Equiv.swap_apply_def, Fin.isValue]; norm_num [Fin.ext_iff]; ring

private lemma sum_perm_fin4 (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) :
    (∑ σ : Equiv.Perm (Fin 4), g (σ 0) (σ 1) (σ 2) (σ 3)) =
      g 0 1 2 3 + g 0 1 3 2 + g 0 2 1 3 + g 0 2 3 1 + g 0 3 1 2 + g 0 3 2 1 +
      g 1 0 2 3 + g 1 0 3 2 + g 1 2 0 3 + g 1 2 3 0 + g 1 3 0 2 + g 1 3 2 0 +
      g 2 0 1 3 + g 2 0 3 1 + g 2 1 0 3 + g 2 1 3 0 + g 2 3 0 1 + g 2 3 1 0 +
      g 3 0 1 2 + g 3 0 2 1 + g 3 1 0 2 + g 3 1 2 0 + g 3 2 0 1 + g 3 2 1 0 := by
  rw [sum_perm_succ, Fin.sum_univ_four]
  simp only [Equiv.Perm.decomposeFin_symm_apply_zero, perm_apply_1, perm_apply_2, perm_apply_3]
  rw [sum_perm_fin3 (fun a b c ↦ g 0 (Equiv.swap 0 0 a.succ) (Equiv.swap 0 0 b.succ)
      (Equiv.swap 0 0 c.succ)),
    sum_perm_fin3 (fun a b c ↦ g 1 (Equiv.swap 0 1 a.succ) (Equiv.swap 0 1 b.succ)
      (Equiv.swap 0 1 c.succ)),
    sum_perm_fin3 (fun a b c ↦ g 2 (Equiv.swap 0 2 a.succ) (Equiv.swap 0 2 b.succ)
      (Equiv.swap 0 2 c.succ)),
    sum_perm_fin3 (fun a b c ↦ g 3 (Equiv.swap 0 3 a.succ) (Equiv.swap 0 3 b.succ)
      (Equiv.swap 0 3 c.succ))]
  simp only [Fin.reduceSucc, Equiv.swap_apply_def, Fin.isValue]; norm_num [Fin.ext_iff]; ring

private lemma freqD_sum14 {d : ℕ} (hb : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (hq : q₁ + q₂ + q₃ + q₄ = 0) :
    freqD hb ((q₁.1 : ℂ) + (q₄.1 : ℂ)) = freqD hb ((q₂.1 : ℂ) + (q₃.1 : ℂ)) := by
  have hC := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrArg Prod.fst hq)
  simp only [Prod.fst_add, Prod.fst_zero, Complex.ofReal_add, Complex.ofReal_zero] at hC
  rw [show (q₁.1 : ℂ) + (q₄.1 : ℂ) = -((q₂.1 : ℂ) + (q₃.1 : ℂ)) by linear_combination hC,
    freqD_neg]

private lemma legBrt_r {d : ℕ} (p : FourMomentum d) :
    legBrt .r p = -Complex.I * (p.1 : ℂ) := rfl
private lemma legBrt_a {d : ℕ} (p : FourMomentum d) : legBrt .a p = 0 := rfl
private lemma legBrt_Er {d : ℕ} (p : FourMomentum d) : legBrt .Er p = 1 := rfl
private lemma legBrt_Ea {d : ℕ} (p : FourMomentum d) : legBrt .Ea p = 0 := rfl
private lemma legBat_r {d : ℕ} (p : FourMomentum d) : legBat .r p = 0 := rfl
private lemma legBat_a {d : ℕ} (p : FourMomentum d) :
    legBat .a p = -Complex.I * (p.1 : ℂ) := rfl
private lemma legBat_Er {d : ℕ} (p : FourMomentum d) : legBat .Er p = 0 := rfl
private lemma legBat_Ea {d : ℕ} (p : FourMomentum d) : legBat .Ea p = -Complex.I := rfl
private lemma legBriCoeff_r : legBriCoeff .r = Complex.I := rfl
private lemma legBriCoeff_a : legBriCoeff .a = 0 := rfl
private lemma legBriCoeff_Er : legBriCoeff .Er = 0 := rfl
private lemma legBriCoeff_Ea : legBriCoeff .Ea = 0 := rfl
private lemma legBaiCoeff_r : legBaiCoeff .r = 0 := rfl
private lemma legBaiCoeff_a : legBaiCoeff .a = Complex.I := rfl
private lemma legBaiCoeff_Er : legBaiCoeff .Er = 0 := rfl
private lemma legBaiCoeff_Ea : legBaiCoeff .Ea = 0 := rfl
private lemma vertex4Term_apply {d : ℕ} (χ₂ σ₂ β ħ : ℂ) (t : Fin 4 → SKLegType)
    (q : Fin 4 → FourMomentum d) (j₀ j₁ j₂ j₃ : Fin 4) :
    vertex4Term χ₂ σ₂ β ħ t q j₀ j₁ j₂ j₃ =
      (χ₂ / 6) * legBrt (t j₀) (q j₀) * legBrt (t j₁) (q j₁) * legBrt (t j₂) (q j₂) *
          legBat (t j₃) (q j₃) +
        (χ₂ * ħ ^ 2 / 24) * legBrt (t j₀) (q j₀) * legBat (t j₁) (q j₁) *
          legBat (t j₂) (q j₂) * legBat (t j₃) (q j₃) -
        (σ₂ / 2) * legBrt (t j₀) (q j₀) * legBrt (t j₁) (q j₁) *
          (legBaiCoeff (t j₂) * legBriCoeff (t j₃) * kDot (q j₂) (q j₃)) *
          (-Complex.I * ((q j₃).1 : ℂ)) -
        (ħ ^ 2 * σ₂ / 8) * legBat (t j₀) (q j₀) * legBat (t j₁) (q j₁) *
          (legBaiCoeff (t j₂) * legBriCoeff (t j₃) * kDot (q j₂) (q j₃)) *
          (-Complex.I * ((q j₃).1 : ℂ)) -
        (ħ ^ 2 * σ₂ / 8) * (legBaiCoeff (t j₀) * legBaiCoeff (t j₁) * kDot (q j₀) (q j₁)) *
          (-Complex.I * (((q j₂).1 : ℂ) + ((q j₃).1 : ℂ))) *
          legBat (t j₂) (q j₂) * legBrt (t j₃) (q j₃) +
        (Complex.I * σ₂ / β) *
          ((1 / 2 : ℂ) * legBrt (t j₀) (q j₀) * legBrt (t j₁) (q j₁) *
              (legBaiCoeff (t j₂) * legBaiCoeff (t j₃) * kDot (q j₂) (q j₃)) *
              freqD (ħ * β) ((q j₃).1 : ℂ) +
            (ħ ^ 2 / 8) * legBat (t j₀) (q j₀) * legBat (t j₁) (q j₁) *
              (legBaiCoeff (t j₂) * legBaiCoeff (t j₃) * kDot (q j₂) (q j₃)) *
              freqD (ħ * β) ((q j₃).1 : ℂ) +
            legBat (t j₀) (q j₀) * legBrt (t j₁) (q j₁) *
              (legBriCoeff (t j₂) * legBaiCoeff (t j₃) * kDot (q j₂) (q j₃)) *
              freqD (ħ * β) ((q j₃).1 : ℂ) -
            (legBriCoeff (t j₀) * legBaiCoeff (t j₁) * kDot (q j₀) (q j₁)) *
              freqD (ħ * β) (((q j₂).1 : ℂ) + ((q j₃).1 : ℂ)) *
              legBat (t j₂) (q j₂) * legBrt (t j₃) (q j₃)) := rfl
private theorem vertex4_unfold {d : ℕ} (χ₂ σ₂ β ħ : ℂ) (τs : Fin 4 → SKLegType)
    (qs : Fin 4 → FourMomentum d) (n : ℕ) (hn : symFactorNat τs = n) :
    vertex4 χ₂ σ₂ β ħ τs qs = Complex.I *
      (vertex4Term χ₂ σ₂ β ħ τs qs 0 1 2 3 + vertex4Term χ₂ σ₂ β ħ τs qs 0 1 3 2 +
       vertex4Term χ₂ σ₂ β ħ τs qs 0 2 1 3 + vertex4Term χ₂ σ₂ β ħ τs qs 0 2 3 1 +
       vertex4Term χ₂ σ₂ β ħ τs qs 0 3 1 2 + vertex4Term χ₂ σ₂ β ħ τs qs 0 3 2 1 +
       vertex4Term χ₂ σ₂ β ħ τs qs 1 0 2 3 + vertex4Term χ₂ σ₂ β ħ τs qs 1 0 3 2 +
       vertex4Term χ₂ σ₂ β ħ τs qs 1 2 0 3 + vertex4Term χ₂ σ₂ β ħ τs qs 1 2 3 0 +
       vertex4Term χ₂ σ₂ β ħ τs qs 1 3 0 2 + vertex4Term χ₂ σ₂ β ħ τs qs 1 3 2 0 +
       vertex4Term χ₂ σ₂ β ħ τs qs 2 0 1 3 + vertex4Term χ₂ σ₂ β ħ τs qs 2 0 3 1 +
       vertex4Term χ₂ σ₂ β ħ τs qs 2 1 0 3 + vertex4Term χ₂ σ₂ β ħ τs qs 2 1 3 0 +
       vertex4Term χ₂ σ₂ β ħ τs qs 2 3 0 1 + vertex4Term χ₂ σ₂ β ħ τs qs 2 3 1 0 +
       vertex4Term χ₂ σ₂ β ħ τs qs 3 0 1 2 + vertex4Term χ₂ σ₂ β ħ τs qs 3 0 2 1 +
       vertex4Term χ₂ σ₂ β ħ τs qs 3 1 0 2 + vertex4Term χ₂ σ₂ β ħ τs qs 3 1 2 0 +
       vertex4Term χ₂ σ₂ β ħ τs qs 3 2 0 1 + vertex4Term χ₂ σ₂ β ħ τs qs 3 2 1 0) / (n : ℂ) := by
  rw [vertex4_def, sum_perm_fin4, symFactor_eq _ n hn]

/-! ### Four-point Feynman rules (remaining twelve, `eq (2198–2243)`) -/

/-- Four-point `arErEr` rule (`eq (2198–2200)`). -/
theorem vertex4_arErEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) : vertex4 χ₂ σ₂ β ħ ![.a, .r, .Er, .Er] ![q₁, q₂, q₃, q₄] =
      -(Complex.I * χ₂ / 2) * (q₁.1 : ℂ) * (q₂.1 : ℂ) + (σ₂ / 2) * (q₂.1 : ℂ) * kDot q₁ q₂ := by
  rw [vertex4_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_a, legBrt_r, legBrt_Er,
    legBat_a, legBat_r, legBat_Er, legBriCoeff_a, legBriCoeff_r, legBriCoeff_Er, legBaiCoeff_a,
    legBaiCoeff_r, legBaiCoeff_Er]
  ring_nf; simp; ring

/-- Four-point `EaarEr` rule (`eq (2202–2204)`), repaired without `ω₁` (`main.tex:2203`). -/
theorem vertex4_EaarEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (hq : q₁ + q₂ + q₃ + q₄ = 0) (hβ : β ≠ 0)
    (hsh₂ : ħ * β * (q₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (q₂.1 : ℂ) / 2) ≠ 0)
    (hsh₂₃ : ħ * β * ((q₂.1 : ℂ) + (q₃.1 : ℂ)) ≠ 0 →
      Complex.sinh (ħ * β * ((q₂.1 : ℂ) + (q₃.1 : ℂ)) / 2) ≠ 0) :
    vertex4 χ₂ σ₂ β ħ ![.Ea, .a, .r, .Er] ![q₁, q₂, q₃, q₄] =
      -(Complex.I * σ₂ / β) * kDot q₂ q₃ *
        (freqD (ħ * β) (q₂.1 : ℂ) - freqD (ħ * β) ((q₂.1 : ℂ) + (q₃.1 : ℂ))) := by
  have hfd₂ := freqDRegDen_ne_zero hsh₂
  have hfd₂₃ := freqDRegDen_ne_zero hsh₂₃
  rw [vertex4_unfold _ _ _ _ _ _ 1 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_a, legBrt_r,
    legBrt_Er, legBat_Ea, legBat_a, legBat_r, legBat_Er, legBriCoeff_Ea, legBriCoeff_a,
    legBriCoeff_r, legBriCoeff_Er, legBaiCoeff_Ea, legBaiCoeff_a, legBaiCoeff_r, legBaiCoeff_Er]
  rw [freqD_sum14 (ħ * β) hq]; simp only [kDot_comm q₃ q₂]
  rw [freqD_eq_div_regDen (ħ * β) (q₂.1 : ℂ),
    freqD_eq_div_regDen (ħ * β) ((q₂.1 : ℂ) + (q₃.1 : ℂ))]
  field_simp [hβ, hfd₂, hfd₂₃]
  ring_nf; simp

/-- Four-point `aaErEr` rule (`eq (2207–2209)`). -/
theorem vertex4_aaErEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) (hβ : β ≠ 0)
    (hsh₁ : ħ * β * (q₁.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (q₁.1 : ℂ) / 2) ≠ 0)
    (hsh₂ : ħ * β * (q₂.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (q₂.1 : ℂ) / 2) ≠ 0) :
    vertex4 χ₂ σ₂ β ħ ![.a, .a, .Er, .Er] ![q₁, q₂, q₃, q₄] =
      (σ₂ / (4 * β)) * kDot q₁ q₂ * (freqD (ħ * β) (q₁.1 : ℂ) + freqD (ħ * β) (q₂.1 : ℂ)) := by
  have hfd₁ := freqDRegDen_ne_zero hsh₁
  have hfd₂ := freqDRegDen_ne_zero hsh₂
  rw [vertex4_unfold _ _ _ _ _ _ 4 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_a, legBrt_Er, legBat_a,
    legBat_Er, legBriCoeff_a, legBriCoeff_Er, legBaiCoeff_a, legBaiCoeff_Er, kDot_comm q₂ q₁]
  rw [freqD_eq_div_regDen (ħ * β) (q₁.1 : ℂ), freqD_eq_div_regDen (ħ * β) (q₂.1 : ℂ)]
  field_simp [hβ, hfd₁, hfd₂]
  ring_nf; simp

/-- Four-point `EaEaar` rule (`eq (2211–2213)`). -/
theorem vertex4_EaEaar {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) : vertex4 χ₂ σ₂ β ħ ![.Ea, .Ea, .a, .r] ![q₁, q₂, q₃, q₄] =
      (Complex.I * ħ ^ 2 * χ₂ / 8) * (q₃.1 : ℂ) * (q₄.1 : ℂ) -
        (ħ ^ 2 * σ₂ / 8) * (q₄.1 : ℂ) * kDot q₃ q₄ := by
  rw [vertex4_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_a, legBrt_r,
    legBat_Ea, legBat_a, legBat_r, legBriCoeff_Ea, legBriCoeff_a, legBriCoeff_r, legBaiCoeff_Ea,
    legBaiCoeff_a, legBaiCoeff_r]
  ring_nf; simp; ring

/-- Four-point `EaaaEr` rule (`eq (2216–2219)`). -/
theorem vertex4_EaaaEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (hq : q₁ + q₂ + q₃ + q₄ = 0) : vertex4 χ₂ σ₂ β ħ ![.Ea, .a, .a, .Er] ![q₁, q₂, q₃, q₄] =
      -(ħ ^ 2 * χ₂ / 8) * (q₂.1 : ℂ) * (q₃.1 : ℂ) +
        (Complex.I * ħ ^ 2 * σ₂ / 8) * ((q₂.1 : ℂ) + (q₃.1 : ℂ)) * kDot q₂ q₃ := by
  have hq4 := eq_neg_of_add_eq_zero_right hq
  rw [vertex4_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_a, legBrt_Er,
    legBat_Ea, legBat_a, legBat_Er, legBriCoeff_Ea, legBriCoeff_a, legBriCoeff_Er, legBaiCoeff_Ea,
    legBaiCoeff_a, legBaiCoeff_Er]
  subst hq4
  simp only [Prod.fst_neg, Prod.fst_add, Complex.ofReal_neg, Complex.ofReal_add,
    kDot_neg_right, kDot_neg_left, kDot_add_right, kDot_add_left, kDot_comm q₃ q₂]
  ring_nf; simp; ring

/-- Four-point `EaEaaa` rule (`eq (2222–2224)`). -/
theorem vertex4_EaEaaa {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) (hβ : β ≠ 0)
    (hsh₃ : ħ * β * (q₃.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (q₃.1 : ℂ) / 2) ≠ 0)
    (hsh₄ : ħ * β * (q₄.1 : ℂ) ≠ 0 → Complex.sinh (ħ * β * (q₄.1 : ℂ) / 2) ≠ 0) :
    vertex4 χ₂ σ₂ β ħ ![.Ea, .Ea, .a, .a] ![q₁, q₂, q₃, q₄] =
      -(ħ ^ 2 * σ₂ / (16 * β)) * kDot q₃ q₄ *
        (freqD (ħ * β) (q₃.1 : ℂ) + freqD (ħ * β) (q₄.1 : ℂ)) := by
  have hfd₃ := freqDRegDen_ne_zero hsh₃
  have hfd₄ := freqDRegDen_ne_zero hsh₄
  rw [vertex4_unfold _ _ _ _ _ _ 4 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_a, legBat_Ea,
    legBat_a, legBriCoeff_Ea, legBriCoeff_a, legBaiCoeff_Ea, legBaiCoeff_a, kDot_comm q₄ q₃]
  rw [freqD_eq_div_regDen (ħ * β) (q₃.1 : ℂ), freqD_eq_div_regDen (ħ * β) (q₄.1 : ℂ)]
  field_simp [hβ, hfd₃, hfd₄]
  ring_nf; simp; split_ifs <;> ring

/-- Four-point `EarErEr` rule (`eq (2226–2227)`). -/
theorem vertex4_EarErEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) :
    vertex4 χ₂ σ₂ β ħ ![.Ea, .r, .Er, .Er] ![q₁, q₂, q₃, q₄] =
      -(Complex.I * χ₂ / 2) * (q₂.1 : ℂ) := by
  rw [vertex4_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_r, legBrt_Er,
    legBat_Ea, legBat_r, legBat_Er, legBriCoeff_Ea, legBriCoeff_r, legBriCoeff_Er, legBaiCoeff_Ea,
    legBaiCoeff_r, legBaiCoeff_Er]
  ring_nf; simp; ring

/-- Four-point `aErErEr` rule (`eq (2229–2230)`). -/
theorem vertex4_aErErEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) :
    vertex4 χ₂ σ₂ β ħ ![.a, .Er, .Er, .Er] ![q₁, q₂, q₃, q₄] = (χ₂ / 6) * (q₁.1 : ℂ) := by
  rw [vertex4_unfold _ _ _ _ _ _ 6 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_a, legBrt_Er, legBat_a,
    legBat_Er, legBriCoeff_a, legBriCoeff_Er, legBaiCoeff_a, legBaiCoeff_Er]
  ring_nf; simp; ring

/-- Four-point `EaEaEar` rule (`eq (2232–2233)`). -/
theorem vertex4_EaEaEar {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) :
    vertex4 χ₂ σ₂ β ħ ![.Ea, .Ea, .Ea, .r] ![q₁, q₂, q₃, q₄] =
      (Complex.I * ħ ^ 2 * χ₂ / 24) * (q₄.1 : ℂ) := by
  rw [vertex4_unfold _ _ _ _ _ _ 6 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_r, legBat_Ea,
    legBat_r, legBriCoeff_Ea, legBriCoeff_r, legBaiCoeff_Ea, legBaiCoeff_r]
  ring_nf; simp

/-- Four-point `EaEaaEr` rule (`eq (2235–2236)`). -/
theorem vertex4_EaEaaEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) :
    vertex4 χ₂ σ₂ β ħ ![.Ea, .Ea, .a, .Er] ![q₁, q₂, q₃, q₄] = -(ħ ^ 2 * χ₂ / 8) * (q₃.1 : ℂ) := by
  rw [vertex4_unfold _ _ _ _ _ _ 2 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_a, legBrt_Er,
    legBat_Ea, legBat_a, legBat_Er, legBriCoeff_Ea, legBriCoeff_a, legBriCoeff_Er, legBaiCoeff_Ea,
    legBaiCoeff_a, legBaiCoeff_Er]
  ring_nf; simp

/-- Four-point `EaErErEr` rule (`eq (2238–2239)`). -/
theorem vertex4_EaErErEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) :
    vertex4 χ₂ σ₂ β ħ ![.Ea, .Er, .Er, .Er] ![q₁, q₂, q₃, q₄] = χ₂ / 6 := by
  rw [vertex4_unfold _ _ _ _ _ _ 6 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_Er, legBat_Ea,
    legBat_Er, legBriCoeff_Ea, legBriCoeff_Er, legBaiCoeff_Ea, legBaiCoeff_Er]
  ring_nf; simp; ring

/-- Four-point `EaEaEaEr` rule (`eq (2241–2242)`). -/
theorem vertex4_EaEaEaEr {d : ℕ} (χ₂ σ₂ β ħ : ℂ) {q₁ q₂ q₃ q₄ : FourMomentum d}
    (_hq : q₁ + q₂ + q₃ + q₄ = 0) :
    vertex4 χ₂ σ₂ β ħ ![.Ea, .Ea, .Ea, .Er] ![q₁, q₂, q₃, q₄] = -(ħ ^ 2 * χ₂ / 24) := by
  rw [vertex4_unfold _ _ _ _ _ _ 6 (by decide)]
  simp only [vertex4Term_apply, vec4_0, vec4_1, vec4_2, vec4_3, legBrt_Ea, legBrt_Er, legBat_Ea,
    legBat_Er, legBriCoeff_Ea, legBriCoeff_Er, legBaiCoeff_Ea, legBaiCoeff_Er]
  ring_nf; simp

end

end Papers.arxiv_2601_22140
