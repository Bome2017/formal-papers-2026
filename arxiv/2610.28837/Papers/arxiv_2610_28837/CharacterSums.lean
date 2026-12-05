module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "Subset sums of power values over
   Galois rings", arXiv:2610.28837, https://arxiv.org/abs/2610.28837. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28837.GaloisRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Power Character Sums and Multiplicative Subgroup Detector

This module develops exact character-sum formulas over Galois rings $\mathrm{GR}(p^m, p^{mf})$,
handles integer-multiplication twists via $p$-adic valuation, and establishes the multiplicative
subgroup detector and uniform Gauss sum bound over finite fields. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_28837.inducedFieldChar`, `Papers.arxiv_2610_28837.subgroupCharSum`:
  induced additive character $\lambda_\psi$ on $\mathbb{F}_{p^f}$ for an additive character $\psi$
  of positive conductor and subgroup sum $\eta_H(\varphi) = \sum_{h \in H} \varphi(h)$.
- `Papers.arxiv_2610_28837.sum_layerPowerValues_addChar`,
  `Papers.arxiv_2610_28837.fullLayerSumNat`, `Papers.arxiv_2610_28837.fullLayerSum`,
  `Papers.arxiv_2610_28837.powerCharSum`, `Papers.arxiv_2610_28837.powerCharSum_eq`:
  exact layer character sums, cumulative full-layer sum $A_r$, and exact power-value sum
  $S(\psi)$.
- `Papers.arxiv_2610_28837.conductor_mulShift_natCast`,
  `Papers.arxiv_2610_28837.inducedFieldChar_mulShift_natCast`,
  `Papers.arxiv_2610_28837.twistedPowerCharSum`,
  `Papers.arxiv_2610_28837.twistedPowerCharSum_eq`:
  conductor reduction $c(\psi_i) = \max\{c(\psi) - v_p(i), 0\}$, induced character scaling
  $\lambda_{\psi_i}(h) = \lambda_\psi(\bar{a} h)$, and exact twisted power sum $S_i(\psi)$.
- `Papers.arxiv_2610_28837.perpMulChars`, `Papers.arxiv_2610_28837.card_perpMulChars`,
  `Papers.arxiv_2610_28837.indicator_nthPowerFinset_eq_sum_perpMulChars`,
  `Papers.arxiv_2610_28837.fieldSubgroupBound`,
  `Papers.arxiv_2610_28837.norm_subgroupCharSum_le`:
  orthogonality detector for $(\mathbb{F}_{p^f}^\times)^d$ and uniform Gauss sum bound $K_H$.

## Source correspondence

`manuscript.tex` (`arXiv:2610.28837`):
- Proposition 1 (, `\eqref{eq:lambda}`, `\eqref{eq:S}`, `\eqref{eq:ci}`,
  `\eqref{eq:scale}`, `\eqref{eq:Si}`): `inducedFieldChar`, `inducedFieldChar_apply_of_residueHom`,
  `inducedFieldChar_ne_one`, `subgroupCharSum`, `sum_layerPowerValues_addChar`,
  `fullLayerSumNat`, `fullLayerSum`, `powerCharSum`, `powerCharSum_eq`,
  `conductor_mulShift_natCast`, `inducedFieldChar_mulShift_natCast`, `twistedPowerCharSum`,
  `twistedPowerCharSum_eq`.
- Section 4 (, `\eqref{eq:detector}`, `\eqref{eq:KH}`): `perpMulChars`,
  `card_perpMulChars`, `indicator_nthPowerFinset_eq_sum_perpMulChars`, `fieldSubgroupBound`,
  `subgroupCharSum_eq_gaussSum`, `subgroupCharSum_of_subgroupIndex_eq_one`,
  `norm_subgroupCharSum_le`.
- Appendix A: `numPowerValues_length_two`,
  `powerCharSum_length_two_zero`, `powerCharSum_length_two_one`, `powerCharSum_length_two_two`.

## Formalization Notes

None.
-/

public section

open scoped Finset
open scoped Papers.arxiv_2610_28837

namespace Papers.arxiv_2610_28837

/-! ### 1. Induced field characters, layer sums, and exact power-value sums -/

/-- The induced additive character $\lambda_\psi$ on $\mathbb{F}_{p^f}$ associated to an additive
character $\psi$ of `GaloisRing p m f`: equals $1$ when `conductor ψ = 0`, and otherwise sends
$h \in \mathbb{F}_{p^f}$ to $\psi(p^{c(\psi) - 1} \widetilde{h})$ for any lift
$\widetilde{h} \in R$. -/
@[expose] noncomputable def inducedFieldChar {p m f : ℕ} [Fact p.Prime]
    (ψ : AddChar (GaloisRing p m f) ℂ) : AddChar (GaloisField p f) ℂ :=
  if hr : 0 < conductor ψ then
    let hm : 1 ≤ m := hr.trans_le (conductor_le_length ψ)
    { toFun := fun h ↦
        Quotient.liftOn' ((residueFieldEquiv hm).symm h)
          (fun x ↦ ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * x))
          fun x y hxy ↦ by
            have hmem : x - y ∈ pPowIdeal p m f 1 :=
              (Submodule.quotientRel_def (pPowIdeal p m f 1)).mp hxy
            obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hmem
            rw [pow_one] at hw
            have hdiff : (p : GaloisRing p m f) ^ (conductor ψ - 1) * (x - y) ∈
                pPowIdeal p m f (conductor ψ) :=
              mem_pPowIdeal_iff_dvd.mpr ⟨w, by
                rw [hw, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]⟩
            have h1 : ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * (x - y)) = 1 :=
              conductor_le_iff.mp le_rfl _ hdiff
            calc
              ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * x)
                = ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * (x - y) +
                    (p : GaloisRing p m f) ^ (conductor ψ - 1) * y) := by
                  rw [← mul_add, sub_add_cancel]
              _ = ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * (x - y)) *
                    ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * y) :=
                  ψ.map_add_eq_mul _ _
              _ = ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * y) := by rw [h1, one_mul]
      map_zero_eq_one' := by
        change Quotient.liftOn' ((residueFieldEquiv hm).symm 0)
          (fun x ↦ ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * x)) _ = 1
        have h0 : (residueFieldEquiv hm).symm 0 = Ideal.Quotient.mk (pPowIdeal p m f 1) 0 := by
          rw [map_zero]; rfl
        rw [h0]
        change ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * 0) = 1
        rw [mul_zero, ψ.map_zero_eq_one]
      map_add_eq_mul' := fun h₁ h₂ ↦ by
        obtain ⟨x₁, hx₁⟩ := residueHom_surjective hm h₁
        obtain ⟨x₂, hx₂⟩ := residueHom_surjective hm h₂
        have heq₁ : (residueFieldEquiv hm).symm h₁ =
            Ideal.Quotient.mk (pPowIdeal p m f 1) x₁ := by
          apply (residueFieldEquiv hm).injective
          rw [RingEquiv.apply_symm_apply, residueFieldEquiv_mk, hx₁]
        have heq₂ : (residueFieldEquiv hm).symm h₂ =
            Ideal.Quotient.mk (pPowIdeal p m f 1) x₂ := by
          apply (residueFieldEquiv hm).injective
          rw [RingEquiv.apply_symm_apply, residueFieldEquiv_mk, hx₂]
        have heq₁₂ : (residueFieldEquiv hm).symm (h₁ + h₂) =
            Ideal.Quotient.mk (pPowIdeal p m f 1) (x₁ + x₂) := by
          rw [map_add, heq₁, heq₂, map_add]
        change Quotient.liftOn' ((residueFieldEquiv hm).symm (h₁ + h₂)) _ _ =
            Quotient.liftOn' ((residueFieldEquiv hm).symm h₁) _ _ *
              Quotient.liftOn' ((residueFieldEquiv hm).symm h₂) _ _
        rw [heq₁₂, heq₁, heq₂]
        change ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * (x₁ + x₂)) =
            ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * x₁) *
              ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * x₂)
        rw [mul_add, ψ.map_add_eq_mul] }
  else 1

/-- Explicit unfolding of `inducedFieldChar ψ` at trivial conductor `0`. -/
@[simp]
lemma inducedFieldChar_of_conductor_eq_zero {p m f : ℕ} [Fact p.Prime]
    {ψ : AddChar (GaloisRing p m f) ℂ} (h0 : conductor ψ = 0) :
    inducedFieldChar ψ = 1 := by
  rw [inducedFieldChar, dite_eq_right (by omega)]

/-- Explicit evaluation of `inducedFieldChar ψ` at any lift `xLift` with
`residueHom hm xLift = h`. -/
theorem inducedFieldChar_apply_of_residueHom {p m f : ℕ} [Fact p.Prime]
    {ψ : AddChar (GaloisRing p m f) ℂ} (hm : 1 ≤ m) (hr : 0 < conductor ψ)
    {h : GaloisField p f} {xLift : GaloisRing p m f} (hx : residueHom hm xLift = h) :
    inducedFieldChar ψ h = ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) * xLift) := by
  rw [inducedFieldChar, dite_eq_left hr]
  have heq : (residueFieldEquiv (hr.trans_le (conductor_le_length ψ))).symm h =
      Ideal.Quotient.mk (pPowIdeal p m f 1) xLift := by
    apply (residueFieldEquiv hm).injective
    rw [RingEquiv.apply_symm_apply, residueFieldEquiv_mk, hx]
  simp only [AddChar.coe_mk]
  rw [heq]
  rfl

/-- Explicit unfolding lemma for `inducedFieldChar ψ` when `0 < conductor ψ`. -/
theorem inducedFieldChar_def {p m f : ℕ} [Fact p.Prime]
    {ψ : AddChar (GaloisRing p m f) ℂ} (hr : 0 < conductor ψ) (h : GaloisField p f) :
    inducedFieldChar ψ h =
      ψ ((p : GaloisRing p m f) ^ (conductor ψ - 1) *
        (residueHom_surjective (hr.trans_le (conductor_le_length ψ)) h).choose) :=
  inducedFieldChar_apply_of_residueHom (hr.trans_le (conductor_le_length ψ)) hr
    (residueHom_surjective (hr.trans_le (conductor_le_length ψ)) h).choose_spec

/-- When `0 < conductor ψ`, the induced field character `inducedFieldChar ψ` is nontrivial. -/
theorem inducedFieldChar_ne_one {p m f : ℕ} [Fact p.Prime]
    {ψ : AddChar (GaloisRing p m f) ℂ} (hr : 0 < conductor ψ) :
    inducedFieldChar ψ ≠ 1 := by
  have hm : 1 ≤ m := hr.trans_le (conductor_le_length ψ)
  obtain ⟨y, hy_mem, hy_ne⟩ := exists_ne_one_of_lt_conductor (Nat.sub_lt hr Nat.one_pos)
  obtain ⟨x, rfl⟩ := mem_pPowIdeal_iff_dvd.mp hy_mem
  intro h1
  apply hy_ne
  have h0 := DFunLike.congr_fun h1 (residueHom hm x)
  rw [inducedFieldChar_apply_of_residueHom hm hr rfl, one_apply] at h0
  exact h0

/-- The subgroup additive character sum $\eta_H(\varphi) = \sum_{h \in H} \varphi(h)$ over the
$d$-th power subgroup $H = (\mathbb{F}_{p^f}^\times)^d$. -/
@[expose] noncomputable def subgroupCharSum (p : ℕ) [Fact p.Prime] (f d : ℕ)
    (φ : AddChar (GaloisField p f) ℂ) : ℂ :=
  ∑ h ∈ Units.nthPowerFinset (GaloisField p f) d, φ h

/-- Explicit unfolding of `subgroupCharSum p f d φ`. -/
lemma subgroupCharSum_def (p : ℕ) [Fact p.Prime] (f d : ℕ)
    (φ : AddChar (GaloisField p f) ℂ) :
    subgroupCharSum p f d φ = ∑ h ∈ Units.nthPowerFinset (GaloisField p f) d, φ h := rfl

/-- At the trivial additive character, `subgroupCharSum` equals `#(Units.nthPowerFinset _ d)`. -/
@[simp]
lemma subgroupCharSum_one (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (d : ℕ) :
    subgroupCharSum p f d 1 = (((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℂ) := by
  rw [subgroupCharSum_def]
  simp [card_nthPowerFinset_galoisField p hf d]

/-- Exact additive character sum over the `j`-th valuation layer `layerPowerValues p m f d j`. -/
theorem sum_layerPowerValues_addChar {p m f d j : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 1 ≤ d) (hpd : ¬ p ∣ d) (hj : j ≤ maxLayerIndex m d)
    (ψ : AddChar (GaloisRing p m f) ℂ) (hr : 1 ≤ conductor ψ) :
    ∑ y ∈ layerPowerValues p m f d j, ψ y =
      if conductor ψ ≤ j * d then
        ((((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℂ) * ((p ^ f : ℂ) ^ (m - j * d - 1)))
      else if conductor ψ = j * d + 1 then
        ((p ^ f : ℂ) ^ (m - conductor ψ)) * subgroupCharSum p f d (inducedFieldChar ψ)
      else 0 := by
  classical
  have hlt : j * d < m := mul_lt_length_of_le_maxLayerIndex hm hd hj
  let lift : GaloisField p f → GaloisRing p m f :=
    fun h ↦ (residueHom_surjective hm h).choose
  have hlift : ∀ h ∈ Units.nthPowerFinset (GaloisField p f) d, residueHom hm (lift h) = h :=
    fun h _ ↦ (residueHom_surjective hm h).choose_spec
  rw [sum_layerPowerValues_eq hm hf hd hpd hj hlift]
  have hsplit :
      (∑ h ∈ Units.nthPowerFinset (GaloisField p f) d,
        ∑ z : pPowIdeal p m f (j * d + 1), ψ ((p : GaloisRing p m f) ^ (j * d) * lift h + z.1)) =
      (∑ h ∈ Units.nthPowerFinset (GaloisField p f) d,
          ψ ((p : GaloisRing p m f) ^ (j * d) * lift h)) *
        (∑ z : pPowIdeal p m f (j * d + 1), ψ z.1) := by
    simp_rw [ψ.map_add_eq_mul, ← Finset.mul_sum, Finset.sum_mul]
  rw [hsplit]
  have hcard_ideal : Fintype.card (pPowIdeal p m f (j * d + 1)) = (p ^ f) ^ (m - j * d - 1) := by
    rw [card_pPowIdeal hf (by omega), Nat.sub_sub]
  by_cases hle : conductor ψ ≤ j * d
  · rw [ite_eq_left hle]
    have htriv_coset : ∀ h ∈ Units.nthPowerFinset (GaloisField p f) d,
        ψ ((p : GaloisRing p m f) ^ (j * d) * lift h) = 1 := fun h _ ↦
      conductor_le_iff.mp hle _ (mem_pPowIdeal_iff_dvd.mpr ⟨lift h, rfl⟩)
    have htriv_ideal : ∀ z : pPowIdeal p m f (j * d + 1), ψ z.1 = 1 := fun z ↦
      conductor_le_iff.mp (hle.trans (Nat.le_succ _)) z.1 z.2
    rw [Finset.sum_congr rfl htriv_coset, Finset.sum_congr rfl (fun z _ ↦ htriv_ideal z),
      Finset.sum_const, Finset.sum_const, Finset.card_univ, hcard_ideal,
      card_nthPowerFinset_galoisField p hf d, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    push_cast
    rfl
  · rw [ite_eq_right hle]
    by_cases heq : conductor ψ = j * d + 1
    · rw [ite_eq_left heq]
      have htriv_ideal : ∀ z : pPowIdeal p m f (j * d + 1), ψ z.1 = 1 := fun z ↦
        conductor_le_iff.mp heq.le z.1 z.2
      have hind : ∑ h ∈ Units.nthPowerFinset (GaloisField p f) d,
          ψ ((p : GaloisRing p m f) ^ (j * d) * lift h) =
          subgroupCharSum p f d (inducedFieldChar ψ) := by
        rw [subgroupCharSum_def]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hsub : conductor ψ - 1 = j * d := by omega
        rw [← hsub]
        exact (inducedFieldChar_apply_of_residueHom hm hr (hlift h hh)).symm
      rw [hind, Finset.sum_congr rfl (fun z _ ↦ htriv_ideal z), Finset.sum_const, Finset.card_univ,
        hcard_ideal, nsmul_eq_mul, mul_one, mul_comm]
      have hexp : m - conductor ψ = m - j * d - 1 := by omega
      rw [hexp]
      push_cast
      rfl
    · rw [ite_eq_right heq]
      have hgt : j * d + 1 < conductor ψ := by omega
      let χ : AddChar (pPowIdeal p m f (j * d + 1)) ℂ :=
        ψ.compAddMonoidHom (pPowIdeal p m f (j * d + 1)).toAddSubgroup.subtype
      have hχ_ne : χ ≠ 1 := by
        obtain ⟨z, hz_mem, hz_ne⟩ := exists_ne_one_of_lt_conductor hgt
        intro h1
        exact hz_ne (DFunLike.congr_fun h1 ⟨z, hz_mem⟩)
      have hsum0 : ∑ z : pPowIdeal p m f (j * d + 1), ψ z.1 = 0 := by
        change ∑ z : pPowIdeal p m f (j * d + 1), χ z = 0
        exact AddChar.sum_eq_zero_of_ne_one hχ_ne
      rw [hsum0, mul_zero]

/-- Integer cumulative full-layer sum $A_r$ counted as a natural number before casting to
$\mathbb{R}$ or $\mathbb{C}$. -/
@[expose] def fullLayerSumNat (p m f d r : ℕ) : ℕ :=
  ((p ^ f - 1) / subgroupIndex p f d) *
    ∑ j ∈ Finset.Icc ((r + d - 1) / d) (maxLayerIndex m d), (p ^ f) ^ (m - j * d - 1)

/-- Explicit unfolding of `fullLayerSumNat p m f d r`. -/
lemma fullLayerSumNat_def (p m f d r : ℕ) :
    fullLayerSumNat p m f d r =
      ((p ^ f - 1) / subgroupIndex p f d) *
        ∑ j ∈ Finset.Icc ((r + d - 1) / d) (maxLayerIndex m d), (p ^ f) ^ (m - j * d - 1) := rfl

/-- Cumulative full-layer sum $A_r \in \mathbb{R}$ over valuation layers with $j d \ge r$. -/
@[expose] def fullLayerSum (p m f d r : ℕ) : ℝ :=
  (fullLayerSumNat p m f d r : ℝ)

/-- Explicit unfolding of `fullLayerSum p m f d r`. -/
lemma fullLayerSum_def (p m f d r : ℕ) :
    fullLayerSum p m f d r = (fullLayerSumNat p m f d r : ℝ) := rfl

/-- Ceiling division identity `(r + d - 1) / d = ⌈(r : ℚ) / (d : ℚ)⌉₊` for `1 ≤ d`. -/
theorem add_sub_one_div_eq_natCeil_div (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (r + d - 1) / d = ⌈(r : ℚ) / (d : ℚ)⌉₊ := by
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
  refine eq_of_forall_ge_iff fun k ↦ ?_
  rw [Nat.ceil_le, div_le_iff₀ hd_pos]
  norm_cast
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Nat.div_eq_of_lt (by omega : d - 1 < d)]
  · constructor
    · intro h
      have h1 : r ≤ (r + d - 1) / d * d := by
        have hrem := Nat.div_add_mod (r + d - 1) d
        have hmod : (r + d - 1) % d ≤ d - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ (by omega))
        rw [mul_comm] at hrem
        omega
      exact le_trans h1 (Nat.mul_le_mul_right d h)
    · intro h
      rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm d k]
      omega

/-- For `1 ≤ d`, `r ≤ j * d ↔ (r + d - 1) / d ≤ j`. -/
theorem le_mul_iff_ceil_div_le {r j d : ℕ} (hd : 1 ≤ d) :
    r ≤ j * d ↔ (r + d - 1) / d ≤ j := by
  rw [add_sub_one_div_eq_natCeil_div r hd, Nat.ceil_le]
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
  rw [div_le_iff₀ hd_pos]
  norm_cast

/-- The complete power-value character sum $S(\psi) = \sum_{y \in P} \psi(y)$. -/
@[expose] noncomputable def powerCharSum (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) : ℂ :=
  ∑ y ∈ powerValues p m f d, ψ y

/-- Explicit unfolding of `powerCharSum p m f d ψ`. -/
lemma powerCharSum_def (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) :
    powerCharSum p m f d ψ = ∑ y ∈ powerValues p m f d, ψ y := rfl

/-- For the trivial additive character, `powerCharSum p m f d 1 = numPowerValues p m f d`. -/
@[simp]
lemma powerCharSum_one (p : ℕ) [Fact p.Prime] (m f d : ℕ) :
    powerCharSum p m f d 1 = (numPowerValues p m f d : ℂ) := by
  rw [powerCharSum_def, numPowerValues_def]
  simp

/-- Exact formula for $S(\psi)$ in terms of `conductor ψ`, `fullLayerSumNat`, and
`subgroupCharSum p f d (inducedFieldChar ψ)`. -/
theorem powerCharSum_eq {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (ψ : AddChar (GaloisRing p m f) ℂ) :
    powerCharSum p m f d ψ =
      if conductor ψ = 0 then (numPowerValues p m f d : ℂ)
      else (fullLayerSumNat p m f d (conductor ψ) : ℂ) +
        if d ∣ (conductor ψ - 1) then
          ((p ^ f : ℂ) ^ (m - conductor ψ)) * subgroupCharSum p f d (inducedFieldChar ψ)
        else 0 := by
  rw [powerCharSum_def]
  by_cases hr0 : conductor ψ = 0
  · rw [ite_eq_left hr0]
    have hψ1 : ψ = 1 := conductor_eq_zero_iff.mp hr0
    rw [hψ1]
    simp [numPowerValues_def]
  · rw [ite_eq_right hr0]
    have hr1 : 1 ≤ conductor ψ := Nat.pos_of_ne_zero hr0
    have hrm : conductor ψ ≤ m := conductor_le_length ψ
    rw [sum_powerValues_eq_sum_layerPowerValues hm hd]
    have hlayer : ∀ j ∈ Finset.Icc 0 (maxLayerIndex m d),
        ∑ y ∈ layerPowerValues p m f d j, ψ y =
          (if conductor ψ ≤ j * d then
            (((p ^ f - 1) / subgroupIndex p f d : ℕ) : ℂ) * ((p ^ f : ℂ) ^ (m - j * d - 1))
            else 0) +
          (if conductor ψ = j * d + 1 then
            ((p ^ f : ℂ) ^ (m - conductor ψ)) * subgroupCharSum p f d (inducedFieldChar ψ)
            else 0) := by
      intro j hj
      rw [sum_layerPowerValues_addChar hm hf (by omega) hpd (Finset.mem_Icc.mp hj).2 ψ hr1]
      split_ifs with h1 h2 h2
      · omega
      · rw [add_zero]
      · rw [zero_add]
      · rw [add_zero]
    rw [Finset.sum_congr rfl hlayer, Finset.sum_add_distrib]
    congr 1
    · rw [fullLayerSumNat_def]
      have hceil : ∀ j, conductor ψ ≤ j * d ↔ (conductor ψ + d - 1) / d ≤ j :=
        fun j ↦ le_mul_iff_ceil_div_le (by omega)
      simp_rw [hceil, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.Icc 0 (maxLayerIndex m d)).filter
          (fun j ↦ (conductor ψ + d - 1) / d ≤ j) =
          Finset.Icc ((conductor ψ + d - 1) / d) (maxLayerIndex m d) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt]
      push_cast
      rw [Finset.mul_sum]
    · by_cases hdvd : d ∣ conductor ψ - 1
      · rw [ite_eq_left hdvd]
        obtain ⟨j₀, hj₀⟩ := hdvd
        have hj₀_mul : j₀ * d + 1 = conductor ψ := by
          rw [mul_comm, ← hj₀, Nat.sub_add_cancel hr1]
        have hj₀_le : j₀ ≤ maxLayerIndex m d := by
          rw [maxLayerIndex_def, Nat.le_div_iff_mul_le (by omega)]
          omega
        have hj₀_mem : j₀ ∈ Finset.Icc 0 (maxLayerIndex m d) :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le j₀, hj₀_le⟩
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left hj₀_mul.symm]
        · intro j _ hne
          rw [ite_eq_right]
          intro hcon
          have : j * d = j₀ * d := by omega
          exact hne (Nat.mul_right_cancel (by omega) this)
        · intro hnot
          exact (hnot hj₀_mem).elim
      · rw [ite_eq_right hdvd]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right]
        intro hcon
        exact hdvd ⟨j, by rw [mul_comm]; omega⟩

/-- Conductor reduction under integer multiplication: for `1 ≤ i`,
`conductor (ψ.mulShift (i : GaloisRing p m f)) = conductor ψ - padicValNat p i`. -/
theorem conductor_mulShift_natCast {p m f : ℕ} [hp : Fact p.Prime]
    (ψ : AddChar (GaloisRing p m f) ℂ) {i : ℕ} (hi : 1 ≤ i) :
    conductor (ψ.mulShift (i : GaloisRing p m f)) = conductor ψ - padicValNat p i := by
  let e := padicValNat p i
  let a := i.divMaxPow p
  have ha_mul : p ^ e * a = i := by
    rw [mul_comm]
    exact Nat.divMaxPow_mul_pow_padicValNat p i
  have ha_ndvd : ¬ p ∣ a := Nat.not_dvd_divMaxPow hp.out.one_lt (by omega)
  have hcast_i : (i : GaloisRing p m f) = (p : GaloisRing p m f) ^ e * (a : GaloisRing p m f) := by
    rw [← ha_mul]
    push_cast
    rfl
  by_cases he : conductor ψ ≤ e
  · have hsub : conductor ψ - e = 0 := Nat.sub_eq_zero_of_le he
    rw [hsub]
    refine Nat.eq_zero_of_le_zero (conductor_le_iff.mpr fun x _ ↦ ?_)
    have hmem : (i : GaloisRing p m f) * x ∈ pPowIdeal p m f (conductor ψ) := by
      rw [hcast_i, mul_assoc]
      exact pPowIdeal_antitone p m f he
        (mem_pPowIdeal_iff_dvd.mpr ⟨(a : GaloisRing p m f) * x, rfl⟩)
    simpa [AddChar.mulShift_apply] using conductor_le_iff.mp le_rfl _ hmem
  · have hlt : e < conductor ψ := Nat.lt_of_not_ge he
    have hm : 1 ≤ m := by
      have hc := conductor_le_length ψ
      omega
    have ha_unit : IsUnit (a : GaloisRing p m f) := by
      rw [isUnit_iff_residueHom_ne_zero hm, map_natCast]
      intro h0
      exact ha_ndvd ((CharP.cast_eq_zero_iff (GaloisField p f) p a).mp h0)
    refine le_antisymm ?_ ?_
    · refine conductor_le_iff.mpr fun x hx ↦ ?_
      obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hx
      have hmem : (i : GaloisRing p m f) * x ∈ pPowIdeal p m f (conductor ψ) := by
        refine mem_pPowIdeal_iff_dvd.mpr ⟨(a : GaloisRing p m f) * w, ?_⟩
        rw [hcast_i, hw]
        have hexp : e + (conductor ψ - e) = conductor ψ := Nat.add_sub_cancel' hlt.le
        calc
          (p : GaloisRing p m f) ^ e * (a : GaloisRing p m f) *
              ((p : GaloisRing p m f) ^ (conductor ψ - e) * w)
            = ((p : GaloisRing p m f) ^ e * (p : GaloisRing p m f) ^ (conductor ψ - e)) *
                ((a : GaloisRing p m f) * w) := by ring
          _ = (p : GaloisRing p m f) ^ conductor ψ * ((a : GaloisRing p m f) * w) := by
              rw [← pow_add, hexp]
      simpa [AddChar.mulShift_apply] using conductor_le_iff.mp le_rfl _ hmem
    · by_contra! hcon
      have hc_le : conductor (ψ.mulShift (i : GaloisRing p m f)) ≤ conductor ψ - 1 - e := by
        change conductor (ψ.mulShift (i : GaloisRing p m f)) < conductor ψ - e at hcon
        omega
      have hmem1 : conductor ψ ≤ conductor ψ - 1 := by
        refine conductor_le_iff.mpr fun y hy ↦ ?_
        obtain ⟨w, hw⟩ := mem_pPowIdeal_iff_dvd.mp hy
        let v := ((ha_unit.unit⁻¹ : (GaloisRing p m f)ˣ) : GaloisRing p m f) * w
        have hmul : (i : GaloisRing p m f) * ((p : GaloisRing p m f) ^ (conductor ψ - 1 - e) * v) =
            y := by
          have hexp : e + (conductor ψ - 1 - e) = conductor ψ - 1 := by omega
          calc
            (i : GaloisRing p m f) * ((p : GaloisRing p m f) ^ (conductor ψ - 1 - e) * v)
              = ((p : GaloisRing p m f) ^ e * (p : GaloisRing p m f) ^ (conductor ψ - 1 - e)) *
                  (((a : GaloisRing p m f) *
                    ((ha_unit.unit⁻¹ : (GaloisRing p m f)ˣ) : GaloisRing p m f)) * w) := by
                  rw [hcast_i]; dsimp only [v]; ring
            _ = (p : GaloisRing p m f) ^ (conductor ψ - 1) * (1 * w) := by
                rw [← pow_add, hexp, IsUnit.mul_val_inv ha_unit]
            _ = y := by rw [one_mul, ← hw]
        have hv_mem : (p : GaloisRing p m f) ^ (conductor ψ - 1 - e) * v ∈
            pPowIdeal p m f (conductor ψ - 1 - e) :=
          mem_pPowIdeal_iff_dvd.mpr ⟨v, rfl⟩
        have htriv := conductor_le_iff.mp hc_le _ hv_mem
        simpa [AddChar.mulShift_apply, hmul] using htriv
      omega

/-- Scaling of the induced finite-field character under integer multiplication by `i ≥ 1`. -/
theorem inducedFieldChar_mulShift_natCast {p m f : ℕ} [hp : Fact p.Prime]
    (ψ : AddChar (GaloisRing p m f) ℂ) {i : ℕ} (hi : 1 ≤ i)
    (hci : 0 < conductor ψ - padicValNat p i) (h : GaloisField p f) :
    inducedFieldChar (ψ.mulShift (i : GaloisRing p m f)) h =
      inducedFieldChar ψ (((i / p ^ padicValNat p i : ℕ) : GaloisField p f) * h) := by
  have hc_eq : conductor (ψ.mulShift (i : GaloisRing p m f)) = conductor ψ - padicValNat p i :=
    conductor_mulShift_natCast ψ hi
  have hc_pos : 0 < conductor (ψ.mulShift (i : GaloisRing p m f)) := hc_eq ▸ hci
  have hr_pos : 0 < conductor ψ := by omega
  have hm : 1 ≤ m := hr_pos.trans_le (conductor_le_length ψ)
  let e := padicValNat p i
  let a := i / p ^ e
  have ha_mul : p ^ e * a = i := by
    have hspec : i.divMaxPow p * p ^ e = i := Nat.divMaxPow_mul_pow_padicValNat p i
    have ha_eq : a = i.divMaxPow p := calc
      a = (i.divMaxPow p * p ^ e) / p ^ e := by rw [hspec]
      _ = i.divMaxPow p := Nat.mul_div_cancel _ (pow_pos hp.out.pos e)
    rw [ha_eq, mul_comm]
    exact hspec
  obtain ⟨xLift, hxLift⟩ := residueHom_surjective hm h
  have hlift_mul :
      residueHom hm ((a : GaloisRing p m f) * xLift) = (a : GaloisField p f) * h := by
    rw [map_mul, map_natCast, hxLift]
  rw [inducedFieldChar_apply_of_residueHom hm hc_pos hxLift,
    inducedFieldChar_apply_of_residueHom hm hr_pos hlift_mul, AddChar.mulShift_apply, hc_eq]
  have hcast :
      (p : GaloisRing p m f) ^ (conductor ψ - 1) * ((a : GaloisRing p m f) * xLift) =
      (i : GaloisRing p m f) *
        ((p : GaloisRing p m f) ^ (conductor ψ - e - 1) * xLift) := by
    have hexp : e + (conductor ψ - e - 1) = conductor ψ - 1 := by omega
    calc
      (p : GaloisRing p m f) ^ (conductor ψ - 1) * ((a : GaloisRing p m f) * xLift)
        = ((p : GaloisRing p m f) ^ e * (a : GaloisRing p m f)) *
            ((p : GaloisRing p m f) ^ (conductor ψ - e - 1) * xLift) := by
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          calc
            (p : GaloisRing p m f) ^ (conductor ψ - 1) * (a : GaloisRing p m f)
              = (p : GaloisRing p m f) ^ (e + (conductor ψ - e - 1)) *
                  (a : GaloisRing p m f) := by
                  rw [hexp]
            _ = (p : GaloisRing p m f) ^ e * (a : GaloisRing p m f) *
                  (p : GaloisRing p m f) ^ (conductor ψ - e - 1) := by
                  rw [pow_add]; ring
      _ = (i : GaloisRing p m f) *
            ((p : GaloisRing p m f) ^ (conductor ψ - e - 1) * xLift) := by
          rw [← ha_mul]; push_cast; rfl
  rw [hcast]

/-- Twisted power-value character sum $S_i(\psi) = \sum_{y \in P} \psi(i y)$ for `i : ℕ`. -/
@[expose] noncomputable def twistedPowerCharSum (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) (i : ℕ) : ℂ :=
  ∑ y ∈ powerValues p m f d, ψ ((i : GaloisRing p m f) * y)

/-- Explicit unfolding of `twistedPowerCharSum p m f d ψ i`. -/
lemma twistedPowerCharSum_def (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) (i : ℕ) :
    twistedPowerCharSum p m f d ψ i =
      ∑ y ∈ powerValues p m f d, ψ ((i : GaloisRing p m f) * y) := rfl

/-- Identification of `twistedPowerCharSum` with `powerCharSum` evaluated at `ψ.mulShift i`. -/
theorem twistedPowerCharSum_eq_powerCharSum_mulShift (p : ℕ) [Fact p.Prime] (m f d : ℕ)
    (ψ : AddChar (GaloisRing p m f) ℂ) (i : ℕ) :
    twistedPowerCharSum p m f d ψ i = powerCharSum p m f d (ψ.mulShift (i : GaloisRing p m f)) :=
  rfl

/-- Exact formula for $S_i(\psi)$ in terms of `c_i = conductor ψ - padicValNat p i`. -/
theorem twistedPowerCharSum_eq {p m f d : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d)
    (ψ : AddChar (GaloisRing p m f) ℂ) {i : ℕ} (hi : 1 ≤ i) :
    twistedPowerCharSum p m f d ψ i =
      if conductor ψ - padicValNat p i = 0 then (numPowerValues p m f d : ℂ)
      else (fullLayerSumNat p m f d (conductor ψ - padicValNat p i) : ℂ) +
        if d ∣ (conductor ψ - padicValNat p i - 1) then
          ((p ^ f : ℂ) ^ (m - (conductor ψ - padicValNat p i))) *
            ∑ h ∈ Units.nthPowerFinset (GaloisField p f) d,
              inducedFieldChar ψ (((i / p ^ padicValNat p i : ℕ) : GaloisField p f) * h)
        else 0 := by
  rw [twistedPowerCharSum_eq_powerCharSum_mulShift,
    powerCharSum_eq hm hf hd hpd (ψ.mulShift (i : GaloisRing p m f)),
    conductor_mulShift_natCast ψ hi]
  by_cases hci : conductor ψ - padicValNat p i = 0
  · rw [ite_eq_left hci, ite_eq_left hci]
  · rw [ite_eq_right hci, ite_eq_right hci]
    congr 1
    by_cases hdvd : d ∣ conductor ψ - padicValNat p i - 1
    · rw [ite_eq_left hdvd, ite_eq_left hdvd, subgroupCharSum_def]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      exact inducedFieldChar_mulShift_natCast ψ hi (Nat.pos_of_ne_zero hci) h
    · rw [ite_eq_right hdvd, ite_eq_right hdvd]

/-! ### 2. Length-two specializations -/

/-- At length `m = 2` and `2 ≤ d`,
`numPowerValues p 2 f d = p ^ f * ((p ^ f - 1) / subgroupIndex p f d)`. -/
theorem numPowerValues_length_two {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) :
    numPowerValues p 2 f d = p ^ f * ((p ^ f - 1) / subgroupIndex p f d) := by
  have hmax : maxLayerIndex 2 d = 0 := by
    rw [maxLayerIndex_def]
    exact Nat.div_eq_of_lt (by omega)
  rw [numPowerValues_eq_sum (by omega) hf hd hpd, hmax, Finset.Icc_self, Finset.sum_singleton,
    zero_mul, Nat.sub_zero, show 2 - 1 = 1 by decide, pow_one, mul_comm]

/-- At length `m = 2` and `2 ≤ d`, `powerCharSum p 2 f d ψ` equals `numPowerValues p 2 f d` when
`conductor ψ = 0`. -/
theorem powerCharSum_length_two_zero {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) {ψ : AddChar (GaloisRing p 2 f) ℂ}
    (hc : conductor ψ = 0) :
    powerCharSum p 2 f d ψ = (numPowerValues p 2 f d : ℂ) := by
  rw [powerCharSum_eq (by omega) hf hd hpd ψ, ite_eq_left hc]

/-- At length `m = 2` and `2 ≤ d`, `powerCharSum p 2 f d ψ` equals
`(p ^ f : ℂ) * subgroupCharSum p f d (inducedFieldChar ψ)` when `conductor ψ = 1`. -/
theorem powerCharSum_length_two_one {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) {ψ : AddChar (GaloisRing p 2 f) ℂ}
    (hc : conductor ψ = 1) :
    powerCharSum p 2 f d ψ = (p ^ f : ℂ) * subgroupCharSum p f d (inducedFieldChar ψ) := by
  have hmax : maxLayerIndex 2 d = 0 := by
    rw [maxLayerIndex_def]
    exact Nat.div_eq_of_lt (by omega)
  have hceil : (1 + d - 1) / d = 1 := by
    rw [Nat.add_sub_cancel_left, Nat.div_self (by omega)]
  rw [powerCharSum_eq (by omega) hf hd hpd ψ, ite_eq_right (by omega), hc]
  have hfull : fullLayerSumNat p 2 f d 1 = 0 := by
    rw [fullLayerSumNat_def, hmax, hceil, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      mul_zero]
  rw [hfull, Nat.cast_zero, zero_add, Nat.sub_self, ite_eq_left (dvd_zero d)]
  simp

/-- At length `m = 2` and `2 ≤ d`, `powerCharSum p 2 f d ψ = 0` when `conductor ψ = 2`. -/
theorem powerCharSum_length_two_two {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 2 ≤ d) (hpd : ¬ p ∣ d) {ψ : AddChar (GaloisRing p 2 f) ℂ}
    (hc : conductor ψ = 2) :
    powerCharSum p 2 f d ψ = 0 := by
  have hmax : maxLayerIndex 2 d = 0 := by
    rw [maxLayerIndex_def]
    exact Nat.div_eq_of_lt (by omega)
  have hceil_pos : 1 ≤ (2 + d - 1) / d :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hndvd : ¬ d ∣ 2 - 1 := by
    intro h
    have hle : d ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    omega
  rw [powerCharSum_eq (by omega) hf hd hpd ψ, ite_eq_right (by omega), hc]
  have hfull : fullLayerSumNat p 2 f d 2 = 0 := by
    rw [fullLayerSumNat_def, hmax, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
  rw [hfull, Nat.cast_zero, zero_add, ite_eq_right hndvd]

/-! ### 3. Subgroup detector and uniform Gauss sum bound over finite fields -/

/-- Embedding from additive characters on the unit quotient `(𝔽_{p^f}ˣ ⧸ H)` to multiplicative
characters on `𝔽_{p^f}`. -/
@[expose] noncomputable def addCharQuotToMulChar (p : ℕ) [Fact p.Prime] (f d : ℕ) :
    AddChar (Additive ((GaloisField p f)ˣ ⧸ Units.nthPowerSubgroup (GaloisField p f) d)) ℂ →
      MulChar (GaloisField p f) ℂ :=
  fun ψ ↦
    let H := Units.nthPowerSubgroup (GaloisField p f) d
    MulChar.equivToUnitHom.symm
      { toFun := fun u ↦ (ψ.val_isUnit (Additive.ofMul (u : (GaloisField p f)ˣ ⧸ H))).unit
        map_one' := Units.ext (by
          change ψ (Additive.ofMul ((1 : (GaloisField p f)ˣ) : (GaloisField p f)ˣ ⧸ H)) = 1
          rw [QuotientGroup.mk_one, ofMul_one, ψ.map_zero_eq_one])
        map_mul' := fun u v ↦ Units.ext (by
          change ψ (Additive.ofMul ((u * v : (GaloisField p f)ˣ) : (GaloisField p f)ˣ ⧸ H)) =
            ψ (Additive.ofMul (u : (GaloisField p f)ˣ ⧸ H)) *
              ψ (Additive.ofMul (v : (GaloisField p f)ˣ ⧸ H))
          rw [QuotientGroup.mk_mul, ofMul_mul, ψ.map_add_eq_mul]) }

private lemma addCharQuotToMulChar_apply_unit (p : ℕ) [Fact p.Prime] (f d : ℕ)
    (ψ : AddChar (Additive ((GaloisField p f)ˣ ⧸
      Units.nthPowerSubgroup (GaloisField p f) d)) ℂ) (u : (GaloisField p f)ˣ) :
    addCharQuotToMulChar p f d ψ (u : GaloisField p f) =
      ψ (Additive.ofMul (u : (GaloisField p f)ˣ ⧸ Units.nthPowerSubgroup (GaloisField p f) d)) := by
  rw [addCharQuotToMulChar, MulChar.equivToUnitHom_symm_coe]
  rfl

/-- Injectivity of `addCharQuotToMulChar p f d`. -/
lemma addCharQuotToMulChar_injective (p : ℕ) [Fact p.Prime] (f d : ℕ) :
    Function.Injective (addCharQuotToMulChar p f d) := by
  intro ψ₁ ψ₂ heq
  ext x
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toMul
  have h1 := DFunLike.congr_fun heq (u : GaloisField p f)
  rw [addCharQuotToMulChar_apply_unit, addCharQuotToMulChar_apply_unit] at h1
  have hx : Additive.ofMul (u : (GaloisField p f)ˣ ⧸
      Units.nthPowerSubgroup (GaloisField p f) d) = x := hu
  simpa only [hx] using h1

/-- Orthogonal multiplicative character set $H^\perp = \{\chi \in \widehat{\mathbb{F}_{p^f}^\times}
: \chi|_H = 1\}$ for $H = (\mathbb{F}_{p^f}^\times)^d$. -/
@[expose] noncomputable def perpMulChars (p : ℕ) [Fact p.Prime] (f d : ℕ) :
    Finset (MulChar (GaloisField p f) ℂ) :=
  Finset.univ.map ⟨addCharQuotToMulChar p f d, addCharQuotToMulChar_injective p f d⟩

/-- Explicit unfolding of `perpMulChars p f d` via `Finset.univ.map`. -/
lemma perpMulChars_def (p : ℕ) [Fact p.Prime] (f d : ℕ) :
    perpMulChars p f d =
      Finset.univ.map ⟨addCharQuotToMulChar p f d, addCharQuotToMulChar_injective p f d⟩ := rfl

/-- Explicit unfolding of `perpMulChars p f d` characterizing membership by triviality on `H`. -/
@[simp, grind =]
lemma mem_perpMulChars_iff {p f d : ℕ} [Fact p.Prime] {χ : MulChar (GaloisField p f) ℂ} :
    χ ∈ perpMulChars p f d ↔ ∀ h ∈ Units.nthPowerFinset (GaloisField p f) d, χ h = 1 := by
  let H := Units.nthPowerSubgroup (GaloisField p f) d
  let Q := Additive ((GaloisField p f)ˣ ⧸ H)
  refine ⟨fun hmem h hh ↦ ?_, fun htriv ↦ ?_⟩
  · rw [perpMulChars_def, Finset.mem_map] at hmem
    obtain ⟨ψ, _, rfl⟩ := hmem
    obtain ⟨v, rfl⟩ := Units.mem_nthPowerFinset_iff.mp hh
    dsimp only [Function.Embedding.coeFn_mk]
    rw [addCharQuotToMulChar_apply_unit]
    have hv : v ^ d ∈ H := Units.pow_mem_nthPowerSubgroup d v
    rw [(QuotientGroup.eq_one_iff (v ^ d)).mpr hv, ofMul_one, ψ.map_zero_eq_one]
  · let hom : ((GaloisField p f)ˣ ⧸ H) →* ℂˣ :=
      QuotientGroup.lift H (MulChar.equivToUnitHom χ) fun u hu ↦ by
        apply Units.ext
        rw [MulChar.coe_equivToUnitHom, Units.val_one]
        exact htriv u ((Units.coe_mem_nthPowerFinset_iff u).mpr hu)
    let ψ : AddChar Q ℂ :=
      { toFun := fun x ↦ (hom x.toMul : ℂ)
        map_zero_eq_one' := by
          change (hom (1 : (GaloisField p f)ˣ ⧸ H) : ℂ) = 1
          rw [map_one, Units.val_one]
        map_add_eq_mul' := fun x y ↦ by
          change (hom (x.toMul * y.toMul) : ℂ) = (hom x.toMul : ℂ) * (hom y.toMul : ℂ)
          rw [map_mul, Units.val_mul] }
    rw [perpMulChars_def, Finset.mem_map]
    refine ⟨ψ, Finset.mem_univ ψ, ?_⟩
    ext u
    dsimp only [Function.Embedding.coeFn_mk]
    rw [addCharQuotToMulChar_apply_unit]
    rfl

/-- The trivial multiplicative character belongs to `perpMulChars p f d`. -/
theorem one_mem_perpMulChars (p : ℕ) [Fact p.Prime] (f d : ℕ) :
    (1 : MulChar (GaloisField p f) ℂ) ∈ perpMulChars p f d := by
  rw [mem_perpMulChars_iff]
  intro h hh
  obtain ⟨u, _, rfl⟩ := Units.mem_nthPowerFinset_iff.mp hh
  exact MulChar.one_apply_coe (u ^ d)

private lemma card_quotient_nthPowerSubgroup (p : ℕ) [Fact p.Prime] {f d : ℕ} (hf : 1 ≤ f) :
    Nat.card ((GaloisField p f)ˣ ⧸ Units.nthPowerSubgroup (GaloisField p f) d) =
      subgroupIndex p f d := by
  classical
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Units.nthPowerSubgroup (GaloisField p f) d)
  have hcard_H : Nat.card (Units.nthPowerSubgroup (GaloisField p f) d) =
      (p ^ f - 1) / subgroupIndex p f d := by
    rw [← Subgroup.card_unitsFinset, ← Units.nthPowerFinset_def,
      card_nthPowerFinset_galoisField p hf d]
  have hcard_U : Nat.card (GaloisField p f)ˣ = p ^ f - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_galoisField p hf]
  have hpos_H : 0 < (p ^ f - 1) / subgroupIndex p f d := by
    rw [← hcard_H, ← Subgroup.card_unitsFinset, ← Units.nthPowerFinset_def]
    exact Units.card_nthPowerFinset_pos d
  rw [hcard_U, hcard_H] at hlag
  have hmul : (p ^ f - 1) / subgroupIndex p f d * subgroupIndex p f d = p ^ f - 1 :=
    Nat.div_mul_cancel (subgroupIndex_dvd_sub_one p f d)
  have heq : Nat.card ((GaloisField p f)ˣ ⧸ Units.nthPowerSubgroup (GaloisField p f) d) *
      ((p ^ f - 1) / subgroupIndex p f d) =
      subgroupIndex p f d * ((p ^ f - 1) / subgroupIndex p f d) := by
    rw [← hlag, mul_comm, hmul]
  exact Nat.mul_right_cancel hpos_H heq

/-- The orthogonal character group `perpMulChars p f d` has cardinality `subgroupIndex p f d`. -/
theorem card_perpMulChars (p : ℕ) [Fact p.Prime] {f : ℕ} (hf : 1 ≤ f) (d : ℕ) :
    #(perpMulChars p f d) = subgroupIndex p f d := by
  classical
  let Q := Additive ((GaloisField p f)ˣ ⧸ Units.nthPowerSubgroup (GaloisField p f) d)
  have hcard_Q : Fintype.card Q = subgroupIndex p f d := by
    rw [← Nat.card_eq_fintype_card]
    exact card_quotient_nthPowerSubgroup p hf
  rw [perpMulChars_def, Finset.card_map, Finset.card_univ, AddChar.card_eq, hcard_Q]

/-- Subgroup indicator formula over $\mathbb{F}_{p^f}^\times$: for `x ≠ 0`,
`1_H(x) = g⁻¹ * ∑ χ ∈ H^⊥, χ(x)`. -/
theorem indicator_nthPowerFinset_eq_sum_perpMulChars {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 1 ≤ d) {x : GaloisField p f} (hx : x ≠ 0) :
    (by classical exact if x ∈ Units.nthPowerFinset (GaloisField p f) d then (1 : ℂ) else 0) =
      (1 / (subgroupIndex p f d : ℂ)) * ∑ χ ∈ perpMulChars p f d, χ x := by
  classical
  let u : (GaloisField p f)ˣ := Units.mk0 x hx
  let H := Units.nthPowerSubgroup (GaloisField p f) d
  let qx : Additive ((GaloisField p f)ˣ ⧸ H) := Additive.ofMul (u : (GaloisField p f)ˣ ⧸ H)
  have hmem_iff : x ∈ Units.nthPowerFinset (GaloisField p f) d ↔ qx = 0 := by
    have hx_eq : x = (u : GaloisField p f) := rfl
    rw [hx_eq, Units.coe_mem_nthPowerFinset_iff]
    change u ∈ H ↔ Additive.ofMul (u : (GaloisField p f)ˣ ⧸ H) = 0
    rw [← QuotientGroup.eq_one_iff (N := H) u]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ congrArg Additive.toMul h⟩
  have hsum : ∑ χ ∈ perpMulChars p f d, χ x =
      ∑ ψ : AddChar (Additive ((GaloisField p f)ˣ ⧸ H)) ℂ, ψ qx := by
    rw [perpMulChars_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    change addCharQuotToMulChar p f d ψ (u : GaloisField p f) = ψ qx
    exact addCharQuotToMulChar_apply_unit p f d ψ u
  rw [hsum, AddChar.sum_apply_eq_ite]
  have hcard_Q : (Fintype.card (Additive ((GaloisField p f)ˣ ⧸ H)) : ℂ) =
      (subgroupIndex p f d : ℂ) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast card_quotient_nthPowerSubgroup p hf
  have hg_ne : (subgroupIndex p f d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (subgroupIndex_pos hd).ne'
  by_cases hxq : x ∈ Units.nthPowerFinset (GaloisField p f) d
  · rw [ite_eq_left hxq, ite_eq_left (hmem_iff.mp hxq), hcard_Q, one_div_mul_cancel hg_ne]
  · rw [ite_eq_right hxq, ite_eq_right (fun h ↦ hxq (hmem_iff.mpr h)), mul_zero]

/-- Uniform finite-field character-sum bound $K_H = \frac{1 + (g - 1)\sqrt{q}}{g}$. -/
@[expose] noncomputable def fieldSubgroupBound (p f d : ℕ) : ℝ :=
  (1 + ((subgroupIndex p f d : ℝ) - 1) * Real.sqrt (p ^ f : ℝ)) / (subgroupIndex p f d : ℝ)

/-- Explicit unfolding of `fieldSubgroupBound p f d`. -/
lemma fieldSubgroupBound_def (p f d : ℕ) :
    fieldSubgroupBound p f d =
      (1 + ((subgroupIndex p f d : ℝ) - 1) * Real.sqrt (p ^ f : ℝ)) /
        (subgroupIndex p f d : ℝ) := rfl

/-- When `1 ≤ d`, `0 < fieldSubgroupBound p f d`. -/
theorem fieldSubgroupBound_pos {p f d : ℕ} (hd : 1 ≤ d) :
    0 < fieldSubgroupBound p f d := by
  have hg1 : (1 : ℝ) ≤ subgroupIndex p f d := by exact_mod_cast subgroupIndex_pos hd
  rw [fieldSubgroupBound_def]
  exact div_pos (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_nonneg.mpr hg1) (Real.sqrt_nonneg _))) (by linarith)

/-- When `1 ≤ d`, `fieldSubgroupBound p f d ≤ Real.sqrt (p ^ f : ℝ)`. -/
theorem fieldSubgroupBound_le_sqrt {p f d : ℕ} [hp : Fact p.Prime] (hd : 1 ≤ d) :
    fieldSubgroupBound p f d ≤ Real.sqrt (p ^ f : ℝ) := by
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := by exact_mod_cast subgroupIndex_pos hd
  have hq_ge : (1 : ℝ) ≤ (p ^ f : ℝ) := by
    exact_mod_cast Nat.one_le_pow f p hp.out.pos
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (p ^ f : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq_ge
  rw [fieldSubgroupBound_def, div_le_iff₀ hg_pos]
  nlinarith

/-- When `subgroupIndex p f d = 1`, `fieldSubgroupBound p f d = 1`. -/
@[simp]
lemma fieldSubgroupBound_of_subgroupIndex_eq_one {p f d : ℕ} (hg : subgroupIndex p f d = 1) :
    fieldSubgroupBound p f d = 1 := by
  rw [fieldSubgroupBound_def, hg]
  norm_num

/-- Expresses `subgroupCharSum p f d φ` via Gauss sums of nontrivial characters in `H^⊥`. -/
theorem subgroupCharSum_eq_gaussSum {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 1 ≤ d) {φ : AddChar (GaloisField p f) ℂ} (hφ : φ ≠ 1) :
    subgroupCharSum p f d φ =
      (1 / (subgroupIndex p f d : ℂ)) *
        (-1 + ∑ χ ∈ @Finset.erase _ (Classical.decEq _) (perpMulChars p f d) 1,
          ∑ x : GaloisField p f, χ x * φ x) := by
  classical
  have h0_notMem : (0 : GaloisField p f) ∉ Units.nthPowerFinset (GaloisField p f) d :=
    Units.zero_notMem_nthPowerFinset d
  have hsum_eq : subgroupCharSum p f d φ =
      ∑ x ∈ Finset.univ.erase (0 : GaloisField p f),
        (if x ∈ Units.nthPowerFinset (GaloisField p f) d then (1 : ℂ) else 0) * φ x := by
    have hite : ∀ x ∈ Finset.univ.erase (0 : GaloisField p f),
        (if x ∈ Units.nthPowerFinset (GaloisField p f) d then (1 : ℂ) else 0) * φ x =
          if x ∈ Units.nthPowerFinset (GaloisField p f) d then φ x else 0 := by
      intro x _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, subgroupCharSum_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hx ↦ ⟨fun h0 ↦ h0_notMem (h0 ▸ hx), hx⟩, And.right⟩
  have hdet : ∑ x ∈ Finset.univ.erase (0 : GaloisField p f),
      (if x ∈ Units.nthPowerFinset (GaloisField p f) d then (1 : ℂ) else 0) * φ x =
      (1 / (subgroupIndex p f d : ℂ)) *
        ∑ χ ∈ perpMulChars p f d, ∑ x : GaloisField p f, χ x * φ x := by
    have hcongr : ∀ x ∈ Finset.univ.erase (0 : GaloisField p f),
        (if x ∈ Units.nthPowerFinset (GaloisField p f) d then (1 : ℂ) else 0) * φ x =
        (1 / (subgroupIndex p f d : ℂ)) * ∑ χ ∈ perpMulChars p f d, χ x * φ x := by
      intro x hx
      rw [indicator_nthPowerFinset_eq_sum_perpMulChars hf hd (Finset.mem_erase.mp hx).1,
        mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ χ x * φ x)
      (Finset.mem_univ (0 : GaloisField p f)), MulChar.map_zero, zero_mul, zero_add]
  rw [hsum_eq, hdet]
  have h1_mem : (1 : MulChar (GaloisField p f) ℂ) ∈ perpMulChars p f d :=
    one_mem_perpMulChars p f d
  have hgauss1 : ∑ x : GaloisField p f, (1 : MulChar (GaloisField p f) ℂ) x * φ x = -1 := by
    change gaussSum (1 : MulChar (GaloisField p f) ℂ) φ = -1
    exact gaussSum_one_left hφ
  rw [← Finset.add_sum_erase _ (fun χ ↦ ∑ x : GaloisField p f, χ x * φ x) h1_mem, hgauss1]

/-- When `subgroupIndex p f d = 1` and `φ ≠ 1`, `subgroupCharSum p f d φ = -1`. -/
theorem subgroupCharSum_of_subgroupIndex_eq_one {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 1 ≤ d) (hg : subgroupIndex p f d = 1)
    {φ : AddChar (GaloisField p f) ℂ} (hφ : φ ≠ 1) :
    subgroupCharSum p f d φ = -1 := by
  classical
  have hcard : #(perpMulChars p f d) = 1 := by rw [card_perpMulChars p hf d, hg]
  have hsub : (perpMulChars p f d).erase 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro χ hχ
    rw [Finset.mem_erase] at hχ
    have heq := Finset.card_le_one.mp hcard.le χ hχ.2 1 (one_mem_perpMulChars p f d)
    exact hχ.1 heq
  rw [subgroupCharSum_eq_gaussSum hf hd hφ]
  change (1 / (subgroupIndex p f d : ℂ)) *
      (-1 + ∑ χ ∈ (perpMulChars p f d).erase 1, ∑ x : GaloisField p f, χ x * φ x) = -1
  simp only [hsub, Finset.sum_empty, add_zero, hg, Nat.cast_one, div_one, one_mul]

/-- Uniform Gauss sum bound $|\eta_H(\varphi)| \le K_H$ for every nontrivial additive character
$\varphi$ of $\mathbb{F}_{p^f}$. -/
theorem norm_subgroupCharSum_le {p f d : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hd : 1 ≤ d) {φ : AddChar (GaloisField p f) ℂ} (hφ : φ ≠ 1) :
    ‖subgroupCharSum p f d φ‖ ≤ fieldSubgroupBound p f d := by
  classical
  have hg_pos : (0 : ℝ) < subgroupIndex p f d := by exact_mod_cast subgroupIndex_pos hd
  let S := (perpMulChars p f d).erase 1
  have hgauss_norm : ∀ χ ∈ S,
      ‖∑ x : GaloisField p f, χ x * φ x‖ = Real.sqrt (p ^ f : ℝ) := by
    intro χ hχ
    have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have hmul := gaussSum_mul_gaussSum_eq_card hχ_ne (AddChar.IsPrimitive.of_ne_one hφ)
    have hconj : gaussSum χ⁻¹ φ⁻¹ = star (gaussSum χ φ) := (star_gaussSum_eq χ φ).symm
    have hsq : (‖gaussSum χ φ‖ : ℝ) ^ 2 = (p ^ f : ℝ) := by
      have hre : (gaussSum χ φ * star (gaussSum χ φ)).re = (p ^ f : ℝ) := by
        rw [← hconj, hmul, card_galoisField p hf, Complex.natCast_re, Nat.cast_pow]
      have hsq_c : (‖gaussSum χ φ‖ ^ 2 : ℝ) = (gaussSum χ φ * star (gaussSum χ φ)).re := by
        have hmc : gaussSum χ φ * star (gaussSum χ φ) =
            ((Complex.normSq (gaussSum χ φ) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        rw [hmc, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsq_c, hre]
    change ‖gaussSum χ φ‖ = Real.sqrt (p ^ f : ℝ)
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm).symm
  have hcard_filt : #S = subgroupIndex p f d - 1 := by
    rw [Finset.card_erase_of_mem (one_mem_perpMulChars p f d), card_perpMulChars p hf d]
  rw [subgroupCharSum_eq_gaussSum hf hd hφ, fieldSubgroupBound_def, norm_mul, one_div, norm_inv,
    Complex.norm_natCast]
  change (subgroupIndex p f d : ℝ)⁻¹ *
      ‖(-1 : ℂ) + ∑ χ ∈ S, ∑ x : GaloisField p f, χ x * φ x‖ ≤ _
  calc
    (subgroupIndex p f d : ℝ)⁻¹ *
        ‖(-1 : ℂ) + ∑ χ ∈ S, ∑ x : GaloisField p f, χ x * φ x‖
      ≤ (subgroupIndex p f d : ℝ)⁻¹ *
          (‖(-1 : ℂ)‖ + ‖∑ χ ∈ S, ∑ x : GaloisField p f, χ x * φ x‖) := by
        gcongr
        exact norm_add_le _ _
    _ ≤ (subgroupIndex p f d : ℝ)⁻¹ *
          (1 + ∑ χ ∈ S, ‖∑ x : GaloisField p f, χ x * φ x‖) := by
        gcongr
        · rw [norm_neg, norm_one]
        · exact norm_sum_le _ _
    _ = (1 + ((subgroupIndex p f d : ℝ) - 1) * Real.sqrt (p ^ f : ℝ)) /
          (subgroupIndex p f d : ℝ) := by
        rw [Finset.sum_congr rfl hgauss_norm, Finset.sum_const, hcard_filt, nsmul_eq_mul,
          Nat.cast_sub (subgroupIndex_pos hd), Nat.cast_one, inv_mul_eq_div]

end Papers.arxiv_2610_28837

end
