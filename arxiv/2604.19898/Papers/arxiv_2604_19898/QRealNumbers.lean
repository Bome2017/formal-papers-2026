module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Pedon, "Analytical properties of
   $q$-metallic numbers", arXiv:2604.19898 (v2), https://arxiv.org/abs/2604.19898. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Periodic
public import Papers.arxiv_2604_19898.QNumbers

/-!
# Morier-Genoud--Ovsienko `q`-Real Numbers and `PSL(2, ℤ)` Modular Symmetries

This module formalizes the Morier-Genoud--Ovsienko `q`-real numbers and `PSL(2, ℤ)` modular
symmetries from Section 2.1 (`\label{sec-qreals}`, `\eqref{defq}`–`\eqref{inv2}`) of
Emmanuel Pedon, *Analytical properties of `q`-metallic numbers* (`arXiv:2604.19898v2`), defining
fractional `q`-real series `qFract`, `q`-real Laurent series `qReal` (`[x]_q ∈ ℤ⸨q⸩`), Laurent
coefficients `qCoeff` (`κ_l(x)`), polynomial fractional forms for `q`-rationals, and the
`PSL(2, ℤ)` modular symmetries `[x + 1]_q = q [x]_q + 1` and `[-1 / x]_q = -1 / (q [x]_q)` for
all `x ∈ ℝ` (and `x ≠ 0` for inversion). All proofs hold under standard Lean axioms.

## Main declarations

* `cfPrefix`, `qFract`: canonical continued-fraction prefix lists `[a₁, …, aₘ]` and fractional
  `q`-deformation in `PowerSeries ℤ`, with `q`-adic stabilization, finite-list evaluation, and
  two-step irrational unfolding.
* `qReal`, `qCoeff`: Morier-Genoud--Ovsienko `q`-real numbers `[x]_q ∈ LaurentSeries ℤ` and their
  Laurent coefficients `κ_l(x) ∈ ℤ`, general finite continued-fraction evaluation, power-series
  integrality on `x ≥ 0`, polynomial rational fractional forms on `ℚ`, and unit characterization
  `IsUnit (qReal x)` for `x ≠ 0`.
* `qReal_add_one`, `qReal_add_int`, `qReal_neg_inv`: `PSL(2, ℤ)` equivariance identities
  `[x + 1]_q = q [x]_q + 1`, `[x + k]_q = q^k [x]_q + [k]_q`, and `[-x⁻¹]_q = -(q [x]_q)⁻¹`.

## Source correspondence

* `q-metallic_AX_2026-09-24.tex` (`arXiv:2604.19898v2`):
  - `\eqref{defq}` and `\eqref{kappa}` (L445–462): `cfPrefix`, `qFract`, `qReal`, `qCoeff`,
    `coeff_qFract_of_irrational`, `qFract_finEvalList_zero`, `qReal_finEvalList`,
    `qReal_finEvalList_eq_qAltTail`, `qFract_of_irrational_twoStep`,
    `qReal_of_irrational_twoStep`.
  - Section 2.1 items 1 & 2, integrality and rational fractional forms (L466–474):
    `qReal_intCast`, `qReal_natCast`, `qReal_of_nonneg`, `qCoeff_eq_zero_of_neg`,
    `exists_poly_div_qReal_rat_nonneg`, `exists_poly_div_qReal_rat`, `isUnit_qReal`,
    `qReal_eq_zero_iff`.
  - `\eqref{inv1}`, `[x + k]_q` (L1427), and `\eqref{inv2}` (L478–484): `qReal_add_one`,
    `qReal_add_int`, `qReal_neg_inv`.
-/

public section

namespace Papers.arxiv_2604_19898

open scoped PowerSeries

/-! ### Canonical continued-fraction prefixes and fractional `q`-numbers `qFract` -/

/-- The prefix `[a₁, …, aₘ]` of the first `m` canonical continued-fraction partial quotients of
`y : ℝ`. -/
noncomputable def cfPrefix (y : ℝ) (m : ℕ) : List ℕ :=
  (List.range m).map fun i ↦ GenContFract.cfDigit y (i + 1)

theorem cfPrefix_def (y : ℝ) (m : ℕ) :
    cfPrefix y m = (List.range m).map fun i ↦ GenContFract.cfDigit y (i + 1) := by rfl

@[simp, grind =] theorem cfPrefix_zero (y : ℝ) : cfPrefix y 0 = [] := by simp [cfPrefix_def]

@[simp, grind =] theorem length_cfPrefix (y : ℝ) (m : ℕ) :
    (cfPrefix y m).length = m := by simp [cfPrefix_def]

/-- Left-step unfolding of `cfPrefix` along `GenContFract.gaussMap`. -/
theorem cfPrefix_succ_left (y : ℝ) (m : ℕ) :
    cfPrefix y (m + 1) = GenContFract.cfDigit y 1 :: cfPrefix (GenContFract.gaussMap y) m := by
  rw [cfPrefix_def, cfPrefix_def, List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ ↦ (GenContFract.cfDigit_gaussMap y i).symm)

private lemma cfPrefix_prefix_of_le {y : ℝ} {m n : ℕ} (hmn : m ≤ n) :
    cfPrefix y m <+: cfPrefix y n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [cfPrefix_def, cfPrefix_def, List.range_add, List.map_append]; exact List.prefix_append _ _

private lemma cfPrefix_mem_pos {y : ℝ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ GenContFract.cfDigit y j) :
    ∀ a ∈ cfPrefix y n, 1 ≤ a := fun a ha ↦ by
  rw [cfPrefix_def, List.mem_map] at ha; rcases ha with ⟨i, hi, rfl⟩
  exact h (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)

/-- A power series with constant term `1` coerces to a unit in `LaurentSeries ℤ`. -/
theorem isUnit_coe_ps {f : PowerSeries ℤ} (hf : PowerSeries.constantCoeff f = 1) :
    IsUnit (f : LaurentSeries ℤ) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr ⟨1, hf.symm⟩).map (HahnSeries.ofPowerSeries ℤ ℤ)

private lemma isUnit_coe_ps_neg {f : PowerSeries ℤ} (hf : PowerSeries.constantCoeff f = -1) :
    IsUnit (f : LaurentSeries ℤ) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr ⟨-1, by simpa using hf.symm⟩).map
    (HahnSeries.ofPowerSeries ℤ ℤ)

private lemma ps_eq_mul_invOfUnit {A B D : PowerSeries ℤ}
    (hD : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ)) (h : A * D = B) :
    A = B * PowerSeries.invOfUnit D 1 := by
  rw [← mul_one A, ← PowerSeries.mul_invOfUnit D 1 hD, ← mul_assoc, h]

/-- Two-step `q`-continued-fraction fractional transformation on `PowerSeries ℤ`. -/
noncomputable def qTwoStep (c d : ℕ) (t : PowerSeries ℤ) : PowerSeries ℤ :=
  let u := qIntNat d + PowerSeries.X ^ d * t
  PowerSeries.X ^ c * u * PowerSeries.invOfUnit (1 + PowerSeries.X * qIntNat c * u) 1

/-- Definitional unfolding of `qTwoStep`. -/
theorem qTwoStep_def (c d : ℕ) (t : PowerSeries ℤ) :
    qTwoStep c d t = let u := qIntNat d + PowerSeries.X ^ d * t
      PowerSeries.X ^ c * u *
        PowerSeries.invOfUnit (1 + PowerSeries.X * qIntNat c * u) 1 := by rfl

/-- Iterated two-step fold of an even-length digit list on a tail power series. -/
noncomputable def qEvenFold : List ℕ → PowerSeries ℤ → PowerSeries ℤ
  | [], t | [_], t => t
  | c :: d :: rest, t => qTwoStep c d (qEvenFold rest t)

/-- Base case `qEvenFold [] t = t`. -/
@[simp] theorem qEvenFold_nil (t : PowerSeries ℤ) : qEvenFold [] t = t := by rfl

/-- Recursive step for `qEvenFold` on two digits. -/
@[simp] theorem qEvenFold_cons_cons (c d : ℕ) (rest : List ℕ) (t : PowerSeries ℤ) :
    qEvenFold (c :: d :: rest) t = qTwoStep c d (qEvenFold rest t) := by rfl

private lemma qTwoStep_sub_eq (c d : ℕ) (t₁ t₂ : PowerSeries ℤ) :
    let D₁ := 1 + PowerSeries.X * qIntNat c * (qIntNat d + PowerSeries.X ^ d * t₁)
    let D₂ := 1 + PowerSeries.X * qIntNat c * (qIntNat d + PowerSeries.X ^ d * t₂)
    qTwoStep c d t₁ - qTwoStep c d t₂ = PowerSeries.X ^ (c + d) * (t₁ - t₂) *
      PowerSeries.invOfUnit D₁ 1 * PowerSeries.invOfUnit D₂ 1 := by
  intro D₁ D₂; set u₁ := qIntNat d + PowerSeries.X ^ d * t₁
  set u₂ := qIntNat d + PowerSeries.X ^ d * t₂
  have hD₁ : PowerSeries.constantCoeff D₁ = ((1 : ℤˣ) : ℤ) := by simp [D₁]
  have hD₂ : PowerSeries.constantCoeff D₂ = ((1 : ℤˣ) : ℤ) := by simp [D₂]
  have h1 : qTwoStep c d t₁ * D₁ = PowerSeries.X ^ c * u₁ := by
    simp only [qTwoStep]; rw [mul_assoc, PowerSeries.invOfUnit_mul D₁ 1 hD₁, mul_one]
  have h2 : qTwoStep c d t₂ * D₂ = PowerSeries.X ^ c * u₂ := by
    simp only [qTwoStep]; rw [mul_assoc, PowerSeries.invOfUnit_mul D₂ 1 hD₂, mul_one]
  refine ps_eq_mul_invOfUnit hD₂ (ps_eq_mul_invOfUnit hD₁ ?_)
  calc (qTwoStep c d t₁ - qTwoStep c d t₂) * D₂ * D₁
      = (qTwoStep c d t₁ * D₁) * D₂ - (qTwoStep c d t₂ * D₂) * D₁ := by ring
    _ = PowerSeries.X ^ c * (u₁ * D₂ - u₂ * D₁) := by rw [h1, h2]; ring
    _ = PowerSeries.X ^ (c + d) * (t₁ - t₂) := by simp only [D₁, D₂, u₁, u₂, pow_add]; ring

/-- Even-length `qEvenFold` contracts differences by `X^(2m)`. -/
theorem X_pow_dvd_qEvenFold_sub :
    ∀ (m : ℕ) {l : List ℕ} (t₁ t₂ : PowerSeries ℤ), (∀ c ∈ l, 1 ≤ c) → l.length = 2 * m →
      PowerSeries.X ^ (2 * m) ∣ (qEvenFold l t₁ - qEvenFold l t₂)
  | 0, l, _, _, _, hlen => by rw [List.eq_nil_of_length_eq_zero hlen]; simp [qEvenFold]
  | m + 1, l, t₁, t₂, hl, hlen => by
    obtain ⟨c, d, rest, rfl⟩ : ∃ c d rest, l = c :: d :: rest := by
      rcases l with _ | ⟨c, _ | ⟨d, rest⟩⟩ <;> simp at hlen <;> [omega; exact ⟨c, d, rest, rfl⟩]
    have hc : 1 ≤ c := hl c List.mem_cons_self
    have hd : 1 ≤ d := hl d (List.mem_cons_of_mem c List.mem_cons_self)
    obtain ⟨g, hg⟩ := X_pow_dvd_qEvenFold_sub m t₁ t₂
      (fun x hx ↦ hl x (List.mem_cons_of_mem c (List.mem_cons_of_mem d hx)))
      (by simp at hlen; omega)
    have hpow : PowerSeries.X ^ (2 * (m + 1)) ∣
        (PowerSeries.X : PowerSeries ℤ) ^ (c + d) * PowerSeries.X ^ (2 * m) := by
      rw [← pow_add]; exact pow_dvd_pow PowerSeries.X (by omega)
    change PowerSeries.X ^ (2 * (m + 1)) ∣
      (qTwoStep c d (qEvenFold rest t₁) - qTwoStep c d (qEvenFold rest t₂))
    rw [qTwoStep_sub_eq, hg, ← mul_assoc (PowerSeries.X ^ (c + d))]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow g) _) _

/-- Evaluating `qEvenFold` at tail `0` recovers `qFinTail` on even-length lists. -/
theorem qEvenFold_zero_of_even :
    ∀ (m : ℕ) {l : List ℕ}, l.length = 2 * m → qEvenFold l 0 = qFinTail l
  | 0, l, hlen => by rw [List.eq_nil_of_length_eq_zero hlen, qFinTail_nil]; rfl
  | m + 1, l, hlen => by
    obtain ⟨c, d, rest, rfl⟩ : ∃ c d rest, l = c :: d :: rest := by
      rcases l with _ | ⟨c, _ | ⟨d, rest⟩⟩ <;> simp at hlen <;> [omega; exact ⟨c, d, rest, rfl⟩]
    change qTwoStep c d (qEvenFold rest 0) = qFinTail (c :: d :: rest)
    rw [qEvenFold_zero_of_even m (by simp at hlen; omega), qFinTail_cons_cons]; rfl

private lemma qTwoStep_succ_left (b a₂ : ℕ) (t : PowerSeries ℤ) :
    qTwoStep (b + 1) a₂ t = PowerSeries.X * qTwoStep b a₂ t *
      PowerSeries.invOfUnit (1 + PowerSeries.X * qTwoStep b a₂ t) 1 := by
  set u := qIntNat a₂ + PowerSeries.X ^ a₂ * t; set s := qTwoStep b a₂ t
  set D₁ := 1 + PowerSeries.X * qIntNat b * u; set D₂ := 1 + PowerSeries.X * qIntNat (b + 1) * u
  have hD₁ : PowerSeries.constantCoeff D₁ = ((1 : ℤˣ) : ℤ) := by simp [D₁]
  have hD₂ : PowerSeries.constantCoeff D₂ = ((1 : ℤˣ) : ℤ) := by simp [D₂]
  have hDs : D₁ * s = PowerSeries.X ^ b * u := by
    simp only [s, qTwoStep]
    rw [mul_comm D₁, mul_assoc, PowerSeries.invOfUnit_mul D₁ 1 hD₁, mul_one]
  have hden : D₁ * (1 + PowerSeries.X * s) = D₂ := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm D₁ PowerSeries.X, mul_assoc, hDs]
    simp only [D₁, D₂]; rw [qIntNat_succ b]; ring
  have hqD₂ : qTwoStep (b + 1) a₂ t * D₂ = PowerSeries.X * (D₁ * s) := by
    simp only [qTwoStep]
    rw [mul_assoc, PowerSeries.invOfUnit_mul D₂ 1 hD₂, mul_one, hDs, pow_succ']; ring
  refine ps_eq_mul_invOfUnit (by simp) ?_
  calc qTwoStep (b + 1) a₂ t * (1 + PowerSeries.X * s)
      = (qTwoStep (b + 1) a₂ t * D₂) * (1 + PowerSeries.X * s) * PowerSeries.invOfUnit D₂ 1 := by
        rw [← mul_one (qTwoStep _ _ _ * _), ← PowerSeries.mul_invOfUnit D₂ 1 hD₂]; ring
    _ = PowerSeries.X * s * (D₂ * PowerSeries.invOfUnit D₂ 1) := by rw [hqD₂, ← hden]; ring
    _ = PowerSeries.X * s := by rw [PowerSeries.mul_invOfUnit D₂ 1 hD₂, mul_one]

private noncomputable def qFractAux (z : ℝ) : PowerSeries ℤ :=
  @dite _ (z = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hz0 ↦
    @dite _ (Irrational z) (Classical.propDecidable _)
      (fun _ ↦ PowerSeries.mk fun j ↦ PowerSeries.coeff j (qFinTail (cfPrefix z (2 * (j + 1)))))
      fun hirr ↦ @dite _ (z ∈ Set.Ico (0 : ℝ) 1) (Classical.propDecidable _)
        (fun hz ↦ qFinTail (cfPrefix z (Classical.choose
          (GenContFract.exists_cfDigit_eq_finEvalInt_zero_of_not_irrational hz hz0 hirr))))
        (fun _ ↦ 0)

/-- Fractional `q`-number `qFract y ∈ PowerSeries ℤ` attached to `Int.fract y ∈ [0, 1)`. -/
noncomputable def qFract (y : ℝ) : PowerSeries ℤ := qFractAux (Int.fract y)

theorem qFract_def (y : ℝ) :
    qFract y = @dite _ (Int.fract y = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hz0 ↦
      @dite _ (Irrational (Int.fract y)) (Classical.propDecidable _)
        (fun _ ↦ PowerSeries.mk fun j ↦
          PowerSeries.coeff j (qFinTail (cfPrefix (Int.fract y) (2 * (j + 1)))))
        fun hirr ↦ @dite _ (Int.fract y ∈ Set.Ico (0 : ℝ) 1) (Classical.propDecidable _)
          (fun hz ↦ qFinTail (cfPrefix (Int.fract y) (Classical.choose
            (GenContFract.exists_cfDigit_eq_finEvalInt_zero_of_not_irrational hz hz0 hirr))))
          (fun _ ↦ 0) := by rfl

@[simp, grind =] theorem qFract_fract (x : ℝ) :
    qFract (Int.fract x) = qFract x := by simp only [qFract, Int.fract_fract]

@[simp, grind =] theorem qFract_zero : qFract 0 = 0 := by simp [qFract_def]

@[simp, grind =] theorem qFract_intCast (k : ℤ) : qFract (k : ℝ) = 0 := by simp [qFract_def]

/-- Explicit power-series definition of `qFract y` for irrational `y ∈ [0, 1)`. -/
theorem qFract_of_irrational {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational y) :
    qFract y =
      PowerSeries.mk fun j ↦ PowerSeries.coeff j (qFinTail (cfPrefix y (2 * (j + 1)))) := by
  rw [qFract_def]; simp only [Int.fract_eq_self.mpr hy, hirr.ne_zero, hirr, ↓reduceDIte]

/-- `q`-adic stabilization of `qFract` on irrational inputs `y ∈ [0, 1)`: every coefficient of
degree `j < 2 * m` matches that of `qFinTail (cfPrefix y (2 * m))`. -/
theorem coeff_qFract_of_irrational {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational y)
    {m j : ℕ} (hj : j < 2 * m) :
    PowerSeries.coeff j (qFract y) = PowerSeries.coeff j (qFinTail (cfPrefix y (2 * m))) := by
  rw [qFract_of_irrational hy hirr, PowerSeries.coeff_mk]; set k := min m (j + 1)
  have hpos : ∀ x ∈ cfPrefix y (2 * k), 1 ≤ x := cfPrefix_mem_pos fun i _ _ ↦
    (GenContFract.irrational_iff_forall_one_le_cfDigit hy).mp hirr i (by omega)
  have hjk : j < 2 * k := by dsimp [k]; omega
  exact (coeff_qFinTail_eq_of_even_prefix (m := k) hpos (length_cfPrefix y (2 * k))
    (cfPrefix_prefix_of_le (by dsimp [k]; omega : 2 * k ≤ 2 * (j + 1))) hjk).symm.trans
    (coeff_qFinTail_eq_of_even_prefix (m := k) hpos (length_cfPrefix y (2 * k))
      (cfPrefix_prefix_of_le (by dsimp [k]; omega : 2 * k ≤ 2 * m)) hjk)

/-- Canonical rational evaluation of `qFract`: if `y = [0; a₁, …, aₙ]` (`n ≥ 1`, `aⱼ ≥ 1`,
`aₙ ≥ 2`), then `qFract y = qFinTail (cfPrefix y n)`. -/
theorem qFract_of_canonical_rat {y : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ GenContFract.cfDigit y j)
    (hlast : 2 ≤ GenContFract.cfDigit y n)
    (hy : y = GenContFract.finEvalInt 0 (GenContFract.cfDigit y) n) :
    qFract y = qFinTail (cfPrefix y n) := by
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := hy ▸ GenContFract.finEvalInt_zero_mem_Ioo hn hpos hlast
  have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy_mem.1.le, hy_mem.2⟩
  have hrat : ¬ Irrational y := fun hirr ↦ by
    rw [hy, GenContFract.finEvalInt_eq_div 0 hpos] at hirr
    exact hirr ⟨(GenContFract.cfNumSeqInt 0 (GenContFract.cfDigit y) n : ℚ) /
      (GenContFract.cfDenSeq (GenContFract.cfDigit y) n : ℚ), by simp⟩
  have hz0 : Int.fract y ≠ 0 := fun h ↦ hy_mem.1.ne' (hfr ▸ h)
  have hirr : ¬ Irrational (Int.fract y) := fun h ↦ hrat (hfr ▸ h)
  have hico : Int.fract y ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  rw [qFract_def]; simp only [hz0, hirr, hico, ↓reduceDIte]
  set P := GenContFract.exists_cfDigit_eq_finEvalInt_zero_of_not_irrational hico hz0 hirr
  obtain ⟨hm1, hmpos, hmlast, _, hmeq⟩ := Classical.choose_spec P
  have hmn : Classical.choose P = n := (GenContFract.finEvalInt_zero_canonical_inj hm1 hn
    (fun j hj1 hjm ↦ by simpa only [hfr] using hmpos j hj1 hjm) hpos
    (by simpa only [hfr] using hmlast) hlast
    (by simpa only [hfr] using hmeq.symm.trans (hfr.symm ▸ hy))).1
  rw [hmn, hfr]

private lemma exists_canonical_list_of_ne_singleton_one {l : List ℕ}
    (hl : ∀ c ∈ l, 1 ≤ c) (hne0 : l ≠ []) (hne1 : l ≠ [1]) :
    ∃ l' : List ℕ, ∃ (hl' : l' ≠ []), (∀ c ∈ l', 1 ≤ c) ∧ 2 ≤ l'.getLast hl' ∧
      GenContFract.finEvalList 0 l = GenContFract.finEvalList 0 l' ∧
      qFinTail l = qFinTail l' := by
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · contradiction
  · have : 2 ≤ a := by
      by_contra hlt; have := hl a List.mem_cons_self; exact hne1 (by congr 1; omega)
    exact ⟨[a], List.cons_ne_nil _ _, hl, by simpa using this, rfl, rfl⟩
  · have hdrop_ne : (a :: b :: rest).dropLast ≠ [] := by
      rw [← List.length_pos_iff, List.length_dropLast]; simp
    set init := (a :: b :: rest).dropLast.dropLast
    set d := (a :: b :: rest).dropLast.getLast hdrop_ne
    set e := (a :: b :: rest).getLast (List.cons_ne_nil _ _)
    have hu_eq : a :: b :: rest = init ++ [d, e] := by
      conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil a (b :: rest))]
      rw [← List.dropLast_append_getLast hdrop_ne]; simp [init, d, e]
    by_cases he2 : 2 ≤ e
    · exact ⟨a :: b :: rest, List.cons_ne_nil _ _, hl, he2, rfl, rfl⟩
    · have he1 : e = 1 := by have := hl e (hu_eq ▸ by simp); omega
      refine ⟨init ++ [d + 1], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        fun c hc ↦ ?_, by simp; have := hl d (hu_eq ▸ by simp); omega,
        by rw [hu_eq, he1]; exact GenContFract.finEvalList_append_collapse 0 init d,
        by rw [hu_eq, he1]; exact qFinTail_append_collapse init d⟩
      rcases List.mem_append.mp hc with hinit | hmem
      · exact hl c (hu_eq ▸ List.mem_append_left _ hinit)
      · simp only [List.mem_singleton] at hmem; omega

/-- Finite-list evaluation of `qFract`: for any positive-digit list `l ≠ [1]`,
`GenContFract.finEvalList 0 l ∈ [0, 1)` and `qFract (GenContFract.finEvalList 0 l) = qFinTail l`. -/
theorem qFract_finEvalList_zero {l : List ℕ} (hl : ∀ c ∈ l, 1 ≤ c) (hne : l ≠ [1]) :
    GenContFract.finEvalList 0 l ∈ Set.Ico (0 : ℝ) 1 ∧
      qFract (GenContFract.finEvalList 0 l) = qFinTail l := by
  by_cases hnil : l = []
  · subst hnil; simp
  · obtain ⟨l', hl'ne, hl'pos, hl'last, heval, htail⟩ :=
      exists_canonical_list_of_ne_singleton_one hl hnil hne
    set n := l'.length; let a : ℕ → ℕ := fun k ↦ if h : k - 1 < l'.length then l'[k - 1] else 0
    have hmap : (List.range n).map (fun i ↦ a (i + 1)) = l' :=
      List.ext_getElem (by simp [n]) fun i _ h2 ↦ by simp [a, h2]
    have ha_pos : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j hj1 hjn ↦ by
      simpa [a, show j - 1 < l'.length by omega] using hl'pos _ (List.getElem_mem (by omega))
    have ha_last : 2 ≤ a n := by
      have hnlt : n - 1 < l'.length := by have := List.length_pos_iff.mpr hl'ne; omega
      simpa [a, hnlt, List.getLast_eq_getElem hl'ne] using hl'last
    have hy_eq : GenContFract.finEvalList 0 l' = GenContFract.finEvalInt 0 a n := by
      rw [GenContFract.finEvalInt_def, hmap]
    set y := GenContFract.finEvalInt 0 a n
    have hy_ioo :=
      GenContFract.finEvalInt_zero_mem_Ioo (List.length_pos_iff.mpr hl'ne) ha_pos ha_last
    have hdig : ∀ k, 1 ≤ k → k ≤ n → GenContFract.cfDigit y k = a k := fun k hk1 hkn ↦
      GenContFract.cfDigit_finEvalInt_zero ha_pos (Or.inr ha_last) hk1 hkn
    have hpref : cfPrefix y n = l' := by
      rw [cfPrefix_def, ← hmap]; exact List.map_congr_left fun i hi ↦
        hdig (i + 1) (by omega) (by have := List.mem_range.mp hi; omega)
    have hy_can : y = GenContFract.finEvalInt 0 (GenContFract.cfDigit y) n := by
      rw [GenContFract.finEvalInt_def, ← cfPrefix_def, hpref, ← hy_eq]
    rw [heval, hy_eq]; refine ⟨⟨hy_ioo.1.le, hy_ioo.2⟩, ?_⟩
    rw [qFract_of_canonical_rat (List.length_pos_iff.mpr hl'ne)
      (fun j hj1 hjn ↦ hdig j hj1 hjn ▸ ha_pos j hj1 hjn)
      (hdig n (List.length_pos_iff.mpr hl'ne) le_rfl ▸ ha_last) hy_can, hpref, htail]

private lemma qFract_eq_qFinTail_of_not_irrational {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) (hrat : ¬ Irrational y) :
    ∃ l : List ℕ, l ≠ [] ∧ (∀ c ∈ l, 1 ≤ c) ∧
      y = GenContFract.finEvalList 0 l ∧ qFract y = qFinTail l := by
  obtain ⟨m, hm1, hmpos, hmlast, _, hyeq⟩ :=
    GenContFract.exists_cfDigit_eq_finEvalInt_zero_of_not_irrational ⟨hy.1.le, hy.2⟩ hy.1.ne' hrat
  exact ⟨cfPrefix y m, List.ne_nil_of_length_pos (by simp; omega), cfPrefix_mem_pos hmpos,
    by rw [cfPrefix_def, ← GenContFract.finEvalInt_def, ← hyeq],
    qFract_of_canonical_rat hm1 hmpos hmlast hyeq⟩

/-- For every `y : ℝ`, `qFract y` has vanishing constant coefficient (`X ∣ qFract y`). -/
@[simp, grind =] theorem constantCoeff_qFract (y : ℝ) :
    PowerSeries.constantCoeff (qFract y) = 0 := by
  rw [← qFract_fract y]; set z := Int.fract y
  have hz : z ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  rcases GenContFract.mem_Ico_cf_trichotomy hz with ⟨hz0, _⟩ |
      ⟨n, hn1, hpos, hlast, _, hzeq⟩ | ⟨hirr, hall, _⟩
  · rw [hz0, qFract_zero, map_zero]
  · rw [qFract_of_canonical_rat hn1 hpos hlast hzeq]
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · rw [show cfPrefix z 1 = [GenContFract.cfDigit z 1] by simp [cfPrefix_def],
        qFinTail_singleton, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (by omega : GenContFract.cfDigit z 1 - 1 ≠ 0), zero_mul]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hd1 : GenContFract.cfDigit z 1 ≠ 0 := by have := hpos 1 le_rfl (by omega); omega
      rw [cfPrefix_succ_left, cfPrefix_succ_left, qFinTail_cons_cons, map_mul, map_mul, map_pow,
        PowerSeries.constantCoeff_X, zero_pow hd1, zero_mul, zero_mul]
  · have hd1 : GenContFract.cfDigit z 1 ≠ 0 := by have := hall 1 le_rfl; omega
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_qFract_of_irrational hz hirr (m := 1)
      (by omega), show 2 * 1 = 2 by rfl, cfPrefix_succ_left, cfPrefix_succ_left, cfPrefix_zero,
      qFinTail_cons_cons, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hd1, zero_mul, zero_mul]

/-- Two-step irrational unfolding of `qFract`: for irrational `y ∈ [0, 1)`, `qFract y` unfolds
across its first two partial quotients `a₁ = cfDigit y 1` and `a₂ = cfDigit y 2`. -/
theorem qFract_of_irrational_twoStep {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational y) :
    let a₁ := GenContFract.cfDigit y 1
    let a₂ := GenContFract.cfDigit y 2
    let u := qIntNat a₂ + PowerSeries.X ^ a₂ *
      qFract (GenContFract.gaussMap (GenContFract.gaussMap y))
    qFract y = PowerSeries.X ^ a₁ * u *
      PowerSeries.invOfUnit (1 + PowerSeries.X * qIntNat a₁ * u) 1 := by
  intro a₁ a₂ u
  change qFract y = qTwoStep a₁ a₂ (qFract (GenContFract.gaussMap (GenContFract.gaussMap y)))
  set y₂ := GenContFract.gaussMap (GenContFract.gaussMap y)
  have hy₂ : y₂ ∈ Set.Ico (0 : ℝ) 1 := GenContFract.gaussMap_mem_Ico _
  have hirr₂ := GenContFract.Irrational.gaussMap (GenContFract.Irrational.gaussMap hirr)
  ext j; set m := j + 1
  rw [coeff_qFract_of_irrational hy hirr (by omega : j < 2 * (m + 1)),
    show 2 * (m + 1) = (2 * m + 1) + 1 by omega, cfPrefix_succ_left, cfPrefix_succ_left,
    GenContFract.cfDigit_gaussMap y 0, qFinTail_cons_cons]
  change PowerSeries.coeff j (qTwoStep a₁ a₂ (qFinTail (cfPrefix y₂ (2 * m)))) =
    PowerSeries.coeff j (qTwoStep a₁ a₂ (qFract y₂))
  obtain ⟨g, hg⟩ : PowerSeries.X ^ (2 * m) ∣ (qFinTail (cfPrefix y₂ (2 * m)) - qFract y₂) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro i hi
    rw [map_sub, coeff_qFract_of_irrational hy₂ hirr₂ hi, sub_self]
  have hsub : PowerSeries.X ^ (2 * m) ∣
      (qTwoStep a₁ a₂ (qFinTail (cfPrefix y₂ (2 * m))) - qTwoStep a₁ a₂ (qFract y₂)) := by
    rw [qTwoStep_sub_eq, hg, ← mul_assoc (PowerSeries.X ^ (a₁ + a₂))]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by rw [← pow_add]; exact pow_dvd_pow PowerSeries.X (by omega)) g) _) _
  have hzero := (PowerSeries.X_pow_dvd_iff.mp hsub) j (by omega)
  rwa [map_sub, sub_eq_zero] at hzero

/-- Unfolding `qFract y` for irrational `y ∈ [0, 1)` by `2m` continued-fraction steps. -/
theorem qFract_eq_qEvenFold_iterate {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1)
    (hirr : Irrational y) : ∀ m : ℕ, qFract y =
      qEvenFold (cfPrefix y (2 * m)) (qFract (GenContFract.gaussMap^[2 * m] y))
  | 0 => by simp
  | m + 1 => by
    set y₂ := GenContFract.gaussMap (GenContFract.gaussMap y)
    have ih := qFract_eq_qEvenFold_iterate (GenContFract.gaussMap_mem_Ico _)
      (GenContFract.Irrational.gaussMap (GenContFract.Irrational.gaussMap hirr)) m
    have hpref : cfPrefix y (2 * (m + 1)) =
        GenContFract.cfDigit y 1 :: GenContFract.cfDigit y 2 :: cfPrefix y₂ (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, cfPrefix_succ_left, cfPrefix_succ_left,
        GenContFract.cfDigit_gaussMap y 0]
    have hiter : GenContFract.gaussMap^[2 * (m + 1)] y = GenContFract.gaussMap^[2 * m] y₂ := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Function.iterate_add_apply]; rfl
    rw [hpref, hiter, qFract_of_irrational_twoStep hy hirr, ih]; rfl

private lemma gaussBranch_irrational_iff {b : ℕ} {w : ℝ} :
    Irrational (GenContFract.gaussBranch (b : ℝ) w) ↔ Irrational w := by
  rw [GenContFract.gaussBranch_eq_inv]
  exact ⟨fun h ↦ irrational_natCast_add_iff.mp (by simpa only [inv_inv] using h.inv),
    fun h ↦ (irrational_natCast_add_iff.mpr h).inv⟩

/-- A Gauss branch `1 / (b + w)` lies in `[0, 1)` when `b ≥ 2` or `w ≠ 0`. -/
theorem gaussBranch_mem_Ico {b : ℕ} (hb : 1 ≤ b) {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1)
    (hbw : 2 ≤ b ∨ w ≠ 0) : GenContFract.gaussBranch (b : ℝ) w ∈ Set.Ico (0 : ℝ) 1 := by
  rw [GenContFract.gaussBranch_eq_inv]
  have h1 : (1 : ℝ) < (b : ℝ) + w := by
    rcases hbw with hb2 | hw0
    · have : (2 : ℝ) ≤ b := by exact_mod_cast hb2
      linarith [hw.1]
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      linarith [lt_of_le_of_ne hw.1 (Ne.symm hw0)]
  exact ⟨(inv_pos.mpr (by linarith)).le, inv_lt_one_of_one_lt₀ h1⟩

/-- The first continued-fraction digit of `gaussBranch b w` is `b`. -/
theorem cfDigit_one_gaussBranch {b : ℕ} (hb : 1 ≤ b) {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1)
    (hbw : 2 ≤ b ∨ w ≠ 0) : GenContFract.cfDigit (GenContFract.gaussBranch (b : ℝ) w) 1 = b := by
  have hc0 := GenContFract.cfDigit_succ_cast_int (gaussBranch_mem_Ico hb hw hbw) 0
  rw [Function.iterate_zero_apply] at hc0
  have : (GenContFract.cfDigit (GenContFract.gaussBranch (b : ℝ) w) 1 : ℤ) = (b : ℤ) := by
    simpa [Int.cast_natCast] using
      hc0.trans (by simpa using GenContFract.gaussDigit_gaussBranch (b : ℤ) hw.1 hw.2)
  omega

/-- Expressing nonzero `w ∈ [0, 1)` as `gaussBranch (cfDigit w 1) (gaussMap w)`. -/
theorem eq_gaussBranch_cfDigit_one {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) (hw0 : w ≠ 0) :
    w = GenContFract.gaussBranch (GenContFract.cfDigit w 1 : ℝ) (GenContFract.gaussMap w) := by
  have hpos : 0 < w := lt_of_le_of_ne hw.1 hw0.symm
  have h0 := GenContFract.cfDigit_succ_cast_real hw 0
  rw [Function.iterate_zero_apply] at h0
  have hinv : w⁻¹ = (GenContFract.cfDigit w 1 : ℝ) + GenContFract.gaussMap w := by
    rw [h0, GenContFract.inv_eq_gaussDigit_add_gaussMap w]
  rw [GenContFract.gaussBranch_eq_inv, ← hinv]
  exact eq_inv_of_mul_eq_one_left (mul_inv_cancel₀ hpos.ne')

private lemma gaussBranch_tail_pos_of_mem_Ico {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) (hw0 : w ≠ 0) :
    1 ≤ GenContFract.cfDigit w 1 ∧ GenContFract.gaussMap w ∈ Set.Ico (0 : ℝ) 1 ∧
      (2 ≤ GenContFract.cfDigit w 1 ∨ GenContFract.gaussMap w ≠ 0) := by
  have hd1 : 1 ≤ GenContFract.cfDigit w 1 :=
    (GenContFract.one_le_cfDigit_succ_iff hw 0).mpr (lt_of_le_of_ne hw.1 (Ne.symm hw0))
  refine ⟨hd1, GenContFract.gaussMap_mem_Ico w, ?_⟩
  by_cases hu0 : GenContFract.gaussMap w = 0
  · left; by_contra hlt; have hb1 : GenContFract.cfDigit w 1 = 1 := by omega
    have hw_br := eq_gaussBranch_cfDigit_one hw hw0
    rw [GenContFract.gaussBranch_eq_inv, hu0, add_zero, hb1, Nat.cast_one, inv_one] at hw_br
    linarith [hw_br ▸ hw.2]
  · exact Or.inr hu0

private lemma qFract_gaussBranch {b : ℕ} (hb : 1 ≤ b) {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1)
    (hbw : 2 ≤ b ∨ w ≠ 0) :
    qFract (GenContFract.gaussBranch (b : ℝ) w) = if w = 0 then qFinTail [b]
      else qTwoStep b (GenContFract.cfDigit w 1) (qFract (GenContFract.gaussMap w)) := by
  set z := GenContFract.gaussBranch (b : ℝ) w
  have hz_ico := gaussBranch_mem_Ico hb hw hbw; have hz_dig1 := cfDigit_one_gaussBranch hb hw hbw
  have hz_gm1 : GenContFract.gaussMap z = w := by
    simpa [z] using GenContFract.gaussMap_gaussBranch (b : ℤ) hw.1 hw.2
  by_cases hw0 : w = 0
  · simp only [hw0, ↓reduceIte]
    have hz_eval : z = GenContFract.finEvalList 0 [b] := by
      simp [z, hw0, GenContFract.gaussBranch_eq_inv, GenContFract.finEvalList_cons]
    have hne1 : ([b] : List ℕ) ≠ [1] := by
      have : 2 ≤ b := hbw.resolve_right (by simp [hw0]); simp; omega
    rw [hz_eval]; refine (qFract_finEvalList_zero (fun a ha ↦ ?_) hne1).2
    rcases List.mem_singleton.mp ha with rfl; exact hb
  · simp only [hw0, ↓reduceIte]
    by_cases hirr : Irrational w
    · have hz_dig2 : GenContFract.cfDigit z 2 = GenContFract.cfDigit w 1 := by
        rw [← GenContFract.cfDigit_gaussMap z 0, hz_gm1]
      change qFract z = qTwoStep b (GenContFract.cfDigit w 1) (qFract (GenContFract.gaussMap w))
      rw [qFract_of_irrational_twoStep hz_ico (gaussBranch_irrational_iff.mpr hirr),
        hz_dig1, hz_dig2, hz_gm1]; rfl
    · obtain ⟨m, hm1, hmpos, hmlast, _, hweq⟩ :=
        GenContFract.exists_cfDigit_eq_finEvalInt_zero_of_not_irrational hw hw0 hirr
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      set w₁ := GenContFract.gaussMap w
      have hgm_tail : qFract w₁ = qFinTail (cfPrefix w₁ k) := by
        have hw1_eval : w₁ = GenContFract.finEvalList 0 (cfPrefix w₁ k) := by
          have hdig1 : (GenContFract.cfDigit w 1 : ℝ) = (GenContFract.gaussDigit w : ℝ) := by
            simpa using GenContFract.cfDigit_succ_cast_real hw 0
          have h1 : w⁻¹ = (GenContFract.cfDigit w 1 : ℝ) + w₁ := by
            rw [GenContFract.inv_eq_gaussDigit_add_gaussMap w, hdig1]
          have h2 : w⁻¹ = (GenContFract.cfDigit w 1 : ℝ) +
              GenContFract.finEvalList 0 (cfPrefix w₁ k) := by
            have hwe := hweq
            rw [GenContFract.finEvalInt_def, ← cfPrefix_def, cfPrefix_succ_left,
              GenContFract.finEvalList_cons, Int.cast_zero, zero_add] at hwe
            conv_lhs => rw [hwe, inv_inv]
            have hadd := GenContFract.finEvalList_eq_add
              (GenContFract.cfDigit w 1 : ℤ) (cfPrefix w₁ k)
            rwa [Int.cast_natCast] at hadd
          linarith
        have hpos1 : ∀ a ∈ cfPrefix w₁ k, 1 ≤ a := fun a ha ↦ by
          rw [cfPrefix_def, List.mem_map] at ha; rcases ha with ⟨i, hi, rfl⟩
          rw [GenContFract.cfDigit_gaussMap w i]
          exact hmpos (i + 2) (by omega) (by have := List.mem_range.mp hi; omega)
        have hne1' : cfPrefix w₁ k ≠ [1] := fun h1 ↦ by
          obtain rfl : k = 1 := by simpa using congrArg List.length h1
          rw [cfPrefix_succ_left, cfPrefix_zero] at h1
          have h2 : GenContFract.cfDigit w 2 = 1 := by
            have hh : GenContFract.cfDigit w₁ 1 = 1 := by simpa using h1
            rwa [GenContFract.cfDigit_gaussMap w 0] at hh
          have hlast2 : 2 ≤ GenContFract.cfDigit w 2 := hmlast; omega
        conv_lhs => rw [hw1_eval]; exact (qFract_finEvalList_zero hpos1 hne1').2
      have hzeval : z = GenContFract.finEvalList 0 (b :: cfPrefix w (k + 1)) := by
        rw [GenContFract.finEvalList_cons, Int.cast_zero, zero_add,
          GenContFract.finEvalList_eq_add (b : ℤ), Int.cast_natCast, cfPrefix_def,
          ← GenContFract.finEvalInt_def, ← hweq]
        exact GenContFract.gaussBranch_eq_inv _ _
      have hpos_all : ∀ a ∈ b :: cfPrefix w (k + 1), 1 ≤ a := fun a ha ↦ by
        rcases List.mem_cons.mp ha with rfl | ha' <;> [exact hb; exact cfPrefix_mem_pos hmpos a ha']
      have hne1 : (b :: cfPrefix w (k + 1)) ≠ [1] := fun heq ↦ by
        have := congrArg List.length heq; simp at this
      rw [hzeval, (qFract_finEvalList_zero hpos_all hne1).2, cfPrefix_succ_left,
        qFinTail_cons_cons, hgm_tail]; rfl

private lemma qFract_one_sub_gaussBranch {b : ℕ} (hb : 1 ≤ b) {w : ℝ}
    (hw : w ∈ Set.Ico (0 : ℝ) 1) (hbw : 2 ≤ b ∨ w ≠ 0) :
    let V := qIntNat (b - 1) + PowerSeries.X ^ (b - 1) * qFract w
    qFract (1 - GenContFract.gaussBranch (b : ℝ) w) =
      PowerSeries.X * V * PowerSeries.invOfUnit (1 + PowerSeries.X * V) 1 := by
  intro V; set d := b - 1
  have h1mt_eq : 1 - GenContFract.gaussBranch (b : ℝ) w = ((1 : ℝ) + ((d : ℝ) + w)⁻¹)⁻¹ := by
    have hdw_pos : (0 : ℝ) < (d : ℝ) + w := by
      rcases hbw with hb2 | hw0
      · have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
        linarith [hw.1]
      · have : 0 < w := lt_of_le_of_ne hw.1 (Ne.symm hw0); linarith [Nat.cast_nonneg (α := ℝ) d]
    have hbreal : (b : ℝ) = (d : ℝ) + 1 := by rw [show b = d + 1 by omega]; push_cast; ring
    rw [GenContFract.gaussBranch_eq_inv, hbreal]
    field_simp [hdw_pos.ne', (by linarith : (d : ℝ) + 1 + w ≠ 0),
      (add_pos zero_lt_one (inv_pos.mpr hdw_pos)).ne']; ring
  by_cases hd0 : d = 0
  · have hw0 : w ≠ 0 := hbw.resolve_left (by omega)
    have hV_eq : V = qFract w := by simp [V, d, hd0]
    set b₂ := GenContFract.cfDigit w 1; set w₁ := GenContFract.gaussMap w
    obtain ⟨hb₂, hw₁_ico, hbw₂⟩ := gaussBranch_tail_pos_of_mem_Ico hw hw0
    have hw_eq := eq_gaussBranch_cfDigit_one hw hw0
    have h1mt_br : 1 - GenContFract.gaussBranch (b : ℝ) w =
        GenContFract.gaussBranch ((b₂ + 1 : ℕ) : ℝ) w₁ := by
      rw [h1mt_eq, hd0, Nat.cast_zero, zero_add]; conv_lhs => rw [hw_eq]
      rw [GenContFract.gaussBranch_eq_inv, GenContFract.gaussBranch_eq_inv, inv_inv,
        Nat.cast_add, Nat.cast_one]; congr 1; ring
    rw [hV_eq, h1mt_br, qFract_gaussBranch (by omega : 1 ≤ b₂ + 1) hw₁_ico (Or.inl (by omega))]
    conv_rhs => rw [hw_eq]
    rw [qFract_gaussBranch hb₂ hw₁_ico hbw₂]
    by_cases hw₁0 : GenContFract.gaussMap w = 0
    · simp only [hw₁0, ↓reduceIte]; exact qFinTail_succ_cons hb₂ []
    · simp only [hw₁0, ↓reduceIte]
      exact qTwoStep_succ_left b₂ (GenContFract.cfDigit w₁ 1) (qFract (GenContFract.gaussMap w₁))
  · have hd1 : 1 ≤ d := by omega
    by_cases hdw_sp : d = 1 ∧ w = 0
    · obtain ⟨hd_eq, hw0⟩ := hdw_sp
      have h1mt_eval :
          1 - GenContFract.gaussBranch (b : ℝ) w = GenContFract.finEvalList 0 [2] := by
        rw [h1mt_eq, hd_eq, hw0, Nat.cast_one, add_zero, inv_one]
        simp [GenContFract.finEvalList_cons]; ring
      rw [show V = 1 by simp [V, d, hd_eq, hw0], h1mt_eval,
        (qFract_finEvalList_zero (fun a ha ↦ by
          rcases List.mem_singleton.mp ha with rfl; omega) (by simp)).2,
        qFinTail_singleton, show 2 - 1 = 1 by rfl, pow_one, mul_one,
        show qIntNat 2 = 1 + PowerSeries.X * 1 by simpa using qIntNat_succ' 1, mul_one]
    · have hdw : 2 ≤ d ∨ w ≠ 0 := by
        by_cases hw0 : w = 0 <;> [left; exact Or.inr hw0]
        have : d ≠ 1 := fun h1 ↦ hdw_sp ⟨h1, hw0⟩; omega
      have hz_ico := gaussBranch_mem_Ico hd1 hw hdw
      have hz_ne : GenContFract.gaussBranch (d : ℝ) w ≠ 0 := by
        rw [GenContFract.gaussBranch_eq_inv]
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        exact inv_ne_zero (by linarith [hw.1])
      have hgm_z : GenContFract.gaussMap (GenContFract.gaussBranch (d : ℝ) w) = w := by
        simpa using GenContFract.gaussMap_gaussBranch (d : ℤ) hw.1 hw.2
      have h1mt_br : 1 - GenContFract.gaussBranch (b : ℝ) w =
          GenContFract.gaussBranch ((1 : ℕ) : ℝ) (GenContFract.gaussBranch (d : ℝ) w) := by
        rw [h1mt_eq, GenContFract.gaussBranch_eq_inv, Nat.cast_one]
        simp [GenContFract.gaussBranch_eq_inv]
      rw [h1mt_br, qFract_gaussBranch le_rfl hz_ico (Or.inr hz_ne)]
      simp only [hz_ne, ↓reduceIte, cfDigit_one_gaussBranch hd1 hw hdw, hgm_z,
        qTwoStep, pow_one, qIntNat_one, mul_one]; rfl

/-! ### Morier-Genoud--Ovsienko `q`-real numbers `qReal` and Laurent coefficients `qCoeff` -/

/-- Morier-Genoud--Ovsienko `q`-deformation `[x]_q ∈ LaurentSeries ℤ` (`\eqref{defq}`). -/
noncomputable def qReal (x : ℝ) : LaurentSeries ℤ :=
  qIntZ ⌊x⌋ + qVar ^ ⌊x⌋ * (qFract (Int.fract x) : LaurentSeries ℤ)

theorem qReal_def (x : ℝ) :
    qReal x = qIntZ ⌊x⌋ + qVar ^ ⌊x⌋ * (qFract (Int.fract x) : LaurentSeries ℤ) := by rfl

/-- The `l`-th Laurent coefficient `κ_l(x) ∈ ℤ` of `[x]_q` (`\eqref{kappa}`). -/
noncomputable def qCoeff (x : ℝ) (l : ℤ) : ℤ := (qReal x).coeff l

theorem qCoeff_def (x : ℝ) (l : ℤ) : qCoeff x l = (qReal x).coeff l := by rfl

@[simp, grind =] theorem coeff_qReal (x : ℝ) (l : ℤ) :
    (qReal x).coeff l = qCoeff x l := by rfl

@[simp, grind =] theorem qReal_intCast (k : ℤ) : qReal (k : ℝ) = qIntZ k := by simp [qReal_def]

@[simp, grind =] theorem qReal_natCast (n : ℕ) :
    qReal (n : ℝ) = (qIntNat n : LaurentSeries ℤ) := by simpa using qReal_intCast (n : ℤ)

@[simp, grind =] theorem qReal_zero : qReal 0 = 0 := by simpa using qReal_intCast 0

@[simp, grind =] theorem qReal_one : qReal 1 = 1 := by simpa using qReal_intCast 1

/-- For `y ∈ [0, 1)`, `qReal y` agrees with the coercion of `qFract y` to `LaurentSeries ℤ`. -/
theorem qReal_of_mem_Ico {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    qReal y = (qFract y : LaurentSeries ℤ) := by
  rw [qReal_def, Int.floor_eq_zero_iff.mpr hy, Int.fract_eq_self.mpr hy, qIntZ_zero, zpow_zero,
    zero_add, one_mul]

/-- General finite continued-fraction evaluation of `qReal` in terms of `qFinTail`
(`\eqref{defq}`), valid for all `a₀ : ℤ` and positive-digit lists `l` (including `l = [1]`). -/
theorem qReal_finEvalList (a₀ : ℤ) {l : List ℕ} (hl : ∀ c ∈ l, 1 ≤ c) :
    qReal (GenContFract.finEvalList a₀ l) =
      qIntZ a₀ + qVar ^ a₀ * (qFinTail l : LaurentSeries ℤ) := by
  rw [GenContFract.finEvalList_eq_add]
  by_cases h1 : l = [1]
  · subst h1
    have heval : GenContFract.finEvalList 0 [1] = 1 := by
      simp [GenContFract.finEvalList_cons, GenContFract.finEvalList_nil]
    have htail : qFinTail [1] = 1 := by
      rw [qFinTail_singleton, Nat.sub_self, pow_zero, one_mul, qIntNat_one]
      simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rw [heval, show (a₀ : ℝ) + 1 = ((a₀ + 1 : ℤ) : ℝ) by push_cast; ring, qReal_intCast,
      qIntZ_add, qIntZ_one, htail, PowerSeries.coe_one]
  · obtain ⟨hico, hq⟩ := qFract_finEvalList_zero hl h1
    rw [qReal_def, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hico, add_zero,
      Int.fract_intCast_add, Int.fract_eq_self.mpr hico, hq]

/-- General finite continued-fraction evaluation of `qReal` in terms of `qAltTail`
(`\eqref{defq}`) for nonempty positive-digit lists `l`. -/
theorem qReal_finEvalList_eq_qAltTail (a₀ : ℤ) {l : List ℕ} (hl_ne : l ≠ [])
    (hl : ∀ c ∈ l, 1 ≤ c) :
    qReal (GenContFract.finEvalList a₀ l) = qIntZ a₀ + qVar ^ a₀ / qAltTail true l := by
  rw [qReal_finEvalList a₀ hl, coe_qFinTail_eq_inv_qAltTail hl_ne hl, div_eq_mul_inv]

/-- Power-series integrality on `[0, ∞)` (Section 2.1, item 1): `[x]_q` is in `ℤ⟦q⟧`. -/
theorem qReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    qReal x = ((qIntNat ⌊x⌋.toNat + PowerSeries.X ^ ⌊x⌋.toNat * qFract (Int.fract x) :
      PowerSeries ℤ) : LaurentSeries ℤ) := by
  have hcast : (⌊x⌋.toNat : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)
  rw [qReal_def, ← hcast, Int.toNat_natCast, qIntZ_natCast, PowerSeries.coe_add,
    PowerSeries.coe_mul, PowerSeries.coe_pow, coe_X_eq_qVar, zpow_natCast]

/-- Every negative-degree Laurent coefficient `κ_l(x)` vanishes when `0 ≤ x`. -/
theorem qCoeff_eq_zero_of_neg {x : ℝ} (hx : 0 ≤ x) {l : ℤ} (hl : l < 0) : qCoeff x l = 0 := by
  rw [qCoeff_def, qReal_of_nonneg hx, HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_notin_image_support ?_
  rintro ⟨n, _, hne⟩; have heq : (n : ℤ) = l := hne; omega

/-! ### Polynomial rational fractional form and unit characterization -/

private noncomputable def qIntPoly (n : ℕ) : Polynomial ℤ := QAnalogue.qInt Polynomial.X n

private lemma toPowerSeries_qIntPoly (n : ℕ) : (qIntPoly n).toPowerSeries = qIntNat n := by
  simpa [qIntPoly, qIntNat_def] using
    QAnalogue.map_qInt Polynomial.coeToPowerSeries.ringHom Polynomial.X n

private lemma coeff_qIntPoly_nonneg (n i : ℕ) : 0 ≤ (qIntPoly n).coeff i := by
  rw [qIntPoly, QAnalogue.qInt_def, Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun k _ ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> omega

private lemma coeff_zero_qIntPoly_of_pos {n : ℕ} (hn : 1 ≤ n) : (qIntPoly n).coeff 0 = 1 := by
  have h := congrArg PowerSeries.constantCoeff (toPowerSeries_qIntPoly n)
  rwa [Polynomial.constantCoeff_coe, constantCoeff_qIntNat_of_pos hn] at h

private lemma poly_mul_nonneg {A B : Polynomial ℤ}
    (hA : ∀ i, 0 ≤ A.coeff i) (hB : ∀ i, 0 ≤ B.coeff i) (i : ℕ) : 0 ≤ (A * B).coeff i := by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hA p.1) (hB p.2)

private lemma poly_X_pow_nonneg (k i : ℕ) : 0 ≤ ((Polynomial.X : Polynomial ℤ) ^ k).coeff i := by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> omega

private lemma exists_poly_qFinTail :
    ∀ {l : List ℕ}, (∀ c ∈ l, 1 ≤ c) →
      ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧ (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
        qFinTail l = P.toPowerSeries * PowerSeries.invOfUnit Q.toPowerSeries 1
  | [], _ => ⟨0, 1, by simp, fun _ ↦ by simp,
      fun i ↦ by rw [Polynomial.coeff_one]; split_ifs <;> omega, by simp⟩
  | [c], hl => ⟨Polynomial.X ^ (c - 1), qIntPoly c,
      coeff_zero_qIntPoly_of_pos (hl c List.mem_cons_self), poly_X_pow_nonneg (c - 1),
      coeff_qIntPoly_nonneg c, by rw [qFinTail_singleton, toPowerSeries_qIntPoly]; simp⟩
  | c :: d :: rest, hl => by
    obtain ⟨P', Q', hQ'0, hP'nn, hQ'nn, ih⟩ := exists_poly_qFinTail
      fun x hx ↦ hl x (List.mem_cons_of_mem c (List.mem_cons_of_mem d hx))
    set U : Polynomial ℤ := qIntPoly d * Q' + Polynomial.X ^ d * P'
    set P : Polynomial ℤ := Polynomial.X ^ c * U
    set Q : Polynomial ℤ := Q' + Polynomial.X * qIntPoly c * U
    have hUnn : ∀ i, 0 ≤ U.coeff i := fun i ↦ by
      rw [Polynomial.coeff_add]
      exact add_nonneg (poly_mul_nonneg (coeff_qIntPoly_nonneg d) hQ'nn i)
        (poly_mul_nonneg (poly_X_pow_nonneg d) hP'nn i)
    have hQ0 : Q.coeff 0 = 1 := by simp [Q, hQ'0, mul_assoc]
    refine ⟨P, Q, hQ0, poly_mul_nonneg (poly_X_pow_nonneg c) hUnn, fun i ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_add, mul_assoc]; exact add_nonneg (hQ'nn i)
        (poly_mul_nonneg (by simpa using poly_X_pow_nonneg 1)
          (poly_mul_nonneg (coeff_qIntPoly_nonneg c) hUnn) i)
    · have hQ'_c : PowerSeries.constantCoeff Q'.toPowerSeries = ((1 : ℤˣ) : ℤ) := by
        simpa using hQ'0
      have hQ_c : PowerSeries.constantCoeff Q.toPowerSeries = ((1 : ℤˣ) : ℤ) := by
        simpa using hQ0
      set u := qIntNat d + PowerSeries.X ^ d * qFinTail rest
      set D := 1 + PowerSeries.X * qIntNat c * u
      have huQ' : u * Q'.toPowerSeries = U.toPowerSeries := by
        rw [show u * Q'.toPowerSeries = (qIntPoly d).toPowerSeries * Q'.toPowerSeries +
            PowerSeries.X ^ d * (qFinTail rest * Q'.toPowerSeries) by
          simp only [u, toPowerSeries_qIntPoly]; ring,
          ih, mul_assoc, PowerSeries.invOfUnit_mul _ 1 hQ'_c, mul_one]; simp [U]
      have hDQ' : D * Q'.toPowerSeries = Q.toPowerSeries := by
        rw [show D * Q'.toPowerSeries = Q'.toPowerSeries +
            PowerSeries.X * (qIntPoly c).toPowerSeries * (u * Q'.toPowerSeries) by
          rw [toPowerSeries_qIntPoly]; ring, huQ']; simp [Q]
      refine ps_eq_mul_invOfUnit hQ_c ?_
      rw [qFinTail_cons_cons, ← hDQ',
        show PowerSeries.X ^ c * u * PowerSeries.invOfUnit D 1 * (D * Q'.toPowerSeries) =
          PowerSeries.X ^ c * (u * Q'.toPowerSeries) * (PowerSeries.invOfUnit D 1 * D) by ring,
        huQ', PowerSeries.invOfUnit_mul D 1 (by simp [D]), mul_one]; simp [P]

private lemma exists_poly_qFract_rat (r : ℚ) :
    ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧ (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
      qFract (r : ℝ) = P.toPowerSeries * PowerSeries.invOfUnit Q.toPowerSeries 1 := by
  set z := Int.fract (r : ℝ)
  have hz : z ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hrat : ¬ Irrational z := fun hirr ↦
    hirr ⟨r - ⌊(r : ℝ)⌋, by rw [show z = (r : ℝ) - ⌊(r : ℝ)⌋ from rfl]; push_cast; rfl⟩
  rw [← qFract_fract (r : ℝ)]
  by_cases hz0 : z = 0
  · rw [show Int.fract (r : ℝ) = 0 from hz0, qFract_zero]
    exact ⟨0, 1, by simp, fun _ ↦ by simp,
      fun i ↦ by rw [Polynomial.coeff_one]; split_ifs <;> omega, by simp⟩
  · obtain ⟨_, _, hlpos, _, hqw⟩ :=
      qFract_eq_qFinTail_of_not_irrational ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), hz.2⟩ hrat
    change ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧ (∀ i, 0 ≤ P.coeff i) ∧
      (∀ i, 0 ≤ Q.coeff i) ∧ qFract z = P.toPowerSeries * PowerSeries.invOfUnit Q.toPowerSeries 1
    rw [hqw]; exact exists_poly_qFinTail hlpos

/-- Nonnegative rational fractional form (Section 2.1, items 1 & 2): for every `r : ℚ` with
`0 ≤ r`, `[r]_q = P(q) / Q(q)` for integer polynomials `P, Q ∈ ℤ[X]` with nonnegative coefficients
and `Q(0) = 1`. -/
theorem exists_poly_div_qReal_rat_nonneg {r : ℚ} (hr : 0 ≤ r) :
    ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧ (∀ i, 0 ≤ P.coeff i) ∧ (∀ i, 0 ≤ Q.coeff i) ∧
      IsUnit ((Q.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) ∧
      qReal (r : ℝ) = ((P.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) /
        ((Q.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) := by
  obtain ⟨P₀, Q, hQ0, hP₀nn, hQnn, hfract⟩ := exists_poly_qFract_rat r
  set m := ⌊(r : ℝ)⌋.toNat; set P : Polynomial ℤ := qIntPoly m * Q + Polynomial.X ^ m * P₀
  have hQ_const : PowerSeries.constantCoeff Q.toPowerSeries = ((1 : ℤˣ) : ℤ) := by
    simpa using hQ0
  refine ⟨P, Q, hQ0, fun i ↦ ?_, hQnn, isUnit_coe_ps (by simpa using hQ0), ?_⟩
  · rw [Polynomial.coeff_add]; exact add_nonneg (poly_mul_nonneg (coeff_qIntPoly_nonneg m) hQnn i)
      (poly_mul_nonneg (poly_X_pow_nonneg m) hP₀nn i)
  · have hps : qIntNat m + PowerSeries.X ^ m * qFract (Int.fract (r : ℝ)) =
        P.toPowerSeries * PowerSeries.invOfUnit Q.toPowerSeries 1 := by
      rw [qFract_fract, hfract, ← toPowerSeries_qIntPoly m]; refine ps_eq_mul_invOfUnit hQ_const ?_
      rw [add_mul, mul_assoc (PowerSeries.X ^ m), mul_assoc P₀.toPowerSeries,
        PowerSeries.invOfUnit_mul _ 1 hQ_const, mul_one]; simp [P]
    rw [qReal_of_nonneg (by exact_mod_cast hr), hps, PowerSeries.coe_mul,
      coe_powerSeries_invOfUnit hQ_const, div_eq_mul_inv]

/-- General rational fractional form (Section 2.1, item 1): for every `r : ℚ`,
`[r]_q = P(q) / Q(q)` for integer polynomials `P, Q ∈ ℤ[X]` with `Q` invertible in
`LaurentSeries ℤ`. -/
theorem exists_poly_div_qReal_rat (r : ℚ) :
    ∃ P Q : Polynomial ℤ, Q ≠ 0 ∧
      IsUnit ((Q.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) ∧
      qReal (r : ℝ) = ((P.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) /
        ((Q.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) := by
  by_cases hr : 0 ≤ r
  · obtain ⟨P, Q, hQ0, _, _, hQunit, hq⟩ := exists_poly_div_qReal_rat_nonneg hr
    exact ⟨P, Q, fun h0 ↦ by simp [h0] at hQ0, hQunit, hq⟩
  · push Not at hr
    have hfl_lt : ⌊(r : ℝ)⌋ < 0 := Int.floor_lt.mpr (by exact_mod_cast hr)
    set m : ℕ := (-⌊(r : ℝ)⌋).toNat; have hfl_eq : ⌊(r : ℝ)⌋ = -(m : ℤ) := by omega
    obtain ⟨P₀, Q₀, hQ₀0, _, _, hfract⟩ := exists_poly_qFract_rat r
    set P : Polynomial ℤ := -(qIntPoly m * Q₀) + P₀; set Q : Polynomial ℤ := Polynomial.X ^ m * Q₀
    have hQ₀_const : PowerSeries.constantCoeff Q₀.toPowerSeries = ((1 : ℤˣ) : ℤ) := by
      simpa using hQ₀0
    have hQ₀_unit := isUnit_coe_ps hQ₀_const
    have hQ_coe : ((Q.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) =
        qVar ^ (m : ℤ) * ((Q₀.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) := by
      have hX : ((Polynomial.X : Polynomial ℤ).toPowerSeries : LaurentSeries ℤ) = qVar := by
        simpa using coe_X_eq_qVar
      simp only [Q, Polynomial.coe_mul, Polynomial.coe_pow, PowerSeries.coe_mul,
        PowerSeries.coe_pow, hX, zpow_natCast]
    have hQ_unit := hQ_coe ▸ (isUnit_qVar_zpow (m : ℤ)).mul hQ₀_unit
    refine ⟨P, Q, fun h0 ↦ hQ_unit.ne_zero (by simp [h0]), hQ_unit, ?_⟩
    have hmul : qReal (r : ℝ) * ((Q.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) =
        ((P.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) := by
      rw [qReal_def, hfl_eq, qFract_fract, hfract, qIntZ_neg, qIntZ_natCast, hQ_coe,
        PowerSeries.coe_mul, coe_powerSeries_invOfUnit hQ₀_const]
      have hqm : qVar ^ (-(m : ℤ)) * qVar ^ (m : ℤ) = 1 := by
        rw [← qVar_zpow_add, neg_add_cancel, zpow_zero]
      have hP_coe : ((P.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) =
          -(qIntNat m : LaurentSeries ℤ) * ((Q₀.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ)
          + ((P₀.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) := by
        simp [P, toPowerSeries_qIntPoly]
      calc _ = -(qVar ^ (-(m : ℤ)) * qVar ^ (m : ℤ)) * (qIntNat m : LaurentSeries ℤ) *
              ((Q₀.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) +
            (qVar ^ (-(m : ℤ)) * qVar ^ (m : ℤ)) *
              ((P₀.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ) *
              (((Q₀.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ)⁻¹ *
                ((Q₀.toPowerSeries : PowerSeries ℤ) : LaurentSeries ℤ)) := by ring
        _ = _ := by rw [hqm, inv_mul_cancel_of_isUnit hQ₀_unit, hP_coe]; ring
    rw [div_eq_mul_inv, ← hmul, mul_assoc, mul_inv_cancel_of_isUnit hQ_unit, mul_one]

private lemma isUnit_coe_qTwoStep (c d : ℕ) (hd : 1 ≤ d) (t : PowerSeries ℤ) :
    IsUnit (qTwoStep c d t : LaurentSeries ℤ) := by
  have hd_ne : d ≠ 0 := by omega
  set u := qIntNat d + PowerSeries.X ^ d * t; set D := 1 + PowerSeries.X * qIntNat c * u
  rw [qTwoStep, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow, coe_X_eq_qVar,
    ← zpow_natCast, coe_powerSeries_invOfUnit (by simp [D] :
      PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ))]
  exact ((isUnit_qVar_zpow _).mul
    (isUnit_coe_ps (by simp [constantCoeff_qIntNat_of_pos hd, hd_ne]))).mul
    (isUnit_inv_of_isUnit (isUnit_coe_ps (by simp [D])))

private lemma isUnit_coe_qFract_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    IsUnit (qFract y : LaurentSeries ℤ) := by
  have hy_ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  rcases GenContFract.mem_Ico_cf_trichotomy hy_ico with ⟨hy0, _⟩ |
      ⟨n, hn1, hpos, hlast, _, hyeq⟩ | ⟨hirr, hall, _⟩
  · exact False.elim (hy.1.ne' hy0)
  · rw [qFract_of_canonical_rat hn1 hpos hlast hyeq]
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have hc1 : 1 ≤ GenContFract.cfDigit y 1 := hpos 1 le_rfl le_rfl
      rw [show cfPrefix y 1 = [GenContFract.cfDigit y 1] by simp [cfPrefix_def],
        qFinTail_singleton, PowerSeries.coe_mul, PowerSeries.coe_pow, coe_X_eq_qVar,
        ← zpow_natCast, coe_powerSeries_invOfUnit (constantCoeff_qIntNat_of_pos hc1)]
      exact (isUnit_qVar_zpow _).mul
        (isUnit_inv_of_isUnit (isUnit_coe_ps (constantCoeff_qIntNat_of_pos hc1)))
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [cfPrefix_succ_left, cfPrefix_succ_left, qFinTail_cons_cons]
      exact isUnit_coe_qTwoStep _ _
        (by rw [GenContFract.cfDigit_gaussMap y 0]; exact hpos 2 (by omega) (by omega)) _
  · rw [qFract_of_irrational_twoStep hy_ico hirr]
    exact isUnit_coe_qTwoStep _ _ (hall 2 (by omega)) _

/-- Every nonzero real number `x ≠ 0` deforms to a unit `[x]_q` in `LaurentSeries ℤ`. -/
theorem isUnit_qReal {x : ℝ} (hx : x ≠ 0) : IsUnit (qReal x) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hfl : ⌊x⌋ < 0 := Int.floor_lt.mpr (by simpa using hneg)
    set m : ℕ := (-⌊x⌋).toNat; have hm1 : 1 ≤ m := by omega
    have hfl_eq : ⌊x⌋ = -(m : ℤ) := by omega
    set F : PowerSeries ℤ := -qIntNat m + qFract (Int.fract x)
    rw [show qReal x = qVar ^ (-(m : ℤ)) * (F : LaurentSeries ℤ) by
      rw [qReal_def, hfl_eq, qIntZ_neg, qIntZ_natCast]
      simp only [F, PowerSeries.coe_add, PowerSeries.coe_neg]; ring]
    exact (isUnit_qVar_zpow _).mul
      (isUnit_coe_ps_neg (by simp [F, constantCoeff_qIntNat_of_pos hm1]))
  · exact False.elim (hx rfl)
  · by_cases hx1 : x < 1
    · rw [qReal_of_mem_Ico ⟨hpos.le, hx1⟩]; exact isUnit_coe_qFract_of_mem_Ioo ⟨hpos, hx1⟩
    · push Not at hx1; rw [qReal_of_nonneg hpos.le]
      have hm1 : 1 ≤ ⌊x⌋.toNat := by
        have : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx1); omega
      exact isUnit_coe_ps
        (by simp [constantCoeff_qIntNat_of_pos hm1, show ⌊x⌋.toNat ≠ 0 by omega])

@[simp, grind =] theorem qReal_eq_zero_iff {x : ℝ} : qReal x = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ by by_contra hne; exact (isUnit_qReal hne).ne_zero h0, fun hx ↦ hx ▸ qReal_zero⟩

/-- Two-step irrational unfolding of `qReal` in `LaurentSeries ℤ` (`\eqref{defq}`): for any
irrational `x : ℝ`, letting `y = Int.fract x` and `a₁ = cfDigit y 1`,
`[x]_q = [⌊x⌋]_q + q^{⌊x⌋} / ([a₁]_{q⁻¹} + q^{-a₁} / [(gaussMap y)⁻¹]_q)`. -/
theorem qReal_of_irrational_twoStep {x : ℝ} (hx : Irrational x) :
    let y := Int.fract x
    let a₁ := GenContFract.cfDigit y 1
    qReal x = qIntZ ⌊x⌋ + qVar ^ ⌊x⌋ /
      (QAnalogue.signedQInt qUnit⁻¹ a₁ +
        qVar ^ (-(a₁ : ℤ)) / qReal ((GenContFract.gaussMap y)⁻¹)) := by
  intro y a₁
  have hy_ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hirr_y : Irrational y := by rw [show y = x - ⌊x⌋ from rfl]; exact hx.sub_intCast ⌊x⌋
  set y₁ := GenContFract.gaussMap y; set y₂ := GenContFract.gaussMap y₁
  set a₂ := GenContFract.cfDigit y 2
  have ha₂ : 1 ≤ a₂ :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hy_ico).mp hirr_y 2 (by omega)
  have hy₁_ico := GenContFract.gaussMap_mem_Ico y; have hy₂_ico := GenContFract.gaussMap_mem_Ico y₁
  have hy₁_inv : y₁⁻¹ = (a₂ : ℝ) + y₂ := by
    rw [GenContFract.inv_eq_gaussDigit_add_gaussMap y₁]
    have h0 := GenContFract.cfDigit_succ_cast_real hy₁_ico 0
    rw [Function.iterate_zero_apply, GenContFract.cfDigit_gaussMap y 0] at h0; rw [← h0]
  set u : PowerSeries ℤ := qIntNat a₂ + PowerSeries.X ^ a₂ * qFract y₂
  have hqr_y₁_inv : qReal (y₁⁻¹) = (u : LaurentSeries ℤ) := by
    rw [hy₁_inv, qReal_def, show (a₂ : ℝ) + y₂ = ((a₂ : ℤ) : ℝ) + y₂ by simp,
      Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hy₂_ico, add_zero,
      Int.fract_intCast_add, Int.fract_eq_self.mpr hy₂_ico, qIntZ_natCast,
      PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_pow, coe_X_eq_qVar, zpow_natCast]
  have hu_unit := isUnit_coe_ps (by simp [u, constantCoeff_qIntNat_of_pos ha₂,
    show a₂ ≠ 0 by omega] : PowerSeries.constantCoeff u = 1)
  set D : PowerSeries ℤ := 1 + PowerSeries.X * qIntNat a₁ * u
  have hD_const : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [D]
  have hmul : (QAnalogue.signedQInt qUnit⁻¹ a₁ + qVar ^ (-(a₁ : ℤ)) / (u : LaurentSeries ℤ)) *
      (qFract y : LaurentSeries ℤ) = 1 := by
    rw [qFract_of_irrational_twoStep hy_ico hirr_y, signedQInt_qUnit_inv, qIntZ_natCast,
      div_eq_mul_inv, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow,
      coe_X_eq_qVar, ← zpow_natCast]
    have hq1 : qVar ^ (1 - (a₁ : ℤ)) * qVar ^ (a₁ : ℤ) = qVar := by
      rw [← qVar_zpow_add, show (1 - (a₁ : ℤ)) + (a₁ : ℤ) = 1 by omega, zpow_one]
    have hq2 : qVar ^ (-(a₁ : ℤ)) * qVar ^ (a₁ : ℤ) = 1 := by
      rw [← qVar_zpow_add, neg_add_cancel, zpow_zero]
    have hD_coe : (D : LaurentSeries ℤ) =
        qVar * (qIntNat a₁ : LaurentSeries ℤ) * (u : LaurentSeries ℤ) + 1 := by
      rw [show D = 1 + PowerSeries.X * qIntNat a₁ * u from rfl, PowerSeries.coe_add,
        PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_mul, coe_X_eq_qVar, add_comm]
    calc (qVar ^ (1 - (a₁ : ℤ)) * (qIntNat a₁ : LaurentSeries ℤ) +
          qVar ^ (-(a₁ : ℤ)) * (u : LaurentSeries ℤ)⁻¹) *
          (qVar ^ (a₁ : ℤ) * (u : LaurentSeries ℤ) *
            ((PowerSeries.invOfUnit D 1 : PowerSeries ℤ) : LaurentSeries ℤ))
        = ((qVar ^ (1 - (a₁ : ℤ)) * qVar ^ (a₁ : ℤ)) * (qIntNat a₁ : LaurentSeries ℤ) *
            (u : LaurentSeries ℤ) + (qVar ^ (-(a₁ : ℤ)) * qVar ^ (a₁ : ℤ)) *
            ((u : LaurentSeries ℤ)⁻¹ * (u : LaurentSeries ℤ))) *
            ((PowerSeries.invOfUnit D 1 : PowerSeries ℤ) : LaurentSeries ℤ) := by ring
      _ = (D : LaurentSeries ℤ) *
            ((PowerSeries.invOfUnit D 1 : PowerSeries ℤ) : LaurentSeries ℤ) := by
          rw [hq1, hq2, inv_mul_cancel_of_isUnit hu_unit, mul_one, hD_coe]
      _ = 1 := by rw [← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit D 1 hD_const,
          PowerSeries.coe_one]
  rw [qReal_def, hqr_y₁_inv, div_eq_mul_inv, (inv_eq_of_mul_eq_one hmul).symm]

/-! ### `PSL(2, ℤ)` symmetries: `[x + 1]_q`, `[x + k]_q`, and `[-1 / x]_q` -/

/-- Translation equivariance (`\eqref{inv1}`): `[x + 1]_q = q [x]_q + 1` for all `x : ℝ`. -/
theorem qReal_add_one (x : ℝ) : qReal (x + 1) = qVar * qReal x + 1 := by
  rw [qReal_def, qReal_def, Int.floor_add_one, Int.fract_add_one, qIntZ_add_one, qVar_zpow_add,
    zpow_one]; ring

/-- Integer-shift equivariance (`[x + k]_q = q^k [x]_q + [k]_q`) for all `x : ℝ` and `k : ℤ`. -/
theorem qReal_add_int (x : ℝ) (k : ℤ) : qReal (x + (k : ℝ)) = qVar ^ k * qReal x + qIntZ k := by
  rw [qReal_def, qReal_def, Int.floor_add_intCast, Int.fract_add_intCast, add_comm ⌊x⌋ k,
    qIntZ_add, qVar_zpow_add]; ring

private lemma coe_one_add_X_mul (V : PowerSeries ℤ) :
    ((1 + PowerSeries.X * V : PowerSeries ℤ) : LaurentSeries ℤ) =
      1 + qVar * (V : LaurentSeries ℤ) := by
  simp only [PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_mul, coe_X_eq_qVar]

private lemma isUnit_one_add_qVar_mul (V : PowerSeries ℤ) :
    IsUnit (1 + qVar * (V : LaurentSeries ℤ)) := by
  rw [← coe_one_add_X_mul]
  exact isUnit_coe_ps (by simp : PowerSeries.constantCoeff (1 + PowerSeries.X * V) = 1)

private lemma coe_X_mul_invOfUnit (V : PowerSeries ℤ) :
    ((PowerSeries.X * V * PowerSeries.invOfUnit (1 + PowerSeries.X * V) 1 : PowerSeries ℤ) :
      LaurentSeries ℤ) =
      qVar * (V : LaurentSeries ℤ) * (1 + qVar * (V : LaurentSeries ℤ))⁻¹ := by
  rw [PowerSeries.coe_mul, PowerSeries.coe_mul, coe_X_eq_qVar,
    coe_powerSeries_invOfUnit (by simp :
      PowerSeries.constantCoeff (1 + PowerSeries.X * V) = ((1 : ℤˣ) : ℤ)), coe_one_add_X_mul]

private lemma neg_inv_qVar_mul_one_add (V : PowerSeries ℤ) :
    -(qVar * (1 + qVar * (V : LaurentSeries ℤ)))⁻¹ =
      qIntZ (-1) + qVar ^ (-1 : ℤ) * (qVar * (V : LaurentSeries ℤ) *
        (1 + qVar * (V : LaurentSeries ℤ))⁻¹) := by
  have hV := laurentToRat_ne_zero_of_isUnit (isUnit_one_add_qVar_mul V)
  have hq := laurentToRat_ne_zero_of_isUnit isUnit_qVar
  apply laurentToRat_injective; rw [qIntZ_neg_one, qVar_zpow_neg, zpow_one]
  simp only [map_add, map_neg, map_one, map_mul, laurentToRat_inv_of_isUnit isUnit_qVar,
    laurentToRat_inv_of_isUnit (isUnit_one_add_qVar_mul V),
    laurentToRat_inv_of_isUnit (isUnit_qVar.mul (isUnit_one_add_qVar_mul V))] at hV hq ⊢
  field_simp [hq, hV]; ring

private lemma qReal_neg_inv_of_gaussBranch (c : ℕ) (hc : 1 ≤ c) {w : ℝ}
    (hw : w ∈ Set.Ico (0 : ℝ) 1) (hcw : 2 ≤ c ∨ w ≠ 0) :
    let x := GenContFract.gaussBranch (c : ℝ) w
    qReal (-x⁻¹) = -(qVar * qReal x)⁻¹ := by
  intro x; have hx_ico := gaussBranch_mem_Ico hc hw hcw
  by_cases hw0 : w = 0
  · have hneg : -x⁻¹ = ((-(c : ℤ) : ℤ) : ℝ) := by
      dsimp [x]; rw [GenContFract.gaussBranch_eq_inv, hw0, add_zero, inv_inv]; push_cast; ring
    have hqx : qReal x = (qFinTail [c] : LaurentSeries ℤ) := by
      rw [qReal_of_mem_Ico hx_ico, qFract_gaussBranch hc hw hcw]; simp [hw0]
    rw [hneg, qReal_intCast, hqx, qIntZ_neg, qIntZ_natCast, qFinTail_singleton,
      PowerSeries.coe_mul, PowerSeries.coe_pow, coe_X_eq_qVar, ← zpow_natCast,
      coe_powerSeries_invOfUnit (constantCoeff_qIntNat_of_pos hc)]
    symm; rw [neg_inj]; apply inv_eq_of_mul_eq_one
    have hqp : qVar * qVar ^ ((c - 1 : ℕ) : ℤ) * qVar ^ (-(c : ℤ)) = 1 := by
      conv_lhs => lhs; lhs; rw [← zpow_one qVar]
      rw [← qVar_zpow_add, ← qVar_zpow_add,
        show (1 : ℤ) + ((c - 1 : ℕ) : ℤ) + -(c : ℤ) = 0 by omega, zpow_zero]
    rw [show qVar * (qVar ^ ((c - 1 : ℕ) : ℤ) * (qIntNat c : LaurentSeries ℤ)⁻¹) *
        (qVar ^ (-(c : ℤ)) * (qIntNat c : LaurentSeries ℤ)) =
        (qVar * qVar ^ ((c - 1 : ℕ) : ℤ) * qVar ^ (-(c : ℤ))) *
        ((qIntNat c : LaurentSeries ℤ)⁻¹ * (qIntNat c : LaurentSeries ℤ)) by ring,
      hqp, inv_mul_cancel_of_isUnit (isUnit_coe_ps (constantCoeff_qIntNat_of_pos hc)), mul_one]
  · set b := GenContFract.cfDigit w 1; set u := GenContFract.gaussMap w
    obtain ⟨hb, hu_ico, hbu⟩ := gaussBranch_tail_pos_of_mem_Ico hw hw0
    set V : PowerSeries ℤ := qIntNat (b - 1) + PowerSeries.X ^ (b - 1) * qFract u
    have hV_split : 1 + PowerSeries.X * V = qIntNat b + PowerSeries.X ^ b * qFract u := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, qIntNat_succ', pow_succ']
      simp only [V]; ring
    have h1V_unit := isUnit_one_add_qVar_mul V
    have hD_ps : PowerSeries.constantCoeff
        (1 + PowerSeries.X * qIntNat c * (1 + PowerSeries.X * V)) = ((1 : ℤˣ) : ℤ) := by simp
    have hD_unit : IsUnit (1 + qVar * (qIntNat c : LaurentSeries ℤ) *
        (1 + qVar * (V : LaurentSeries ℤ))) := by
      convert isUnit_coe_ps hD_ps using 1; simp only [PowerSeries.coe_add, PowerSeries.coe_one,
        PowerSeries.coe_mul, coe_X_eq_qVar]
    have hqx : (qFract x : LaurentSeries ℤ) =
        qVar ^ (c : ℤ) * (1 + qVar * (V : LaurentSeries ℤ)) *
        (1 + qVar * (qIntNat c : LaurentSeries ℤ) * (1 + qVar * (V : LaurentSeries ℤ)))⁻¹ := by
      dsimp [x]; rw [qFract_gaussBranch hc hw hcw]; simp only [hw0, ↓reduceIte]
      change ((qTwoStep c b (qFract u) : PowerSeries ℤ) : LaurentSeries ℤ) = _
      rw [qTwoStep, ← hV_split, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow,
        coe_X_eq_qVar, zpow_natCast, coe_powerSeries_invOfUnit hD_ps, coe_one_add_X_mul]
      simp only [PowerSeries.coe_add, PowerSeries.coe_one, PowerSeries.coe_mul, coe_X_eq_qVar]
    have h1mw_ico : 1 - w ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by linarith [hw.2], by linarith [lt_of_le_of_ne hw.1 (Ne.symm hw0)]⟩
    have hq1mw : (qFract (1 - w) : LaurentSeries ℤ) =
        qVar * (V : LaurentSeries ℤ) * (1 + qVar * (V : LaurentSeries ℤ))⁻¹ := by
      have h1 := qFract_one_sub_gaussBranch hb hu_ico hbu
      rw [← eq_gaussBranch_cfDigit_one hw hw0] at h1; rw [h1]; exact coe_X_mul_invOfUnit V
    have hneg_eq : -x⁻¹ = ((-(c + 1 : ℤ) : ℤ) : ℝ) + (1 - w) := by
      dsimp [x]; rw [GenContFract.gaussBranch_eq_inv, inv_inv]; push_cast; ring
    have h_inv_id : -(qVar * (qVar ^ (c : ℤ) * (1 + qVar * (V : LaurentSeries ℤ)) *
          (1 + qVar * (qIntNat c : LaurentSeries ℤ) *
            (1 + qVar * (V : LaurentSeries ℤ)))⁻¹))⁻¹ =
        qIntZ (-(c + 1 : ℤ)) + qVar ^ (-(c + 1 : ℤ)) * (qVar * (V : LaurentSeries ℤ) *
          (1 + qVar * (V : LaurentSeries ℤ))⁻¹) := by
      have hqunit := isUnit_qVar.mul
        (((isUnit_qVar_zpow (c : ℤ)).mul h1V_unit).mul (isUnit_inv_of_isUnit hD_unit))
      apply laurentToRat_injective
      have hV := laurentToRat_ne_zero_of_isUnit h1V_unit
      have hD := laurentToRat_ne_zero_of_isUnit hD_unit
      have hq := laurentToRat_ne_zero_of_isUnit isUnit_qVar
      have hqc := laurentToRat_ne_zero_of_isUnit (isUnit_qVar_zpow (c : ℤ))
      have hnat_c1 : (c : ℤ) + 1 = ((c + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [show qIntZ (-(c + 1 : ℤ)) =
          -(qVar ^ (-(c + 1 : ℤ)) * (1 + qVar * (qIntNat c : LaurentSeries ℤ))) by
        rw [qIntZ_neg, hnat_c1, qIntZ_natCast, qIntNat_succ', PowerSeries.coe_add,
          PowerSeries.coe_one, PowerSeries.coe_mul, coe_X_eq_qVar, ← hnat_c1]]
      simp only [map_neg, map_add, map_one, map_mul,
        laurentToRat_inv_of_isUnit hqunit, laurentToRat_inv_of_isUnit hD_unit,
        laurentToRat_inv_of_isUnit h1V_unit, laurentToRat_zpow_of_isUnit isUnit_qVar] at hV hD ⊢
      rw [show (laurentToRat qVar) ^ (-(c + 1 : ℤ)) =
          ((laurentToRat qVar) * (laurentToRat qVar) ^ (c : ℤ))⁻¹ by
        rw [zpow_neg, zpow_add₀ hq, zpow_one, mul_comm]]
      field_simp [hq, hqc, hV, hD]; ring
    rw [qReal_of_mem_Ico hx_ico, hneg_eq, qReal_def, Int.floor_intCast_add,
      Int.floor_eq_zero_iff.mpr h1mw_ico, add_zero, Int.fract_intCast_add,
      Int.fract_eq_self.mpr h1mw_ico, hqx, hq1mw, ← h_inv_id]

/-- Modular inversion equivariance (`\eqref{inv2}`): `[-1 / x]_q = -1 / (q [x]_q)` for all
nonzero `x : ℝ`. -/
theorem qReal_neg_inv {x : ℝ} (hx : x ≠ 0) : qReal (-x⁻¹) = -(qVar * qReal x)⁻¹ := by
  have hpos_case : ∀ {y : ℝ}, 0 < y → qReal (-y⁻¹) = -(qVar * qReal y)⁻¹ := by
    intro y hy
    rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hy_ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.le, hy1⟩
      obtain ⟨hc1, hw_ico, hcw⟩ := gaussBranch_tail_pos_of_mem_Ico hy_ico hy.ne'
      have hy_br := eq_gaussBranch_cfDigit_one hy_ico hy.ne'
      conv_lhs => rw [hy_br]
      conv_rhs => rw [hy_br]
      exact qReal_neg_inv_of_gaussBranch _ hc1 hw_ico hcw
    · rw [inv_one, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, qReal_intCast, qReal_one,
        mul_one, qIntZ_neg_one]
    · set a₀ : ℕ := ⌊y⌋.toNat
      have ha₀ : 1 ≤ a₀ := by
        have : (1 : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast hy1.le); omega
      set u : ℝ := Int.fract y
      have hu_ico : u ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
      have hy_eq : y = (a₀ : ℝ) + u := by
        have hfl : ⌊y⌋ = (a₀ : ℤ) := by have := Int.floor_nonneg.mpr hy.le; omega
        simpa [u, hfl] using (Int.floor_add_fract y).symm
      have hau : 2 ≤ a₀ ∨ u ≠ 0 := by
        by_cases hu0 : u = 0 <;> [left; exact Or.inr hu0]
        by_contra hlt; have ha1 : a₀ = 1 := by omega
        rw [ha1, hu0, Nat.cast_one, add_zero] at hy_eq; linarith
      have hy_inv_br : y⁻¹ = GenContFract.gaussBranch (a₀ : ℝ) u := by
        rw [GenContFract.gaussBranch_eq_inv, hy_eq]
      have hneg_eq : -y⁻¹ = ((-1 : ℤ) : ℝ) + (1 - GenContFract.gaussBranch (a₀ : ℝ) u) := by
        rw [hy_inv_br]; push_cast; ring
      have h1m_ico : 1 - GenContFract.gaussBranch (a₀ : ℝ) u ∈ Set.Ico (0 : ℝ) 1 := by
        rw [← hy_inv_br]
        exact ⟨by linarith [inv_lt_one_of_one_lt₀ hy1], by linarith [inv_pos.mpr hy]⟩
      set V : PowerSeries ℤ := qIntNat (a₀ - 1) + PowerSeries.X ^ (a₀ - 1) * qFract u
      have h1V_coe : (1 + qVar * (V : LaurentSeries ℤ)) = qReal y := by
        have hqy : qReal y = (qIntNat a₀ : LaurentSeries ℤ) + qVar ^ (a₀ : ℤ) *
            (qFract u : LaurentSeries ℤ) := by
          rw [hy_eq, show (a₀ : ℝ) + u = ((a₀ : ℤ) : ℝ) + u by simp, qReal_def,
            Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hu_ico, add_zero,
            Int.fract_intCast_add, Int.fract_eq_self.mpr hu_ico, qIntZ_natCast]
        rw [hqy]; conv_rhs => rw [show a₀ = (a₀ - 1) + 1 by omega, qIntNat_succ', Nat.cast_add,
          Nat.cast_one, qVar_zpow_add, zpow_one, PowerSeries.coe_add, PowerSeries.coe_one,
          PowerSeries.coe_mul, coe_X_eq_qVar]
        simp only [V, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_pow,
          coe_X_eq_qVar, zpow_natCast]; ring
      rw [hneg_eq, qReal_def, Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h1m_ico, add_zero,
        Int.fract_intCast_add, Int.fract_eq_self.mpr h1m_ico, qFract_one_sub_gaussBranch ha₀
        hu_ico hau, coe_X_mul_invOfUnit V, ← h1V_coe]
      exact (neg_inv_qVar_mul_one_add V).symm
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · set y := -x⁻¹; have hy : 0 < y := neg_pos.mpr (inv_neg''.mpr hxneg)
    have hy_eq : qReal x = -(qVar * qReal y)⁻¹ := by
      simpa [y, inv_neg, inv_inv, neg_neg] using hpos_case hy
    apply laurentToRat_injective
    rw [map_neg, laurentToRat_inv_of_isUnit (isUnit_qVar.mul (isUnit_qReal hx)), map_mul, hy_eq,
      map_neg, laurentToRat_inv_of_isUnit (isUnit_qVar.mul (isUnit_qReal hy.ne')), map_mul]
    field_simp [laurentToRat_ne_zero_of_isUnit isUnit_qVar,
      laurentToRat_ne_zero_of_isUnit (isUnit_qReal hy.ne')]
  · exact False.elim (hx rfl)
  · exact hpos_case hxpos

end Papers.arxiv_2604_19898
