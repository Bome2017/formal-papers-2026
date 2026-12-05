module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity
public import Papers.arxiv_2606_08009.RegularityBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Regularity Lower Bounds and Counterexamples to Unqualified Formulas in `arXiv:2606.08009`

Over `MvPolynomial V k`, this module establishes the minimal-generator Castelnuovo–Mumford
regularity lower bound for arbitrary monomial ideals and proves three concrete counterexamples
documenting source discrepancies in `arXiv:2606.08009`:

1. **Eq. `\label{regularity dominant}` literal index slip (`Fin 3`)**: `I = (x₀² x₁, x₂²)` in
   `ℚ[x₀, x₁, x₂]` (`q = 2`, `n = 3`) is dominant with `polyReg I = 4`, refuting the literal
   `q`-indexed sum `\sum_{i=1}^q a_i - q + 1 = (2 + 1) - 2 + 1 = 2`.
2. **Branch 1 counterexample to literal Theorem 1.14 / Proposition 1.17 (`Fin 11`)**:
   `branch1Ideal ℚ` (`q = 3`, `s = 2`, extra generator `u₃ = x₀² x₅²`) satisfies Branch 1 of
   Remark 1.13, has `reg(R/I) = 8` and `reg(I) = 9`, while its integral
   closure has minimal generator `g` of degree `11`, giving `11 ≤ reg(Ī)` and `10 ≤ reg(R/Ī)`.
3. **Branch 2 counterexample to literal Theorem 1.14 / Proposition 1.17 (`Fin 10`)**:
   `branch2Ideal ℚ` (`q = 2`, `s = 2`, extra generator `u₂ = x₀² x₁ x₅ x₆²`) fails Branch 1 and
   satisfies Branch 2 of Remark 1.13, has `reg(R/I) = 9` and `reg(I) = 10`,
   while its integral closure has minimal generator `g` of degree `12`, giving `12 ≤ reg(Ī)` and
   `11 ≤ reg(R/Ī)`.

## Main declarations

- `Papers.arxiv_2606_08009.mem_minimalMonomialExponents_notMem_idealOfVars_mul`,
  `Papers.arxiv_2606_08009.le_polyReg_ofIdealObj_of_mem_minimalMonomialExponents`,
  `Papers.arxiv_2606_08009.le_polyReg_quotientIdealObj_of_mem_minimalMonomialExponents`:
  minimal-generator regularity lower bounds for monomial ideals and their quotients.
- `Papers.arxiv_2606_08009.dominantIndexSlipTuple`,
  `Papers.arxiv_2606_08009.dominantIndexSlipIdeal`,
  `Papers.arxiv_2606_08009.dominant_reg_literal_index_counterexample`: counterexample to the
  literal index bound `i ≤ q` in eq. `\label{regularity dominant}`.
- `Papers.arxiv_2606_08009.branch1Tuple`, `Papers.arxiv_2606_08009.branch1Ideal`,
  `Papers.arxiv_2606_08009.isACIGeneratorTuple_branch1`,
  `Papers.arxiv_2606_08009.theorem114_branch1_counterexample`: Branch 1 counterexample to
  literal Theorem 1.14 and Proposition 1.17.
- `Papers.arxiv_2606_08009.branch2Tuple`, `Papers.arxiv_2606_08009.branch2Ideal`,
  `Papers.arxiv_2606_08009.isACIGeneratorTuple_branch2`,
  `Papers.arxiv_2606_08009.theorem114_branch2_counterexample`: Branch 2 counterexample to
  literal Theorem 1.14 and Proposition 1.17.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1):
- Eq. `\label{regularity dominant}` (line 145): `dominant_reg_literal_index_counterexample`.
- Remark 1.13 (`\label{remark1.13}`, lines 297–304), Theorem 1.14 (`\label{th1.14}`, lines
  306–334), and Proposition 1.17 (lines 366–376): `theorem114_branch1_counterexample`,
  `theorem114_branch2_counterexample`.

## Formalization Notes

In `Manuscript.tex` (`arXiv:2606.08009`):
- Eq. `\label{regularity dominant}` (line 145) writes `\sum_{i=1}^q a_i - q + 1` instead of
  summing over all `n` variables (`dominant_reg_literal_index_counterexample`).
- Theorem 1.14 (`\label{th1.14}`, lines 306–334) and Proposition 1.17 (lines 366–376) fail under
  both branches of Remark 1.13 when `u_{q+1}` is not squarefree, as
  witnessed by `theorem114_branch1_counterexample` and `theorem114_branch2_counterexample`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators

section MinimalGeneratorLowerBound

universe u

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Every minimal monomial generator `monomial b 1` of a monomial ideal `J` lies outside
`TauCeti.idealOfVars V k * J`. -/
theorem mem_minimalMonomialExponents_notMem_idealOfVars_mul {V k : Type*} [CommRing k]
    [Nontrivial k] {J : Ideal (MvPolynomial V k)} (hJ : MvPolynomial.IsMonomialIdeal J)
    {b : V →₀ ℕ} (hb : b ∈ MvPolynomial.minimalMonomialExponents J) :
    MvPolynomial.monomial b (1 : k) ∉ TauCeti.idealOfVars V k * J := by
  classical
  intro hmem
  have hsub : ∀ d ∈ (MvPolynomial.monomial b (1 : k)).support,
      ∃ b' ∈ MvPolynomial.monomialUpperSet J, b' < d := by
    refine Submodule.mul_induction_on hmem ?_ ?_
    · intro x hx y hy d hd
      obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul x y hd)
      have hx0 : x.coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq]
        clear hd α hα β hβ y hy
        induction hx using Submodule.span_induction with
        | mem z hz => obtain ⟨v, rfl⟩ := hz; simp
        | zero => simp
        | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul c _ _ h => rw [smul_eq_mul, map_mul, h, mul_zero]
      have hα_ne : α ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hα (h0 ▸ hx0)
      refine ⟨β, MvPolynomial.mem_monomialUpperSet_iff.mpr (hJ.mem_iff.mp hy β hβ),
        lt_of_le_of_ne le_add_self fun heq ↦ hα_ne ?_⟩
      ext v
      have hv := congrArg (fun f : V →₀ ℕ ↦ f v) heq
      simp only [Finsupp.add_apply] at hv
      rw [Finsupp.zero_apply]
      omega
    · intro f₁ f₂ hf₁ hf₂ d hd
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
      · exact hf₁ d h1
      · exact hf₂ d h2
  have hb_supp : b ∈ (MvPolynomial.monomial b (1 : k)).support := by
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
  obtain ⟨b', hb'_mem, hb'_lt⟩ := hsub b hb_supp
  exact hb'_lt.ne (hb.eq_of_le hb'_mem hb'_lt.le)

/-- **Minimal-generator regularity lower bound (ideal):** if `b ∈ minimalMonomialExponents J`, then
`((b.degree : ℤ) : WithBot ℤ) ≤ polyReg J`. -/
theorem le_polyReg_ofIdealObj_of_mem_minimalMonomialExponents {V k : Type u} [Field k] [Finite V]
    {J : Ideal (MvPolynomial V k)} (hJ : MvPolynomial.IsMonomialIdeal J)
    {b : V →₀ ℕ} (hb : b ∈ MvPolynomial.minimalMonomialExponents J) :
    ((b.degree : ℤ) : WithBot ℤ) ≤
      TauCeti.polyReg (TauCeti.ofIdealObj V k J
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJ)) := by
  let hJ_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJ
  simpa only [Int.cast_natCast] using Ideal.le_polyReg_ofIdealObj_of_notMem_mul hJ_hom
    (MvPolynomial.mem_monomialUpperSet_iff.mp hb.prop)
    (TauCeti.monomial_mem_mvPolynomialGrade V k b 1)
    (mem_minimalMonomialExponents_notMem_idealOfVars_mul hJ hb)

/-- **Minimal-generator regularity lower bound (quotient):** if `J ≠ ⊤` and
`b ∈ minimalMonomialExponents J`, then `((b.degree : ℤ) - 1 : WithBot ℤ) ≤ polyReg (R / J)`. -/
theorem le_polyReg_quotientIdealObj_of_mem_minimalMonomialExponents {V k : Type u} [Field k]
    [Finite V] {J : Ideal (MvPolynomial V k)} (hJ : MvPolynomial.IsMonomialIdeal J)
    (hJ_top : J ≠ ⊤) {b : V →₀ ℕ} (hb : b ∈ MvPolynomial.minimalMonomialExponents J) :
    (((b.degree : ℤ) - 1 : ℤ) : WithBot ℤ) ≤
      TauCeti.polyReg (TauCeti.quotientIdealObj V k J
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJ)) := by
  let hJ_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hJ
  have hJ_bot : J ≠ ⊥ := fun hbot ↦ by
    have hmem : MvPolynomial.monomial b (1 : k) ∈ (⊥ : Ideal (MvPolynomial V k)) :=
      hbot ▸ MvPolynomial.mem_monomialUpperSet_iff.mp hb.prop
    rw [Ideal.mem_bot] at hmem
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp hmem)
  let _ : Module.Finite (MvPolynomial V k) (TauCeti.quotientIdealObj V k J hJ_hom) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ J))
  have hge := le_polyReg_ofIdealObj_of_mem_minimalMonomialExponents hJ hb
  rw [← TauCeti.polyReg_quotientIdealObj_add_one hJ_hom hJ_bot hJ_top] at hge
  cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj V k J hJ_hom) with
  | bot =>
      rw [hq, WithBot.bot_add] at hge
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (b.degree : ℤ)) hge)
  | coe z =>
      rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at hge
      exact WithBot.coe_le_coe.mpr (by omega)

end MinimalGeneratorLowerBound

section CommonFinHelpers

private lemma degree_equivFunOnFinite_symm_nat {n : ℕ} (f : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm f).degree = ∑ i : Fin n, f i := by
  simp [Finsupp.degree_eq_sum]

private lemma degree_sub_monomialGcd_equivFunOnFinite_symm {n : ℕ} (f g : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm f -
      monomialGcd (Finsupp.equivFunOnFinite.symm f)
        (Finsupp.equivFunOnFinite.symm g)).degree =
      ∑ i : Fin n, (f i - min (f i) (g i)) := by
  simp [Finsupp.degree_eq_sum, monomialGcd_apply]

private lemma finset_sup_apply_fin {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n →₀ ℕ)
    (v : Fin n) : (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma vec_ne_at {n : ℕ} {a b : Fin n →₀ ℕ} (x : Fin n) (h : a x ≠ b x) : a ≠ b :=
  fun heq ↦ h (congrArg (fun f : Fin n →₀ ℕ ↦ f x) heq)

private lemma vec_not_le_at {n : ℕ} {a b : Fin n →₀ ℕ} (x : Fin n) (h : b x < a x) : ¬ (a ≤ b) :=
  fun hab ↦ Nat.not_le_of_gt h (hab x)

private lemma disjoint_support_at {n : ℕ} {a b : Fin n →₀ ℕ} (h : ∀ x : Fin n, a x = 0 ∨ b x = 0) :
    Disjoint a.support b.support :=
  Finset.disjoint_left.mpr fun x hxa hxb ↦
    (h x).elim (Finsupp.mem_support_iff.mp hxa) (Finsupp.mem_support_iff.mp hxb)

private lemma nat_le_of_sub_one_lt_rat {m n : ℕ} {q : ℚ} (hq : q ≤ (n : ℚ))
    (hm : m = 0 ∨ ((m - 1 : ℕ) : ℚ) < q) : m ≤ n := by
  rcases hm with rfl | hlt
  · exact Nat.zero_le n
  · have : m - 1 < n := Nat.cast_lt.mp (hlt.trans_le hq)
    omega

private lemma isACIGeneratorTuple_of_witnesses {V : Type*} (k : Type*) [CommRing k] [Nontrivial k]
    {I : Ideal (MvPolynomial V k)} {q : ℕ} (hq : 0 < q) {u : Fin (q + 1) → V →₀ ℕ}
    (hspan : I = Ideal.span (Set.range fun r : Fin (q + 1) ↦ MvPolynomial.monomial (u r) (1 : k)))
    (hu0 : ∀ i : Fin q, u i.castSucc ≠ 0)
    (hdisj : Pairwise fun i j : Fin q ↦ Disjoint (u i.castSucc).support (u j.castSucc).support)
    (hlast_nle : ∀ i : Fin q, ¬ (u (Fin.last q) ≤ u i.castSucc))
    (hcast_nle : ∀ i : Fin q, ¬ (u i.castSucc ≤ u (Fin.last q))) :
    IsACIGeneratorTuple k I u := by
  have himg : (Set.range fun r : Fin (q + 1) ↦ MvPolynomial.monomial (u r) (1 : k)) =
      (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range u := by ext p; simp
  have hI : MvPolynomial.IsMonomialIdeal I := by
    rw [hspan, himg]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) _
  have hcast_inj : Function.Injective (u ∘ Fin.castSucc) :=
    injective_of_ne_zero_of_pairwise_disjoint_support (u := u ∘ Fin.castSucc) hu0 hdisj
  have hcast_anti : IsAntichain (· ≤ ·) (Set.range (u ∘ Fin.castSucc)) :=
    isAntichain_range_of_ne_zero_of_pairwise_disjoint_support (u := u ∘ Fin.castSucc) hu0 hdisj
  have hinj : Function.Injective u := fun a b hab ↦ by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact congrArg Fin.castSucc (hcast_inj hab)
    · exact False.elim (hlast_nle i hab.symm.le)
    · exact False.elim (hlast_nle j hab.le)
    · rfl
  have hanti : IsAntichain (· ≤ ·) (Set.range u) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact hcast_anti (Set.mem_range_self i) (Set.mem_range_self j) hne hle
    · exact hcast_nle i hle
    · exact hlast_nle j hle
    · exact hne rfl
  have hrange : Set.range u = MvPolynomial.minimalMonomialExponents I :=
    (hI.eq_minimalMonomialExponents_iff (B := Set.range u)).mpr
      ⟨hanti, hspan.trans (congrArg Ideal.span himg)⟩
  exact IsACIGeneratorTuple.of_pos hq hI hinj hrange
    (isRegular_monomial_ofFn_iff.mpr ⟨hu0, hdisj⟩)

end CommonFinHelpers

section DominantLiteralIndexCounterexample

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Exponent tuple `(![2, 1, 0], ![0, 0, 2])` in `Fin 3 →₀ ℕ` for the dominant index-slip
counterexample. -/
noncomputable def dominantIndexSlipTuple : Fin 2 → Fin 3 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![2, 1, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 2]]

lemma dominantIndexSlipTuple_def :
    dominantIndexSlipTuple =
      ![Finsupp.equivFunOnFinite.symm ![2, 1, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 2]] := by
  unfold dominantIndexSlipTuple; rfl

/-- Three-variable dominant monomial ideal `(x₀² x₁, x₂²)` in `MvPolynomial (Fin 3) k`. -/
noncomputable def dominantIndexSlipIdeal (k : Type*) [CommSemiring k] :
    Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1, MvPolynomial.X 2 ^ 2}

lemma dominantIndexSlipIdeal_def (k : Type*) [CommSemiring k] :
    dominantIndexSlipIdeal k =
      Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1, MvPolynomial.X 2 ^ 2} := by
  unfold dominantIndexSlipIdeal; rfl

private lemma dominantIndexSlipIdeal_eq_span_range (k : Type*) [CommSemiring k] :
    dominantIndexSlipIdeal k = Ideal.span
      (Set.range fun r : Fin 2 ↦ MvPolynomial.monomial (dominantIndexSlipTuple r) (1 : k)) := by
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) ^ 2 * MvPolynomial.X 1 =
      MvPolynomial.monomial (dominantIndexSlipTuple 0) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [dominantIndexSlipTuple])
  have h1 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ^ 2 =
      MvPolynomial.monomial (dominantIndexSlipTuple 1) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [dominantIndexSlipTuple])
  rw [dominantIndexSlipIdeal_def, h0, h1]
  congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]

/-- **Counterexample to literal eq. `\label{regularity dominant}` (`Manuscript.tex` line 145):**
for `I = (x₀² x₁, x₂²)` in `ℚ[x₀, x₁, x₂]` (`q = 2` generators in `n = 3` variables), `I` is
dominant, `polyReg I = 4`, whereas the literal `q`-indexed sum `\sum_{i=1}^q a_i - q + 1` gives
`(2 + 1) - 2 + 1 = 2 ≠ 4`. -/
theorem dominant_reg_literal_index_counterexample :
    let I := dominantIndexSlipIdeal ℚ
    have himg : (Set.range fun r : Fin 2 ↦
          MvPolynomial.monomial (dominantIndexSlipTuple r) (1 : ℚ)) =
        (fun α : Fin 3 →₀ ℕ ↦ MvPolynomial.monomial α (1 : ℚ)) ''
          Set.range dominantIndexSlipTuple := by ext p; simp
    have hmon : MvPolynomial.IsMonomialIdeal I := by
      change MvPolynomial.IsMonomialIdeal (dominantIndexSlipIdeal ℚ)
      rw [dominantIndexSlipIdeal_eq_span_range, himg]
      exact MvPolynomial.isMonomialIdeal_span_monomial_image _
    let hI := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 3) ℚ hmon
    let q := (MvPolynomial.minimalMonomialFinset I).card
    let a : Fin 3 → ℕ := fun v ↦ (MvPolynomial.minimalMonomialFinset I).sup fun α ↦ α v
    IsDominantMonomialIdeal I ∧ q = 2 ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) ℚ I hI) = (4 : ℤ) ∧
      ((∑ i : Fin 2, (a ⟨i.1, by omega⟩ : ℤ)) - (q : ℤ) + 1 : ℤ) = (2 : ℤ) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) ℚ I hI) ≠
        (((∑ i : Fin 2, (a ⟨i.1, by omega⟩ : ℤ)) - (q : ℤ) + 1 : ℤ) : WithBot ℤ) := by
  intro I himg hmon hI q a
  have hanti : IsAntichain (· ≤ ·) (Set.range dominantIndexSlipTuple) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · exact vec_not_le_at 0 (by simp [dominantIndexSlipTuple]) hle
    · exact vec_not_le_at 2 (by simp [dominantIndexSlipTuple]) hle
    · exact hne rfl
  have hrange : Set.range dominantIndexSlipTuple = MvPolynomial.minimalMonomialExponents I :=
    (hmon.eq_minimalMonomialExponents_iff (B := Set.range dominantIndexSlipTuple)).mpr
      ⟨hanti, (dominantIndexSlipIdeal_eq_span_range ℚ).trans (congrArg Ideal.span himg)⟩
  have hfin : MvPolynomial.minimalMonomialFinset I =
      {dominantIndexSlipTuple 0, dominantIndexSlipTuple 1} := by
    ext α
    rw [MvPolynomial.mem_minimalMonomialFinset_iff, ← hrange]
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_range]
    exact ⟨fun ⟨r, hr⟩ ↦ by fin_cases r <;> [exact Or.inl hr.symm; exact Or.inr hr.symm],
      fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
  have hne01 : dominantIndexSlipTuple 0 ≠ dominantIndexSlipTuple 1 :=
    vec_ne_at 0 (by simp [dominantIndexSlipTuple])
  have hdom : IsDominantMonomialIdeal I := by
    rw [isDominantMonomialIdeal_iff, ← hrange]
    refine ⟨hmon, ?_⟩
    rintro _ ⟨r, rfl⟩
    fin_cases r
    · refine ⟨0, by simp [dominantIndexSlipTuple], fun w ⟨j, hj⟩ hne ↦ ?_⟩
      fin_cases j
      · exact absurd hj.symm hne
      · simp [← hj, dominantIndexSlipTuple]
    · refine ⟨2, by simp [dominantIndexSlipTuple], fun w ⟨j, hj⟩ hne ↦ ?_⟩
      fin_cases j
      · simp [← hj, dominantIndexSlipTuple]
      · exact absurd hj.symm hne
  have hbot : I ≠ ⊥ := fun hbot ↦ by
    have hmem : MvPolynomial.monomial (dominantIndexSlipTuple 0) (1 : ℚ) ∈
        (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)) := by
      rw [← hbot]
      change MvPolynomial.monomial (dominantIndexSlipTuple 0) (1 : ℚ) ∈ dominantIndexSlipIdeal ℚ
      rw [dominantIndexSlipIdeal_eq_span_range]
      exact Ideal.subset_span (Set.mem_range_self 0)
    rw [Ideal.mem_bot] at hmem
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp hmem)
  have hq : q = 2 := by dsimp only [q]; rw [hfin, Finset.card_pair hne01]
  have ha0 : a ⟨0, by decide⟩ = 2 := by
    dsimp only [a]; rw [hfin, Finset.sup_insert, Finset.sup_singleton]
    simp [dominantIndexSlipTuple]
  have ha1 : a ⟨1, by decide⟩ = 1 := by
    dsimp only [a]; rw [hfin, Finset.sup_insert, Finset.sup_singleton]
    simp [dominantIndexSlipTuple]
  have hsum2 : ((∑ i : Fin 2, (a ⟨i.1, by omega⟩ : ℤ)) - (q : ℤ) + 1 : ℤ) = (2 : ℤ) := by
    rw [Fin.sum_univ_two, hq]
    change ((a ⟨0, by decide⟩ : ℤ) + (a ⟨1, by decide⟩ : ℤ) - 2 + 1 : ℤ) = 2
    rw [ha0, ha1]; norm_num
  have hreg4 : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) ℚ I hI) = (4 : ℤ) := by
    have hreg := polyReg_ofIdeal_of_isDominantMonomialIdeal_sum hdom hbot
    change TauCeti.polyReg (TauCeti.ofIdealObj (Fin 3) ℚ I hI) = _ at hreg
    have ha2 : a ⟨2, by decide⟩ = 2 := by
      dsimp only [a]; rw [hfin, Finset.sup_insert, Finset.sup_singleton]
      simp [dominantIndexSlipTuple]
    have hsum3 : (∑ v : Fin 3, (MvPolynomial.minimalMonomialFinset I).sup fun α ↦ α v) = 5 := by
      rw [Fin.sum_univ_three]
      change a ⟨0, by decide⟩ + a ⟨1, by decide⟩ + a ⟨2, by decide⟩ = 5
      rw [ha0, ha1, ha2]
    change _ = _ at hreg
    rw [hsum3, show (MvPolynomial.minimalMonomialFinset I).card = 2 from hq] at hreg
    exact hreg.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by norm_num))
  refine ⟨hdom, hq, hreg4, hsum2, ?_⟩
  rw [hreg4, hsum2]; decide

end DominantLiteralIndexCounterexample

section Branch1Counterexample

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Generator exponent tuple in `Fin 11 →₀ ℕ` (`q = 3`, `s = 2`) for the Branch 1 counterexample
to literal Theorem 1.14 and Proposition 1.17. -/
noncomputable def branch1Tuple : Fin 4 → Fin 11 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 3, 1, 1, 1, 1, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    Finsupp.equivFunOnFinite.symm ![2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]]

lemma branch1Tuple_def :
    branch1Tuple =
      ![Finsupp.equivFunOnFinite.symm ![3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 3, 1, 1, 1, 1, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
        Finsupp.equivFunOnFinite.symm ![2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]] := by
  unfold branch1Tuple; rfl

/-- Eleven-variable semidominant ACI monomial ideal satisfying Branch 1 of Remark 1.13 whose
integral closure has regularity strictly exceeding `reg(I)`:
`(x₀³ x₁ x₂ x₃ x₄, x₅³ x₆ x₇ x₈ x₉, x₁₀², x₀² x₅²)`. -/
noncomputable def branch1Ideal (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 11) k) :=
  Ideal.span
    {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
        MvPolynomial.X 4,
     MvPolynomial.X 5 ^ 3 * MvPolynomial.X 6 * MvPolynomial.X 7 * MvPolynomial.X 8 *
        MvPolynomial.X 9,
     MvPolynomial.X 10 ^ 2,
     MvPolynomial.X 0 ^ 2 * MvPolynomial.X 5 ^ 2}

lemma branch1Ideal_def (k : Type*) [CommSemiring k] :
    branch1Ideal k = Ideal.span
      {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
          MvPolynomial.X 4,
       MvPolynomial.X 5 ^ 3 * MvPolynomial.X 6 * MvPolynomial.X 7 * MvPolynomial.X 8 *
          MvPolynomial.X 9,
       MvPolynomial.X 10 ^ 2,
       MvPolynomial.X 0 ^ 2 * MvPolynomial.X 5 ^ 2} := by
  unfold branch1Ideal; rfl

private lemma branch1Ideal_eq_span_range (k : Type*) [CommSemiring k] :
    branch1Ideal k = Ideal.span
      (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (branch1Tuple r) (1 : k)) := by
  have hX : ∀ i : Fin 11, (MvPolynomial.X i : MvPolynomial (Fin 11) k) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := fun _ ↦ rfl
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 11) k) ^ 3 * MvPolynomial.X 1 *
        MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 =
      MvPolynomial.monomial (branch1Tuple 0) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, hX 1, hX 2, hX 3, hX 4]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [branch1Tuple])
  have h1 : (MvPolynomial.X 5 : MvPolynomial (Fin 11) k) ^ 3 * MvPolynomial.X 6 *
        MvPolynomial.X 7 * MvPolynomial.X 8 * MvPolynomial.X 9 =
      MvPolynomial.monomial (branch1Tuple 1) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, hX 6, hX 7, hX 8, hX 9]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [branch1Tuple])
  have h2 : (MvPolynomial.X 10 : MvPolynomial (Fin 11) k) ^ 2 =
      MvPolynomial.monomial (branch1Tuple 2) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [branch1Tuple])
  have h3 : (MvPolynomial.X 0 : MvPolynomial (Fin 11) k) ^ 2 * MvPolynomial.X 5 ^ 2 =
      MvPolynomial.monomial (branch1Tuple 3) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [branch1Tuple])
  rw [branch1Ideal_def, h0, h1, h2, h3]
  congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]

/-- Over `ℚ`, `branch1Tuple` is an ACI generator tuple for `branch1Ideal ℚ` (`q = 3`). -/
theorem isACIGeneratorTuple_branch1 :
    IsACIGeneratorTuple ℚ (branch1Ideal ℚ) branch1Tuple := by
  refine isACIGeneratorTuple_of_witnesses ℚ (q := 3) (by decide) (branch1Ideal_eq_span_range ℚ)
    (fun i ↦ by
      fin_cases i <;> [exact vec_ne_at 0 (by simp [branch1Tuple]);
        exact vec_ne_at 5 (by simp [branch1Tuple]);
        exact vec_ne_at 10 (by simp [branch1Tuple])])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij
              | exact disjoint_support_at fun x ↦ by fin_cases x <;> simp [branch1Tuple])
    (fun i ↦ by
      fin_cases i <;> [exact vec_not_le_at 5 (by simp [branch1Tuple]);
        exact vec_not_le_at 0 (by simp [branch1Tuple]);
        exact vec_not_le_at 0 (by simp [branch1Tuple])])
    (fun i ↦ by
      fin_cases i <;> [exact vec_not_le_at 1 (by simp [branch1Tuple]);
        exact vec_not_le_at 6 (by simp [branch1Tuple]);
        exact vec_not_le_at 10 (by simp [branch1Tuple])])

private lemma mem_integralClosure_branch1 {b : Fin 11 →₀ ℕ} (w : Fin 4 → ℚ)
    (hw0 : ∀ r, 0 ≤ w r := by intro r; fin_cases r <;> norm_num)
    (hw1 : w 0 + w 1 + w 2 + w 3 = 1 := by norm_num)
    (hwb : ∀ x : Fin 11, w 0 * (branch1Tuple 0 x : ℚ) + w 1 * (branch1Tuple 1 x : ℚ) +
      w 2 * (branch1Tuple 2 x : ℚ) + w 3 * (branch1Tuple 3 x : ℚ) ≤ (b x : ℚ)) :
    b ∈ MvPolynomial.monomialUpperSet (branch1Ideal ℚ).integralClosureIdeal :=
  (isACIGeneratorTuple_branch1.mem_monomialUpperSet_integralClosureIdeal_iff b).mpr
    ⟨w, hw0, by rwa [Fin.sum_univ_four], fun x ↦ by rw [Fin.sum_univ_four]; exact hwb x⟩

/-- **Branch 1 counterexample to literal Theorem 1.14 and Proposition 1.17:**
on `branch1Ideal ℚ` in `ℚ[x₀, …, x₁₀]` (`q = 3`, `s = 2`, non-squarefree `u₃ = x₀² x₅²`),
Branch 1 of Remark 1.13 holds, `reg(R/I) = 8`, `reg(I) = 9`, whereas the minimal generator
`x₀ x₁ x₂ x₃ x₄ x₅² x₆ x₇ x₈ x₉ ∈ G(Ī)` of degree `11` forces `11 ≤ reg(Ī)` and `10 ≤ reg(R/Ī)`,
refuting both literal Theorem 1.14 and literal Proposition 1.17. -/
theorem theorem114_branch1_counterexample :
    let u := branch1Tuple
    let I := branch1Ideal ℚ
    let hI := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 11) ℚ
      isACIGeneratorTuple_branch1.isMonomialIdeal
    let hIC := Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI
    let S : Finset (Fin 3) := Finset.univ.filter fun j : Fin 3 ↦ j.1 < 2
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
    IsACIGeneratorTuple ℚ I u ∧
      IsMinimalLcmDivisibleACITuple u 2 ∧
      (∀ i : Fin 3, i.1 < 2 →
        ∃ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
            Set.range (u ∘ Fin.castSucc),
          ¬ ((u i.castSucc).support ∩ (u (Fin.last 3)).support ⊆ v.support)) ∧
      ACITupleIntegralClosureCondition ℚ I u 2 ∧
      ACIIntegralClosureCondition ℚ I ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 11) ℚ I hI) = (8 : ℤ) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 11) ℚ I hI) = (9 : ℤ) ∧
      ((10 : ℤ) : WithBot ℤ) ≤
        TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 11) ℚ I.integralClosureIdeal hIC) ∧
      ((11 : ℤ) : WithBot ℤ) ≤
        TauCeti.polyReg (TauCeti.ofIdealObj (Fin 11) ℚ I.integralClosureIdeal hIC) ∧
      ¬ (TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 11) ℚ I.integralClosureIdeal hIC) ≤
          (((S.sup' hS fun j ↦
              (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - 3 : ℤ) : WithBot ℤ)) ∧
      ¬ Ideal.HasKuronyaPintyeProperty I := by
  intro u I hI hIC S hS
  have hu_aci : IsACIGeneratorTuple ℚ I u := isACIGeneratorTuple_branch1
  have hm : IsMinimalLcmDivisibleACITuple u 2 := by
    rw [isMinimalLcmDivisibleACITuple_iff_sup hu_aci.injective]
    refine ⟨le_rfl, by omega, ?_, fun T hTF hTle ↦ ?_⟩
    · intro x
      have hF : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
      rw [finset_sup_apply_fin, hF]
      simp only [Finset.sup_insert, Finset.sup_singleton, Function.comp_apply]
      fin_cases x <;> simp [u, branch1Tuple]
    · obtain ⟨i, hiF, hiT⟩ := Finset.exists_of_ssubset hTF
      have hi2 : i.1 < 2 := (Finset.mem_filter.mp hiF).2
      have hfail : ∀ x : Fin 11, x ∈ (u i.castSucc).support →
          0 < u (Fin.last 3) x → False := fun x hxi hx3 ↦ by
        have hTx0 : (T.sup (u ∘ Fin.castSucc)) x = 0 := by
          rw [finset_sup_apply_fin]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j hjT ↦ ?_)
          have hji : j ≠ i := fun h ↦ hiT (h ▸ hjT)
          exact Nat.le_of_eq (Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp (hu_aci.pairwise_disjoint_support hji) hxi))
        have hle := (hTle x).trans_eq hTx0
        omega
      fin_cases i
      · exact hfail 0 (by simp [u, branch1Tuple]) (by simp [u, branch1Tuple])
      · exact hfail 5 (by simp [u, branch1Tuple]) (by simp [u, branch1Tuple])
      · exact absurd hi2 (by decide)
  let v0 : Fin 11 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1]
  let v1 : Fin 11 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1]
  let g : Fin 11 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0]
  have hv0_min : v0 ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal := by
    refine ⟨mem_integralClosure_branch1 ![0, 1 / 2, 1 / 2, 0]
      (hwb := fun x ↦ by fin_cases x <;> simp [v0, branch1Tuple] <;> norm_num),
      fun b hb hle ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hwb⟩ := (hu_aci.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc0 := (hwb 0).trans (Nat.cast_le.mpr (hle 0))
    have hc5 := (hwb 5).trans (Nat.cast_le.mpr (hle 5))
    have hc10 := (hwb 10).trans (Nat.cast_le.mpr (hle 10))
    rw [Fin.sum_univ_four] at hw1 hc0 hc5 hc10
    simp [v0, u, branch1Tuple] at hc0 hc5 hc10
    have hw0_eq : w 0 = 0 := by linarith [hw0 0, hw0 3]
    have hw3_eq : w 3 = 0 := by linarith [hw0 0, hw0 3]
    have hw1_ge : 1 / 2 ≤ w 1 := by linarith [hw0 1, hw0 2]
    have hw2_ge : 1 / 3 ≤ w 2 := by linarith [hw0 1, hw0 2]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_four, hw0_eq, hw3_eq] at hx
    simp only [u, branch1Tuple] at hx
    exact nat_le_of_sub_one_lt_rat hx (by
      fin_cases x <;> simp [v0] <;> linarith [hw1_ge, hw2_ge])
  have hv1_min : v1 ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal := by
    refine ⟨mem_integralClosure_branch1 ![1 / 2, 0, 1 / 2, 0]
      (hwb := fun x ↦ by fin_cases x <;> simp [v1, branch1Tuple] <;> norm_num),
      fun b hb hle ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hwb⟩ := (hu_aci.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc0 := (hwb 0).trans (Nat.cast_le.mpr (hle 0))
    have hc5 := (hwb 5).trans (Nat.cast_le.mpr (hle 5))
    have hc10 := (hwb 10).trans (Nat.cast_le.mpr (hle 10))
    rw [Fin.sum_univ_four] at hw1 hc0 hc5 hc10
    simp [v1, u, branch1Tuple] at hc0 hc5 hc10
    have hw1_eq : w 1 = 0 := by linarith [hw0 1, hw0 3]
    have hw3_eq : w 3 = 0 := by linarith [hw0 1, hw0 3]
    have hw0_ge : 1 / 2 ≤ w 0 := by linarith [hw0 0, hw0 2]
    have hw2_ge : 1 / 3 ≤ w 2 := by linarith [hw0 0, hw0 2]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_four, hw1_eq, hw3_eq] at hx
    simp only [u, branch1Tuple] at hx
    exact nat_le_of_sub_one_lt_rat hx (by
      fin_cases x <;> simp [v1] <;> linarith [hw0_ge, hw2_ge])
  have hg_min : g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal := by
    refine ⟨mem_integralClosure_branch1 ![1 / 3, 2 / 3, 0, 0]
      (hwb := fun x ↦ by fin_cases x <;> simp [g, branch1Tuple] <;> norm_num),
      fun b hb hle ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hwb⟩ := (hu_aci.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc0 := (hwb 0).trans (Nat.cast_le.mpr (hle 0))
    have hc5 := (hwb 5).trans (Nat.cast_le.mpr (hle 5))
    have hc10 := (hwb 10).trans (Nat.cast_le.mpr (hle 10))
    rw [Fin.sum_univ_four] at hw1 hc0 hc5 hc10
    simp [g, u, branch1Tuple] at hc0 hc5 hc10
    have hw2_eq : w 2 = 0 := by linarith [hw0 2]
    have hw3_eq : w 3 = 0 := by linarith [hw0 3]
    have hw0_eq : w 0 = 1 / 3 := by linarith [hw0 0, hw0 1]
    have hw1_eq : w 1 = 2 / 3 := by linarith [hw0 0, hw0 1]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_four, hw0_eq, hw1_eq, hw2_eq, hw3_eq] at hx
    simp only [u, branch1Tuple] at hx
    exact nat_le_of_sub_one_lt_rat hx (by
      fin_cases x <;> simp [g])
  have hbranch1 : ∀ i : Fin 3, i.1 < 2 →
      ∃ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
          Set.range (u ∘ Fin.castSucc),
        ¬ ((u i.castSucc).support ∩ (u (Fin.last 3)).support ⊆ v.support) := by
    intro i hi
    fin_cases i
    · refine ⟨v0, ⟨hv0_min, fun ⟨j, hj⟩ ↦ ?_⟩, fun hsub ↦ ?_⟩
      · have hj10 := congrArg (fun f : Fin 11 →₀ ℕ ↦ f 10) hj
        fin_cases j <;> simp [v0, u, branch1Tuple] at hj10
      · have h0 : (0 : Fin 11) ∈ (u (0 : Fin 3).castSucc).support ∩ (u (Fin.last 3)).support := by
          simp [u, branch1Tuple]
        exact (by simp [v0] : (0 : Fin 11) ∉ v0.support) (hsub h0)
    · refine ⟨v1, ⟨hv1_min, fun ⟨j, hj⟩ ↦ ?_⟩, fun hsub ↦ ?_⟩
      · have hj10 := congrArg (fun f : Fin 11 →₀ ℕ ↦ f 10) hj
        fin_cases j <;> simp [v1, u, branch1Tuple] at hj10
      · have h5 : (5 : Fin 11) ∈ (u (1 : Fin 3).castSucc).support ∩ (u (Fin.last 3)).support := by
          simp [u, branch1Tuple]
        exact (by simp [v1] : (5 : Fin 11) ∉ v1.support) (hsub h5)
    · exact absurd hi (by decide)
  have hcond : ACITupleIntegralClosureCondition ℚ I u 2 := Or.inl hbranch1
  have hacond : ACIIntegralClosureCondition ℚ I := Or.inr ⟨3, 2, u, hu_aci, hm, hcond⟩
  have hreg_I_pair := polyReg_ofIdeal_of_aci_minimalLcm hI hu_aci hm
  have hreg_q_pair := polyReg_quotient_of_aci_minimalLcm hI hu_aci hm
  have hc0 : u (0 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := rfl
  have hc1 : u (1 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 3, 1, 1, 1, 1, 0] := rfl
  have hc2 : u (2 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] := rfl
  have hcl : u (Fin.last 3) =
      Finsupp.equivFunOnFinite.symm ![2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] := rfl
  have hdeg_sum : (∑ i : Fin 3, (u i.castSucc).degree : ℤ) = 16 := by
    rw [Fin.sum_univ_three]
    change (((u (0 : Fin 3).castSucc).degree + (u (1 : Fin 3).castSucc).degree +
      (u (2 : Fin 3).castSucc).degree : ℕ) : ℤ) = 16
    rw [hc0, hc1, hc2, degree_equivFunOnFinite_symm_nat, degree_equivFunOnFinite_symm_nat,
      degree_equivFunOnFinite_symm_nat]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; decide
  have hmin_val : (S.inf' hS fun j ↦
      ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last 3))).degree : ℤ)) = 5 := by
    have sub_deg : ∀ j : Fin 3, j.1 < 2 →
        ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last 3))).degree : ℤ) = 5 := by
      intro j hj
      fin_cases j
      · change ((u (0 : Fin 3).castSucc -
          monomialGcd (u (0 : Fin 3).castSucc) (u (Fin.last 3))).degree : ℤ) = 5
        rw [hc0, hcl, degree_sub_monomialGcd_equivFunOnFinite_symm]; decide
      · change ((u (1 : Fin 3).castSucc -
          monomialGcd (u (1 : Fin 3).castSucc) (u (Fin.last 3))).degree : ℤ) = 5
        rw [hc1, hcl, degree_sub_monomialGcd_equivFunOnFinite_symm]; decide
      · exact absurd hj (by decide)
    refine le_antisymm ?_ (Finset.le_inf' hS _ fun j hj ↦ by
      rw [sub_deg j (Finset.mem_filter.mp hj).2])
    exact (Finset.inf'_le (f := fun j : Fin 3 ↦
        ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last 3))).degree : ℤ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 3), by decide⟩)).trans_eq
      (sub_deg 0 (by decide))
  have hreg_I_val : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 11) ℚ I hI) = (9 : ℤ) := by
    have h2 := hreg_I_pair.2
    change TauCeti.polyReg (TauCeti.ofIdealObj (Fin 11) ℚ I hI) = _ at h2
    rw [hdeg_sum, hmin_val] at h2
    exact h2.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by norm_num))
  have hreg_q_val : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 11) ℚ I hI) = (8 : ℤ) := by
    have h2 := hreg_q_pair.2
    change TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 11) ℚ I hI) = _ at h2
    rw [hdeg_sum, hmin_val] at h2
    exact h2.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by norm_num))
  have hbound_8 : (S.sup' hS fun j ↦
      (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - 3 = (8 : ℤ) := by
    have h1 := hreg_q_pair.1
    change TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 11) ℚ I hI) = _ at h1
    rw [hreg_q_val] at h1
    exact WithBot.coe_eq_coe.mp h1.symm
  have hIC_mon : MvPolynomial.IsMonomialIdeal I.integralClosureIdeal :=
    hu_aci.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal
  have hIC_top : I.integralClosureIdeal ≠ ⊤ := integralClosureIdeal_ne_top hu_aci.ne_top
  have hg_deg : g.degree = 11 := by
    dsimp only [g]
    rw [degree_equivFunOnFinite_symm_nat]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; decide
  have hIC_ge11 : ((11 : ℤ) : WithBot ℤ) ≤
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 11) ℚ I.integralClosureIdeal hIC) := by
    have hge := le_polyReg_ofIdealObj_of_mem_minimalMonomialExponents hIC_mon hg_min
    rwa [hg_deg] at hge
  have hIC_q_ge10 : ((10 : ℤ) : WithBot ℤ) ≤
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 11) ℚ I.integralClosureIdeal hIC) := by
    have hge := le_polyReg_quotientIdealObj_of_mem_minimalMonomialExponents hIC_mon hIC_top hg_min
    rwa [hg_deg] at hge
  have hnot_114 : ¬ (TauCeti.polyReg
      (TauCeti.quotientIdealObj (Fin 11) ℚ I.integralClosureIdeal hIC) ≤
        (((S.sup' hS fun j ↦
            (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - 3 : ℤ) : WithBot ℤ)) := by
    rw [hbound_8]
    exact fun hle ↦ by
      have hcontra := hIC_q_ge10.trans hle
      rw [WithBot.coe_le_coe] at hcontra; omega
  have hnot_kp : ¬ Ideal.HasKuronyaPintyeProperty I := fun hkp ↦ by
    have hle := (Ideal.hasKuronyaPintyeProperty_iff I).mp hkp hI
    have hcontra := hIC_ge11.trans (hle.trans_eq hreg_I_val)
    rw [WithBot.coe_le_coe] at hcontra; omega
  exact ⟨hu_aci, hm, hbranch1, hcond, hacond, hreg_q_val, hreg_I_val,
    hIC_q_ge10, hIC_ge11, hnot_114, hnot_kp⟩

end Branch1Counterexample

section Branch2Counterexample

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Generator exponent tuple in `Fin 10 →₀ ℕ` (`q = 2`, `s = 2`) for the Branch 2 counterexample
to literal Theorem 1.14 and Proposition 1.17. -/
noncomputable def branch2Tuple : Fin 3 → Fin 10 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![2, 3, 1, 1, 1, 0, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 3, 2, 1, 1, 1],
    Finsupp.equivFunOnFinite.symm ![2, 1, 0, 0, 0, 1, 2, 0, 0, 0]]

lemma branch2Tuple_def :
    branch2Tuple =
      ![Finsupp.equivFunOnFinite.symm ![2, 3, 1, 1, 1, 0, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 3, 2, 1, 1, 1],
        Finsupp.equivFunOnFinite.symm ![2, 1, 0, 0, 0, 1, 2, 0, 0, 0]] := by
  unfold branch2Tuple; rfl

/-- Ten-variable semidominant ACI monomial ideal failing Branch 1 and satisfying Branch 2 of
Remark 1.13 whose integral closure has regularity strictly exceeding
`reg(I)`: `(x₀² x₁³ x₂ x₃ x₄, x₅³ x₆² x₇ x₈ x₉, x₀² x₁ x₅ x₆²)`. -/
noncomputable def branch2Ideal (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 10) k) :=
  Ideal.span
    {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 * MvPolynomial.X 3 *
        MvPolynomial.X 4,
     MvPolynomial.X 5 ^ 3 * MvPolynomial.X 6 ^ 2 * MvPolynomial.X 7 * MvPolynomial.X 8 *
        MvPolynomial.X 9,
     MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 5 * MvPolynomial.X 6 ^ 2}

lemma branch2Ideal_def (k : Type*) [CommSemiring k] :
    branch2Ideal k = Ideal.span
      {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 * MvPolynomial.X 3 *
          MvPolynomial.X 4,
       MvPolynomial.X 5 ^ 3 * MvPolynomial.X 6 ^ 2 * MvPolynomial.X 7 * MvPolynomial.X 8 *
          MvPolynomial.X 9,
       MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 5 * MvPolynomial.X 6 ^ 2} := by
  unfold branch2Ideal; rfl

private lemma branch2Ideal_eq_span_range (k : Type*) [CommSemiring k] :
    branch2Ideal k = Ideal.span
      (Set.range fun r : Fin 3 ↦ MvPolynomial.monomial (branch2Tuple r) (1 : k)) := by
  have hX : ∀ i : Fin 10, (MvPolynomial.X i : MvPolynomial (Fin 10) k) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := fun _ ↦ rfl
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 10) k) ^ 2 * MvPolynomial.X 1 ^ 3 *
        MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 =
      MvPolynomial.monomial (branch2Tuple 0) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, hX 2, hX 3, hX 4]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [branch2Tuple])
  have h1 : (MvPolynomial.X 5 : MvPolynomial (Fin 10) k) ^ 3 * MvPolynomial.X 6 ^ 2 *
        MvPolynomial.X 7 * MvPolynomial.X 8 * MvPolynomial.X 9 =
      MvPolynomial.monomial (branch2Tuple 1) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, hX 7, hX 8, hX 9]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [branch2Tuple])
  have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 10) k) ^ 2 * MvPolynomial.X 1 *
        MvPolynomial.X 5 * MvPolynomial.X 6 ^ 2 =
      MvPolynomial.monomial (branch2Tuple 2) (1 : k) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, hX 1, hX 5]
    simp only [MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [branch2Tuple])
  rw [branch2Ideal_def, h0, h1, h2]
  congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

/-- Over `ℚ`, `branch2Tuple` is an ACI generator tuple for `branch2Ideal ℚ` (`q = 2`). -/
theorem isACIGeneratorTuple_branch2 :
    IsACIGeneratorTuple ℚ (branch2Ideal ℚ) branch2Tuple := by
  refine isACIGeneratorTuple_of_witnesses ℚ (q := 2) (by decide) (branch2Ideal_eq_span_range ℚ)
    (fun i ↦ by
      fin_cases i <;> [exact vec_ne_at 0 (by simp [branch2Tuple]);
        exact vec_ne_at 5 (by simp [branch2Tuple])])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij
              | exact disjoint_support_at fun x ↦ by fin_cases x <;> simp [branch2Tuple])
    (fun i ↦ by
      fin_cases i <;> [exact vec_not_le_at 5 (by simp [branch2Tuple]);
        exact vec_not_le_at 0 (by simp [branch2Tuple])])
    (fun i ↦ by
      fin_cases i <;> [exact vec_not_le_at 2 (by simp [branch2Tuple]);
        exact vec_not_le_at 7 (by simp [branch2Tuple])])

private lemma mem_integralClosure_branch2 {b : Fin 10 →₀ ℕ} (w : Fin 3 → ℚ)
    (hw0 : ∀ r, 0 ≤ w r := by intro r; fin_cases r <;> norm_num)
    (hw1 : w 0 + w 1 + w 2 = 1 := by norm_num)
    (hwb : ∀ x : Fin 10, w 0 * (branch2Tuple 0 x : ℚ) + w 1 * (branch2Tuple 1 x : ℚ) +
      w 2 * (branch2Tuple 2 x : ℚ) ≤ (b x : ℚ)) :
    b ∈ MvPolynomial.monomialUpperSet (branch2Ideal ℚ).integralClosureIdeal :=
  (isACIGeneratorTuple_branch2.mem_monomialUpperSet_integralClosureIdeal_iff b).mpr
    ⟨w, hw0, by rwa [Fin.sum_univ_three], fun x ↦ by rw [Fin.sum_univ_three]; exact hwb x⟩

/-- **Branch 2 counterexample to literal Theorem 1.14 and Proposition 1.17:**
on `branch2Ideal ℚ` in `ℚ[x₀, …, x₉]` (`q = 2`, `s = 2`, non-squarefree `u₂ = x₀² x₁ x₅ x₆²`),
Branch 1 of Remark 1.13 fails on every index while Branch 2 holds (`v₀'` and `v₁'` achieve minimal
exponents `1` on shared supports `{0, 1}` and `{5, 6}` and avoid the rest of `u₀`, `u₁`),
`reg(R/I) = 9`, `reg(I) = 10`, whereas minimal generator `g = x₀ x₁² x₂ x₃ x₄ x₅² x₆ x₇ x₈ x₉`
of degree `12` forces `12 ≤ reg(Ī)` and `11 ≤ reg(R/Ī)`. -/
theorem theorem114_branch2_counterexample :
    let u := branch2Tuple
    let I := branch2Ideal ℚ
    let hI := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 10) ℚ
      isACIGeneratorTuple_branch2.isMonomialIdeal
    let hIC := Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI
    let S : Finset (Fin 2) := Finset.univ.filter fun j : Fin 2 ↦ j.1 < 2
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
    IsACIGeneratorTuple ℚ I u ∧
      IsMinimalLcmDivisibleACITuple u 2 ∧
      ¬ (∀ i : Fin 2, i.1 < 2 →
          ∃ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
              Set.range (u ∘ Fin.castSucc),
            ¬ ((u i.castSucc).support ∩ (u (Fin.last 2)).support ⊆ v.support)) ∧
      (∀ i : Fin 2, i.1 < 2 →
        (∀ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
            Set.range (u ∘ Fin.castSucc),
          (u i.castSucc).support ∩ (u (Fin.last 2)).support ⊆ v.support) →
        ∃ v'' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
            Set.range (u ∘ Fin.castSucc),
          Disjoint (v''.support \ ((u i.castSucc).support ∩ (u (Fin.last 2)).support))
            (u i.castSucc).support ∧
          ∀ x ∈ (u i.castSucc).support ∩ (u (Fin.last 2)).support,
            ∀ g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal,
              x ∈ g.support → v'' x ≤ g x) ∧
      ACITupleIntegralClosureCondition ℚ I u 2 ∧
      ACIIntegralClosureCondition ℚ I ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 10) ℚ I hI) = (9 : ℤ) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) ℚ I hI) = (10 : ℤ) ∧
      ((11 : ℤ) : WithBot ℤ) ≤
        TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 10) ℚ I.integralClosureIdeal hIC) ∧
      ((12 : ℤ) : WithBot ℤ) ≤
        TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) ℚ I.integralClosureIdeal hIC) ∧
      ¬ (TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 10) ℚ I.integralClosureIdeal hIC) ≤
          (((S.sup' hS fun j ↦
              (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - 2 : ℤ) : WithBot ℤ)) ∧
      ¬ Ideal.HasKuronyaPintyeProperty I := by
  intro u I hI hIC S hS
  have hu_aci : IsACIGeneratorTuple ℚ I u := isACIGeneratorTuple_branch2
  have hm : IsMinimalLcmDivisibleACITuple u 2 := by
    rw [isMinimalLcmDivisibleACITuple_iff_sup hu_aci.injective]
    refine ⟨le_rfl, le_rfl, ?_, fun T hTF hTle ↦ ?_⟩
    · intro x
      have hF : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 2) = {0, 1} := by decide
      rw [finset_sup_apply_fin, hF]
      simp only [Finset.sup_insert, Finset.sup_singleton, Function.comp_apply]
      fin_cases x <;> simp [u, branch2Tuple]
    · obtain ⟨i, _, hiT⟩ := Finset.exists_of_ssubset hTF
      have hfail : ∀ x : Fin 10, x ∈ (u i.castSucc).support →
          0 < u (Fin.last 2) x → False := fun x hxi hx2 ↦ by
        have hTx0 : (T.sup (u ∘ Fin.castSucc)) x = 0 := by
          rw [finset_sup_apply_fin]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j hjT ↦ ?_)
          have hji : j ≠ i := fun h ↦ hiT (h ▸ hjT)
          exact Nat.le_of_eq (Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp (hu_aci.pairwise_disjoint_support hji) hxi))
        have hle := (hTle x).trans_eq hTx0
        omega
      fin_cases i
      · exact hfail 0 (by simp [u, branch2Tuple]) (by simp [u, branch2Tuple])
      · exact hfail 5 (by simp [u, branch2Tuple]) (by simp [u, branch2Tuple])
  let v0' : Fin 10 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 1, 0, 0, 0, 2, 2, 1, 1, 1]
  let v1' : Fin 10 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 2, 1, 1, 1, 1, 1, 0, 0, 0]
  let g : Fin 10 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 2, 1, 1, 1, 2, 1, 1, 1, 1]
  have hv0'_min : v0' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal := by
    refine ⟨mem_integralClosure_branch2 ![0, 1 / 2, 1 / 2]
      (hwb := fun x ↦ by fin_cases x <;> simp [v0', branch2Tuple] <;> norm_num),
      fun b hb hle ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hwb⟩ := (hu_aci.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc0 := (hwb 0).trans (Nat.cast_le.mpr (hle 0))
    have hc2 := (hwb 2).trans (Nat.cast_le.mpr (hle 2))
    have hc5 := (hwb 5).trans (Nat.cast_le.mpr (hle 5))
    rw [Fin.sum_univ_three] at hw1 hc0 hc2 hc5
    simp [v0', u, branch2Tuple] at hc0 hc2 hc5
    have hw0_eq : w 0 = 0 := by linarith [hw0 0]
    have hw1_eq : w 1 = 1 / 2 := by linarith [hw0 1, hw0 2]
    have hw2_eq : w 2 = 1 / 2 := by linarith [hw0 1, hw0 2]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_three, hw0_eq, hw1_eq, hw2_eq] at hx
    simp only [u, branch2Tuple] at hx
    exact nat_le_of_sub_one_lt_rat hx (by
      fin_cases x <;> simp [v0']; norm_num)
  have hv1'_min : v1' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal := by
    refine ⟨mem_integralClosure_branch2 ![1 / 2, 0, 1 / 2]
      (hwb := fun x ↦ by fin_cases x <;> simp [v1', branch2Tuple] <;> norm_num),
      fun b hb hle ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hwb⟩ := (hu_aci.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc1 := (hwb 1).trans (Nat.cast_le.mpr (hle 1))
    have hc6 := (hwb 6).trans (Nat.cast_le.mpr (hle 6))
    have hc7 := (hwb 7).trans (Nat.cast_le.mpr (hle 7))
    rw [Fin.sum_univ_three] at hw1 hc1 hc6 hc7
    simp [v1', u, branch2Tuple] at hc1 hc6 hc7
    have hw1_eq : w 1 = 0 := by linarith [hw0 1]
    have hw0_eq : w 0 = 1 / 2 := by linarith [hw0 0, hw0 2]
    have hw2_eq : w 2 = 1 / 2 := by linarith [hw0 0, hw0 2]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_three, hw0_eq, hw1_eq, hw2_eq] at hx
    simp only [u, branch2Tuple] at hx
    exact nat_le_of_sub_one_lt_rat hx (by
      fin_cases x <;> simp [v1']; norm_num)
  have hg_min : g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal := by
    refine ⟨mem_integralClosure_branch2 ![1 / 2, 1 / 2, 0]
      (hwb := fun x ↦ by fin_cases x <;> simp [g, branch2Tuple] <;> norm_num),
      fun b hb hle ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hwb⟩ := (hu_aci.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
    have hc0 := (hwb 0).trans (Nat.cast_le.mpr (hle 0))
    have hc6 := (hwb 6).trans (Nat.cast_le.mpr (hle 6))
    rw [Fin.sum_univ_three] at hw1 hc0 hc6
    simp [g, u, branch2Tuple] at hc0 hc6
    have hw2_eq : w 2 = 0 := by linarith [hw0 2]
    have hw0_eq : w 0 = 1 / 2 := by linarith [hw0 0, hw0 1]
    have hw1_eq : w 1 = 1 / 2 := by linarith [hw0 0, hw0 1]
    intro x
    have hx := hwb x
    rw [Fin.sum_univ_three, hw0_eq, hw1_eq, hw2_eq] at hx
    simp only [u, branch2Tuple] at hx
    exact nat_le_of_sub_one_lt_rat hx (by
      fin_cases x <;> simp [g] <;> norm_num)
  have hall_sub : ∀ i : Fin 2, ∀ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
      Set.range (u ∘ Fin.castSucc),
      (u i.castSucc).support ∩ (u (Fin.last 2)).support ⊆ v.support := by
    intro i v ⟨hv_min, hv_not⟩ x hx
    by_contra hx_not
    have hvx0 : v x = 0 := Finsupp.notMem_support_iff.mp hx_not
    have hxi := (Finset.mem_inter.mp hx).1
    have hxl := (Finset.mem_inter.mp hx).2
    have hle_er := hu_aci.le_erase_sup_of_mem_minimal_integralClosure_of_eq_zero hm hv_min hxi hxl
      hvx0
    fin_cases i
    · have h_er :
          ((Finset.univ.erase (0 : Fin 2)).sup (u ∘ Fin.castSucc)) = u (1 : Fin 2).castSucc := by
        rw [show (Finset.univ.erase (0 : Fin 2)) = {1} from by decide, Finset.sup_singleton]
        rfl
      change v ≤ (Finset.univ.erase (0 : Fin 2)).sup (u ∘ Fin.castSucc) at hle_er
      rw [h_er] at hle_er
      have hu1_min := hu_aci.castSucc_mem_minimalMonomialExponents_integralClosureIdeal 1
      exact hv_not ⟨1, (hu1_min.eq_of_le hv_min.prop hle_er).symm⟩
    · have h_er :
          ((Finset.univ.erase (1 : Fin 2)).sup (u ∘ Fin.castSucc)) = u (0 : Fin 2).castSucc := by
        rw [show (Finset.univ.erase (1 : Fin 2)) = {0} from by decide, Finset.sup_singleton]
        rfl
      change v ≤ (Finset.univ.erase (1 : Fin 2)).sup (u ∘ Fin.castSucc) at hle_er
      rw [h_er] at hle_er
      have hu0_min := hu_aci.castSucc_mem_minimalMonomialExponents_integralClosureIdeal 0
      exact hv_not ⟨0, (hu0_min.eq_of_le hv_min.prop hle_er).symm⟩
  have hnot_branch1 : ¬ (∀ i : Fin 2, i.1 < 2 →
      ∃ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
          Set.range (u ∘ Fin.castSucc),
        ¬ ((u i.castSucc).support ∩ (u (Fin.last 2)).support ⊆ v.support)) := fun h1 ↦ by
    obtain ⟨v, hv, hnsub⟩ := h1 0 (by decide)
    exact hnsub (hall_sub 0 v hv)
  have hbranch2 : ∀ i : Fin 2, i.1 < 2 →
      (∀ v ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
          Set.range (u ∘ Fin.castSucc),
        (u i.castSucc).support ∩ (u (Fin.last 2)).support ⊆ v.support) →
      ∃ v'' ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal \
          Set.range (u ∘ Fin.castSucc),
        Disjoint (v''.support \ ((u i.castSucc).support ∩ (u (Fin.last 2)).support))
          (u i.castSucc).support ∧
        ∀ x ∈ (u i.castSucc).support ∩ (u (Fin.last 2)).support,
          ∀ g ∈ MvPolynomial.minimalMonomialExponents I.integralClosureIdeal,
            x ∈ g.support → v'' x ≤ g x := by
    intro i _ _
    fin_cases i
    · refine ⟨v0', ⟨hv0'_min, fun ⟨j, hj⟩ ↦ ?_⟩, ?_, fun x hx g _ hxg ↦ ?_⟩
      · have hj5 := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 5) hj
        fin_cases j <;> simp [v0', u, branch2Tuple] at hj5
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hx' := Finset.mem_sdiff.mp hx1
        fin_cases x <;> simp [v0', u, branch2Tuple] at hx' hx2
      · have hv1 : v0' x ≤ 1 := by
          fin_cases x <;> simp [v0', u, branch2Tuple] at hx ⊢
        exact hv1.trans (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxg))
    · refine ⟨v1', ⟨hv1'_min, fun ⟨j, hj⟩ ↦ ?_⟩, ?_, fun x hx g _ hxg ↦ ?_⟩
      · have hj1 := congrArg (fun f : Fin 10 →₀ ℕ ↦ f 1) hj
        fin_cases j <;> simp [v1', u, branch2Tuple] at hj1
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hx' := Finset.mem_sdiff.mp hx1
        fin_cases x <;> simp [v1', u, branch2Tuple] at hx' hx2
      · have hv1 : v1' x ≤ 1 := by
          fin_cases x <;> simp [v1', u, branch2Tuple] at hx ⊢
        exact hv1.trans (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxg))
  have hcond : ACITupleIntegralClosureCondition ℚ I u 2 := Or.inr hbranch2
  have hacond : ACIIntegralClosureCondition ℚ I := Or.inr ⟨2, 2, u, hu_aci, hm, hcond⟩
  have hreg_I_pair := polyReg_ofIdeal_of_aci_minimalLcm hI hu_aci hm
  have hreg_q_pair := polyReg_quotient_of_aci_minimalLcm hI hu_aci hm
  have hc0 : u (0 : Fin 2).castSucc =
      Finsupp.equivFunOnFinite.symm ![2, 3, 1, 1, 1, 0, 0, 0, 0, 0] := rfl
  have hc1 : u (1 : Fin 2).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 3, 2, 1, 1, 1] := rfl
  have hcl : u (Fin.last 2) =
      Finsupp.equivFunOnFinite.symm ![2, 1, 0, 0, 0, 1, 2, 0, 0, 0] := rfl
  have hdeg_sum : (∑ i : Fin 2, (u i.castSucc).degree : ℤ) = 16 := by
    rw [Fin.sum_univ_two]
    change (((u (0 : Fin 2).castSucc).degree + (u (1 : Fin 2).castSucc).degree : ℕ) : ℤ) = 16
    rw [hc0, hc1, degree_equivFunOnFinite_symm_nat, degree_equivFunOnFinite_symm_nat]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; decide
  have hmin_val : (S.inf' hS fun j ↦
      ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last 2))).degree : ℤ)) = 5 := by
    have sub_deg : ∀ j : Fin 2,
        ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last 2))).degree : ℤ) = 5 := by
      intro j
      fin_cases j
      · change ((u (0 : Fin 2).castSucc -
          monomialGcd (u (0 : Fin 2).castSucc) (u (Fin.last 2))).degree : ℤ) = 5
        rw [hc0, hcl, degree_sub_monomialGcd_equivFunOnFinite_symm]; decide
      · change ((u (1 : Fin 2).castSucc -
          monomialGcd (u (1 : Fin 2).castSucc) (u (Fin.last 2))).degree : ℤ) = 5
        rw [hc1, hcl, degree_sub_monomialGcd_equivFunOnFinite_symm]; decide
    refine le_antisymm ?_ (Finset.le_inf' hS _ fun j _ ↦ by rw [sub_deg j])
    exact (Finset.inf'_le (f := fun j : Fin 2 ↦
        ((u j.castSucc - monomialGcd (u j.castSucc) (u (Fin.last 2))).degree : ℤ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 2), by decide⟩)).trans_eq (sub_deg 0)
  have hreg_I_val : TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) ℚ I hI) = (10 : ℤ) := by
    have h2 := hreg_I_pair.2
    change TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) ℚ I hI) = _ at h2
    rw [hdeg_sum, hmin_val] at h2
    exact h2.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by norm_num))
  have hreg_q_val : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 10) ℚ I hI) = (9 : ℤ) := by
    have h2 := hreg_q_pair.2
    change TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 10) ℚ I hI) = _ at h2
    rw [hdeg_sum, hmin_val] at h2
    exact h2.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by norm_num))
  have hbound_9 : (S.sup' hS fun j ↦
      (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - 2 = (9 : ℤ) := by
    have h1 := hreg_q_pair.1
    change TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 10) ℚ I hI) = _ at h1
    rw [hreg_q_val] at h1
    exact WithBot.coe_eq_coe.mp h1.symm
  have hIC_mon : MvPolynomial.IsMonomialIdeal I.integralClosureIdeal :=
    hu_aci.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal
  have hIC_top : I.integralClosureIdeal ≠ ⊤ := integralClosureIdeal_ne_top hu_aci.ne_top
  have hg_deg : g.degree = 12 := by
    dsimp only [g]
    rw [degree_equivFunOnFinite_symm_nat]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; decide
  have hIC_ge12 : ((12 : ℤ) : WithBot ℤ) ≤
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) ℚ I.integralClosureIdeal hIC) := by
    have hge := le_polyReg_ofIdealObj_of_mem_minimalMonomialExponents hIC_mon hg_min
    rwa [hg_deg] at hge
  have hIC_q_ge11 : ((11 : ℤ) : WithBot ℤ) ≤
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 10) ℚ I.integralClosureIdeal hIC) := by
    have hge := le_polyReg_quotientIdealObj_of_mem_minimalMonomialExponents hIC_mon hIC_top hg_min
    rwa [hg_deg] at hge
  have hnot_114 : ¬ (TauCeti.polyReg
      (TauCeti.quotientIdealObj (Fin 10) ℚ I.integralClosureIdeal hIC) ≤
        (((S.sup' hS fun j ↦
            (((Finset.univ.erase j.castSucc).sup u).degree : ℤ)) - 2 : ℤ) : WithBot ℤ)) := by
    rw [hbound_9]
    exact fun hle ↦ by
      have hcontra := hIC_q_ge11.trans hle
      rw [WithBot.coe_le_coe] at hcontra; omega
  have hnot_kp : ¬ Ideal.HasKuronyaPintyeProperty I := fun hkp ↦ by
    have hle := (Ideal.hasKuronyaPintyeProperty_iff I).mp hkp hI
    have hcontra := hIC_ge12.trans (hle.trans_eq hreg_I_val)
    rw [WithBot.coe_le_coe] at hcontra; omega
  exact ⟨hu_aci, hm, hnot_branch1, hbranch2, hcond, hacond, hreg_q_val, hreg_I_val,
    hIC_q_ge11, hIC_ge12, hnot_114, hnot_kp⟩

end Branch2Counterexample

end Papers.arxiv_2606_08009
