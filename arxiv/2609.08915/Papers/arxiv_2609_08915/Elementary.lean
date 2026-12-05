module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Short Additive Models: Elementary Properties and Relation Kernel

Existence of relation-free alphabets, `minRelFreeDiam` (`L_k(q)`), elementary invariance and
monotonicity (`M-lem:elementary`), translated coordinates `translateZero`, rational relation space
`shortRelSubspace`, real kernel `realKernel`, model existence by rational density, and the
four-letter irrational witness from Sections 1 and 2 (`M-sec:intro`, `M-sec:prelim`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `exists_hasNoShortRelInt`, `minRelFreeDiam`, `minRelFreeDiam_le`,
  `exists_hasNoShortRelInt_alphabetDiam_eq_minRelFreeDiam`, `minRelFreeDiam_le_universalModelDiam`.
- `isOrderEquiv_rev_neg`, `isOrderModel_add_const`, `isOrderModel_const_mul`, `gcdReduce`,
  `exists_primitive_isOrderModel_alphabetDiam_le`,
  `exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam`, `IsOrderModel.comp`,
  `universalModelDiam_zero`, `universalModelDiam_one`, `universalModelDiam_two`,
  `universalModelDiam_mono`.
- `deleteZero`, `restoreZero`, `translateZero`, `shortRelSubspace`, `shortRelRank`, `kernelDim`,
  `realKernel`, `finrank_realKernel`, `shortRelRank_lt`, `one_le_kernelDim`,
  `exists_isOrderModel`, `example_four_witness`.

## Source correspondence

- `M-sec:intro` (Example, lines 134–141): `example_four_witness`.
- `M-sec:prelim` (`L_k(q)`): `minRelFreeDiam`, `exists_hasNoShortRelInt`.
- `M-lem:elementary`: `isOrderEquiv_rev_neg`, `isOrderModel_add_const`, `isOrderModel_const_mul`,
  `gcdReduce`, `exists_primitive_isOrderModel_alphabetDiam_le`,
  `exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam`, `IsOrderModel.comp`,
  `universalModelDiam_one`, `universalModelDiam_two`, `universalModelDiam_mono`.
- Rank and kernel (`M-sec:prelim`): `deleteZero`, `restoreZero`, `translateZero`,
  `shortRelSubspace`, `shortRelRank`, `kernelDim`, `realKernel`, `finrank_realKernel`,
  `shortRelRank_lt`, `one_le_kernelDim`, `exists_isOrderModel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section RelationFreeDiam

/-- For every `k` and `q`, `i ↦ (q + 2) ^ i` has no short `q`-relation. -/
theorem exists_hasNoShortRelInt (k q : ℕ) : ∃ S : Fin k → ℤ, HasNoShortRelInt q S := by
  let b : ℤ := (q : ℤ) + 2; let S : Fin k → ℤ := fun i ↦ b ^ (i : ℕ)
  refine ⟨S, fun _ _ hij ↦ pow_lt_pow_right₀ (by omega) hij, fun δ hbal hmass hdot ↦ ?_⟩
  by_contra hne
  have hnz : ∃ i : Fin k, δ i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hnz
  let supp : Finset (Fin k) := Finset.univ.filter fun j ↦ δ j ≠ 0
  let hsupp : supp.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin k := supp.max' hsupp
  have hi₀_max : ∀ j : Fin k, δ j ≠ 0 → j ≤ i₀ := fun j hj ↦
    Finset.le_max' supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  suffices hmain : ∀ γ : Fin k → ℤ, IsBalanced γ → balancedMass γ ≤ q → dotInt S γ = 0 →
      (∀ j, γ j ≠ 0 → j ≤ i₀) → 0 < γ i₀ → False by
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.max'_mem supp hsupp)).2 with hneg | hpos
    · exact hmain (-δ) hbal.neg (by rwa [hbal.balancedMass_neg_eq])
        (by rw [dotInt_neg_right, hdot, neg_zero]) (fun j hj ↦ hi₀_max j (by simpa using hj))
        (by simp; omega)
    · exact hmain δ hbal hmass hdot hi₀_max hpos
  intro γ hbalγ hmassγ hdotγ hmaxγ hposγ
  let low : Finset (Fin k) := Finset.univ.filter (· < i₀)
  have hsplit : dotInt S γ = γ i₀ * S i₀ + ∑ j ∈ low, γ j * S j := by
    have hsub : ∀ j : Fin k, j ∉ insert i₀ low → γ j * S j = 0 := fun j hj ↦ by
      simp only [low, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      have hjn : γ j = 0 := by
        by_contra hne'
        exact absurd (hmaxγ j hne') (not_le.mpr (lt_of_le_of_ne (not_lt.mp hj.2) (Ne.symm hj.1)))
      simp [hjn]
    rw [dotInt_def, ← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hsub j hj),
      Finset.sum_insert (by simp [low])]
  have hi₀_pos : 0 < (i₀ : ℕ) := by
    by_contra h0; have hsum : ∑ j : Fin k, γ j = 0 := (isBalanced_iff γ).mp hbalγ
    have hzero : ∀ j : Fin k, j ≠ i₀ → γ j = 0 := fun j hj ↦ by
      by_contra hne'
      exact hj (Fin.ext (by have := Fin.le_iff_val_le_val.mp (hmaxγ j hne'); omega))
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hzero j hj) (by simp)] at hsum; omega
  have hpow_nonneg : 0 ≤ b ^ ((i₀ : ℕ) - 1) := pow_nonneg (by omega) _
  have hlow : -((q : ℤ) * b ^ ((i₀ : ℕ) - 1)) ≤ ∑ j ∈ low, γ j * S j := by
    have hneg_sum : (∑ j ∈ low, ((-γ j).toNat : ℤ)) ≤ q := by
      have hle_bal : ∑ j ∈ low, (-γ j).toNat ≤ balancedMass (-γ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
      rw [hbalγ.balancedMass_neg_eq] at hle_bal; exact_mod_cast hle_bal.trans hmassγ
    calc -((q : ℤ) * b ^ ((i₀ : ℕ) - 1))
        ≤ -(∑ j ∈ low, ((-γ j).toNat : ℤ)) * b ^ ((i₀ : ℕ) - 1) := by nlinarith
      _ = ∑ j ∈ low, -((-γ j).toNat : ℤ) * b ^ ((i₀ : ℕ) - 1) := by
            simp [← Finset.sum_mul, Finset.sum_neg_distrib]
      _ ≤ ∑ j ∈ low, γ j * S j := Finset.sum_le_sum fun j hj ↦ by
            have hpow : b ^ (j : ℕ) ≤ b ^ ((i₀ : ℕ) - 1) :=
              pow_le_pow_right₀ (by omega) (Nat.le_pred_of_lt (Finset.mem_filter.mp hj).2)
            have hSj : 0 ≤ S j := pow_nonneg (by omega) _
            have h1 : -((-γ j).toNat : ℤ) ≤ γ j := by omega
            have h2 : -((-γ j).toNat : ℤ) ≤ 0 := by omega
            exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right h1 hSj)
  have hpow_eq : S i₀ = b * b ^ ((i₀ : ℕ) - 1) := by
    change b ^ (i₀ : ℕ) = b * b ^ ((i₀ : ℕ) - 1); rw [← pow_succ', Nat.sub_add_cancel hi₀_pos]
  have hpow_pos : 0 < b ^ ((i₀ : ℕ) - 1) := pow_pos (by omega) _
  have hmain_lt : (q : ℤ) * b ^ ((i₀ : ℕ) - 1) < γ i₀ * S i₀ := by
    rw [hpow_eq]; have : (q : ℤ) < b := by omega
    have : b ≤ γ i₀ * b := le_mul_of_one_le_left (by omega) hposγ; nlinarith
  omega
/-- The least diameter `L_k(q)` of a `k`-element integer alphabet with no nonzero `q`-relation. -/
noncomputable def minRelFreeDiam (k q : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S : Fin k → ℤ, HasNoShortRelInt q S ∧ alphabetDiam S = d}
/-- Definitional unfolding of `minRelFreeDiam`. -/
theorem minRelFreeDiam_def (k q : ℕ) : minRelFreeDiam k q =
    sInf {d : ℕ | ∃ S : Fin k → ℤ, HasNoShortRelInt q S ∧ alphabetDiam S = d} := rfl
/-- Any relation-free integer `k`-alphabet bounds `minRelFreeDiam k q` from above. -/
theorem minRelFreeDiam_le {k q : ℕ} {S : Fin k → ℤ} (hS : HasNoShortRelInt q S) :
    minRelFreeDiam k q ≤ alphabetDiam S := Nat.sInf_le ⟨S, hS, rfl⟩
/-- Some relation-free integer `k`-alphabet attains `minRelFreeDiam k q`. -/
theorem exists_hasNoShortRelInt_alphabetDiam_eq_minRelFreeDiam (k q : ℕ) :
    ∃ S : Fin k → ℤ, HasNoShortRelInt q S ∧ alphabetDiam S = minRelFreeDiam k q := by
  obtain ⟨S₀, hS₀⟩ := exists_hasNoShortRelInt k q
  exact Nat.sInf_mem (⟨alphabetDiam S₀, S₀, hS₀, rfl⟩ : Set.Nonempty
    {d : ℕ | ∃ S : Fin k → ℤ, HasNoShortRelInt q S ∧ alphabetDiam S = d})
/-- Lower bound criterion for `minRelFreeDiam k q`. -/
theorem le_minRelFreeDiam {k q d : ℕ}
    (hle : ∀ S : Fin k → ℤ, HasNoShortRelInt q S → d ≤ alphabetDiam S) :
    d ≤ minRelFreeDiam k q := by
  obtain ⟨S, hS, hdiam⟩ := exists_hasNoShortRelInt_alphabetDiam_eq_minRelFreeDiam k q
  exact hdiam ▸ hle S hS
/-- For any real alphabet `T` with no short `q`-relation, `minModelDiam q T = minRelFreeDiam`. -/
theorem HasNoShortRel.minModelDiam_eq_minRelFreeDiam {k q : ℕ} {T : Fin k → ℝ}
    (hT : HasNoShortRel q T) : minModelDiam q T = minRelFreeDiam k q := by
  simp only [minModelDiam_def, minRelFreeDiam_def]; congr 1; ext d
  exact ⟨fun ⟨S, hS, hd⟩ ↦ ⟨S, hT.isOrderModel_iff.mp hS, hd⟩,
    fun ⟨S, hS, hd⟩ ↦ ⟨S, hT.isOrderModel_iff.mpr hS, hd⟩⟩
/-- `minRelFreeDiam k q ≤ universalModelDiam k q`. -/
theorem minRelFreeDiam_le_universalModelDiam (k q : ℕ) :
    minRelFreeDiam k q ≤ universalModelDiam k q := by
  obtain ⟨S, hS, _⟩ := exists_hasNoShortRelInt_alphabetDiam_eq_minRelFreeDiam k q
  have hT : HasNoShortRel q (fun i ↦ (S i : ℝ)) := (hasNoShortRelInt_iff_hasNoShortRel S).mp hS
  rw [← hT.minModelDiam_eq_minRelFreeDiam]; exact minModelDiam_le_universalModelDiam hT.1
end RelationFreeDiam

section ElementaryProperties

/-- Reflecting both alphabets (`t ↦ -t` and reversing indices) preserves `q`-equivalence
(`M-lem:elementary` (1)). -/
theorem isOrderEquiv_rev_neg {m q : ℕ} {T₁ T₂ : Fin m → ℝ} (h : IsOrderEquiv q T₁ T₂) :
    IsOrderEquiv q (fun i ↦ -T₁ (Fin.rev i)) (fun i ↦ -T₂ (Fin.rev i)) := by
  let rev : Fin m ≃ Fin m := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have sm_rev : ∀ {T : Fin m → ℝ}, StrictMono T → StrictMono fun i ↦ -T (Fin.rev i) :=
    fun hT _ _ hij ↦ neg_lt_neg (hT (Fin.rev_lt_rev.mpr hij))
  refine ⟨sm_rev h.1, sm_rev h.2.1, fun δ hbal hmass ↦ ?_⟩
  let δ' : Fin m → ℤ := δ ∘ Fin.rev
  have hbal' : IsBalanced δ' := by
    rw [isBalanced_iff]; exact (Equiv.sum_comp rev δ).trans ((isBalanced_iff δ).mp hbal)
  have hmass' : balancedMass δ' = balancedMass δ := by
    rw [balancedMass_def, balancedMass_def]; exact Equiv.sum_comp rev fun i ↦ (δ i).toNat
  have hdot : ∀ T : Fin m → ℝ, dotReal (fun i ↦ -T (Fin.rev i)) δ = -dotReal T δ' := fun T ↦ by
    simp only [dotReal_def, mul_neg, Finset.sum_neg_distrib, neg_inj]
    simpa [rev, δ'] using (Equiv.sum_comp rev fun i ↦ (δ i : ℝ) * T (Fin.rev i)).symm
  rw [hdot T₁, hdot T₂, neg_eq_zero, neg_eq_zero]; exact h.2.2 δ' hbal' (hmass'.symm ▸ hmass)

/-- Reflection equivalence for `IsOrderEquiv`. -/
theorem isOrderEquiv_rev_neg_iff {m q : ℕ} {T₁ T₂ : Fin m → ℝ} :
    IsOrderEquiv q (fun i ↦ -T₁ (Fin.rev i)) (fun i ↦ -T₂ (Fin.rev i)) ↔
      IsOrderEquiv q T₁ T₂ := ⟨fun h ↦ by simpa using isOrderEquiv_rev_neg h, isOrderEquiv_rev_neg⟩
/-- Reflecting both `T` and an integer model `S` preserves `IsOrderModel`. -/
theorem isOrderModel_rev_neg {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} (h : IsOrderModel q T S) :
    IsOrderModel q (fun i ↦ -T (Fin.rev i)) (fun i ↦ -S (Fin.rev i)) := by
  rw [isOrderModel_def]; simpa only [Int.cast_neg] using isOrderEquiv_rev_neg h
/-- Translating a real alphabet by a constant preserves `q`-equivalence. -/
theorem isOrderEquiv_add_const_right {m q : ℕ} {T : Fin m → ℝ} (hT : StrictMono T) (e : ℝ) :
    IsOrderEquiv q T (fun i ↦ T i + e) :=
  ⟨hT, fun _ _ hij ↦ add_lt_add_left (hT hij) e,
    fun δ hbal _ ↦ by rw [dotReal_add_const_of_isBalanced T e hbal]⟩
/-- Scaling a real alphabet by a positive real constant preserves `q`-equivalence. -/
theorem isOrderEquiv_const_mul_right {m q : ℕ} {T : Fin m → ℝ} (hT : StrictMono T) {c : ℝ}
    (hc : 0 < c) : IsOrderEquiv q T (fun i ↦ c * T i) :=
  ⟨hT, fun _ _ hij ↦ mul_lt_mul_of_pos_left (hT hij) hc,
    fun _ _ _ ↦ by rw [dotReal_const_mul, mul_eq_zero, or_iff_right hc.ne']⟩
/-- Translating an integer model by `e` preserves `IsOrderModel` (`M-lem:elementary` (1)). -/
theorem isOrderModel_add_const {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} (e : ℤ)
    (h : IsOrderModel q T S) : IsOrderModel q T (fun i ↦ S i + e) := by
  have heqv : IsOrderEquiv q (fun i ↦ (S i : ℝ)) (fun i ↦ (S i : ℝ) + (e : ℝ)) :=
    isOrderEquiv_add_const_right (fun _ _ hij ↦ Int.cast_lt.mpr (h.strictMono_int hij)) (e : ℝ)
  exact h.trans (by simpa [Int.cast_add] using heqv)
/-- Scaling an integer model by a positive integer `c` preserves `IsOrderModel`
(`M-lem:elementary` (1)). -/
theorem isOrderModel_const_mul {m q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} {c : ℤ} (hc : 0 < c)
    (h : IsOrderModel q T S) : IsOrderModel q T (fun i ↦ c * S i) := by
  have heqv : IsOrderEquiv q (fun i ↦ (S i : ℝ)) (fun i ↦ (c : ℝ) * (S i : ℝ)) :=
    isOrderEquiv_const_mul_right (fun _ _ hij ↦ Int.cast_lt.mpr (h.strictMono_int hij))
      (Int.cast_pos.mpr hc)
  exact h.trans (by simpa [Int.cast_mul] using heqv)

/-- The gcd of the absolute values of the entries of `S : Fin m → ℤ`. -/
def alphabetGcd {m : ℕ} (S : Fin m → ℤ) : ℕ := Finset.univ.gcd fun i ↦ (S i).natAbs
/-- Definitional unfolding of `alphabetGcd`. -/
theorem alphabetGcd_def {m : ℕ} (S : Fin m → ℤ) :
    alphabetGcd S = Finset.univ.gcd fun i ↦ (S i).natAbs := rfl
/-- Dividing an integer alphabet by `alphabetGcd S`. -/
def gcdReduce {m : ℕ} (S : Fin m → ℤ) : Fin m → ℤ := fun i ↦ S i / (alphabetGcd S : ℤ)
/-- Definitional unfolding of `gcdReduce`. -/
theorem gcdReduce_def {m : ℕ} (S : Fin m → ℤ) :
    gcdReduce S = fun i ↦ S i / (alphabetGcd S : ℤ) := rfl

/-- A strictly increasing alphabet of length at least `2` has positive `alphabetGcd`. -/
theorem alphabetGcd_pos_of_strictMono {m : ℕ} (hm : 2 ≤ m) {S : Fin m → ℤ} (hS : StrictMono S) :
    0 < alphabetGcd S := by
  have hne : S ⟨0, by omega⟩ ≠ 0 ∨ S ⟨1, by omega⟩ ≠ 0 := by
    have := hS (by simp [Fin.lt_def] : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩); omega
  rw [alphabetGcd_def, Nat.pos_iff_ne_zero, ne_eq, Finset.gcd_eq_zero_iff]; push Not
  rcases hne with h0 | h1
  · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, Int.natAbs_ne_zero.mpr h0⟩
  · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, Int.natAbs_ne_zero.mpr h1⟩

private lemma alphabetGcd_mul_gcdReduce {m : ℕ} (S : Fin m → ℤ) (i : Fin m) :
    (alphabetGcd S : ℤ) * gcdReduce S i = S i :=
  Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
/-- Dividing a model of length `≥ 2` by `alphabetGcd` preserves `IsOrderModel`
(`M-lem:elementary` (2)). -/
theorem isOrderModel_gcdReduce {m q : ℕ} (hm : 2 ≤ m) {T : Fin m → ℝ} {S : Fin m → ℤ}
    (h : IsOrderModel q T S) : IsOrderModel q T (gcdReduce S) := by
  have hgcd := alphabetGcd_pos_of_strictMono hm h.strictMono_int
  have hgcdZ : (0 : ℤ) < (alphabetGcd S : ℤ) := Int.natCast_pos.mpr hgcd
  have hsm : StrictMono (gcdReduce S) := fun i j hij ↦ lt_of_mul_lt_mul_left
    (by rw [alphabetGcd_mul_gcdReduce, alphabetGcd_mul_gcdReduce]; exact h.strictMono_int hij)
    hgcdZ.le
  refine isOrderModel_iff_int.mpr ⟨h.strictMono_real, hsm, fun δ hbal hmass ↦ ?_⟩
  have hdot : dotInt S δ = (alphabetGcd S : ℤ) * dotInt (gcdReduce S) δ := by
    rw [← dotInt_const_mul]; congr 1; ext i; exact (alphabetGcd_mul_gcdReduce S i).symm
  rw [(isOrderModel_iff_int.mp h).2.2 δ hbal hmass, hdot, mul_eq_zero, or_iff_right hgcdZ.ne']
/-- Dividing a strictly increasing alphabet of length `≥ 2` starting at `0` by `alphabetGcd`
produces a primitive alphabet (`M-lem:elementary` (2)). -/
theorem isPrimitiveAlphabet_gcdReduce {m : ℕ} (hm : 2 ≤ m) {S : Fin m → ℤ} (hS : StrictMono S)
    (hpos : 0 < m) (h0 : S ⟨0, hpos⟩ = 0) : IsPrimitiveAlphabet (gcdReduce S) := by
  have hgcd := alphabetGcd_pos_of_strictMono hm hS
  refine ⟨hpos, by simp [gcdReduce, h0], ?_⟩
  have hdvd : alphabetGcd S * (Finset.univ.gcd fun i ↦ (gcdReduce S i).natAbs) ∣ alphabetGcd S := by
    rw [alphabetGcd_def]; refine Finset.dvd_gcd fun i _ ↦ ?_
    rw [show (S i).natAbs = alphabetGcd S * (gcdReduce S i).natAbs by
      rw [← alphabetGcd_mul_gcdReduce S i, Int.natAbs_mul, Int.natAbs_natCast]]
    exact Nat.mul_dvd_mul_left _ (Finset.gcd_dvd (Finset.mem_univ i))
  exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hgcd).mp (by simpa using hdvd))
/-- `gcdReduce` does not increase the diameter of a monotone alphabet (`M-lem:elementary` (2)). -/
theorem alphabetDiam_gcdReduce_le {m : ℕ} {S : Fin m → ℤ} (hS : Monotone S) :
    alphabetDiam (gcdReduce S) ≤ alphabetDiam S := by
  rcases m with _ | n
  · simp
  · have hm : 0 < n + 1 := Nat.succ_pos n
    by_cases hgcd : 0 < alphabetGcd S
    · have hsm : Monotone (gcdReduce S) := fun i j hij ↦ le_of_mul_le_mul_left
        (by rw [alphabetGcd_mul_gcdReduce, alphabetGcd_mul_gcdReduce]; exact hS hij)
        (Int.natCast_pos.mpr hgcd)
      have hcast :
          ((alphabetGcd S * alphabetDiam (gcdReduce S) : ℕ) : ℤ) = (alphabetDiam S : ℤ) := by
        rw [Nat.cast_mul, intCast_alphabetDiam hm hsm, intCast_alphabetDiam hm hS, mul_sub,
          alphabetGcd_mul_gcdReduce, alphabetGcd_mul_gcdReduce]
      rw [← Int.ofNat.inj hcast]; exact Nat.le_mul_of_pos_left _ hgcd
    · have hgcd0 : alphabetGcd S = 0 := by omega
      simp [gcdReduce, hgcd0]
/-- Every order-preserving `q`-model of length `m ≥ 2` can be replaced by a primitive model of no
larger diameter (`M-lem:elementary` (2)). -/
theorem exists_primitive_isOrderModel_alphabetDiam_le {m q : ℕ} (hm : 2 ≤ m) {T : Fin m → ℝ}
    {S : Fin m → ℤ} (h : IsOrderModel q T S) :
    ∃ S' : Fin m → ℤ,
      IsOrderModel q T S' ∧ IsPrimitiveAlphabet S' ∧ alphabetDiam S' ≤ alphabetDiam S := by
  have hpos : 0 < m := by omega
  let S₁ : Fin m → ℤ := fun i ↦ S i + (-S ⟨0, hpos⟩)
  have hS₁ : IsOrderModel q T S₁ := isOrderModel_add_const (-S ⟨0, hpos⟩) h
  exact ⟨gcdReduce S₁, isOrderModel_gcdReduce hm hS₁,
    isPrimitiveAlphabet_gcdReduce hm hS₁.strictMono_int hpos (by simp [S₁]),
    (alphabetDiam_gcdReduce_le hS₁.strictMono_int.monotone).trans
      (alphabetDiam_add_const S (-S ⟨0, hpos⟩)).le⟩
/-- When `2 ≤ m` and `T` admits a `q`-model, there is a primitive `q`-model attaining
`minModelDiam q T` (`M-lem:elementary` (2)). -/
theorem exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam {m q : ℕ} (hm : 2 ≤ m)
    {T : Fin m → ℝ} (hex : ∃ S : Fin m → ℤ, IsOrderModel q T S) :
    ∃ S : Fin m → ℤ,
      IsOrderModel q T S ∧ IsPrimitiveAlphabet S ∧ alphabetDiam S = minModelDiam q T := by
  obtain ⟨S₀, hS₀, hdiam₀⟩ := exists_isOrderModel_alphabetDiam_eq_minModelDiam hex
  obtain ⟨S, hS, hprim, hle⟩ := exists_primitive_isOrderModel_alphabetDiam_le hm hS₀
  exact ⟨S, hS, hprim, le_antisymm (hle.trans hdiam₀.le) (minModelDiam_le hS)⟩
/-- Every `q`-model attaining `minModelDiam q T` has coordinate gcd `1` after shifting its first
letter to `0` (`M-lem:elementary` (2)). -/
theorem alphabetGcd_sub_first_eq_one_of_alphabetDiam_eq_minModelDiam {m q : ℕ} (hm : 2 ≤ m)
    {T : Fin m → ℝ} {S : Fin m → ℤ} (hS : IsOrderModel q T S)
    (hdiam : alphabetDiam S = minModelDiam q T) :
    alphabetGcd (fun i ↦ S i + (-S ⟨0, by omega⟩)) = 1 := by
  have hpos : 0 < m := by omega
  let S₁ : Fin m → ℤ := fun i ↦ S i + (-S ⟨0, hpos⟩)
  have hS₁ : IsOrderModel q T S₁ := isOrderModel_add_const (-S ⟨0, hpos⟩) hS
  have hred : IsOrderModel q T (gcdReduce S₁) := isOrderModel_gcdReduce hm hS₁
  have hle : alphabetDiam S ≤ alphabetDiam (gcdReduce S₁) := hdiam ▸ minModelDiam_le hred
  have hS₁_diam : alphabetDiam S₁ = alphabetDiam S := alphabetDiam_add_const S (-S ⟨0, hpos⟩)
  have hgcd_pos : 0 < alphabetGcd S₁ := alphabetGcd_pos_of_strictMono hm hS₁.strictMono_int
  have hdiam_pos : 0 < alphabetDiam (gcdReduce S₁) :=
    alphabetDiam_pos_of_strictMono hm hred.strictMono_int
  rcases m with _ | n
  · omega
  · have hcast : ((alphabetGcd S₁ * alphabetDiam (gcdReduce S₁) : ℕ) : ℤ) =
        (alphabetDiam S₁ : ℤ) := by
      rw [Nat.cast_mul, intCast_alphabetDiam hpos hred.strictMono_int.monotone,
        intCast_alphabetDiam hpos hS₁.strictMono_int.monotone, mul_sub,
        alphabetGcd_mul_gcdReduce, alphabetGcd_mul_gcdReduce]
    have hmul_eq : alphabetGcd S₁ * alphabetDiam (gcdReduce S₁) = alphabetDiam S₁ :=
      Int.ofNat.inj hcast
    nlinarith [hle, hS₁_diam]
private lemma sum_extend_zero {m k : ℕ} {M : Type*} [AddCommMonoid M]
    {ι : Fin k → Fin m} (hι : Function.Injective ι) (δ : Fin k → ℤ)
    (f : Fin m → ℤ → M) (hf0 : ∀ j, f j 0 = 0) :
    ∑ j : Fin m, f j (Function.extend ι δ (fun _ ↦ (0 : ℤ)) j) =
      ∑ i : Fin k, f (ι i) (δ i) := by
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin k)).image ι))
    (fun j _ hj ↦ by rw [Function.extend_apply' δ _ j (by simpa [Set.mem_range] using hj), hf0 j])]
  rw [Finset.sum_image (fun i _ j _ hij ↦ hι hij)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hι.extend_apply δ _ i]
/-- Restricting `q`-equivalent alphabets along a strictly increasing index map `ι` preserves
`q`-equivalence (`M-lem:elementary` (3)). -/
theorem IsOrderEquiv.comp {m k q : ℕ} {T₁ T₂ : Fin m → ℝ} {ι : Fin k → Fin m}
    (hι : StrictMono ι) (h : IsOrderEquiv q T₁ T₂) : IsOrderEquiv q (T₁ ∘ ι) (T₂ ∘ ι) := by
  classical
  refine ⟨h.1.comp hι, h.2.1.comp hι, fun δ hbal hmass ↦ ?_⟩
  let δ' : Fin m → ℤ := Function.extend ι δ (fun _ ↦ (0 : ℤ))
  have hbal' : IsBalanced δ' := by
    rw [isBalanced_iff]
    exact (sum_extend_zero hι.injective δ (fun _ (x : ℤ) ↦ x) fun _ ↦ rfl).trans
      ((isBalanced_iff δ).mp hbal)
  have hmass' : balancedMass δ' = balancedMass δ :=
    sum_extend_zero hι.injective δ (fun _ (x : ℤ) ↦ x.toNat) fun _ ↦ rfl
  have hdot : ∀ T : Fin m → ℝ, dotReal (T ∘ ι) δ = dotReal T δ' := fun T ↦
    (sum_extend_zero hι.injective δ (fun j (x : ℤ) ↦ (x : ℝ) * T j) fun _ ↦ by simp).symm
  rw [hdot T₁, hdot T₂]; exact h.2.2 δ' hbal' (hmass'.symm ▸ hmass)
/-- Restricting a `q`-model along `ι` produces a `q`-model of the sub-alphabet
(`M-lem:elementary` (3)). -/
theorem IsOrderModel.comp {m k q : ℕ} {T : Fin m → ℝ} {S : Fin m → ℤ} {ι : Fin k → Fin m}
    (hι : StrictMono ι) (h : IsOrderModel q T S) : IsOrderModel q (T ∘ ι) (S ∘ ι) :=
  IsOrderEquiv.comp hι h
/-- Sub-alphabet diameter cannot exceed the ambient alphabet diameter for monotone `S`. -/
theorem alphabetDiam_comp_le {m k : ℕ} {S : Fin m → ℤ} (hS : Monotone S) {ι : Fin k → Fin m}
    (hι : StrictMono ι) : alphabetDiam (S ∘ ι) ≤ alphabetDiam S := by
  rcases k with _ | k'
  · simp
  · have hk : 0 < k' + 1 := Nat.succ_pos k'; have hm : 0 < m := Fin.pos (ι ⟨0, hk⟩)
    rw [← Int.ofNat_le, intCast_alphabetDiam hk (hS.comp hι.monotone), intCast_alphabetDiam hm hS]
    exact sub_le_sub (hS (by simp only [Fin.le_iff_val_le_val]; omega))
      (hS (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
/-- Restricting along `ι` does not increase `minModelDiam` whenever the ambient alphabet admits a
model (`M-lem:elementary` (3)). -/
theorem minModelDiam_comp_le {m k q : ℕ} {T : Fin m → ℝ} {ι : Fin k → Fin m}
    (hι : StrictMono ι) (hex : ∃ S : Fin m → ℤ, IsOrderModel q T S) :
    minModelDiam q (T ∘ ι) ≤ minModelDiam q T := by
  obtain ⟨S, hS, hdiam⟩ := exists_isOrderModel_alphabetDiam_eq_minModelDiam hex
  exact hdiam ▸ (minModelDiam_le (hS.comp hι)).trans
    (alphabetDiam_comp_le hS.strictMono_int.monotone hι)
/-- `H_0(q) = 0`. -/
@[simp, grind =] theorem universalModelDiam_zero (q : ℕ) : universalModelDiam 0 q = 0 := by
  refine le_antisymm (universalModelDiam_le fun T hT ↦ ?_) (Nat.zero_le _)
  have hS : IsOrderModel q T Fin.elim0 := isOrderModel_iff_int.mpr ⟨hT, fun i ↦ Fin.elim0 i,
    fun δ _ _ ↦ by simp [dotReal_def, dotInt_def]⟩
  simpa using minModelDiam_le hS
/-- `H_1(q) = 0` (`M-lem:elementary` (4)). -/
@[simp, grind =] theorem universalModelDiam_one (q : ℕ) : universalModelDiam 1 q = 0 := by
  refine le_antisymm (universalModelDiam_le fun T hT ↦ ?_) (Nat.zero_le _)
  have hS : IsOrderModel q T (fun _ ↦ 0) := isOrderModel_iff_int.mpr
    ⟨hT, Subsingleton.strictMono _, fun δ hbal _ ↦ by
      have h0 : δ = 0 := by
        ext i; have hs : ∑ j : Fin 1, δ j = 0 := (isBalanced_iff δ).mp hbal
        rw [Fin.sum_univ_one] at hs; simpa [show i = 0 from Subsingleton.elim _ _] using hs
      subst h0; simp⟩
  simpa using minModelDiam_le hS
private lemma isOrderModel_two_zero_one {q : ℕ} {T : Fin 2 → ℝ} (hT : StrictMono T) :
    IsOrderModel q T ![0, 1] := by
  refine isOrderModel_iff_int.mpr ⟨hT, by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all,
    fun δ hbal _ ↦ ?_⟩
  have hsum : δ 0 + δ 1 = 0 := by simpa [Fin.sum_univ_two] using (isBalanced_iff δ).mp hbal
  have hd0 : δ 0 = -δ 1 := by omega
  have hdotR : dotReal T δ = (δ 1 : ℝ) * (T 1 - T 0) := by
    simp [dotReal_def, Fin.sum_univ_two, hd0]; ring
  have hdotI : dotInt ![0, 1] δ = δ 1 := by simp [dotInt_def, Fin.sum_univ_two, hd0]
  have hpos : T 1 - T 0 ≠ 0 := sub_ne_zero.mpr (hT (by decide : (0 : Fin 2) < 1)).ne'
  rw [hdotR, hdotI, mul_eq_zero, or_iff_left hpos, Int.cast_eq_zero]
/-- `H_2(q) = 1` (`M-lem:elementary` (4)). -/
@[simp, grind =] theorem universalModelDiam_two (q : ℕ) : universalModelDiam 2 q = 1 := by
  refine le_antisymm (universalModelDiam_le fun T hT ↦ by
    simpa using minModelDiam_le (isOrderModel_two_zero_one (q := q) hT)) ?_
  let T₀ : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  have hT₀ : StrictMono T₀ := fun i j hij ↦ Nat.cast_lt.mpr hij
  exact (le_minModelDiam ⟨![0, 1], isOrderModel_two_zero_one hT₀⟩ fun _ hS ↦
    alphabetDiam_pos_of_strictMono (le_refl 2) hS.strictMono_int).trans
      (minModelDiam_le_universalModelDiam hT₀)
end ElementaryProperties

section TranslatedCoordinates

/-- Delete coordinate `0` from a vector `δ : Fin (n + 1) → ℤ`. -/
def deleteZero {n : ℕ} (δ : Fin (n + 1) → ℤ) : Fin n → ℤ := fun i ↦ δ i.succ
/-- Definitional unfolding of `deleteZero`. -/
theorem deleteZero_def {n : ℕ} (δ : Fin (n + 1) → ℤ) : deleteZero δ = fun i ↦ δ i.succ := rfl
@[simp, grind =] theorem deleteZero_apply {n : ℕ} (δ : Fin (n + 1) → ℤ) (i : Fin n) :
    deleteZero δ i = δ i.succ := rfl
/-- Restore coordinate `0` of a balanced vector from its deleted coordinates `v : Fin n → ℤ`. -/
def restoreZero {n : ℕ} (v : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.cons (-∑ i, v i) v
/-- Definitional unfolding of `restoreZero`. -/
theorem restoreZero_def {n : ℕ} (v : Fin n → ℤ) :
    restoreZero v = Fin.cons (-∑ i, v i) v := rfl
@[simp, grind =] theorem restoreZero_zero {n : ℕ} (v : Fin n → ℤ) :
    restoreZero v 0 = -∑ i, v i := rfl
@[simp, grind =] theorem restoreZero_succ {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    restoreZero v i.succ = v i := rfl
/-- `restoreZero v` is always balanced. -/
theorem isBalanced_restoreZero {n : ℕ} (v : Fin n → ℤ) : IsBalanced (restoreZero v) := by
  rw [isBalanced_iff, Fin.sum_univ_succ]; simp
@[simp, grind =] theorem deleteZero_restoreZero {n : ℕ} (v : Fin n → ℤ) :
    deleteZero (restoreZero v) = v := by ext i; simp
/-- Restoring coordinate `0` recovers any balanced vector from its deleted form. -/
theorem IsBalanced.restoreZero_deleteZero {n : ℕ} {δ : Fin (n + 1) → ℤ} (h : IsBalanced δ) :
    restoreZero (deleteZero δ) = δ := by
  ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
  have hsum : δ 0 + ∑ j : Fin n, δ j.succ = 0 := by
    rw [← Fin.sum_univ_succ]; exact (isBalanced_iff δ).mp h
  simp only [restoreZero_zero, deleteZero_apply]; omega
/-- Translate `T : Fin (n + 1) → ℝ` by subtracting `T 0` and deleting coordinate `0`. -/
def translateZero {n : ℕ} (T : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i ↦ T i.succ - T 0
/-- Definitional unfolding of `translateZero`. -/
theorem translateZero_def {n : ℕ} (T : Fin (n + 1) → ℝ) :
    translateZero T = fun i ↦ T i.succ - T 0 := rfl
@[simp, grind =] theorem translateZero_apply {n : ℕ} (T : Fin (n + 1) → ℝ) (i : Fin n) :
    translateZero T i = T i.succ - T 0 := rfl
/-- All coordinates of `translateZero T` are positive when `T` is strictly increasing. -/
theorem translateZero_pos {n : ℕ} {T : Fin (n + 1) → ℝ} (hT : StrictMono T) (i : Fin n) :
    0 < translateZero T i := sub_pos.mpr (hT (Fin.succ_pos i))
/-- `translateZero T` is strictly increasing when `T` is strictly increasing. -/
theorem translateZero_strictMono {n : ℕ} {T : Fin (n + 1) → ℝ} (hT : StrictMono T) :
    StrictMono (translateZero T) := fun _ _ hij ↦
  sub_lt_sub_right (hT (Fin.succ_lt_succ_iff.mpr hij)) (T 0)
/-- When `1 ≤ n` and `T` is strictly increasing, `translateZero T ≠ 0`. -/
theorem translateZero_ne_zero {n : ℕ} (hn : 1 ≤ n) {T : Fin (n + 1) → ℝ} (hT : StrictMono T) :
    translateZero T ≠ 0 := fun h0 ↦ by
  have hpos := translateZero_pos hT ⟨0, hn⟩
  have hz : translateZero T ⟨0, hn⟩ = 0 := congrFun h0 ⟨0, hn⟩; linarith
/-- Pairing a balanced vector `δ` with `T` equals pairing `deleteZero δ` with `translateZero T`. -/
theorem IsBalanced.dotReal_eq_sum_translateZero {n : ℕ} (T : Fin (n + 1) → ℝ)
    {δ : Fin (n + 1) → ℤ} (hδ : IsBalanced δ) :
    dotReal T δ = ∑ i : Fin n, (deleteZero δ i : ℝ) * translateZero T i := by
  have h0 : δ 0 = -∑ i : Fin n, δ i.succ := by
    have hs : δ 0 + ∑ i : Fin n, δ i.succ = 0 := by
      rw [← Fin.sum_univ_succ]; exact (isBalanced_iff δ).mp hδ
    omega
  rw [dotReal_def, Fin.sum_univ_succ, h0]
  simp only [Int.cast_neg, Int.cast_sum, neg_mul, deleteZero_apply, translateZero_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
/-- Pairing `restoreZero v` with `T` equals pairing `v` with `translateZero T`. -/
theorem dotReal_restoreZero {n : ℕ} (T : Fin (n + 1) → ℝ) (v : Fin n → ℤ) :
    dotReal T (restoreZero v) = ∑ i : Fin n, (v i : ℝ) * translateZero T i := by
  rw [(isBalanced_restoreZero v).dotReal_eq_sum_translateZero T, deleteZero_restoreZero]
/-- The rational subspace `V ⊆ ℚ^n` spanned by deleted rows of all vanishing `q`-relations. -/
noncomputable def shortRelSubspace {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ {v : Fin n → ℚ | ∃ δ ∈ zeroProfile q T, v = fun i ↦ (deleteZero δ i : ℚ)}
/-- Definitional unfolding of `shortRelSubspace`. -/
theorem shortRelSubspace_def {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) : shortRelSubspace q T =
    Submodule.span ℚ
      {v : Fin n → ℚ | ∃ δ ∈ zeroProfile q T, v = fun i ↦ (deleteZero δ i : ℚ)} := rfl
/-- Every deleted row of a vanishing `q`-relation lies in `shortRelSubspace q T`. -/
theorem deleteZero_mem_shortRelSubspace {n q : ℕ} {T : Fin (n + 1) → ℝ} {δ : Fin (n + 1) → ℤ}
    (hδ : δ ∈ zeroProfile q T) : (fun i ↦ (deleteZero δ i : ℚ)) ∈ shortRelSubspace q T :=
  Submodule.subset_span ⟨δ, hδ, rfl⟩
/-- The complete short-relation rank `r = dim V`. -/
noncomputable def shortRelRank {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) : ℕ :=
  Module.finrank ℚ (shortRelSubspace q T)
/-- Definitional unfolding of `shortRelRank`. -/
theorem shortRelRank_def {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    shortRelRank q T = Module.finrank ℚ (shortRelSubspace q T) := rfl
/-- The kernel dimension `d = n - r` (for `m = n + 1`, `d = m - 1 - r`). -/
noncomputable def kernelDim {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) : ℕ := n - shortRelRank q T
/-- Definitional unfolding of `kernelDim`. -/
theorem kernelDim_def {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    kernelDim q T = n - shortRelRank q T := rfl
/-- The real kernel `L = ker_ℝ V ⊆ ℝ^n` cut out by `shortRelSubspace q T`. -/
noncomputable def realKernel {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | ∀ v ∈ shortRelSubspace q T, ∑ i, (v i : ℝ) * x i = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hx hy v hv ↦ by simp [mul_add, Finset.sum_add_distrib, hx v hv, hy v hv]
  smul_mem' := fun _ _ hx v hv ↦ by simp [mul_left_comm, ← Finset.mul_sum, hx v hv]
/-- Definitional unfolding of `realKernel`. -/
theorem realKernel_def {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    (realKernel q T : Set (Fin n → ℝ)) =
      {x : Fin n → ℝ | ∀ v ∈ shortRelSubspace q T, ∑ i, (v i : ℝ) * x i = 0} := rfl
@[simp, grind =] theorem mem_realKernel_iff {n q : ℕ} {T : Fin (n + 1) → ℝ} {x : Fin n → ℝ} :
    x ∈ realKernel q T ↔ ∀ v ∈ shortRelSubspace q T, ∑ i, (v i : ℝ) * x i = 0 := Iff.rfl
/-- Membership in `realKernel q T` in terms of `zeroProfile q T`. -/
theorem mem_realKernel_iff_forall_zeroProfile {n q : ℕ} {T : Fin (n + 1) → ℝ} {x : Fin n → ℝ} :
    x ∈ realKernel q T ↔ ∀ δ ∈ zeroProfile q T, ∑ i, (deleteZero δ i : ℝ) * x i = 0 := by
  refine ⟨fun hx δ hδ ↦ by exact_mod_cast hx _ (deleteZero_mem_shortRelSubspace hδ),
    fun hx v hv ↦ ?_⟩
  rw [shortRelSubspace_def] at hv
  induction hv using Submodule.span_induction with
  | mem w hw => obtain ⟨δ, hδ, rfl⟩ := hw; exact_mod_cast hx δ hδ
  | zero => simp
  | add _ _ _ _ hw₁ hw₂ => simp [add_mul, Finset.sum_add_distrib, hw₁, hw₂]
  | smul _ _ _ hw => simp [mul_assoc, ← Finset.mul_sum, hw]
/-- `translateZero T` lies in `realKernel q T`. -/
theorem translateZero_mem_realKernel {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    translateZero T ∈ realKernel q T := by
  rw [mem_realKernel_iff_forall_zeroProfile]
  intro δ hδ; rw [← hδ.1.dotReal_eq_sum_translateZero T]; exact hδ.2.2
/-- `q`-equivalent alphabets have the same `shortRelSubspace`. -/
theorem shortRelSubspace_eq_of_isOrderEquiv {n q : ℕ} {T₁ T₂ : Fin (n + 1) → ℝ}
    (h : IsOrderEquiv q T₁ T₂) : shortRelSubspace q T₁ = shortRelSubspace q T₂ := by
  simp only [shortRelSubspace_def, h.zeroProfile_eq]
/-- `q`-equivalent alphabets have the same `realKernel`. -/
theorem realKernel_eq_of_isOrderEquiv {n q : ℕ} {T₁ T₂ : Fin (n + 1) → ℝ}
    (h : IsOrderEquiv q T₁ T₂) : realKernel q T₁ = realKernel q T₂ := by
  ext x; simp [mem_realKernel_iff, shortRelSubspace_eq_of_isOrderEquiv h]

private def dotMapQ {n k : ℕ} (u : Fin k → (Fin n → ℚ)) : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun x j := ∑ i, u j i * x i
  map_add' x y := by ext j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [mul_left_comm, ← Finset.mul_sum]

private lemma dotMapQ_range_eq_top {n k : ℕ} (u : Fin k → (Fin n → ℚ))
    (hu : LinearIndependent ℚ u) : LinearMap.range (dotMapQ u) = ⊤ := by
  by_contra hne
  have hlt := lt_top_iff_ne_top.mpr hne
  have hfin_lt : Module.finrank ℚ (LinearMap.range (dotMapQ u)) < Module.finrank ℚ (Fin k → ℚ) :=
    lt_of_lt_of_eq (Submodule.finrank_lt_finrank_of_lt hlt) (finrank_top _ _)
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (dotMapQ u))
  have hann_ne : (LinearMap.range (dotMapQ u)).dualAnnihilator ≠ ⊥ := fun hbot ↦ by
    have : 0 < Module.finrank ℚ (LinearMap.range (dotMapQ u)).dualAnnihilator := by omega
    rw [hbot, finrank_bot] at this; omega
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne
  let c : Fin k → ℚ := fun j ↦ f (Pi.single j 1)
  have hc_ne : c ≠ 0 := fun hc0 ↦ hf_ne (LinearMap.ext fun y ↦ by
    have hy : y = ∑ j : Fin k, y j • Pi.single j (1 : ℚ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum]
    simp [map_smul, show ∀ j, f (Pi.single j 1) = 0 from fun j ↦ congrFun hc0 j])
  have hcomb : ∑ j : Fin k, c j • u j = 0 := by
    ext i
    have hfi := (Submodule.mem_dualAnnihilator _).mp hf_mem _ ⟨Pi.single i 1, rfl⟩
    have hMx : dotMapQ u (Pi.single i 1) = ∑ j : Fin k, u j i • Pi.single j (1 : ℚ) := by
      ext j; simp [dotMapQ, Finset.sum_apply, Pi.single_apply]
    rw [hMx, map_sum] at hfi; simpa [c, Finset.sum_apply, smul_eq_mul, mul_comm] using hfi
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hu c hcomb))

private lemma dot_eq_zero_of_mem_span {n r : ℕ} {V : Submodule ℚ (Fin n → ℚ)}
    (b : Module.Basis (Fin r) ℚ V) {R : Type*} [CommRing R] (φ : ℚ →+* R)
    {y : Fin n → R} (hy : ∀ j : Fin r, ∑ i, φ ((b j).1 i) * y i = 0)
    {v : Fin n → ℚ} (hv : v ∈ V) : ∑ i, φ (v i) * y i = 0 := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (b.span_eq.symm ▸ Submodule.mem_top : (⟨v, hv⟩ : V) ∈ _)
  rw [show v = ∑ j : Fin r, c j • (b j).1 from by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using
      (congrArg Subtype.val hc).symm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc ∑ i : Fin n, φ (c j) * φ ((b j).1 i) * y i
      = φ (c j) * ∑ i : Fin n, φ ((b j).1 i) * y i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = 0 := by rw [hy j, mul_zero]

/-- The real dimension of `realKernel q T` equals `kernelDim q T = n - shortRelRank q T`. -/
theorem finrank_realKernel {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    Module.finrank ℝ (realKernel q T) = kernelDim q T := by
  let V := shortRelSubspace q T; let b : Module.Basis (Fin (shortRelRank q T)) ℚ V :=
    Module.finBasis ℚ V
  let u : Fin (shortRelRank q T) → (Fin n → ℚ) := fun j ↦ (b j).1
  have hM_range := dotMapQ_range_eq_top u (b.linearIndependent.map' V.subtype V.ker_subtype)
  choose w hw using fun k : Fin (shortRelRank q T) ↦
    LinearMap.mem_range.mp (hM_range.symm ▸ Submodule.mem_top : Pi.single k (1 : ℚ) ∈ _)
  let ev : (Fin n → ℝ) →ₗ[ℝ] (Fin (shortRelRank q T) → ℝ) :=
    { toFun := fun x j ↦ ∑ i, (u j i : ℝ) * x i
      map_add' := fun x y ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext j; simp [mul_left_comm, ← Finset.mul_sum] }
  have hev_range : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff]; intro y _
    rw [show y = ∑ k : Fin (shortRelRank q T), y k • Pi.single k (1 : ℝ) from by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ⟨fun i ↦ (w k i : ℝ), ?_⟩
    ext j; simpa [ev, dotMapQ, Pi.single_apply, apply_ite (Rat.cast (K := ℝ))] using
      congrArg (Rat.cast (K := ℝ)) (congrFun (hw k) j)
  have hev_ker : LinearMap.ker ev = realKernel q T := by
    ext x; rw [LinearMap.mem_ker, mem_realKernel_iff]
    exact ⟨fun hx _ hv ↦ dot_eq_zero_of_mem_span b (Rat.castHom ℝ) (fun j ↦ congrFun hx j) hv,
      fun hx ↦ by ext j; exact hx (u j) (b j).2⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker ev
  rw [hev_range, hev_ker, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
  rw [kernelDim_def]; omega

/-- For `1 ≤ n` and strictly increasing `T : Fin (n + 1) → ℝ`, `shortRelRank q T < n`. -/
theorem shortRelRank_lt {n : ℕ} (hn : 1 ≤ n) (q : ℕ) {T : Fin (n + 1) → ℝ}
    (hT : StrictMono T) : shortRelRank q T < n := by
  have hpos : 0 < Module.finrank ℝ (realKernel q T) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨translateZero T, translateZero_mem_realKernel q T⟩,
      ne_of_apply_ne Subtype.val (translateZero_ne_zero hn hT)⟩
  rw [finrank_realKernel, kernelDim_def] at hpos; omega

/-- For `1 ≤ n` and strictly increasing `T : Fin (n + 1) → ℝ`, `1 ≤ kernelDim q T`. -/
theorem one_le_kernelDim {n : ℕ} (hn : 1 ≤ n) (q : ℕ) {T : Fin (n + 1) → ℝ}
    (hT : StrictMono T) : 1 ≤ kernelDim q T := by
  rw [kernelDim_def]; have := shortRelRank_lt hn q hT; omega

private lemma exists_rat_span_realKernel {n : ℕ} (q : ℕ) (T : Fin (n + 1) → ℝ) :
    ∃ (d : ℕ) (u : Fin d → (Fin n → ℚ)) (c : Fin d → ℝ), d = kernelDim q T ∧
      (∀ k j, ∑ i, ((shortRelSubspace q T |> Module.finBasis ℚ) j).1 i * u k i = 0) ∧
      (translateZero T = ∑ k : Fin d, c k • fun i ↦ (u k i : ℝ)) := by
  let V := shortRelSubspace q T; let b := Module.finBasis ℚ V
  let uV : Fin (Module.finrank ℚ V) → (Fin n → ℚ) := fun j ↦ (b j).1
  let M := dotMapQ uV
  have hM_range : LinearMap.range M = ⊤ :=
    dotMapQ_range_eq_top uV (b.linearIndependent.map' V.subtype V.ker_subtype)
  have hKℚ_fin : Module.finrank ℚ (LinearMap.ker M) = kernelDim q T := by
    have hrank := LinearMap.finrank_range_add_finrank_ker M
    rw [hM_range, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
    rw [kernelDim_def, shortRelRank_def]; exact Nat.eq_sub_of_add_eq' hrank
  let d := kernelDim q T; let uK := Module.finBasisOfFinrankEq ℚ (LinearMap.ker M) hKℚ_fin
  let u : Fin d → (Fin n → ℚ) := fun k ↦ (uK k).1
  have hu_ker : ∀ k j, ∑ i, (b j).1 i * u k i = 0 := fun k j ↦
    congrFun (LinearMap.mem_ker.mp (uK k).2) j
  have hu_mem : ∀ k, (fun i ↦ (u k i : ℝ)) ∈ realKernel q T := fun k v hv ↦
    dot_eq_zero_of_mem_span b (Rat.castHom ℝ) (fun j ↦ by
      simpa using congrArg (Rat.cast (K := ℝ)) (hu_ker k j)) hv
  let uℝ : Fin d → realKernel q T := fun k ↦ ⟨fun i ↦ (u k i : ℝ), hu_mem k⟩
  have hsurj := dotMapQ_range_eq_top u
    (uK.linearIndependent.map' (LinearMap.ker M).subtype (LinearMap.ker M).ker_subtype)
  choose v hv using fun l : Fin d ↦
    LinearMap.mem_range.mp (hsurj.symm ▸ Submodule.mem_top : Pi.single l (1 : ℚ) ∈ _)
  have huℝ_indep : LinearIndependent ℝ uℝ := by
    rw [Fintype.linearIndependent_iff]; intro c hc l
    have hcoord : ∑ i : Fin n, (v l i : ℝ) * (∑ k : Fin d, c k * (u k i : ℝ)) = 0 := by
      have h0 : ∀ i : Fin n, ∑ k : Fin d, c k * (u k i : ℝ) = 0 := fun i ↦ by
        simpa [uℝ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun (congrArg (fun z : realKernel q T ↦ z.1) hc) i
      simp [h0]
    have hswap : ∑ i : Fin n, (v l i : ℝ) * (∑ k : Fin d, c k * (u k i : ℝ)) =
        ∑ k : Fin d, c k * ∑ i : Fin n, ((u k i * v l i : ℚ) : ℝ) := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    have hsingle : ∀ k : Fin d, ∑ i : Fin n, ((u k i * v l i : ℚ) : ℝ) =
        if k = l then 1 else 0 := fun k ↦ by
      simpa [dotMapQ, Pi.single_apply, apply_ite (Rat.cast (K := ℝ))] using
        congrArg (Rat.cast (K := ℝ)) (congrFun (hv l) k)
    rw [hswap] at hcoord
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hcoord
    exact hcoord
  have hspan_top : Submodule.span ℝ (Set.range uℝ) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card huℝ_indep, Fintype.card_fin, finrank_realKernel])
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hspan_top.symm ▸ Submodule.mem_top :
      (⟨translateZero T, translateZero_mem_realKernel q T⟩ : realKernel q T) ∈ _)
  exact ⟨d, u, c, rfl, hu_ker, by simpa [Finsupp.linearCombination_apply,
    Finsupp.sum_fintype, uℝ] using (congrArg (fun z : realKernel q T ↦ z.1) hc).symm⟩
/-- Every strictly increasing real alphabet `T : Fin m → ℝ` admits an order-preserving `q`-model,
constructed by rational density in `realKernel q T` and clearing denominators. -/
theorem exists_isOrderModel {m : ℕ} (q : ℕ) {T : Fin m → ℝ} (hT : StrictMono T) :
    ∃ S : Fin m → ℤ, IsOrderModel q T S := by
  rcases m with _ | n
  · exact ⟨Fin.elim0, isOrderModel_iff_int.mpr ⟨hT, fun i ↦ Fin.elim0 i,
      fun δ _ _ ↦ by simp [dotReal_def, dotInt_def]⟩⟩
  · obtain ⟨d, u, c, _, hu_ker, hx_eq⟩ := exists_rat_span_realKernel q T
    let b := Module.finBasis ℚ (shortRelSubspace q T)
    let B : Finset (Fin (n + 1) → ℤ) := (finite_isBalanced_balancedMass_le (n + 1) q).toFinset
    let gaps : Finset ℝ := {1} ∪ (Finset.univ.image fun i : Fin n ↦ translateZero T i / 2) ∪
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
        fun p ↦ (translateZero T p.2 - translateZero T p.1) / 2) ∪
      ((B.filter fun δ ↦ dotReal T δ ≠ 0).image fun δ ↦
        |dotReal T δ| / (∑ i : Fin n, |(deleteZero δ i : ℝ)| + 1))
    have hgaps_pos : ∀ g ∈ gaps, 0 < g := fun g hg ↦ by
      simp only [gaps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter] at hg
      rcases hg with ((rfl | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨δ, ⟨_, hdot⟩, rfl⟩
      · norm_num
      · exact div_pos (translateZero_pos hT i) (by norm_num)
      · exact div_pos (sub_pos.mpr (translateZero_strictMono hT hp)) (by norm_num)
      · exact div_pos (abs_pos.mpr hdot) (add_pos_of_nonneg_of_pos
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one)
    let ε : ℝ := gaps.inf' ⟨1, by simp [gaps]⟩ id
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr hgaps_pos
    have hε_le : ∀ g ∈ gaps, ε ≤ g := fun g hg ↦ Finset.inf'_le id hg
    let scale : ℝ := (d : ℝ) + 1; have hscale_pos : 0 < scale := by positivity
    have hr_ex : ∀ k : Fin d, ∃ r : ℚ,
        |c k - (r : ℝ)| < ε / (scale * (∑ i : Fin n, |(u k i : ℝ)| + 1)) := fun k ↦ by
      let η := ε / (scale * (∑ i : Fin n, |(u k i : ℝ)| + 1))
      have hη : 0 < η := div_pos hε_pos (mul_pos hscale_pos
        (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one))
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : c k - η < c k + η)
      exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose r hr using hr_ex; let y : Fin n → ℚ := ∑ k : Fin d, r k • u k
    have hy_close : ∀ i : Fin n, |(y i : ℝ) - translateZero T i| < ε := fun i ↦ by
      rw [hx_eq, show (y i : ℝ) = ∑ k : Fin d, (r k : ℝ) * (u k i : ℝ) from by
        simp [y, Finset.sum_apply, smul_eq_mul], Finset.sum_apply, ← Finset.sum_sub_distrib]
      calc |∑ k : Fin d, ((r k : ℝ) * (u k i : ℝ) - (c k • fun j ↦ (u k j : ℝ)) i)|
          ≤ ∑ k : Fin d, |c k - (r k : ℝ)| * |(u k i : ℝ)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              rw [show (r k : ℝ) * (u k i : ℝ) - (c k • fun j ↦ (u k j : ℝ)) i =
                -(c k - (r k : ℝ)) * (u k i : ℝ) by simp [smul_eq_mul]; ring, abs_mul, abs_neg])
        _ ≤ ∑ _ : Fin d, (ε / scale) := Finset.sum_le_sum fun k _ ↦ by
            have ht : |(u k i : ℝ)| ≤ ∑ j : Fin n, |(u k j : ℝ)| + 1 := by
              linarith [Finset.single_le_sum (f := fun j ↦ |(u k j : ℝ)|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)]
            have hSp : 0 < ∑ j : Fin n, |(u k j : ℝ)| + 1 := add_pos_of_nonneg_of_pos
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
            exact (mul_le_mul (hr k).le ht (abs_nonneg _)
              (div_nonneg hε_pos.le (mul_pos hscale_pos hSp).le)).trans_eq
              (by field_simp [hscale_pos.ne', hSp.ne'])
        _ = (d : ℝ) * (ε / scale) := by simp
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ hscale_pos]; nlinarith
    have hy_pos : ∀ i : Fin n, 0 < y i := fun i ↦ by
      have := hε_le _ (by simp [gaps] : translateZero T i / 2 ∈ gaps)
      have ⟨_, _⟩ := abs_lt.mp (hy_close i); exact Rat.cast_pos.mp (by linarith : (0 : ℝ) < y i)
    have hy_sm : StrictMono y := fun i j hij ↦ by
      have := hε_le _ (by
        simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; left; right; exact ⟨(i, j), hij, rfl⟩)
      have ⟨_, _⟩ := abs_lt.mp (hy_close i); have ⟨_, _⟩ := abs_lt.mp (hy_close j)
      exact Rat.cast_lt.mp (by linarith : (y i : ℝ) < (y j : ℝ))
    have hy_ker : ∀ j, ∑ i, (b j).1 i * y i = 0 := fun j ↦ by
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [show ∑ x, (b j).1 x * (r k * u k x) = r k * ∑ x, (b j).1 x * u k x by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring, hu_ker k j, mul_zero]
    let D : ℕ := ∏ i : Fin n, (y i).den; have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (y i).pos
    let z : Fin n → ℤ := fun i ↦ ((D : ℚ) * y i).num
    have hz_eq : ∀ i : Fin n, (z i : ℚ) = (D : ℚ) * y i := fun i ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (y j).den) (Finset.mem_univ i)
      have hk' : (D : ℚ) = ((y i).den : ℚ) * (k : ℚ) := by exact_mod_cast hk
      have hden_ne : ((y i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y i).pos.ne'
      have hrat : (D : ℚ) * y i = (((k : ℤ) * (y i).num : ℤ) : ℚ) := by
        (conv_lhs => rw [← Rat.num_div_den (y i), hk']); push_cast; field_simp
      dsimp [z]; rw [hrat, Rat.num_intCast]
    let S : Fin (n + 1) → ℤ := Fin.cons 0 z
    have hS_sm : StrictMono S := Fin.strictMono_iff_lt_succ.mpr fun ⟨i, hi⟩ ↦ by
      cases i with
      | zero =>
        change S 0 < S (Fin.succ ⟨0, hi⟩)
        simp only [S, Fin.cons_zero, Fin.cons_succ, ← Int.cast_lt (R := ℚ), Int.cast_zero, hz_eq]
        exact mul_pos (Nat.cast_pos.mpr hD_pos) (hy_pos ⟨0, hi⟩)
      | succ k =>
        change S (Fin.succ ⟨k, Nat.lt_of_succ_lt hi⟩) < S (Fin.succ ⟨k + 1, hi⟩)
        simp only [S, Fin.cons_succ, ← Int.cast_lt (R := ℚ), hz_eq]
        exact mul_lt_mul_of_pos_left (hy_sm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
          (Nat.cast_pos.mpr hD_pos)
    refine ⟨S, isOrderModel_iff_int.mpr ⟨hT, hS_sm, fun δ hbal hmass ↦ ?_⟩⟩
    have hdotS : (dotInt S δ : ℚ) = (D : ℚ) * ∑ i : Fin n, (deleteZero δ i : ℚ) * y i := by
      have h0 : δ 0 = -∑ i : Fin n, δ i.succ := by
        have hs : δ 0 + ∑ i : Fin n, δ i.succ = 0 := by
          rw [← Fin.sum_univ_succ]; exact (isBalanced_iff δ).mp hbal
        omega
      rw [dotInt_def, Fin.sum_univ_succ, h0]
      simp only [S, Fin.cons_zero, mul_zero, Fin.cons_succ, zero_add, Int.cast_sum, Int.cast_mul,
        deleteZero_apply, hz_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    rw [← Int.cast_eq_zero (α := ℚ), hdotS, mul_eq_zero, or_iff_right hD_ne]
    refine ⟨fun hdotT ↦ dot_eq_zero_of_mem_span b (RingHom.id ℚ) hy_ker
      (deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdotT⟩), fun hsum_y ↦ ?_⟩
    by_contra hdotT; have hδB : δ ∈ B := (Set.Finite.mem_toFinset _).mpr ⟨hbal, hmass⟩
    have hgap := hε_le _ (by
      simp only [gaps, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      right; exact ⟨δ, ⟨hδB, hdotT⟩, rfl⟩)
    have hsum_yR : ∑ i : Fin n, (deleteZero δ i : ℝ) * (y i : ℝ) = 0 := by exact_mod_cast hsum_y
    have hdiff : |dotReal T δ| ≤ (∑ i : Fin n, |(deleteZero δ i : ℝ)|) * ε := by
      rw [hbal.dotReal_eq_sum_translateZero T, ← sub_zero (∑ i, _), ← hsum_yR,
        ← Finset.sum_sub_distrib]
      calc |∑ i : Fin n, ((deleteZero δ i : ℝ) * translateZero T i -
              (deleteZero δ i : ℝ) * (y i : ℝ))|
          ≤ ∑ i : Fin n, |(deleteZero δ i : ℝ) * (translateZero T i - (y i : ℝ))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by ring_nf)
        _ ≤ ∑ i : Fin n, |(deleteZero δ i : ℝ)| * ε := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hy_close i).le (abs_nonneg _)
        _ = (∑ i : Fin n, |(deleteZero δ i : ℝ)|) * ε := (Finset.sum_mul _ _ _).symm
    have hbound : ε * (∑ i : Fin n, |(deleteZero δ i : ℝ)| + 1) ≤ |dotReal T δ| :=
      (le_div_iff₀ (add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one)).mp hgap
    linarith
/-- `H_m(q)` is nondecreasing in `m` (`M-lem:elementary` (4)). -/
theorem universalModelDiam_mono (m q : ℕ) :
    universalModelDiam m q ≤ universalModelDiam (m + 1) q := by
  rcases m with _ | n
  · simp
  · obtain ⟨T, hT, hdiam⟩ := exists_minModelDiam_eq_universalModelDiam (n + 1) q
    rw [← hdiam]; let T' : Fin (n + 2) → ℝ := Fin.snoc T (T (Fin.last n) + 1)
    have hT' : StrictMono T' := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      refine Fin.lastCases (by simp [T']) (fun j ↦ ?_) i
      have h1 : T' j.castSucc.castSucc = T j.castSucc := by simp [T']
      have h2 : T' j.castSucc.succ = T j.succ := by
        have hs : j.castSucc.succ = j.succ.castSucc := rfl
        dsimp only [T']; rw [hs, Fin.snoc_castSucc]
      rw [h1, h2]; exact hT j.castSucc_lt_succ
    have hcomp : T' ∘ Fin.castSucc = T := by ext i; simp [T']
    have hex : ∃ S' : Fin (n + 2) → ℤ, IsOrderModel q T' S' := exists_isOrderModel q hT'
    rw [← hcomp]
    exact (minModelDiam_comp_le (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h) hex).trans
      (minModelDiam_le_universalModelDiam hT')
end TranslatedCoordinates
section ConcreteExamples
/-- **Section 1 witness (`lines 134–141`)**: for any irrational `θ ∈ (0, 1)`, `![0, 1, 3, 6]` is a
primitive order-preserving `2`-model of `![0, θ, 1, 2]` of diameter `6`. -/
theorem example_four_witness {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Irrational θ) :
    IsOrderModel 2 ![0, θ, 1, 2] ![0, 1, 3, 6] ∧
      IsPrimitiveAlphabet ![0, 1, 3, 6] ∧ alphabetDiam ![0, 1, 3, 6] = 6 := by
  have hT : StrictMono ![0, θ, 1, 2] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; linarith
  have hS : StrictMono (![0, 1, 3, 6] : Fin 4 → ℤ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨isOrderModel_iff_int.mpr ⟨hT, hS, fun δ hbal hmass ↦ ?_⟩, ?_, by simp⟩
  · have hdotR : dotReal ![0, θ, 1, 2] δ = (δ 1 : ℝ) * θ + ((δ 2 + 2 * δ 3 : ℤ) : ℝ) := by
      simp [dotReal_def, Fin.sum_univ_four]; ring
    have hdotI : dotInt ![0, 1, 3, 6] δ = δ 1 + 3 * (δ 2 + 2 * δ 3) := by
      simp [dotInt_def, Fin.sum_univ_four]; ring
    have hb1 : (δ 1).natAbs ≤ 2 := (hbal.natAbs_le_balancedMass 1).trans hmass
    rw [hdotR, hdotI]; refine ⟨fun hR ↦ ?_, fun hI ↦ ?_⟩
    · have h1 : δ 1 = 0 := by
        by_contra hb
        have hbR : (δ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
        have hrat : θ = ((-(δ 2 + 2 * δ 3) : ℤ) : ℝ) / ((δ 1 : ℤ) : ℝ) := by
          rw [eq_div_iff hbR]; push_cast at hR ⊢; linarith
        exact hθ.ne_rational (-(δ 2 + 2 * δ 3)) (δ 1) hrat
      have h2 : δ 2 + 2 * δ 3 = 0 := by
        have h1R : (δ 1 : ℝ) = 0 := by simp [h1]
        rw [h1R, zero_mul, zero_add, Int.cast_eq_zero] at hR; exact hR
      omega
    · have h1 : δ 1 = 0 := by omega
      have h2 : δ 2 + 2 * δ 3 = 0 := by omega
      simp [h1, h2]
  · rw [isPrimitiveAlphabet_iff]; refine ⟨rfl, Nat.dvd_one.mp ?_⟩
    exact Finset.gcd_dvd (f := fun i : Fin 4 ↦ ((![0, 1, 3, 6] : Fin 4 → ℤ) i).natAbs)
      (Finset.mem_univ 1)
end ConcreteExamples

end Papers.arxiv_2609_08915
