module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.BRSTWardIdentities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 5 Exponential BRST and Partial-Derivative Action Lemmas

Formalizes Lemma 5.3, Lemma 5.5, Lemma 5.7, exact BRST invariance of the Faddeev--Popov action, and
Lemma 5.9 of Jiuhe Liu, "An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* Lemma 5.3 (`wickExpectation_exp_brstQC_lemma`): vanishing of
  $\langle \exp(\frac{i}{h} S_{\mathrm{int}})(Q_C(\frac{i}{h} S)\theta' + Q_C(\theta')) g
  \rangle_{B, P}$ for any invariant density $g$;
* Lemma 5.5 (`wickExpectation_exp_brstQD_lemma`): vanishing of
  $\langle \exp(\frac{i}{h} S_{\mathrm{int}})(Q_D(\frac{i}{h} S)\theta' + Q_D(\theta')) g
  \rangle_{B, P}$;
* Lemma 5.7 (`wickExpectation_exp_partialX_lemma`): vanishing of
  $\langle \exp(\frac{i}{h} S_{\mathrm{int}})(\partial_k(\frac{i}{h} S)\theta' + \partial_k \theta')
  \rangle_{B, P}$;
* Section 5 BRST multiplier $M_a = \frac{i}{h} \lambda_a$ (`brstQDMultiplier`), exact BRST
  invariance $Q_C(\frac{i}{h} S) + Q_D(\frac{i}{h} S) = 0$
  (`brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero`), and Lemma 5.9
  (`wickExpectation_exp_brst_sum_lemma`).

## Main declarations

* `wickExpectation_exp_brstQC_lemma`: Lemma 5.3 ($Q_C$ exponential Ward lemma).
* `wickExpectation_exp_brstQD_lemma`: Lemma 5.5 ($Q_D$ exponential Ward lemma).
* `wickExpectation_exp_partialX_lemma`: Lemma 5.7 ($\partial_k$ exponential IBP lemma).
* `brstQDMultiplier`, `brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero`: BRST invariance of
  $\frac{i}{h} S$.
* `wickExpectation_exp_brst_sum_lemma`: Lemma 5.9 ($Q_C + Q_D$ cancellation under expectation).

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Lemmas 5.3, 5.5, 5.7, and 5.9 (lines 878--1010) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section Section5ActionLemmas

variable {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℂ A] {n m : ℕ}

omit [Algebra ℚ A] in
private theorem fStruct_coeff_smul_ident (fStruct : Fin m → Fin m → Fin m → A)
    (a b : Fin m) (p : A) :
    p • ((halfSeries *
        ∑ c : Fin m, ∑ d : Fin m,
          (ofCoeff (fStruct c d a) : FormalBRSTSeries A n m) * varC c * varC d) * varCBar b) =
      halfSeries *
        ∑ c : Fin m, ∑ d : Fin m,
          ofCoeff (fStruct c d a * p) * varC c * varC d * varCBar b := by
  rw [Algebra.smul_def, algebraMap_eq_ofCoeff, mul_assoc halfSeries, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hc1 : Commute (ofCoeff p : FormalBRSTSeries A n m) halfSeries :=
    commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero _) _
  have hmul_coeff : (ofCoeff p * ofCoeff (fStruct c d a) : FormalBRSTSeries A n m) =
      ofCoeff (fStruct c d a * p) := by
    rw [← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul, mul_comm p,
      algebraMap_eq_ofCoeff]
  calc ofCoeff p *
        (halfSeries * (ofCoeff (fStruct c d a) * varC c * varC d * varCBar b))
      = (ofCoeff p * halfSeries) *
        (ofCoeff (fStruct c d a) * varC c * varC d * varCBar b) := by
          simp only [mul_assoc]
    _ = halfSeries * ((ofCoeff p * ofCoeff (fStruct c d a)) *
        (varC c * varC d * varCBar b)) := by
          rw [hc1.eq]
          simp only [mul_assoc]
    _ = halfSeries * (ofCoeff (fStruct c d a * p) *
        varC c * varC d * varCBar b) := by
          rw [hmul_coeff]
          simp only [mul_assoc]

omit [Algebra ℚ A] in
private theorem brstQC_freeActionPart
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm)
    (P : Matrix (Fin m) (Fin m) A)
    {fStruct : Fin m → Fin m → Fin m → A}
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, D a j ∈ paritySubmodule 0) (A₀ : A) :
    brstQC fStruct D
      (iOverH * ofCoeff A₀ +
        iOverH * (halfSeries *
          ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
        ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (P a b)) =
    -(invIH : FormalBRSTSeries A n m) *
      (∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
        ofCoeff (B i j) * varX i * varC a * D a j) -
    halfSeries *
      (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        ofCoeff (fStruct c d a * P a b) * varC c * varC d * varCBar b) := by
  rw [map_add, map_add]
  have h1 : brstQC fStruct D (iOverH * ofCoeff A₀) = 0 := by
    rw [iOverH_def, iSeries_def, mul_assoc, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def,
      LinearMap.map_smul, brstQC_mul fStruct hD, brstQC_varHInv, brstQC_ofCoeff,
      zero_mul, mul_zero, add_zero, smul_zero]
  have h2 : brstQC fStruct D
      (iOverH * (halfSeries *
        ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j)) =
      -(invIH : FormalBRSTSeries A n m) *
        ∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
          ofCoeff (B i j) * varX i * varC a * D a j := by
    rw [neg_invIH, brstQC_mul fStruct hD]
    have hi0 : brstQC fStruct D iOverH = 0 := by
      rw [iOverH_def, iSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def,
        LinearMap.map_smul, brstQC_varHInv, smul_zero]
    rw [hi0, zero_mul, zero_add,
      seriesInvolute_eq_self_of_mem_paritySubmodule_zero iOverH_mem_paritySubmodule_zero]
    congr 1
    rw [halfSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, LinearMap.map_smul, map_sum]
    have hij_eval : ∀ i j : Fin (n + m),
        brstQC fStruct D (ofCoeff (B i j) * varX i * varX j) =
          (∑ a : Fin m, ofCoeff (B j i) * varX j * varC a * D a i) +
          (∑ a : Fin m, ofCoeff (B i j) * varX i * varC a * D a j) := by
      intro i j
      rw [mul_assoc, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, LinearMap.map_smul,
        Algebra.smul_def, algebraMap_eq_ofCoeff, brstQC_mul fStruct hD,
        seriesInvolute_eq_self_of_mem_paritySubmodule_zero (varX_mem_paritySubmodule_zero i),
        brstQC_varX, brstQC_varX, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hsym : B i j = B j i := (hB.apply i j).symm
        have hcommX : Commute (varX j : FormalBRSTSeries A n m) (varC a * D a i) :=
          commute_of_mem_paritySubmodule_zero (varX_mem_paritySubmodule_zero j) _
        rw [hsym, hcommX.symm.eq, ← mul_assoc (ofCoeff (B j i)) (varX j) (varC a * D a i),
          ← mul_assoc (ofCoeff (B j i) * varX j) (varC a) (D a i)]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← mul_assoc (ofCoeff (B i j)) (varX i) (varC a * D a j),
          ← mul_assoc (ofCoeff (B i j) * varX i) (varC a) (D a j)]
    have hsum_ij :
        (∑ i : Fin (n + m),
          brstQC fStruct D (∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j)) =
        (∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
          ofCoeff (B j i) * varX j * varC a * D a i) +
        (∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
          ofCoeff (B i j) * varX i * varC a * D a j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hij_eval i j
    rw [hsum_ij]
    have hswap :
        (∑ x : Fin (n + m), ∑ y : Fin (n + m), ∑ a : Fin m,
          ofCoeff (B y x) * varX y * varC a * D a x) =
        ∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
          ofCoeff (B i j) * varX i * varC a * D a j := Finset.sum_comm
    rw [hswap]
    have htwo : ∀ S : FormalBRSTSeries A n m, halfCoeff A • (S + S) = S := fun S ↦ by
      have h2S : S + S = (2 : A) • S := by
        have h2eq : (2 : A) = 1 + 1 := by norm_num
        rw [h2eq, add_smul, one_smul]
      rw [h2S, smul_smul, halfCoeff_mul_two, one_smul]
    exact htwo _
  have h3 : brstQC fStruct D
      (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (P a b)) =
      -(halfSeries *
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          ofCoeff (fStruct c d a * P a b) * varC c * varC d * varCBar b) := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcP : Commute (ofCoeff (P a b) : FormalBRSTSeries A n m) (varC a * varCBar b) :=
      commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero _) _
    have hr : (varC a : FormalBRSTSeries A n m) * varCBar b * ofCoeff (P a b) =
        P a b • (varC a * varCBar b) := by
      rw [Algebra.smul_def, algebraMap_eq_ofCoeff, hcP.eq]
    rw [hr, LinearMap.map_smul, brstQC_mul fStruct hD, brstQC_varCBar, mul_zero, add_zero,
      brstQC_varC, neg_mul, neg_mul, smul_neg]
    congr 1
    exact fStruct_coeff_smul_ident fStruct a b (P a b)
  rw [h1, h2, h3, zero_add, sub_eq_add_neg]

private theorem exp_intAction_mem_parity_zero
    {f : FormalBRSTSeries A n m} {φ : Fin m → FormalBRSTSeries A n m}
    {L : Fin m → Fin m → FormalBRSTSeries A n m} (A₀ : A)
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A)
    (hf : f ∈ paritySubmodule 0) (hφ : ∀ a, φ a ∈ paritySubmodule 0)
    (hL : ∀ a b, L a b ∈ paritySubmodule 0) :
    expSeries (iOverHFaddeevPopovIntAction f φ L A₀ B P) ∈ paritySubmodule 0 :=
  expSeries_mem_paritySubmodule_zero
    (iOverHFaddeevPopovIntAction_mem_paritySubmodule_zero A₀ B P hf hφ hL)

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem exp_sub_cancel_ident {E S W T T' : FormalBRSTSeries A n m}
    (hE : E ∈ paritySubmodule 0) :
    W * (E * T) + E * ((S - W) * T + T') = E * (S * T + T') := by
  have hc : W * (E * T) = E * (W * T) := by
    rw [← mul_assoc W E T, (commute_of_mem_paritySubmodule_zero hE W).symm.eq, mul_assoc]
  rw [hc, sub_mul, mul_add, mul_sub, mul_add]
  abel

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem exp_sum2_cancel_ident {E S T T' G : FormalBRSTSeries A n m}
    (hE : E ∈ paritySubmodule 0) (F : Fin m → Fin m → FormalBRSTSeries A n m) :
    -(∑ a : Fin m, ∑ b : Fin m, F a b * (E * T * G)) +
      E * ((S + ∑ a : Fin m, ∑ b : Fin m, F a b) * T + T') * G =
    E * (S * T + T') * G := by
  have hs : (∑ a : Fin m, ∑ b : Fin m, F a b * (E * T * G)) =
      (∑ a : Fin m, ∑ b : Fin m, F a b) * (E * T * G) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
  let W := ∑ a : Fin m, ∑ b : Fin m, F a b
  change -(∑ a : Fin m, ∑ b : Fin m, F a b * (E * T * G)) + E * ((S + W) * T + T') * G =
    E * (S * T + T') * G
  have hc : Commute E W := commute_of_mem_paritySubmodule_zero hE W
  have hw : W * (E * T * G) = E * (W * T) * G := by
    calc W * (E * T * G)
        = (W * E) * T * G := by simp only [mul_assoc]
      _ = (E * W) * T * G := by rw [hc.symm.eq]
      _ = E * (W * T) * G := by simp only [mul_assoc]
  rw [hs]
  change -(W * (E * T * G)) + E * ((S + W) * T + T') * G = E * (S * T + T') * G
  rw [hw]
  simp only [add_mul, mul_add]
  abel

omit [Algebra ℚ A] in
private theorem exp_sum1_cancel_ident {E S T T' : FormalBRSTSeries A n m}
    (hE : E ∈ paritySubmodule 0) (F : Fin (n + m) → FormalBRSTSeries A n m) :
    -(invIH : FormalBRSTSeries A n m) * (∑ i : Fin (n + m), F i * (E * T)) +
      E * ((S - -(invIH : FormalBRSTSeries A n m) * ∑ i : Fin (n + m), F i) * T + T') =
    E * (S * T + T') := by
  have hs : (∑ i : Fin (n + m), F i * (E * T)) =
      (∑ i : Fin (n + m), F i) * (E * T) := (Finset.sum_mul _ _ _).symm
  let W := -(invIH : FormalBRSTSeries A n m) * ∑ i : Fin (n + m), F i
  rw [hs, ← mul_assoc (-(invIH : FormalBRSTSeries A n m)) (∑ i : Fin (n + m), F i) (E * T)]
  change W * (E * T) + E * ((S - W) * T + T') = E * (S * T + T')
  exact exp_sub_cancel_ident hE

/-- **Lemma 5.3** (`Q_C lemma`): Under the Faddeev--Popov assumptions, for any $\theta' \in R$ and
any invariant density $g$,
$$\left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right)
  \left(Q_C\left(\frac{i}{h} S\right) \theta' + Q_C(\theta')\right) g \right\rangle_{B, P} = 0.$$ -/
theorem wickExpectation_exp_brstQC_lemma
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m} (hD : ∀ a j, IsPureBosonic (D a j))
    {f : FormalBRSTSeries A n m} (hf : f ∈ paritySubmodule 0)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, φ a ∈ paritySubmodule 0)
    {L : Fin m → Fin m → FormalBRSTSeries A n m} (hL : ∀ a b, L a b ∈ paritySubmodule 0)
    {A₀ : A}
    (hSint : iOverHFaddeevPopovIntAction f φ L A₀ B P ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries A n m} (hg : IsInvariantDensity D g)
    (θ' : FormalBRSTSeries A n m) :
    wickExpectation B P
      (expSeries (iOverHFaddeevPopovIntAction f φ L A₀ B P) *
        (brstQC fStruct D (iOverHFaddeevPopovAction f φ L) * θ' + brstQC fStruct D θ') * g) =
      0 := by
  have hD_even : ∀ a j, D a j ∈ paritySubmodule 0 := fun a j ↦
    isPureBosonic_mem_paritySubmodule_zero (hD a j)
  let Sint := iOverHFaddeevPopovIntAction f φ L A₀ B P
  have hexp_even : expSeries Sint ∈ paritySubmodule 0 :=
    exp_intAction_mem_parity_zero A₀ B P hf hφ hL
  have hward := wickExpectation_brstQC_ward hB hBdet hPdet hLie hD hg (expSeries Sint * θ')
  have hQC_theta :
      brstQC fStruct D (expSeries Sint * θ') =
        expSeries Sint * (brstQC fStruct D Sint * θ' + brstQC fStruct D θ') := by
    rw [brstQC_mul fStruct hD_even,
      seriesInvolute_eq_self_of_mem_paritySubmodule_zero hexp_even,
      brstQC_expSeries fStruct hD_even hSint
        (iOverHFaddeevPopovIntAction_mem_paritySubmodule_zero A₀ B P hf hφ hL),
      mul_add, mul_assoc]
  have hQC_Sint :
      brstQC fStruct D Sint =
        brstQC fStruct D (iOverHFaddeevPopovAction f φ L) -
          (-(invIH : FormalBRSTSeries A n m) *
            (∑ i : Fin (n + m), ∑ j : Fin (n + m), ∑ a : Fin m,
              ofCoeff (B i j) * varX i * varC a * D a j) -
          halfSeries *
            (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
              ofCoeff (fStruct c d a * P a b) * varC c * varC d * varCBar b)) := by
    dsimp only [Sint]
    rw [iOverHFaddeevPopovIntAction_eq_sub, map_sub, brstQC_freeActionPart hB P hD_even A₀]
  rw [hQC_theta, hQC_Sint, exp_sub_cancel_ident hexp_even] at hward
  exact hward

/-- **Lemma 5.5** (`Q_D lemma`): Under the Faddeev--Popov assumptions, for any $\theta' \in R$ and
any pure-bosonic series $g$ (in particular any invariant density $g$),
$$\left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right)
  \left(Q_D\left(\frac{i}{h} S\right) \theta' + Q_D(\theta')\right) g \right\rangle_{B, P} = 0.$$ -/
theorem wickExpectation_exp_brstQD_lemma
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {M : Fin m → FormalBRSTSeries A n m} (hM : ∀ b, IsPureBosonic (M b))
    {f : FormalBRSTSeries A n m} (hf : f ∈ paritySubmodule 0)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, φ a ∈ paritySubmodule 0)
    {L : Fin m → Fin m → FormalBRSTSeries A n m} (hL : ∀ a b, L a b ∈ paritySubmodule 0)
    {A₀ : A}
    (hSint : iOverHFaddeevPopovIntAction f φ L A₀ B P ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries A n m} (hg : IsPureBosonic g)
    (θ' : FormalBRSTSeries A n m) :
    wickExpectation B P
      (expSeries (iOverHFaddeevPopovIntAction f φ L A₀ B P) *
        (brstQD M (iOverHFaddeevPopovAction f φ L) * θ' + brstQD M θ') * g) = 0 := by
  have hM_even : ∀ b, M b ∈ paritySubmodule 0 := fun b ↦
    isPureBosonic_mem_paritySubmodule_zero (hM b)
  let Sint := iOverHFaddeevPopovIntAction f φ L A₀ B P
  have hexp_even : expSeries Sint ∈ paritySubmodule 0 :=
    exp_intAction_mem_parity_zero A₀ B P hf hφ hL
  have hward := wickExpectation_brstQD_ward B hPdet hM (expSeries Sint * θ' * g)
  have hQD_theta :
      brstQD M (expSeries Sint * θ' * g) =
        expSeries Sint * (brstQD M Sint * θ' + brstQD M θ') * g := by
    rw [brstQD_mul hM_even (expSeries Sint * θ') g, brstQD_of_isPureBosonic M hg, mul_zero,
      add_zero, brstQD_mul hM_even (expSeries Sint) θ',
      seriesInvolute_eq_self_of_mem_paritySubmodule_zero hexp_even,
      brstQD_expSeries hM_even hSint
        (iOverHFaddeevPopovIntAction_mem_paritySubmodule_zero A₀ B P hf hφ hL),
      mul_add, mul_assoc]
  have hQD_free :
      brstQD M
        (iOverH * ofCoeff A₀ +
          iOverH * (halfSeries *
            ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
          ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (P a b)) =
      -(∑ a : Fin m, ∑ b : Fin m, varC a * M b * ofCoeff (P a b)) := by
    rw [map_add, map_add]
    have hbos1 : IsPureBosonic (iOverH * ofCoeff A₀ : FormalBRSTSeries A n m) := by
      rw [iOverH_def, iSeries_def]
      exact isPureBosonic_mul
        (isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv)
        (isPureBosonic_ofCoeff A₀)
    have hbos2 : IsPureBosonic
        (iOverH * (halfSeries *
          ∑ i : Fin (n + m), ∑ j : Fin (n + m),
            (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j)) := by
      have hi : IsPureBosonic (iOverH : FormalBRSTSeries A n m) := by
        rw [iOverH_def, iSeries_def]
        exact isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv
      have hh : IsPureBosonic (halfSeries : FormalBRSTSeries A n m) := by
        rw [halfSeries_def]; exact isPureBosonic_ofCoeff _
      have hsum_bos : ∀ S : Finset (Fin (n + m)),
          IsPureBosonic (∑ i ∈ S, ∑ j : Fin (n + m),
            (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty =>
          have hz : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
            rw [← algebraMap_eq_ofCoeff, map_zero]
          rw [Finset.sum_empty, hz]; exact isPureBosonic_ofCoeff 0
        | insert x S hx ih =>
          rw [Finset.sum_insert hx]
          refine isPureBosonic_add ?_ ih
          have hinner : ∀ T : Finset (Fin (n + m)),
              IsPureBosonic (∑ j ∈ T,
                (ofCoeff (B x j) : FormalBRSTSeries A n m) * varX x * varX j) := by
            intro T; classical
            induction T using Finset.induction_on with
            | empty =>
              have hz : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
                rw [← algebraMap_eq_ofCoeff, map_zero]
              rw [Finset.sum_empty, hz]; exact isPureBosonic_ofCoeff 0
            | insert y T hy ihT =>
              rw [Finset.sum_insert hy]
              exact isPureBosonic_add
                (isPureBosonic_mul
                  (isPureBosonic_mul (isPureBosonic_ofCoeff _) (isPureBosonic_varX x))
                  (isPureBosonic_varX y)) ihT
          exact hinner Finset.univ
      exact isPureBosonic_mul hi (isPureBosonic_mul hh (hsum_bos Finset.univ))
    rw [brstQD_of_isPureBosonic M hbos1, brstQD_of_isPureBosonic M hbos2, zero_add, zero_add,
      map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hc1 : Commute (ofCoeff (P a b) : FormalBRSTSeries A n m) (varC a * varCBar b) :=
      commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero _) _
    have hc2 : Commute (ofCoeff (P a b) : FormalBRSTSeries A n m) (varC a * M b) :=
      commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero _) _
    have hr : (varC a : FormalBRSTSeries A n m) * varCBar b * ofCoeff (P a b) =
        P a b • (varC a * varCBar b) := by
      rw [Algebra.smul_def, algebraMap_eq_ofCoeff, hc1.eq]
    rw [hr, LinearMap.map_smul, brstQD_mul hM_even, brstQD_varC, zero_mul, zero_add,
      seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varC_mem_paritySubmodule_one a),
      brstQD_varCBar, neg_mul, smul_neg, Algebra.smul_def, algebraMap_eq_ofCoeff, hc2.symm.eq]
  have hQD_Sint :
      brstQD M Sint =
        brstQD M (iOverHFaddeevPopovAction f φ L) +
          ∑ a : Fin m, ∑ b : Fin m, varC a * M b * ofCoeff (P a b) := by
    dsimp only [Sint]
    rw [iOverHFaddeevPopovIntAction_eq_sub, map_sub, hQD_free, sub_neg_eq_add]
  rw [hQD_theta, hQD_Sint,
    exp_sum2_cancel_ident hexp_even (fun a b ↦ varC a * M b * ofCoeff (P a b))] at hward
  exact hward

/-- **Lemma 5.7**: For symmetric invertible $B$ and any $\theta' \in R$,
$$\left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right)
  \left(\partial_k\left(\frac{i}{h} S\right) \theta' + \partial_k(\theta')\right)
  \right\rangle_{B, P} = 0.$$ -/
theorem wickExpectation_exp_partialX_lemma
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    (P : Matrix (Fin m) (Fin m) A)
    {f : FormalBRSTSeries A n m} (hf : f ∈ paritySubmodule 0)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, φ a ∈ paritySubmodule 0)
    {L : Fin m → Fin m → FormalBRSTSeries A n m} (hL : ∀ a b, L a b ∈ paritySubmodule 0)
    {A₀ : A}
    (hSint : iOverHFaddeevPopovIntAction f φ L A₀ B P ∈ filtrationSubmodule 1)
    (k : Fin (n + m)) (θ' : FormalBRSTSeries A n m) :
    wickExpectation B P
      (expSeries (iOverHFaddeevPopovIntAction f φ L A₀ B P) *
        (partialX k (iOverHFaddeevPopovAction f φ L) * θ' + partialX k θ')) = 0 := by
  let Sint := iOverHFaddeevPopovIntAction f φ L A₀ B P
  have hexp_even : expSeries Sint ∈ paritySubmodule 0 :=
    exp_intAction_mem_parity_zero A₀ B P hf hφ hL
  have hibp := wickExpectation_partialX_ibp hB hBdet P k (expSeries Sint * θ')
  have hp_theta :
      partialX k (expSeries Sint * θ') =
        expSeries Sint * (partialX k Sint * θ' + partialX k θ') := by
    rw [partialX_mul,
      partialX_expSeries_of_even k hSint
        (iOverHFaddeevPopovIntAction_mem_paritySubmodule_zero A₀ B P hf hφ hL),
      mul_add, mul_assoc]
  have hp_free :
      partialX k
        (iOverH * ofCoeff A₀ +
          iOverH * (halfSeries *
            ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
          ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (P a b)) =
      -(invIH : FormalBRSTSeries A n m) * ∑ i : Fin (n + m), ofCoeff (B i k) * varX i := by
    rw [map_add, map_add, neg_invIH]
    have h1 : partialX k (iOverH * ofCoeff A₀ : FormalBRSTSeries A n m) = 0 := by
      rw [partialX_mul, iOverH_def, partialX_mul, iSeries_def, partialX_ofCoeff, partialX_varHInv,
        partialX_ofCoeff, zero_mul, mul_zero, add_zero, zero_mul, mul_zero, add_zero]
    have h3 : partialX k
        (∑ a : Fin m, ∑ b : Fin m,
          (varC a : FormalBRSTSeries A n m) * varCBar b * ofCoeff (P a b)) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [map_sum]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [partialX_mul, partialX_mul, partialX_varC, partialX_varCBar, partialX_ofCoeff,
        zero_mul, mul_zero, add_zero, zero_mul, mul_zero, add_zero]
    rw [h1, h3, zero_add, add_zero]
    have hi0 : partialX k (iOverH : FormalBRSTSeries A n m) = 0 := by
      rw [iOverH_def, partialX_mul, iSeries_def, partialX_ofCoeff, partialX_varHInv,
        zero_mul, mul_zero, add_zero]
    rw [partialX_mul, hi0, zero_mul, zero_add]
    congr 1
    rw [halfSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, LinearMap.map_smul, map_sum]
    have hij : ∀ i j : Fin (n + m),
        partialX k ((ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j) =
          (if i = k then ofCoeff (B k j) * varX j else 0) +
          (if j = k then ofCoeff (B i k) * varX i else 0) := by
      intro i j
      rw [mul_assoc, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def, LinearMap.map_smul,
        Algebra.smul_def, algebraMap_eq_ofCoeff, partialX_mul, partialX_varX, partialX_varX,
        mul_add]
      congr 1
      · split_ifs with hik
        · subst hik; rw [one_mul]
        · rw [zero_mul, mul_zero]
      · split_ifs with hjk
        · subst hjk; rw [mul_one]
        · rw [mul_zero, mul_zero]
    have hsum_ij :
        (∑ i : Fin (n + m),
          partialX k (∑ j : Fin (n + m),
            (ofCoeff (B i j) : FormalBRSTSeries A n m) * varX i * varX j)) =
        (∑ i : Fin (n + m), ∑ j : Fin (n + m),
          if i = k then (ofCoeff (B k j) : FormalBRSTSeries A n m) * varX j else 0) +
        (∑ i : Fin (n + m), ∑ j : Fin (n + m),
          if j = k then (ofCoeff (B i k) : FormalBRSTSeries A n m) * varX i else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hij i j
    rw [hsum_ij]
    have hs1 : (∑ i : Fin (n + m), ∑ j : Fin (n + m),
        if i = k then (ofCoeff (B k j) : FormalBRSTSeries A n m) * varX j else 0) =
        ∑ i : Fin (n + m), ofCoeff (B i k) * varX i := by
      have hout : ∀ (G : Fin (n + m) → FormalBRSTSeries A n m),
          (∑ i : Fin (n + m), ∑ j : Fin (n + m), if i = k then G j else 0) =
            ∑ j : Fin (n + m), G j := by
        intro G
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
      rw [hout (fun j ↦ (ofCoeff (B k j) : FormalBRSTSeries A n m) * varX j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hB.apply k j]
    have hs2 : (∑ i : Fin (n + m), ∑ j : Fin (n + m),
        if j = k then (ofCoeff (B i k) : FormalBRSTSeries A n m) * varX i else 0) =
        ∑ i : Fin (n + m), ofCoeff (B i k) * varX i := by
      have hinn : ∀ (X : FormalBRSTSeries A n m),
          (∑ j : Fin (n + m), if j = k then X else 0) = X := by
        intro X
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
      exact Finset.sum_congr rfl fun i _ ↦ hinn _
    rw [hs1, hs2]
    have htwo : ∀ S : FormalBRSTSeries A n m, halfCoeff A • (S + S) = S := fun S ↦ by
      have h2S : S + S = (2 : A) • S := by
        have h2eq : (2 : A) = 1 + 1 := by norm_num
        rw [h2eq, add_smul, one_smul]
      rw [h2S, smul_smul, halfCoeff_mul_two, one_smul]
    exact htwo _
  have hp_Sint :
      partialX k Sint =
        partialX k (iOverHFaddeevPopovAction f φ L) -
          (-(invIH : FormalBRSTSeries A n m) * ∑ i : Fin (n + m), ofCoeff (B i k) * varX i) := by
    dsimp only [Sint]
    rw [iOverHFaddeevPopovIntAction_eq_sub, map_sub, hp_free]
  rw [hp_theta, hp_Sint, exp_sum1_cancel_ident hexp_even (fun i ↦ ofCoeff (B i k) * varX i)] at hibp
  exact hibp

omit [Algebra ℚ A] in
/-- Standard BRST multiplier $M_a := \frac{i}{h} \lambda_a = \frac{i}{h} X^{n+a}$ from Section 5
(`Algebraic_Proof_of_Gauge_Fixing_Independence.tex`, line 980). -/
noncomputable def brstQDMultiplier (a : Fin m) : FormalBRSTSeries A n m :=
  iOverH * varLambda a

omit [Algebra ℚ A] in
theorem brstQDMultiplier_def (a : Fin m) :
    (brstQDMultiplier a : FormalBRSTSeries A n m) = iOverH * varLambda a := by rfl

omit [Algebra ℚ A] in
theorem isPureBosonic_brstQDMultiplier (a : Fin m) :
    IsPureBosonic (brstQDMultiplier a : FormalBRSTSeries A n m) := by
  rw [brstQDMultiplier_def, iOverH_def, iSeries_def, varLambda_def]
  exact isPureBosonic_mul
    (isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv)
    (isPureBosonic_varX _)

omit [Algebra ℚ A] in
/-- Exact BRST invariance of the Faddeev--Popov action
$$Q_C\left(\frac{i}{h} S\right) + Q_D\left(\frac{i}{h} S\right) = 0$$
for $M_a = \frac{i}{h} \lambda_a$ and $L_a^b = \sum_k D_a^k \partial_k \phi^b$
(used in the proof of Lemma 5.9, lines 999--1003). -/
theorem brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries A n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsPureBosonic (φ a)) :
    brstQC fStruct D (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)) +
      brstQD brstQDMultiplier (iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)) = 0 := by
  have hf_bos : IsPureBosonic f :=
    (isFormalPowerSeriesInX_iff.mp (isInvariantSeries_iff.mp hf).1).1
  have hf_inv : ∀ a : Fin m, ∑ k : Fin (n + m), D a k * partialX k f = 0 :=
    (isInvariantSeries_iff.mp hf).2
  have hD_even : ∀ a j, D a j ∈ paritySubmodule 0 := fun a j ↦
    isPureBosonic_mem_paritySubmodule_zero (hD a j)
  have hM_bos : ∀ a, IsPureBosonic (brstQDMultiplier a : FormalBRSTSeries A n m) :=
    isPureBosonic_brstQDMultiplier
  have hM_even : ∀ a, (brstQDMultiplier a : FormalBRSTSeries A n m) ∈ paritySubmodule 0 :=
    fun a ↦ isPureBosonic_mem_paritySubmodule_zero (hM_bos a)
  have hL_bos : ∀ a b : Fin m, IsPureBosonic (faddeevPopovOp D φ a b) := by
    intro a b
    rw [faddeevPopovOp_def]
    have hsum_bos : ∀ S : Finset (Fin (n + m)),
        IsPureBosonic (∑ k ∈ S, D a k * partialX k (φ b)) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty =>
        have hz : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
          rw [← algebraMap_eq_ofCoeff, map_zero]
        rw [Finset.sum_empty, hz]; exact isPureBosonic_ofCoeff 0
      | insert k S hk ih =>
        rw [Finset.sum_insert hk]
        have hp_bos : IsPureBosonic (partialX k (φ b)) := by
          rw [isPureBosonic_iff]
          intro idx
          rw [partialX_coeff]
          obtain ⟨c, hc⟩ := isPureBosonic_iff.mp (hφ b) (idx.1, idx.2 + Finsupp.single k 1)
          exact ⟨((idx.2 k + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩
        exact isPureBosonic_add (isPureBosonic_mul (hD a k) hp_bos) ih
    exact hsum_bos Finset.univ
  rw [iOverHFaddeevPopovAction_def, map_add, map_add]
  have hQC_f : brstQC fStruct D (iOverH * f) = 0 := by
    rw [brstQC_mul fStruct hD_even,
      seriesInvolute_eq_self_of_mem_paritySubmodule_zero iOverH_mem_paritySubmodule_zero]
    have hi0 : brstQC fStruct D iOverH = 0 := by
      rw [iOverH_def, iSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def,
        LinearMap.map_smul, brstQC_varHInv, smul_zero]
    rw [hi0, zero_mul, zero_add, brstQC_of_isPureBosonic fStruct D hf_bos]
    have hinv : (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k f) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ha : (∑ k : Fin (n + m), varC a * D a k * partialX k f) =
          varC a * ∑ k : Fin (n + m), D a k * partialX k f := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      rw [ha, hf_inv a, mul_zero]
    rw [hinv, mul_zero]
  have hQC_lam :
      brstQC fStruct D (iOverH * ∑ a : Fin m, varLambda a * φ a) =
        ∑ a : Fin m, ∑ c : Fin m, iOverH * varLambda a * varC c * faddeevPopovOp D φ c a := by
    rw [brstQC_mul fStruct hD_even,
      seriesInvolute_eq_self_of_mem_paritySubmodule_zero iOverH_mem_paritySubmodule_zero]
    have hi0 : brstQC fStruct D iOverH = 0 := by
      rw [iOverH_def, iSeries_def, ← algebraMap_eq_ofCoeff, ← Algebra.smul_def,
        LinearMap.map_smul, brstQC_varHInv, smul_zero]
    rw [hi0, zero_mul, zero_add, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [varLambda_def, brstQC_mul fStruct hD_even, brstQC_varX,
      seriesInvolute_eq_self_of_mem_paritySubmodule_zero (varX_mem_paritySubmodule_zero _)]
    have hlam0 : (∑ c : Fin m, varC c * D c (Fin.natAdd n a)) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by rw [hD_lam c a, mul_zero]
    rw [hlam0, zero_mul, zero_add, brstQC_of_isPureBosonic fStruct D (hφ a)]
    have hsum_op : (∑ c : Fin m, ∑ k : Fin (n + m), varC c * D c k * partialX k (φ a)) =
        ∑ c : Fin m, varC c * faddeevPopovOp D φ c a := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [faddeevPopovOp_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    rw [hsum_op, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [mul_assoc]
  have hQC_ghost :
      brstQC fStruct D (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D φ a b) =
      0 := by
    have h_as_QC :
        (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * faddeevPopovOp D φ a b) =
        -∑ b : Fin m, varCBar b * brstQC fStruct D (φ b) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [brstQC_of_isPureBosonic fStruct D (hφ b)]
      have hsum_op : (∑ a : Fin m, ∑ k : Fin (n + m), varC a * D a k * partialX k (φ b)) =
          ∑ a : Fin m, varC a * faddeevPopovOp D φ a b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [faddeevPopovOp_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      rw [hsum_op, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hanti : (varCBar b : FormalBRSTSeries A n m) * varC a = -(varC a * varCBar b) :=
        anticommute_of_mem_paritySubmodule_one
          (varCBar_mem_paritySubmodule_one b) (varC_mem_paritySubmodule_one a)
      rw [← mul_assoc, hanti, neg_mul, neg_neg]
    rw [h_as_QC, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [brstQC_mul fStruct hD_even, brstQC_varCBar, zero_mul, zero_add,
      brstQC_sq_eq_zero hLie hD hAct (φ b), mul_zero]
  have hQD_bos :
      brstQD brstQDMultiplier (iOverH * (f + ∑ a : Fin m, varLambda a * φ a)) = 0 := by
    have hi_bos : IsPureBosonic (iOverH : FormalBRSTSeries A n m) := by
      rw [iOverH_def, iSeries_def]
      exact isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv
    have hlam_bos : ∀ S : Finset (Fin m),
        IsPureBosonic (∑ a ∈ S, varLambda a * φ a) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty =>
        have hz : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
          rw [← algebraMap_eq_ofCoeff, map_zero]
        rw [Finset.sum_empty, hz]; exact isPureBosonic_ofCoeff 0
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, varLambda_def]
        exact isPureBosonic_add (isPureBosonic_mul (isPureBosonic_varX _) (hφ a)) ih
    exact brstQD_of_isPureBosonic _
      (isPureBosonic_mul hi_bos (isPureBosonic_add hf_bos (hlam_bos Finset.univ)))
  have hQD_ghost :
      brstQD brstQDMultiplier
        (∑ c : Fin m, ∑ a : Fin m, varC c * varCBar a * faddeevPopovOp D φ c a) =
      -∑ a : Fin m, ∑ c : Fin m, iOverH * varLambda a * varC c * faddeevPopovOp D φ c a := by
    have hstep :
        brstQD brstQDMultiplier
          (∑ c : Fin m, ∑ a : Fin m, varC c * varCBar a * faddeevPopovOp D φ c a) =
        -∑ c : Fin m, ∑ a : Fin m, iOverH * varLambda a * varC c * faddeevPopovOp D φ c a := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [brstQD_mul hM_even (varC c * varCBar a) (faddeevPopovOp D φ c a),
        brstQD_of_isPureBosonic _ (hL_bos c a), mul_zero, add_zero,
        brstQD_mul hM_even (varC c) (varCBar a), brstQD_varC, zero_mul, zero_add,
        seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varC_mem_paritySubmodule_one c),
        brstQD_varCBar, neg_mul, neg_mul]
      congr 1
      rw [brstQDMultiplier_def]
      have hcomm : Commute (iOverH * varLambda a : FormalBRSTSeries A n m) (varC c) := by
        have hm := hM_even a
        rw [brstQDMultiplier_def] at hm
        exact commute_of_mem_paritySubmodule_zero hm (varC c)
      rw [hcomm.symm.eq]
    rw [hstep, Finset.sum_comm]
  rw [hQD_bos, mul_add iOverH f, map_add, hQC_f, hQC_lam, hQC_ghost, hQD_ghost]
  abel

/-- **Lemma 5.9**: With $M_a = \frac{i}{h} \lambda_a$, for any $\theta' \in R$ and any invariant
density $g$,
$$\left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right)
  \left(Q_C(\theta') + Q_D(\theta')\right) g \right\rangle_{B, P} = 0.$$ -/
theorem wickExpectation_exp_brst_sum_lemma
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {fStruct : Fin m → Fin m → Fin m → A} (hLie : IsUnimodularLieStructure fStruct)
    {D : Fin m → Fin (n + m) → FormalBRSTSeries A n m}
    (hD : ∀ a j, IsPureBosonic (D a j))
    (hD_lam : ∀ a b : Fin m, D a (Fin.natAdd n b) = 0)
    (hAct : IsFormalLieAction fStruct D)
    {f : FormalBRSTSeries A n m} (hf : IsInvariantSeries D f)
    {φ : Fin m → FormalBRSTSeries A n m} (hφ : ∀ a, IsPureBosonic (φ a))
    {A₀ : A}
    (hSint : iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P ∈ filtrationSubmodule 1)
    {g : FormalBRSTSeries A n m} (hg : IsInvariantDensity D g)
    (θ' : FormalBRSTSeries A n m) :
    wickExpectation B P
      (expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P) *
        (brstQC fStruct D θ' + brstQD brstQDMultiplier θ') * g) = 0 := by
  have hf_bos : IsPureBosonic f :=
    (isFormalPowerSeriesInX_iff.mp (isInvariantSeries_iff.mp hf).1).1
  have hg_bos : IsPureBosonic g :=
    (isFormalPowerSeriesInX_iff.mp (isInvariantDensity_iff.mp hg).1).1
  have hf_even : f ∈ paritySubmodule 0 := isPureBosonic_mem_paritySubmodule_zero hf_bos
  have hφ_even : ∀ a, φ a ∈ paritySubmodule 0 := fun a ↦
    isPureBosonic_mem_paritySubmodule_zero (hφ a)
  have hL_even : ∀ a b, faddeevPopovOp D φ a b ∈ paritySubmodule 0 := by
    intro a b
    rw [faddeevPopovOp_def]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    have h1 := isPureBosonic_mem_paritySubmodule_zero (hD a k)
    have h2 := partialX_mem_paritySubmodule k (hφ_even b)
    simpa using mul_mem_paritySubmodule h1 h2
  have hlemC := wickExpectation_exp_brstQC_lemma hB hBdet hPdet hLie hD hf_even hφ_even hL_even
    hSint hg θ'
  have hlemD := wickExpectation_exp_brstQD_lemma B hPdet isPureBosonic_brstQDMultiplier
    hf_even hφ_even hL_even hSint hg_bos θ'
  have hsum0 := brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero hLie hD hD_lam hAct hf hφ
  let E := expSeries (iOverHFaddeevPopovIntAction f φ (faddeevPopovOp D φ) A₀ B P)
  let S := iOverHFaddeevPopovAction f φ (faddeevPopovOp D φ)
  have hadd :
      wickExpectation B P
        (E * (brstQC fStruct D S * θ' + brstQC fStruct D θ') * g +
         E * (brstQD brstQDMultiplier S * θ' + brstQD brstQDMultiplier θ') * g) = 0 := by
    rw [map_add, hlemC, hlemD, add_zero]
  have hcomb :
      E * (brstQC fStruct D S * θ' + brstQC fStruct D θ') * g +
        E * (brstQD brstQDMultiplier S * θ' + brstQD brstQDMultiplier θ') * g =
      E * ((brstQC fStruct D S + brstQD brstQDMultiplier S) * θ' +
        (brstQC fStruct D θ' + brstQD brstQDMultiplier θ')) * g := by
    simp only [add_mul, mul_add]
    abel
  rw [hcomb, hsum0, zero_mul, zero_add] at hadd
  exact hadd

end Section5ActionLemmas

end Papers.arxiv_2609_05872
