module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding
   automorphisms of finite abelian groups", arXiv:2603.29299, https://arxiv.org/abs/2603.29299,
   DOI: https://doi.org/10.1142/s0219498828500077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29299.PGroupValuation

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound

/-!
# Realization of Every Power of $2$ as $|\mathrm{Aut}(G)|/|G|$

Exhibits finite abelian groups realizing every $2^k$ ($k \in \mathbb{N}$) as the ratio
$|\mathrm{Aut}(G)|/|G|$, formalizing the four explicit families from Section 2 and Theorem 2 of
Ryan McCulloch's paper.

## Main declarations

- **Unlabelled Proposition (Section 2)**:
  - `addAut_div_card_zmod_pow_two_prod`, `mulAut_div_card_of_mulEquiv_zmod_pow_two_prod`:
    item (1), $|\mathrm{Aut}(\mathbb{Z}_{2^i} \times \mathbb{Z}_{2^{i+1}})|/|G| = 2^{2(i-1)}$
    for $i \ge 1$.
  - `addAut_div_card_zmod_two_pow_two_prod`,
    `mulAut_div_card_of_mulEquiv_zmod_two_pow_two_prod`: item (2),
    $|\mathrm{Aut}(\mathbb{Z}_2 \times \mathbb{Z}_{2^i} \times \mathbb{Z}_{2^{i+1}})|/|G| =
    2^{2i+1}$ for $i \ge 2$.
  - `addAut_div_card_zmod_two_three_nine`, `mulAut_div_card_of_mulEquiv_zmod_two_three_nine`:
    item (3), $|\mathrm{Aut}(\mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}_9)|/|G| = 2$.
  - `addAut_div_card_zmod_two_five_twentyfive`,
    `mulAut_div_card_of_mulEquiv_zmod_two_five_twentyfive`: item (4),
    $|\mathrm{Aut}(\mathbb{Z}_2 \times \mathbb{Z}_5 \times \mathbb{Z}_{25})|/|G| = 8$.
- **Theorem 2**: `theorem_two`, `theorem_two_ulift`, `theorem_two_add`, `theorem_two_add_ulift`.

## Source correspondence

`An_Answer.tex` (`arXiv:2603.29299`):
- Section 2 (`Unlabelled Proposition`, lines 139--147): items (1)--(4).
- Section 1 (`\label{Intro thm 2}`, lines 119--121; Section 2, line 137):
  `theorem_two`, `theorem_two_ulift`, `theorem_two_add`, `theorem_two_add_ulift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29299

/-! ### 1. Index equivalences and concrete prime-power calculations -/

section Helpers

private def zmodProdTwoEquiv (p a b : ℕ) :
    (ZMod (p ^ a) × ZMod (p ^ b)) ≃+ ∀ k : Fin 2, ZMod (p ^ (![a, b] k)) where
  toFun x k := match k with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv _ := funext fun k ↦ match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  map_add' _ _ := funext fun k ↦ match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

private def zmodProdThreeEquiv (p a b c : ℕ) :
    (ZMod (p ^ a) × ZMod (p ^ b) × ZMod (p ^ c)) ≃+
      ∀ k : Fin 3, ZMod (p ^ (![a, b, c] k)) where
  toFun x k := match k with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2.1
    | ⟨2, _⟩ => x.2.2
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv _ := funext fun k ↦ match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  map_add' _ _ := funext fun k ↦ match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

private lemma card_addAut_zmod_pow_two_prod {i : ℕ} (hi : 1 ≤ i) :
    Nat.card (AddAut (ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) =
      2 ^ (2 * (i - 1)) * (2 ^ i * 2 ^ (i + 1)) := by
  let e : Fin 2 → ℕ := ![i, i + 1]
  have he : StrictMono e := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [e]
  have hpos : ∀ k : Fin 2, 1 ≤ e k := fun k ↦ by
    fin_cases k
    · exact hi
    · exact Nat.le_add_right_of_le hi
  have he0 : e 0 = i := rfl
  have he1 : e 1 = i + 1 := rfl
  rw [card_addAut_of_addEquiv_pi_zmod_prime_pow Nat.prime_two he.monotone hpos
    (zmodProdTwoEquiv 2 i (i + 1))]
  simp_rw [AddCommGroup.hillarRheaMaxIdx_of_strictMono he,
    AddCommGroup.hillarRheaMinIdx_of_strictMono he, Fin.prod_univ_two, he0, he1]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero,
    Nat.sub_self, mul_one, one_mul, Nat.add_sub_cancel]
  have hpow : (2 ^ (i - 1)) ^ 2 = 2 ^ (2 * (i - 1)) := by rw [← pow_mul, mul_comm]
  have hsucc : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
  rw [show (2 ^ 2 - 2 : ℕ) = 2 by decide, hpow, hsucc]
  ring

private lemma card_addAut_zmod_two_pow_two_prod {i : ℕ} (hi : 2 ≤ i) :
    Nat.card (AddAut (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) =
      2 ^ (2 * i + 1) * (2 * (2 ^ i * 2 ^ (i + 1))) := by
  let e : Fin 3 → ℕ := ![1, i, i + 1]
  have he : StrictMono e := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [e] <;> omega
  have hpos : ∀ k : Fin 3, 1 ≤ e k := fun k ↦ by
    fin_cases k
    · dsimp [e]; decide
    · dsimp [e]; omega
    · dsimp [e]; omega
  have he0 : e 0 = 1 := rfl
  have he1 : e 1 = i := rfl
  have he2 : e 2 = i + 1 := rfl
  let baseIso : (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) ≃+
      (ZMod (2 ^ 1) × ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) :=
    AddEquiv.prodCongr (ZMod.ringEquivCongr (pow_one 2).symm).toAddEquiv (AddEquiv.refl _)
  rw [card_addAut_of_addEquiv_pi_zmod_prime_pow Nat.prime_two he.monotone hpos
    (baseIso.trans (zmodProdThreeEquiv 2 1 i (i + 1)))]
  simp_rw [AddCommGroup.hillarRheaMaxIdx_of_strictMono he,
    AddCommGroup.hillarRheaMinIdx_of_strictMono he, Fin.prod_univ_three, he0, he1, he2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceSub, pow_one,
    pow_zero, Nat.sub_self, one_pow, mul_one, one_mul, Nat.add_sub_cancel]
  have h1 : (2 ^ 2 - 2 : ℕ) = 2 := by decide
  have h2 : (2 ^ 3 - 2 ^ 2 : ℕ) = 4 := by decide
  have hexp : 2 * i + 1 = 3 + 2 * (i - 1) := by omega
  have hpow : (2 ^ (i - 1)) ^ 2 = 2 ^ (2 * (i - 1)) := by rw [← pow_mul, mul_comm]
  have hsucc : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
  rw [h1, h2, hexp, pow_add, show (2 ^ 3 : ℕ) = 8 by decide, hpow, hsucc]
  ring

private lemma card_addAut_zmod_three_prod_nine :
    Nat.card (AddAut (ZMod 3 × ZMod 9)) = 108 := by
  let e : Fin 2 → ℕ := ![1, 2]
  have he : StrictMono e := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [e]
  have hpos : ∀ k : Fin 2, 1 ≤ e k := fun k ↦ by
    fin_cases k <;> decide
  have h3 : (3 : ℕ) ^ 1 = 3 := by norm_num
  have h9 : (3 : ℕ) ^ 2 = 9 := by norm_num
  let baseIso : (ZMod 3 × ZMod 9) ≃+ (ZMod (3 ^ 1) × ZMod (3 ^ 2)) :=
    AddEquiv.prodCongr (ZMod.ringEquivCongr h3.symm).toAddEquiv
      (ZMod.ringEquivCongr h9.symm).toAddEquiv
  rw [card_addAut_of_addEquiv_pi_zmod_prime_pow (by decide : Nat.Prime 3) he.monotone hpos
    (baseIso.trans (zmodProdTwoEquiv 3 1 2))]
  simp_rw [AddCommGroup.hillarRheaMaxIdx_of_strictMono he,
    AddCommGroup.hillarRheaMinIdx_of_strictMono he]
  decide

private lemma card_addAut_zmod_five_prod_twentyfive :
    Nat.card (AddAut (ZMod 5 × ZMod 25)) = 2000 := by
  let e : Fin 2 → ℕ := ![1, 2]
  have he : StrictMono e := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [e]
  have hpos : ∀ k : Fin 2, 1 ≤ e k := fun k ↦ by
    fin_cases k <;> decide
  have h5 : (5 : ℕ) ^ 1 = 5 := by norm_num
  have h25 : (5 : ℕ) ^ 2 = 25 := by norm_num
  let baseIso : (ZMod 5 × ZMod 25) ≃+ (ZMod (5 ^ 1) × ZMod (5 ^ 2)) :=
    AddEquiv.prodCongr (ZMod.ringEquivCongr h5.symm).toAddEquiv
      (ZMod.ringEquivCongr h25.symm).toAddEquiv
  rw [card_addAut_of_addEquiv_pi_zmod_prime_pow (by decide : Nat.Prime 5) he.monotone hpos
    (baseIso.trans (zmodProdTwoEquiv 5 1 2))]
  simp_rw [AddCommGroup.hillarRheaMaxIdx_of_strictMono he,
    AddCommGroup.hillarRheaMinIdx_of_strictMono he]
  decide

end Helpers

/-! ### 2. Unlabelled Proposition (Section 2, items (1)--(4)) -/

section PropositionItems

/-- Ratio formula for the canonical additive group
$\mathbb{Z}/2^i\mathbb{Z} \times \mathbb{Z}/2^{i+1}\mathbb{Z}$ with $i \ge 1$. -/
theorem addAut_div_card_zmod_pow_two_prod {i : ℕ} (hi : 1 ≤ i) :
    (Nat.card (AddAut (ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) : ℚ) /
        Nat.card (ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) =
      (2 : ℚ) ^ (2 * (i - 1)) := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero i (by decide)⟩
  have : NeZero (2 ^ (i + 1)) := ⟨pow_ne_zero (i + 1) (by decide)⟩
  have hcard : Nat.card (ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) = 2 ^ i * 2 ^ (i + 1) := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hcard_ne : (Nat.card (ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) : ℚ) ≠ 0 := by
    rw [hcard]
    positivity
  rw [card_addAut_zmod_pow_two_prod hi, ← hcard]
  push_cast
  exact mul_div_cancel_right₀ _ hcard_ne

/-- Ratio formula for any additive abelian group $A \simeq_+
\mathbb{Z}/2^i\mathbb{Z} \times \mathbb{Z}/2^{i+1}\mathbb{Z}$ with $i \ge 1$. -/
theorem addAut_div_card_of_addEquiv_zmod_pow_two_prod {A : Type*} [AddCommGroup A]
    {i : ℕ} (hi : 1 ≤ i) (iso : A ≃+ ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A = (2 : ℚ) ^ (2 * (i - 1)) := by
  rw [addAut_div_card_congr iso]
  exact addAut_div_card_zmod_pow_two_prod hi

/-- Ratio formula on $\mathrm{Multiplicative}(\mathbb{Z}/2^i\mathbb{Z} \times
\mathbb{Z}/2^{i+1}\mathbb{Z})$ for $i \ge 1$. -/
theorem mulAut_div_card_zmod_pow_two_prod {i : ℕ} (hi : 1 ≤ i) :
    (Nat.card (MulAut (Multiplicative (ZMod (2 ^ i) × ZMod (2 ^ (i + 1))))) : ℚ) /
        Nat.card (Multiplicative (ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) =
      (2 : ℚ) ^ (2 * (i - 1)) := by
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_zmod_pow_two_prod hi

/-- For any abelian group
$G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}/2^i\mathbb{Z} \times \mathbb{Z}/2^{i+1}\mathbb{Z})$
with $i \ge 1$, $|\mathrm{Aut}(G)|/|G| = 2^{2(i-1)}$. -/
theorem mulAut_div_card_of_mulEquiv_zmod_pow_two_prod {G : Type*} [CommGroup G]
    {i : ℕ} (hi : 1 ≤ i) (iso : G ≃* Multiplicative (ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G = (2 : ℚ) ^ (2 * (i - 1)) := by
  rw [mulAut_div_card_congr iso]
  exact mulAut_div_card_zmod_pow_two_prod hi

/-- Ratio formula for the canonical additive group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2^i\mathbb{Z} \times \mathbb{Z}/2^{i+1}\mathbb{Z}$
with $i \ge 2$. -/
theorem addAut_div_card_zmod_two_pow_two_prod {i : ℕ} (hi : 2 ≤ i) :
    (Nat.card (AddAut (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) : ℚ) /
        Nat.card (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) =
      (2 : ℚ) ^ (2 * i + 1) := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero i (by decide)⟩
  have : NeZero (2 ^ (i + 1)) := ⟨pow_ne_zero (i + 1) (by decide)⟩
  have hcard :
      Nat.card (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) = 2 * (2 ^ i * 2 ^ (i + 1)) := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
  have hcard_ne : (Nat.card (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) : ℚ) ≠ 0 := by
    rw [hcard]
    positivity
  rw [card_addAut_zmod_two_pow_two_prod hi, ← hcard]
  push_cast
  exact mul_div_cancel_right₀ _ hcard_ne

/-- Ratio formula for any additive abelian group $A \simeq_+
\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2^i\mathbb{Z} \times \mathbb{Z}/2^{i+1}\mathbb{Z}$
with $i \ge 2$. -/
theorem addAut_div_card_of_addEquiv_zmod_two_pow_two_prod {A : Type*} [AddCommGroup A]
    {i : ℕ} (hi : 2 ≤ i) (iso : A ≃+ ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1))) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A = (2 : ℚ) ^ (2 * i + 1) := by
  rw [addAut_div_card_congr iso]
  exact addAut_div_card_zmod_two_pow_two_prod hi

/-- Ratio formula on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2^i\mathbb{Z} \times \mathbb{Z}/2^{i+1}\mathbb{Z})$ for $i \ge 2$. -/
theorem mulAut_div_card_zmod_two_pow_two_prod {i : ℕ} (hi : 2 ≤ i) :
    (Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1))))) : ℚ) /
        Nat.card (Multiplicative (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) =
      (2 : ℚ) ^ (2 * i + 1) := by
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_zmod_two_pow_two_prod hi

/-- For any abelian group
$G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2^i\mathbb{Z} \times \mathbb{Z}/2^{i+1}\mathbb{Z})$ with $i \ge 2$,
$|\mathrm{Aut}(G)|/|G| = 2^{2i+1}$. -/
theorem mulAut_div_card_of_mulEquiv_zmod_two_pow_two_prod {G : Type*} [CommGroup G]
    {i : ℕ} (hi : 2 ≤ i)
    (iso : G ≃* Multiplicative (ZMod 2 × ZMod (2 ^ i) × ZMod (2 ^ (i + 1)))) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G = (2 : ℚ) ^ (2 * i + 1) := by
  rw [mulAut_div_card_congr iso]
  exact mulAut_div_card_zmod_two_pow_two_prod hi

/-- Ratio formula on the canonical additive group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}$. -/
theorem addAut_div_card_zmod_two_three_nine :
    (Nat.card (AddAut (ZMod 2 × ZMod 3 × ZMod 9)) : ℚ) /
        Nat.card (ZMod 2 × ZMod 3 × ZMod 9) =
      2 := by
  have hcop : Nat.Coprime (Nat.card (ZMod 2)) (Nat.card (ZMod 3 × ZMod 9)) := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
    decide
  rw [addAut_div_card_prod_of_coprime hcop, IsAddCyclic.card_addAut (ZMod 2),
    Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod,
    card_addAut_zmod_three_prod_nine]
  norm_num

/-- Ratio formula for any additive abelian group $A \simeq_+
\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}$. -/
theorem addAut_div_card_of_addEquiv_zmod_two_three_nine {A : Type*} [AddCommGroup A]
    (iso : A ≃+ ZMod 2 × ZMod 3 × ZMod 9) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A = 2 := by
  rw [addAut_div_card_congr iso]
  exact addAut_div_card_zmod_two_three_nine

/-- Ratio formula on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z})$. -/
theorem mulAut_div_card_zmod_two_three_nine :
    (Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 3 × ZMod 9))) : ℚ) /
        Nat.card (Multiplicative (ZMod 2 × ZMod 3 × ZMod 9)) =
      2 := by
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_zmod_two_three_nine

/-- For any abelian group $G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z})$, $|\mathrm{Aut}(G)|/|G| = 2$. -/
theorem mulAut_div_card_of_mulEquiv_zmod_two_three_nine {G : Type*} [CommGroup G]
    (iso : G ≃* Multiplicative (ZMod 2 × ZMod 3 × ZMod 9)) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G = 2 := by
  rw [mulAut_div_card_congr iso]
  exact mulAut_div_card_zmod_two_three_nine

/-- Ratio formula on the canonical additive group
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/25\mathbb{Z}$. -/
theorem addAut_div_card_zmod_two_five_twentyfive :
    (Nat.card (AddAut (ZMod 2 × ZMod 5 × ZMod 25)) : ℚ) /
        Nat.card (ZMod 2 × ZMod 5 × ZMod 25) =
      8 := by
  have hcop : Nat.Coprime (Nat.card (ZMod 2)) (Nat.card (ZMod 5 × ZMod 25)) := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
    decide
  rw [addAut_div_card_prod_of_coprime hcop, IsAddCyclic.card_addAut (ZMod 2),
    Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod,
    card_addAut_zmod_five_prod_twentyfive]
  norm_num

/-- Ratio formula for any additive abelian group $A \simeq_+
\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/25\mathbb{Z}$. -/
theorem addAut_div_card_of_addEquiv_zmod_two_five_twentyfive {A : Type*} [AddCommGroup A]
    (iso : A ≃+ ZMod 2 × ZMod 5 × ZMod 25) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A = 8 := by
  rw [addAut_div_card_congr iso]
  exact addAut_div_card_zmod_two_five_twentyfive

/-- Ratio formula on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/25\mathbb{Z})$. -/
theorem mulAut_div_card_zmod_two_five_twentyfive :
    (Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 5 × ZMod 25))) : ℚ) /
        Nat.card (Multiplicative (ZMod 2 × ZMod 5 × ZMod 25)) =
      8 := by
  rw [mulAut_div_card_eq_addAut_div_card]
  exact addAut_div_card_zmod_two_five_twentyfive

/-- For any abelian group $G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/25\mathbb{Z})$, $|\mathrm{Aut}(G)|/|G| = 8$. -/
theorem mulAut_div_card_of_mulEquiv_zmod_two_five_twentyfive {G : Type*} [CommGroup G]
    (iso : G ≃* Multiplicative (ZMod 2 × ZMod 5 × ZMod 25)) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G = 8 := by
  rw [mulAut_div_card_congr iso]
  exact mulAut_div_card_zmod_two_five_twentyfive

end PropositionItems

/-! ### 3. Realization of every power of $2$ -/

section TheoremTwo

/-- Additive universe-polymorphic realization of every power of $2$: every $2^k$
($k \in \mathbb{N}$) occurs as $|\mathrm{AddAut}(A)|/|A|$ for a finite additive abelian group
$A$. -/
theorem theorem_two_add_ulift.{u} :
    ∀ k : ℕ, ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A),
      (Nat.card (AddAut A) : ℚ) / Nat.card A = (2 : ℚ) ^ k := by
  intro k
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · refine ⟨ULift.{u} (ZMod (2 ^ (t + 1)) × ZMod (2 ^ (t + 2))), inferInstance,
      inferInstance, ?_⟩
    rw [addAut_div_card_of_addEquiv_zmod_pow_two_prod (Nat.le_add_left 1 t) AddEquiv.ulift]
    simp
  · rcases t with _ | _ | s
    · refine ⟨ULift.{u} (ZMod 2 × ZMod 3 × ZMod 9), inferInstance, inferInstance, ?_⟩
      rw [addAut_div_card_of_addEquiv_zmod_two_three_nine AddEquiv.ulift]
      norm_num
    · refine ⟨ULift.{u} (ZMod 2 × ZMod 5 × ZMod 25), inferInstance, inferInstance, ?_⟩
      rw [addAut_div_card_of_addEquiv_zmod_two_five_twentyfive AddEquiv.ulift]
      norm_num
    · refine ⟨ULift.{u} (ZMod 2 × ZMod (2 ^ (s + 2)) × ZMod (2 ^ (s + 3))), inferInstance,
        inferInstance, ?_⟩
      rw [addAut_div_card_of_addEquiv_zmod_two_pow_two_prod (by omega : 2 ≤ s + 2)
        AddEquiv.ulift]

/-- Additive realization of every power of $2$ in `Type`. -/
theorem theorem_two_add :
    ∀ k : ℕ, ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A),
      (Nat.card (AddAut A) : ℚ) / Nat.card A = (2 : ℚ) ^ k :=
  theorem_two_add_ulift.{0}

/-- Universe-polymorphic realization of every power of $2$: every $2^k$ ($k \in \mathbb{N}$)
equals $|\mathrm{Aut}(G)|/|G|$ for a finite abelian group $G$. -/
theorem theorem_two_ulift.{u} :
    ∀ k : ℕ, ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
      (Nat.card (MulAut G) : ℚ) / Nat.card G = (2 : ℚ) ^ k := by
  intro k
  obtain ⟨A, hA, hfin, hratio⟩ := theorem_two_add_ulift.{u} k
  refine ⟨Multiplicative A, inferInstance, inferInstance, ?_⟩
  rw [mulAut_div_card_eq_addAut_div_card]
  exact hratio

/-- Every power of $2$ can equal $|\mathrm{Aut}(G)|/|G|$ for a finite abelian group $G$. -/
theorem theorem_two :
    ∀ k : ℕ, ∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
      (Nat.card (MulAut G) : ℚ) / Nat.card G = (2 : ℚ) ^ k :=
  theorem_two_ulift.{0}

end TheoremTwo

end Papers.arxiv_2603_29299
