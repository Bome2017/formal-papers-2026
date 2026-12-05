module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_24412.RemainderSets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Congruence Criteria for Iterated Remainder Sets

Congruence characterizations for elements of the Pierce and Engel iterated remainder sets
$S_j(n)$ and $T_j(n)$ lying in the fixed-quotient bands $I_t(n)$, $I_t^\circ(n)$, $J_t(n)$,
and $J_t^\circ(n)$, together with the tuple index sets $\mathcal{D}_P(j, t)$ and
$\mathcal{D}_E(j, t)$, alternating/signed shift coefficients $A_P(d)$ and $A_E(d)$,
moduli $m(d)$ and $M_\sigma(j, t)$, residue unions $U_{j,t}^{(\sigma)}(a)$, local densities
$D_{j,t}^{(\sigma)}(a)$, and band-counting estimates.

## Main declarations

- **Shift coefficients and tuple moduli**:
  - `Papers.arxiv_2609_24412.coeffAInt`, `Papers.arxiv_2609_24412.coeffA`,
    `Papers.arxiv_2609_24412.pierceCoeff`, `Papers.arxiv_2609_24412.engelCoeff`,
    `Papers.arxiv_2609_24412.tupleMod`.
  - `Papers.arxiv_2609_24412.coeffAInt_append_sub_coeffAInt_append`,
    `Papers.arxiv_2609_24412.coeffAInt_eq_sum`, `Papers.arxiv_2609_24412.coeffA_eq_sum`.
- **Tuple index sets**:
  - `Papers.arxiv_2609_24412.pierceData`, `Papers.arxiv_2609_24412.engelData`,
    `Papers.arxiv_2609_24412.mem_pierceData_iff`, `Papers.arxiv_2609_24412.mem_engelData_iff`.
- **Base characterizations and congruence propagation**:
  - `Papers.arxiv_2609_24412.mem_pierceRemainderSet_one_iff`,
    `Papers.arxiv_2609_24412.mem_engelRemainderSet_one_iff`,
    `Papers.arxiv_2609_24412.backward_congruence_propagation`,
    `Papers.arxiv_2609_24412.forward_congruence_propagation`.
- **Band congruence criteria**:
  - `Papers.arxiv_2609_24412.mem_pierceRemainderSet_iff_of_mem_pierceBandOpen`,
    `Papers.arxiv_2609_24412.mem_pierceRemainderSet_iff_of_mem_pierceBand_ne_endpoint`,
    `Papers.arxiv_2609_24412.mem_engelRemainderSet_iff_of_mem_engelBandOpen`,
    `Papers.arxiv_2609_24412.mem_engelRemainderSet_iff_of_mem_engelBand_ne_endpoint`.
- **Moduli, residue unions, local densities, and interval counts**:
  - `Papers.arxiv_2609_24412.pierceModulus`, `Papers.arxiv_2609_24412.engelModulus`,
    `Papers.arxiv_2609_24412.pierceResidueUnion`, `Papers.arxiv_2609_24412.engelResidueUnion`,
    `Papers.arxiv_2609_24412.pierceLocalDensity`, `Papers.arxiv_2609_24412.engelLocalDensity`,
    `Papers.arxiv_2609_24412.abs_pierceBand_card_div_sub_le`,
    `Papers.arxiv_2609_24412.isBigO_pierceBand_card_div_sub`,
    `Papers.arxiv_2609_24412.abs_engelBand_card_div_sub_le`,
    `Papers.arxiv_2609_24412.isBigO_engelBand_card_div_sub`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 2 (`\mathcal{D}_P(j,t)`, `\mathcal{D}_E(j,t)`, `A(q_2,\ldots,q_j;\varepsilon)`,
  `m(d)`, `A_P(d)`, `A_E(d)`): `Papers.arxiv_2609_24412.pierceData`,
  `Papers.arxiv_2609_24412.engelData`, `Papers.arxiv_2609_24412.coeffA`,
  `Papers.arxiv_2609_24412.tupleMod`, `Papers.arxiv_2609_24412.pierceCoeff`,
  `Papers.arxiv_2609_24412.engelCoeff`.
- Section 3 (`\label{lemma: S1 characterization}`, `M_\sigma(j,t)`, `U_{j,t}^{(\sigma)}(a)`,
  `D_{j,t}^{(\sigma)}(a)`): `Papers.arxiv_2609_24412.mem_pierceRemainderSet_one_iff`,
  `Papers.arxiv_2609_24412.mem_engelRemainderSet_one_iff`,
  `Papers.arxiv_2609_24412.backward_congruence_propagation`,
  `Papers.arxiv_2609_24412.mem_pierceRemainderSet_iff_of_mem_pierceBandOpen`,
  `Papers.arxiv_2609_24412.mem_engelRemainderSet_iff_of_mem_engelBandOpen`,
  `Papers.arxiv_2609_24412.pierceModulus`, `Papers.arxiv_2609_24412.engelModulus`,
  `Papers.arxiv_2609_24412.pierceResidueUnion`, `Papers.arxiv_2609_24412.engelResidueUnion`,
  `Papers.arxiv_2609_24412.pierceLocalDensity`, `Papers.arxiv_2609_24412.engelLocalDensity`,
  `Papers.arxiv_2609_24412.isBigO_pierceBand_card_div_sub`,
  `Papers.arxiv_2609_24412.isBigO_engelBand_card_div_sub`.
- Section 6:
  `Papers.arxiv_2609_24412.coeffAInt_append_sub_coeffAInt_append`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24412

/-!
### Shift coefficients and tuple moduli
-/

/-- The signed shift coefficient $A(q_2, \ldots, q_j; \varepsilon)$ over integer tuples, defined
by `coeffAInt [] eps = eps` and `coeffAInt (qs ++ [q]) eps = eps * (1 - q * coeffAInt qs eps)`. -/
def coeffAInt (qs : List ℤ) (eps : ℤ) : ℤ := qs.foldl (fun acc q ↦ eps * (1 - q * acc)) eps

/-- Definitional unfolding of `Papers.arxiv_2609_24412.coeffAInt`. -/
theorem coeffAInt_def (qs : List ℤ) (eps : ℤ) :
    coeffAInt qs eps = qs.foldl (fun acc q ↦ eps * (1 - q * acc)) eps := rfl

/-- Base case `coeffAInt [] eps = eps`. -/
@[simp, grind =]
theorem coeffAInt_nil (eps : ℤ) : coeffAInt [] eps = eps := rfl

/-- Appending one element satisfies
`coeffAInt (qs ++ [q]) eps = eps * (1 - q * coeffAInt qs eps)`. -/
@[simp, grind =]
theorem coeffAInt_concat (qs : List ℤ) (q eps : ℤ) :
    coeffAInt (qs ++ [q]) eps = eps * (1 - q * coeffAInt qs eps) := by simp [coeffAInt_def]

/-- Tail-stripping identity for `coeffAInt`. -/
theorem coeffAInt_append_sub_coeffAInt_append (us vs ts : List ℤ) (eps : ℤ) :
    coeffAInt (us ++ ts) eps - coeffAInt (vs ++ ts) eps =
      (-eps) ^ ts.length * ts.prod * (coeffAInt us eps - coeffAInt vs eps) := by
  induction ts using List.reverseRecOn with
  | nil => simp
  | append_singleton ts t ih =>
    rw [← List.append_assoc, ← List.append_assoc, coeffAInt_concat, coeffAInt_concat,
      List.length_append, List.length_singleton, List.prod_append, List.prod_singleton]
    have hstep :
        eps * (1 - t * coeffAInt (us ++ ts) eps) - eps * (1 - t * coeffAInt (vs ++ ts) eps) =
          (-eps) * t * (coeffAInt (us ++ ts) eps - coeffAInt (vs ++ ts) eps) := by ring
    rw [hstep, ih, pow_succ]
    ring

/-- Explicit sum formula for `coeffAInt` when `eps = 1 ∨ eps = -1`. -/
theorem coeffAInt_eq_sum (qs : List ℤ) {eps : ℤ} (heps : eps = 1 ∨ eps = -1) :
    coeffAInt qs eps =
      -∑ i : Fin (qs.length + 1),
        (-eps) ^ (qs.length + 1 - i.1) * (qs.drop i.1).prod := by
  induction qs using List.reverseRecOn with
  | nil => simp
  | append_singleton qs q ih =>
    rw [coeffAInt_concat, ih, List.length_append, List.length_singleton]
    have hsum_split :
        ∑ i : Fin (qs.length + 1 + 1),
            (-eps) ^ (qs.length + 1 + 1 - i.1) * ((qs ++ [q]).drop i.1).prod =
          (∑ i : Fin (qs.length + 1),
            (-eps) ^ (qs.length + 1 + 1 - i.castSucc.1) *
              ((qs ++ [q]).drop i.castSucc.1).prod) +
          (-eps) ^ (qs.length + 1 + 1 - (Fin.last (qs.length + 1)).1) *
            ((qs ++ [q]).drop (Fin.last (qs.length + 1)).1).prod :=
      Fin.sum_univ_castSucc _
    have hlast :
        (-eps) ^ (qs.length + 1 + 1 - (Fin.last (qs.length + 1)).1) *
          ((qs ++ [q]).drop (Fin.last (qs.length + 1)).1).prod = -eps := by
      have hdrop : (qs ++ [q]).drop (qs.length + 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_append, List.length_singleton]
      simp [Fin.val_last, hdrop]
    have hcast :
        ∑ i : Fin (qs.length + 1),
            (-eps) ^ (qs.length + 1 + 1 - i.castSucc.1) *
              ((qs ++ [q]).drop i.castSucc.1).prod =
          (-eps) * q *
            ∑ i : Fin (qs.length + 1),
              (-eps) ^ (qs.length + 1 - i.1) * (qs.drop i.1).prod := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.1 ≤ qs.length := Nat.lt_succ_iff.mp i.2
      have hpow : qs.length + 1 + 1 - i.castSucc.1 = (qs.length + 1 - i.1) + 1 := by
        simp only [Fin.val_castSucc]; omega
      have hdrop : (qs ++ [q]).drop i.castSucc.1 = qs.drop i.1 ++ [q] := by
        simp only [Fin.val_castSucc, List.drop_append_of_le_length hi]
      rw [hpow, pow_succ', hdrop, List.prod_append, List.prod_singleton]
      ring
    rw [hsum_split, hlast, hcast]
    have heps2 : eps * (-eps) = -1 := by rcases heps with rfl | rfl <;> norm_num
    calc
      eps * (1 - q * -∑ i : Fin (qs.length + 1), (-eps) ^ (qs.length + 1 - i.1) *
          (qs.drop i.1).prod)
          = eps + (eps * q) * ∑ i : Fin (qs.length + 1), (-eps) ^ (qs.length + 1 - i.1) *
              (qs.drop i.1).prod := by ring
      _ = -((-eps) * q * ∑ i : Fin (qs.length + 1), (-eps) ^ (qs.length + 1 - i.1) *
              (qs.drop i.1).prod + (-eps)) := by ring

/-- The signed shift coefficient $A(q_2, \ldots, q_j; \varepsilon)$ over natural-number tuples. -/
def coeffA (qs : List ℕ) (eps : ℤ) : ℤ := qs.foldl (fun acc q ↦ eps * (1 - (q : ℤ) * acc)) eps

/-- Definitional unfolding of `Papers.arxiv_2609_24412.coeffA`. -/
theorem coeffA_def (qs : List ℕ) (eps : ℤ) :
    coeffA qs eps = qs.foldl (fun acc q ↦ eps * (1 - (q : ℤ) * acc)) eps := rfl

/-- Base case `coeffA [] eps = eps`. -/
@[simp, grind =]
theorem coeffA_nil (eps : ℤ) : coeffA [] eps = eps := rfl

/-- Appending one element satisfies `coeffA (qs ++ [q]) eps = eps * (1 - q * coeffA qs eps)`. -/
@[simp, grind =]
theorem coeffA_concat (qs : List ℕ) (q : ℕ) (eps : ℤ) :
    coeffA (qs ++ [q]) eps = eps * (1 - (q : ℤ) * coeffA qs eps) := by simp [coeffA_def]

/-- Relating `coeffA` to `coeffAInt` via integer coercion. -/
theorem coeffA_eq_coeffAInt (qs : List ℕ) (eps : ℤ) :
    coeffA qs eps = coeffAInt (qs.map Int.ofNat) eps := by
  induction qs using List.reverseRecOn with
  | nil => simp
  | append_singleton qs q ih =>
    rw [List.map_append, List.map_singleton, coeffA_concat, coeffAInt_concat, ih]; simp

/-- Tail-stripping identity for `coeffA`. -/
theorem coeffA_append_sub_coeffA_append (us vs ts : List ℕ) (eps : ℤ) :
    coeffA (us ++ ts) eps - coeffA (vs ++ ts) eps =
      (-eps) ^ ts.length * (ts.prod : ℤ) * (coeffA us eps - coeffA vs eps) := by
  rw [coeffA_eq_coeffAInt, coeffA_eq_coeffAInt, coeffA_eq_coeffAInt, coeffA_eq_coeffAInt,
    List.map_append, List.map_append, coeffAInt_append_sub_coeffAInt_append]
  have hprod : (ts.map Int.ofNat).prod = (ts.prod : ℤ) := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      simp only [List.map_cons, List.prod_cons, Int.ofNat_eq_natCast, Nat.cast_mul, ih]
  rw [List.length_map, hprod]

/-- Explicit sum formula for `coeffA` when `eps = 1 ∨ eps = -1`. -/
theorem coeffA_eq_sum (qs : List ℕ) {eps : ℤ} (heps : eps = 1 ∨ eps = -1) :
    coeffA qs eps =
      -∑ i : Fin (qs.length + 1),
        (-eps) ^ (qs.length + 1 - i.1) * ((qs.drop i.1).prod : ℤ) := by
  rw [coeffA_eq_coeffAInt, coeffAInt_eq_sum _ heps]
  congr 1
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i ↦ ?_
  simp only [finCongr_apply, Fin.val_cast, List.length_map]
  rw [← List.map_drop]
  congr 1
  induction (qs.drop i.1) with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, Int.ofNat_eq_natCast, Nat.cast_mul, ih]

/-- The Pierce shift coefficient $A_P(d) = A(q_2, \ldots, q_j; 1)$ for
$d = (p; q_2, \ldots, q_j)$. -/
def pierceCoeff (d : ℕ × List ℕ) : ℤ := coeffA d.2 1

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceCoeff`. -/
theorem pierceCoeff_def (d : ℕ × List ℕ) : pierceCoeff d = coeffA d.2 1 := rfl

/-- Base case `pierceCoeff (p, []) = 1`. -/
@[simp, grind =]
theorem pierceCoeff_nil (p : ℕ) : pierceCoeff (p, []) = 1 := rfl

/-- Recurrence for `pierceCoeff` upon appending a quotient `q`. -/
@[simp, grind =]
theorem pierceCoeff_concat (p : ℕ) (qs : List ℕ) (q : ℕ) :
    pierceCoeff (p, qs ++ [q]) = 1 - (q : ℤ) * pierceCoeff (p, qs) := by simp [pierceCoeff_def]

/-- The Engel shift coefficient $A_E(d) = A(q_2, \ldots, q_j; -1)$ for
$d = (p; q_2, \ldots, q_j)$. -/
def engelCoeff (d : ℕ × List ℕ) : ℤ := coeffA d.2 (-1)

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelCoeff`. -/
theorem engelCoeff_def (d : ℕ × List ℕ) : engelCoeff d = coeffA d.2 (-1) := rfl

/-- Base case `engelCoeff (p, []) = -1`. -/
@[simp, grind =]
theorem engelCoeff_nil (p : ℕ) : engelCoeff (p, []) = -1 := rfl

/-- Recurrence for `engelCoeff` upon appending a quotient `q`. -/
@[simp, grind =]
theorem engelCoeff_concat (p : ℕ) (qs : List ℕ) (q : ℕ) :
    engelCoeff (p, qs ++ [q]) = (q : ℤ) * engelCoeff (p, qs) - 1 := by
  rw [engelCoeff_def, engelCoeff_def, coeffA_concat]; ring

/-- The tuple modulus $m(d) = p q_2 \cdots q_j$ for $d = (p; q_2, \ldots, q_j)$. -/
def tupleMod (d : ℕ × List ℕ) : ℕ := d.1 * d.2.prod

/-- Definitional unfolding of `Papers.arxiv_2609_24412.tupleMod`. -/
theorem tupleMod_def (d : ℕ × List ℕ) : tupleMod d = d.1 * d.2.prod := rfl

/-- Base case `tupleMod (p, []) = p`. -/
@[simp, grind =]
theorem tupleMod_nil (p : ℕ) : tupleMod (p, []) = p := by simp [tupleMod_def]

/-- Multiplicativity of `tupleMod` upon appending a quotient `q`. -/
@[simp, grind =]
theorem tupleMod_concat (p : ℕ) (qs : List ℕ) (q : ℕ) :
    tupleMod (p, qs ++ [q]) = tupleMod (p, qs) * q := by simp [tupleMod_def, mul_assoc]

/-! ### Tuple index sets -/

/-- The finite set $\mathcal{D}_P(j, t) = \{(p; q_2, \ldots, q_j) : p \text{ prime},
p < q_2 < \cdots < q_j \le t\}$ for $j \ge 1$ (and $\varnothing$ for $j = 0$). -/
def pierceData (j t : ℕ) : Finset (ℕ × List ℕ) :=
  if j = 0 then ∅
  else
    (((Finset.Icc 2 t).filter Nat.Prime) ×ˢ
      ((Fintype.piFinset (fun _ : Fin (j - 1) ↦ Finset.Icc 2 t)).image List.ofFn)).filter
        (fun d ↦ List.IsChain (· < ·) (d.1 :: d.2))

/-- The finite set $\mathcal{D}_E(j, t) = \{(p; q_2, \ldots, q_j) : p \text{ prime},
p \le q_2 \le \cdots \le q_j \le t\}$ for $j \ge 1$ (and $\varnothing$ for $j = 0$). -/
def engelData (j t : ℕ) : Finset (ℕ × List ℕ) :=
  if j = 0 then ∅
  else
    (((Finset.Icc 2 t).filter Nat.Prime) ×ˢ
      ((Fintype.piFinset (fun _ : Fin (j - 1) ↦ Finset.Icc 2 t)).image List.ofFn)).filter
        (fun d ↦ List.IsChain (· ≤ ·) (d.1 :: d.2))

/-- For `j = 0`, `pierceData 0 t = ∅`. -/
@[simp, grind =]
theorem pierceData_zero (t : ℕ) : pierceData 0 t = ∅ := by
  simp [pierceData]

/-- For `j = 0`, `engelData 0 t = ∅`. -/
@[simp, grind =]
theorem engelData_zero (t : ℕ) : engelData 0 t = ∅ := by
  simp [engelData]

/-- Membership characterization for `pierceData j t` when `1 ≤ j`. -/
theorem mem_pierceData_iff {j t p : ℕ} {qs : List ℕ} (hj : 1 ≤ j) :
    (p, qs) ∈ pierceData j t ↔
      p.Prime ∧ qs.length = j - 1 ∧ List.IsChain (· < ·) (p :: qs) ∧ ∀ q ∈ p :: qs, q ≤ t := by
  rw [pierceData, ite_eq_right (fun hj0 ↦ absurd hj0 (by omega)), Finset.mem_filter,
    Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨⟨_, hpt⟩, hp⟩, ⟨f, hf, hfq⟩⟩, hchain⟩
    rw [Fintype.mem_piFinset] at hf
    subst hfq
    refine ⟨hp, List.length_ofFn, hchain, fun q hq ↦ ?_⟩
    simp only [List.mem_cons, List.mem_ofFn] at hq
    rcases hq with rfl | ⟨i, rfl⟩
    · exact hpt
    · exact (Finset.mem_Icc.mp (hf i)).2
  · rintro ⟨hp, hlen, hchain, hle⟩
    refine ⟨⟨⟨⟨hp.two_le, hle p (by simp)⟩, hp⟩, ?_⟩, hchain⟩
    refine ⟨fun i ↦ qs[i.1]'(by omega), Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hmem : qs[i.1]'(by omega) ∈ p :: qs := List.mem_cons_of_mem p (List.getElem_mem _)
      have hge2 : 2 ≤ qs[i.1]'(by omega) := by
        have hrel := List.isChain_iff_pairwise.mp hchain
        have hlt :=
          List.pairwise_iff_getElem.mp hrel 0 (i.1 + 1) (by simp) (by simp [hlen]) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
        exact hp.two_le.trans hlt.le
      exact ⟨hge2, hle _ hmem⟩
    · apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        simp

/-- Membership characterization for `engelData j t` when `1 ≤ j`. -/
theorem mem_engelData_iff {j t p : ℕ} {qs : List ℕ} (hj : 1 ≤ j) :
    (p, qs) ∈ engelData j t ↔
      p.Prime ∧ qs.length = j - 1 ∧ List.IsChain (· ≤ ·) (p :: qs) ∧ ∀ q ∈ p :: qs, q ≤ t := by
  rw [engelData, ite_eq_right (fun hj0 ↦ absurd hj0 (by omega)), Finset.mem_filter,
    Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨⟨_, hpt⟩, hp⟩, ⟨f, hf, hfq⟩⟩, hchain⟩
    rw [Fintype.mem_piFinset] at hf
    subst hfq
    refine ⟨hp, List.length_ofFn, hchain, fun q hq ↦ ?_⟩
    simp only [List.mem_cons, List.mem_ofFn] at hq
    rcases hq with rfl | ⟨i, rfl⟩
    · exact hpt
    · exact (Finset.mem_Icc.mp (hf i)).2
  · rintro ⟨hp, hlen, hchain, hle⟩
    refine ⟨⟨⟨⟨hp.two_le, hle p (by simp)⟩, hp⟩, ?_⟩, hchain⟩
    refine ⟨fun i ↦ qs[i.1]'(by omega), Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hmem : qs[i.1]'(by omega) ∈ p :: qs := List.mem_cons_of_mem p (List.getElem_mem _)
      have hge2 : 2 ≤ qs[i.1]'(by omega) := by
        have hrel := List.isChain_iff_pairwise.mp hchain
        have hle_p :=
          List.pairwise_iff_getElem.mp hrel 0 (i.1 + 1) (by simp) (by simp [hlen]) (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle_p
        exact hp.two_le.trans hle_p
      exact ⟨hge2, hle _ hmem⟩
    · apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        simp

/-- Characterization of `pierceData 1 t` as primes `p ≤ t` paired with `[]`. -/
theorem pierceData_one (t : ℕ) :
    pierceData 1 t = ((Finset.Icc 2 t).filter Nat.Prime).image (fun p ↦ (p, [])) := by
  ext ⟨p, qs⟩
  rw [mem_pierceData_iff le_rfl, Finset.mem_image]
  simp only [Nat.sub_self, List.length_eq_zero_iff, Finset.mem_filter, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hp, rfl, _, hle⟩
    exact ⟨p, ⟨⟨hp.two_le, hle p (by simp)⟩, hp⟩, rfl, rfl⟩
  · rintro ⟨p', ⟨⟨_, hpt⟩, hp'⟩, rfl, rfl⟩
    refine ⟨hp', rfl, List.isChain_singleton p', fun q hq ↦ ?_⟩
    simp only [List.mem_singleton] at hq
    subst hq
    exact hpt

/-- Characterization of `engelData 1 t` as primes `p ≤ t` paired with `[]`. -/
theorem engelData_one (t : ℕ) :
    engelData 1 t = ((Finset.Icc 2 t).filter Nat.Prime).image (fun p ↦ (p, [])) := by
  ext ⟨p, qs⟩
  rw [mem_engelData_iff le_rfl, Finset.mem_image]
  simp only [Nat.sub_self, List.length_eq_zero_iff, Finset.mem_filter, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hp, rfl, _, hle⟩
    exact ⟨p, ⟨⟨hp.two_le, hle p (by simp)⟩, hp⟩, rfl, rfl⟩
  · rintro ⟨p', ⟨⟨_, hpt⟩, hp'⟩, rfl, rfl⟩
    refine ⟨hp', rfl, List.isChain_singleton p', fun q hq ↦ ?_⟩
    simp only [List.mem_singleton] at hq
    subst hq
    exact hpt

/-- Monotonicity of `pierceData j t` in `t`. -/
theorem pierceData_mono {j t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    pierceData j t₁ ⊆ pierceData j t₂ := by
  intro ⟨p, qs⟩ h
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at h
  · rw [mem_pierceData_iff hj] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, fun q hq ↦ (h.2.2.2 q hq).trans ht⟩

/-- Monotonicity of `engelData j t` in `t`. -/
theorem engelData_mono {j t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    engelData j t₁ ⊆ engelData j t₂ := by
  intro ⟨p, qs⟩ h
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at h
  · rw [mem_engelData_iff hj] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, fun q hq ↦ (h.2.2.2 q hq).trans ht⟩

/-- Every tuple `d ∈ pierceData j t` has strictly positive modulus `0 < tupleMod d`. -/
theorem tupleMod_pos_of_mem_pierceData {j t : ℕ} {d : ℕ × List ℕ} (hd : d ∈ pierceData j t) :
    0 < tupleMod d := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at hd
  · rcases d with ⟨p, qs⟩
    rw [mem_pierceData_iff hj] at hd
    rw [tupleMod_def]
    refine Nat.mul_pos hd.1.pos (List.prod_pos fun q hq ↦ ?_)
    have hrel := List.isChain_iff_pairwise.mp hd.2.2.1
    have hlt := List.pairwise_cons.mp hrel
    exact hd.1.pos.trans (hlt.1 q hq)

/-- Every tuple `d ∈ engelData j t` has strictly positive modulus `0 < tupleMod d`. -/
theorem tupleMod_pos_of_mem_engelData {j t : ℕ} {d : ℕ × List ℕ} (hd : d ∈ engelData j t) :
    0 < tupleMod d := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at hd
  · rcases d with ⟨p, qs⟩
    rw [mem_engelData_iff hj] at hd
    rw [tupleMod_def]
    refine Nat.mul_pos hd.1.pos (List.prod_pos fun q hq ↦ ?_)
    have hrel := List.isChain_iff_pairwise.mp hd.2.2.1
    have hle := List.pairwise_cons.mp hrel
    exact hd.1.pos.trans_le (hle.1 q hq)

/-!
### Base characterizations and congruence propagation
-/

/-- Characterization of $S_1(n)$: for $u < n$, $u \in S_1(n)$ if and only if there exists a prime
$p$ dividing $n - u$ with $p(u + 1) \le n - u$. -/
theorem mem_pierceRemainderSet_one_iff {n u : ℕ} (hu : u < n) :
    u ∈ pierceRemainderSet n 1 ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n - u ∧ p * (u + 1) ≤ n - u := by
  rw [mem_pierceRemainderSet_succ, pierceRemainderSet_zero]
  constructor
  · rintro ⟨k, hk, hk0, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hq_ge : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
    have hdm : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hmod_lt : n % k < k := Nat.mod_lt n hk_pos
    have hsub : n - n % k = k * (n / k) := by omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : n / k ≠ 1)
    refine ⟨p, hp, dvd_trans hdvd ⟨k, by rw [hsub, mul_comm]⟩, ?_⟩
    have hp_le : p ≤ n / k := Nat.le_of_dvd (by omega) hdvd
    calc
      p * (n % k + 1) ≤ (n / k) * (n % k + 1) := Nat.mul_le_mul_right _ hp_le
      _ ≤ (n / k) * k := Nat.mul_le_mul_left _ hmod_lt
      _ = n - n % k := by rw [hsub, mul_comm]
  · rintro ⟨p, hp, hdvd, hle⟩
    have hmul_eq : p * ((n - u) / p) = n - u := Nat.mul_div_cancel' hdvd
    have hpos : 0 < n - u := by omega
    set k : ℕ := (n - u) / p
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, mul_zero] at hmul_eq
        omega
      · exact hkpos
    have hk_le : k ≤ n / 2 := by
      have h2 : 2 ≤ p := hp.two_le
      have hmul2 : 2 * k ≤ n - u := by
        calc
          2 * k ≤ p * k := Nat.mul_le_mul_right k h2
          _ = n - u := hmul_eq
      omega
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_pos.ne', ?_⟩
    have hlt : u < k := by
      have h1 : p * (u + 1) ≤ p * k := hle.trans hmul_eq.symm.le
      have h2 : u + 1 ≤ k := Nat.le_of_mul_le_mul_left h1 hp.pos
      omega
    have hdm : n = u + p * k := by
      calc
        n = u + (n - u) := by omega
        _ = u + p * k := by rw [hmul_eq]
    conv_lhs => rw [hdm, mul_comm p k]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Characterization of $T_1(n)$: for $u < n$, $u \in T_1(n)$ if and only if there exists a prime
$p$ dividing $n + u$ with $p(u + 1) \le n + u$. -/
theorem mem_engelRemainderSet_one_iff {n u : ℕ} (hu : u < n) :
    u ∈ engelRemainderSet n 1 ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n + u ∧ p * (u + 1) ≤ n + u := by
  rw [mem_engelRemainderSet_succ, engelRemainderSet_zero]
  constructor
  · rintro ⟨k, hk, hk0, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hn_pos : 0 < n := by omega
    obtain ⟨q, hq_ge1, hqk, hlt⟩ := exists_mul_eq_add_engelMod hn_pos hk_pos
    have hq_ge2 : 2 ≤ q := by
      by_contra hq1
      have hqeq : q = 1 := by omega
      subst hqeq
      omega
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    refine ⟨p, hp, dvd_trans hdvd ⟨k, by rw [← hqk, mul_comm]⟩, ?_⟩
    have hp_le : p ≤ q := Nat.le_of_dvd (by omega) hdvd
    calc
      p * (engelMod n k + 1) ≤ q * (engelMod n k + 1) := Nat.mul_le_mul_right _ hp_le
      _ ≤ q * k := Nat.mul_le_mul_left _ hlt
      _ = n + engelMod n k := hqk
  · rintro ⟨p, hp, hdvd, hle⟩
    have hmul_eq : p * ((n + u) / p) = n + u := Nat.mul_div_cancel' hdvd
    set k : ℕ := (n + u) / p
    have hlt : u < k := by
      have h1 : p * (u + 1) ≤ p * k := hle.trans hmul_eq.symm.le
      have h2 : u + 1 ≤ k := Nat.le_of_mul_le_mul_left h1 hp.pos
      omega
    have hk_le : k ≤ n - 1 := by
      have h2 : 2 ≤ p := hp.two_le
      have hmul2 : 2 * k ≤ n + u := by
        calc
          2 * k ≤ p * k := Nat.mul_le_mul_right k h2
          _ = n + u := hmul_eq
      omega
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, by omega, ?_⟩
    symm
    refine engelMod_eq_of_mul_sub (q := p) hlt ?_
    exact hmul_eq

/-- Backward congruence propagation over an arbitrary positive list `qs = [q₁, …, qⱼ]`:
if $r_j \equiv A_{\varepsilon,j} n \pmod{q_1 \cdots q_j}$ for $\varepsilon \in \{1, -1\}$,
then the recursively defined values $r_{k-1} = (n - \varepsilon r_k) / q_k$ are integers and
satisfy $r_k \equiv A_{\varepsilon,k} n \pmod{q_1 \cdots q_k}$ for all $1 \le k \le j$. -/
theorem backward_congruence_propagation {eps n rLast : ℤ} (heps : eps = 1 ∨ eps = -1)
    {qs : List ℕ} (hqs : ∀ q ∈ qs, 0 < q)
    (hmod : rLast ≡ coeffA qs.tail eps * n [ZMOD (qs.prod : ℤ)]) :
    ∃ r : ℕ → ℤ, r qs.length = rLast ∧
      (∀ (k : ℕ) (hk : k < qs.length), (qs[k] : ℤ) * r k = n - eps * r (k + 1)) ∧
      (∀ k, 1 ≤ k → k ≤ qs.length →
        r k ≡ coeffA ((qs.take k).tail) eps * n [ZMOD ((qs.take k).prod : ℤ)]) := by
  induction qs using List.reverseRecOn generalizing rLast with
  | nil =>
    refine ⟨fun _ ↦ rLast, rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun k hk1 hk2 ↦ ?_⟩
    simp only [List.length_nil] at hk2
    omega
  | append_singleton qs q ih =>
    have hq_pos : 0 < q := hqs q (by simp)
    have hq_ne : (q : ℤ) ≠ 0 := by omega
    have heps2 : eps * eps = 1 := by rcases heps with rfl | rfl <;> norm_num
    have hqs_pos : ∀ x ∈ qs, 0 < x := fun x hx ↦ hqs x (by simp [hx])
    rcases qs with _ | ⟨q0, qs'⟩
    · simp only [List.nil_append, List.length_singleton, List.tail_cons, coeffA_nil,
        List.prod_cons, List.prod_nil, mul_one] at hmod ⊢
      have hdvd : (q : ℤ) ∣ n - eps * rLast := by
        obtain ⟨c, hc⟩ := hmod.dvd
        refine ⟨eps * c, ?_⟩
        calc
          n - eps * rLast = (eps * eps) * n - eps * rLast := by rw [heps2, one_mul]
          _ = eps * (eps * n - rLast) := by ring
          _ = eps * ((q : ℤ) * c) := by rw [hc]
          _ = (q : ℤ) * (eps * c) := by ring
      let r0 : ℤ := (n - eps * rLast) / (q : ℤ)
      have hr0 : (q : ℤ) * r0 = n - eps * rLast := by
        rw [mul_comm]
        exact Int.ediv_mul_cancel hdvd
      refine ⟨fun k ↦ if k = 0 then r0 else rLast, by simp, fun k hk ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
      · have hk0 : k = 0 := by omega
        subst hk0
        simpa using hr0
      · have hk1' : k = 1 := by omega
        subst hk1'
        simpa using hmod
    · set qs0 := q0 :: qs'
      have htail : (qs0 ++ [q]).tail = qs0.tail ++ [q] := rfl
      rw [htail, coeffA_concat, List.prod_append, List.prod_singleton, Nat.cast_mul] at hmod
      obtain ⟨c, hc⟩ := hmod.dvd
      have hdvd_q : (q : ℤ) ∣ n - eps * rLast := by
        refine ⟨eps * (qs0.prod : ℤ) * c + coeffA qs0.tail eps * n, ?_⟩
        calc
          n - eps * rLast = (eps * eps) * n - eps * rLast := by rw [heps2, one_mul]
          _ = (eps * eps) * (1 - (q : ℤ) * coeffA qs0.tail eps) * n - eps * rLast +
                (q : ℤ) * coeffA qs0.tail eps * n := by rw [heps2]; ring
          _ = eps * (eps * (1 - (q : ℤ) * coeffA qs0.tail eps) * n - rLast) +
                (q : ℤ) * coeffA qs0.tail eps * n := by ring
          _ = eps * ((qs0.prod : ℤ) * (q : ℤ) * c) + (q : ℤ) * coeffA qs0.tail eps * n := by
              rw [hc]
          _ = (q : ℤ) * (eps * (qs0.prod : ℤ) * c + coeffA qs0.tail eps * n) := by ring
      let rPrev : ℤ := (n - eps * rLast) / (q : ℤ)
      have hrPrev_eq : (q : ℤ) * rPrev = n - eps * rLast := by
        rw [mul_comm]
        exact Int.ediv_mul_cancel hdvd_q
      have hmod_prev : rPrev ≡ coeffA qs0.tail eps * n [ZMOD (qs0.prod : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine Int.dvd_of_mul_dvd_mul_left hq_ne ⟨-eps * c, ?_⟩
        calc
          (q : ℤ) * (coeffA qs0.tail eps * n - rPrev)
              = (q : ℤ) * (coeffA qs0.tail eps * n) - (n - eps * rLast) := by
                rw [mul_sub, hrPrev_eq]
          _ = -(eps * eps) * (1 - (q : ℤ) * coeffA qs0.tail eps) * n + eps * rLast := by
              rw [heps2]; ring
          _ = -eps * (eps * (1 - (q : ℤ) * coeffA qs0.tail eps) * n - rLast) := by ring
          _ = -eps * ((qs0.prod : ℤ) * (q : ℤ) * c) := by rw [hc]
          _ = (q : ℤ) * (qs0.prod : ℤ) * (-eps * c) := by ring
      obtain ⟨r', hr'_last, hr'_step, hr'_mod⟩ := ih hqs_pos hmod_prev
      refine ⟨fun k ↦ if k ≤ qs0.length then r' k else rLast, ?_, ?_, ?_⟩
      · simp
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk_lt | hk_eq
        · have hk1_le : k + 1 ≤ qs0.length := hk_lt
          dsimp only
          split_ifs
          · rw [List.getElem_append_left hk_lt]
            exact hr'_step k hk_lt
          · exfalso; omega
        · subst hk_eq
          dsimp only
          split_ifs
          · exfalso; omega
          · rw [hr'_last]
            simp [hrPrev_eq]
          · exfalso; omega
          · exfalso; omega
      · intro k hk1 hk2
        rw [List.length_append, List.length_singleton] at hk2
        rcases Nat.lt_or_eq_of_le hk2 with hk_lt | hk_eq
        · have hk_le : k ≤ qs0.length := Nat.lt_succ_iff.mp hk_lt
          dsimp only
          split_ifs
          · rw [List.take_append_of_le_length hk_le]
            exact hr'_mod k hk1 hk_le
        · subst hk_eq
          dsimp only
          split_ifs
          · exfalso; omega
          · have htake : (qs0 ++ [q]).take (qs0.length + 1) = qs0 ++ [q] := by
              rw [List.take_of_length_le]
              simp
            rw [htake, htail, coeffA_concat, List.prod_append, List.prod_singleton, Nat.cast_mul,
              Int.modEq_iff_dvd]
            exact ⟨c, hc⟩

/-- Forward congruence propagation over a list `qs = [q₁, …, qⱼ]`: if
$q_k r_{k-1} = n - \varepsilon r_k$ for all $1 \le k \le j$ with $\varepsilon \in \{1, -1\}$,
then $r_j \equiv A_{\varepsilon,j} n \pmod{q_1 \cdots q_j}$. -/
theorem forward_congruence_propagation {eps n : ℤ} (heps : eps = 1 ∨ eps = -1)
    {qs : List ℕ} {r : ℕ → ℤ}
    (hstep : ∀ (k : ℕ) (hk : k < qs.length), (qs[k] : ℤ) * r k = n - eps * r (k + 1)) :
    1 ≤ qs.length → r qs.length ≡ coeffA qs.tail eps * n [ZMOD (qs.prod : ℤ)] := by
  have heps2 : eps * eps = 1 := by rcases heps with rfl | rfl <;> norm_num
  induction qs using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton qs q ih =>
    intro _
    rcases qs with _ | ⟨q0, qs'⟩
    · simp only [List.nil_append, List.length_singleton, List.tail_cons, coeffA_nil,
        List.prod_cons, List.prod_nil, mul_one]
      have h0 := hstep 0 (by simp)
      simp only [List.nil_append, List.getElem_singleton] at h0
      rw [Int.modEq_iff_dvd]
      refine ⟨eps * r 0, ?_⟩
      calc
        eps * n - r 1 = eps * n - (eps * eps) * r 1 := by rw [heps2, one_mul]
        _ = eps * (n - eps * r 1) := by ring
        _ = eps * ((q : ℤ) * r 0) := by rw [← h0]
        _ = (q : ℤ) * (eps * r 0) := by ring
    · set qs0 := q0 :: qs'
      have hstep0 : ∀ (k : ℕ) (hk : k < qs0.length), (qs0[k] : ℤ) * r k = n - eps * r (k + 1) := by
        intro k hk
        have h := hstep k (by rw [List.length_append, List.length_singleton]; omega)
        rwa [List.getElem_append_left hk] at h
      have ih0 := ih hstep0 (by simp [qs0])
      obtain ⟨c, hc⟩ := ih0.dvd
      have hlast := hstep qs0.length (by simp)
      simp only [List.getElem_append_right, le_refl, Nat.sub_self, List.getElem_singleton] at hlast
      have htail : (qs0 ++ [q]).tail = qs0.tail ++ [q] := rfl
      rw [List.length_append, List.length_singleton, htail, coeffA_concat, List.prod_append,
        List.prod_singleton, Nat.cast_mul, Int.modEq_iff_dvd]
      refine ⟨-eps * c, ?_⟩
      calc
        eps * (1 - (q : ℤ) * coeffA qs0.tail eps) * n - r (qs0.length + 1)
            = eps * (1 - (q : ℤ) * coeffA qs0.tail eps) * n -
                (eps * eps) * r (qs0.length + 1) := by rw [heps2, one_mul]
        _ = eps * ((n - eps * r (qs0.length + 1)) - (q : ℤ) * (coeffA qs0.tail eps * n)) := by
            ring
        _ = eps * ((q : ℤ) * r qs0.length - (q : ℤ) * (coeffA qs0.tail eps * n)) := by
            rw [← hlast]
        _ = eps * ((q : ℤ) * (-(coeffA qs0.tail eps * n - r qs0.length))) := by ring
        _ = eps * ((q : ℤ) * (-((qs0.prod : ℤ) * c))) := by rw [hc]
        _ = (qs0.prod : ℤ) * (q : ℤ) * (-eps * c) := by ring

/-!
### Band congruence criteria
-/

private theorem exists_pierce_chain {n j r : ℕ} (hj : 1 ≤ j) (hr : r ∈ pierceRemainderSet n j) :
    ∃ (qs : List ℕ) (rs : ℕ → ℕ),
      qs.length = j - 1 ∧ rs 1 ∈ pierceRemainderSet n 1 ∧ rs j = r ∧
      (∀ k (hk : k < qs.length),
        n = qs[k] * rs (k + 1) + rs (k + 2) ∧ rs (k + 2) < rs (k + 1)) := by
  induction j, hj using Nat.le_induction generalizing r with
  | base => exact ⟨[], fun _ ↦ r, by simp, hr, rfl, fun k hk ↦ absurd hk (by simp)⟩
  | succ j hj ih =>
    rw [mem_pierceRemainderSet_succ] at hr
    obtain ⟨u, hu, hu0, rfl⟩ := hr
    obtain ⟨qs, rs, hlen, hrs1, hrsj, hstep⟩ := ih hu
    have hlen' : (qs ++ [n / u]).length = j := by rw [List.length_append, hlen]; simp; omega
    refine ⟨qs ++ [n / u], fun i ↦ if i ≤ j then rs i else n % u, by omega,
      by simpa [hj] using hrs1, by simp, fun k hk ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (show k ≤ qs.length by omega) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      simpa [show k + 1 ≤ j by omega, show k + 2 ≤ j by omega] using hstep k hlt
    · have hdm : n / u * u + n % u = n := by rw [mul_comm]; exact Nat.div_add_mod n u
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
        show qs.length + 1 = j by omega, le_refl, ↓reduceIte,
        show ¬ qs.length + 2 ≤ j by omega, hrsj]
      exact ⟨hdm.symm, Nat.mod_lt n (Nat.pos_of_ne_zero hu0)⟩

private theorem exists_engel_chain {n j r : ℕ} (hj : 1 ≤ j) (hn : 0 < n)
    (hr : r ∈ engelRemainderSet n j) :
    ∃ (qs : List ℕ) (rs : ℕ → ℕ),
      qs.length = j - 1 ∧ rs 1 ∈ engelRemainderSet n 1 ∧ rs j = r ∧
      (∀ k (hk : k < qs.length),
        qs[k] * rs (k + 1) = n + rs (k + 2) ∧ rs (k + 2) < rs (k + 1)) := by
  induction j, hj using Nat.le_induction generalizing r with
  | base => exact ⟨[], fun _ ↦ r, by simp, hr, rfl, fun k hk ↦ absurd hk (by simp)⟩
  | succ j hj ih =>
    rw [mem_engelRemainderSet_succ] at hr
    obtain ⟨u, hu, hu0, rfl⟩ := hr
    obtain ⟨qs, rs, hlen, hrs1, hrsj, hstep⟩ := ih hu
    obtain ⟨q, _, hqu, hmod_lt⟩ := exists_mul_eq_add_engelMod hn (Nat.pos_of_ne_zero hu0)
    have hlen' : (qs ++ [q]).length = j := by rw [List.length_append, hlen]; simp; omega
    refine ⟨qs ++ [q], fun i ↦ if i ≤ j then rs i else engelMod n u, by omega,
      by simpa [hj] using hrs1, by simp, fun k hk ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (show k ≤ qs.length by omega) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      simpa [show k + 1 ≤ j by omega, show k + 2 ≤ j by omega] using hstep k hlt
    · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
        show qs.length + 1 = j by omega, le_refl, ↓reduceIte,
        show ¬ qs.length + 2 ≤ j by omega, hrsj]
      exact ⟨hqu, hmod_lt⟩

private theorem le_of_isChain_le_last {l : List ℕ} {t : ℕ} (hchain : List.IsChain (· ≤ ·) l)
    (hne : l ≠ []) (hlast : l.getLast hne ≤ t) : ∀ q ∈ l, q ≤ t := by
  have hpw := List.isChain_iff_pairwise.mp hchain
  intro q hq
  rw [List.mem_iff_getElem] at hq
  obtain ⟨idx, hidx, rfl⟩ := hq
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have hgl : l[l.length - 1]'(by omega) = l.getLast hne := (List.getLast_eq_getElem hne).symm
  rcases Nat.lt_or_eq_of_le (show idx ≤ l.length - 1 by omega) with hlt | rfl
  · have hle := List.pairwise_iff_getElem.mp hpw idx (l.length - 1) hidx (by omega) hlt
    exact (hgl ▸ hle).trans hlast
  · rwa [hgl]

private theorem getLast_cons_eq {p : ℕ} {qs : List ℕ} {m : ℕ} (hlen : qs.length = m + 1) :
    (p :: qs).getLast (List.cons_ne_nil p qs) = qs[m]'(by omega) := by
  have hne : qs ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLast_cons hne, List.getLast_eq_getElem hne]; congr 1; omega

private theorem head_le_last_of_isChain_le {p : ℕ} {qs : List ℕ} {m : ℕ}
    (hchain : List.IsChain (· ≤ ·) (p :: qs)) (hlen : qs.length = m + 1) :
    p ≤ qs[m]'(by omega) := by
  have hpw := List.isChain_iff_pairwise.mp hchain
  have hle := List.pairwise_iff_getElem.mp hpw 0 (m + 1) (by simp) (by simp [hlen]) (by omega)
  simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hle

private theorem pos_of_mem_isChain_le {p : ℕ} {qs : List ℕ} (hp : 0 < p)
    (hchain : List.IsChain (· ≤ ·) (p :: qs)) : ∀ q ∈ p :: qs, 0 < q := fun q hq ↦
  (List.mem_cons.mp hq).elim (fun e ↦ e ▸ hp)
    (fun h ↦ hp.trans_le ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)).1 q h))

private theorem forward_congruence_of_nat_chain {n r p j : ℕ} {eps : ℤ}
    (heps : eps = 1 ∨ eps = -1) {qs : List ℕ} {rs : ℕ → ℕ} {r0 : ℕ}
    (hj : 1 ≤ j) (hlen : qs.length = j - 1) (hrsj : rs j = r)
    (h0 : (p : ℤ) * (r0 : ℤ) = (n : ℤ) - eps * (rs 1 : ℤ))
    (hstep : ∀ k (hk : k < qs.length),
      (qs[k] : ℤ) * (rs (k + 1) : ℤ) = (n : ℤ) - eps * (rs (k + 2) : ℤ)) :
    (r : ℤ) ≡ coeffA qs eps * (n : ℤ) [ZMOD (tupleMod (p, qs) : ℤ)] := by
  let rZ : ℕ → ℤ := fun k ↦ if k = 0 then (r0 : ℤ) else (rs k : ℤ)
  have hstepZ : ∀ k (hk : k < (p :: qs).length),
      (((p :: qs)[k] : ℕ) : ℤ) * rZ k = (n : ℤ) - eps * rZ (k + 1) := fun k hk ↦ by
    rcases k with _ | k
    · simpa [rZ] using h0
    · simpa [rZ] using hstep k (Nat.lt_of_succ_lt_succ hk)
  have hfwd := forward_congruence_propagation heps hstepZ (by simp)
  have hlen_pqs : (p :: qs).length = j := by simp [hlen]; omega
  rw [hlen_pqs, show rZ j = (r : ℤ) by simp [rZ, show j ≠ 0 by omega, hrsj],
    List.tail_cons, List.prod_cons, Nat.cast_mul] at hfwd
  simpa [tupleMod_def] using hfwd

/-- Band congruence criterion for Pierce iterated remainder sets $S_j(n)$ on the open band
$I_t^\circ(n)$: for $j \ge 1$, $t \ge j + 1$, and $n \ge t(t+2)$, an element $r \in I_t^\circ(n)$
lies in $S_j(n)$ if and only if $r \equiv A_P(d) n \pmod{m(d)}$ for some
$d \in \mathcal{D}_P(j, t)$. -/
theorem mem_pierceRemainderSet_iff_of_mem_pierceBandOpen {j t n r : ℕ}
    (hj : 1 ≤ j) (ht : j + 1 ≤ t) (hn : t * (t + 2) ≤ n) (hr : r ∈ pierceBandOpen n t) :
    r ∈ pierceRemainderSet n j ↔
      ∃ d ∈ pierceData j t, (r : ℤ) ≡ pierceCoeff d * (n : ℤ) [ZMOD tupleMod d] := by
  rw [mem_pierceBandOpen_iff] at hr
  obtain ⟨hr_lo, hr_hi⟩ := hr
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; simp at hr_lo
  have hn_pos : 0 < n := by nlinarith
  have hr_lt_n : r < n := by nlinarith
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · rw [mem_pierceRemainderSet_one_iff hr_lt_n]
    constructor
    · rintro ⟨p, hp, hdvd, hle⟩
      have h1 : (p + 1) * r < n := by
        have : p * (r + 1) = p * r + p := by ring
        have : (p + 1) * r = p * r + r := by ring
        have := hp.two_le; omega
      have hpt : p ≤ t := by
        have : p + 1 < t + 2 := Nat.lt_of_mul_lt_mul_right (h1.trans hr_lo); omega
      refine ⟨(p, []), (mem_pierceData_iff le_rfl).mpr
        ⟨hp, rfl, List.isChain_singleton p, by simpa using hpt⟩, ?_⟩
      rw [pierceCoeff_nil, one_mul, tupleMod_nil, Int.modEq_iff_dvd, ← Nat.cast_sub hr_lt_n.le]
      exact Int.natCast_dvd_natCast.mpr hdvd
    · rintro ⟨⟨p, qs⟩, hd, hmod⟩
      rw [mem_pierceData_iff le_rfl] at hd
      obtain ⟨hp, hlen, _, hle_t⟩ := hd
      obtain rfl : qs = [] := List.eq_nil_of_length_eq_zero hlen
      rw [pierceCoeff_nil, one_mul, tupleMod_nil, Int.modEq_iff_dvd] at hmod
      have hpt : p ≤ t := hle_t p (by simp)
      have hdvd : p ∣ n - r := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_sub hr_lt_n.le]; exact hmod
      have hlt_sub : (p + 1) * r < n := (Nat.mul_le_mul_right r (by omega)).trans_lt hr_hi
      have hpr1 : (p + 1) * r = p * r + r := by ring
      have hdvd_diff : p ∣ n - (p + 1) * r := by
        rw [show n - (p + 1) * r = (n - r) - p * r by omega]
        exact Nat.dvd_sub hdvd ⟨r, rfl⟩
      have hp_le_diff : p ≤ n - (p + 1) * r := Nat.le_of_dvd (by omega) hdvd_diff
      have hpr2 : p * (r + 1) = p * r + p := by ring
      exact ⟨p, hp, hdvd, by omega⟩
  · constructor
    · intro hrS
      obtain ⟨qs, rs, hlen, hrs1, hrsj, hstep⟩ := exists_pierce_chain hj hrS
      have hrs1_lt : rs 1 < n := mem_pierceRemainderSet_lt_n hn_pos hrs1
      obtain ⟨p, hp, hdvd_p, hle_p⟩ := (mem_pierceRemainderSet_one_iff hrs1_lt).mp hrs1
      have hlen_pqs : (p :: qs).length = j := by simp [hlen]; omega
      have hchain : List.IsChain (· < ·) (p :: qs) := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hi' : i + 1 < j := by omega
        rcases i with _ | i
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          obtain ⟨h0eq, h0lt⟩ := hstep 0 (by omega)
          simp only [Nat.zero_add] at h0eq h0lt
          by_contra hge
          have hmul : qs[0]'(by omega) * (rs 1 + 1) ≤ p * (rs 1 + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hq0_mul : qs[0]'(by omega) * (rs 1 + 1) =
              qs[0]'(by omega) * rs 1 + qs[0]'(by omega) := by ring
          have hq0_pos : 1 ≤ qs[0]'(by omega) := Nat.pos_of_ne_zero fun hq0 ↦ by
            rw [hq0, zero_mul, zero_add] at h0eq; omega
          omega
        · simp only [List.getElem_cons_succ]
          obtain ⟨h1eq, h1lt⟩ := hstep i (by omega)
          obtain ⟨h2eq, h2lt⟩ := hstep (i + 1) (by omega)
          have hi2 : i + 1 + 1 = i + 2 := by omega
          rw [hi2] at h2eq h2lt
          have hq_pos : 1 ≤ qs[i]'(by omega) := Nat.pos_of_ne_zero fun hq0 ↦ by
            rw [hq0, zero_mul, zero_add] at h1eq
            have hdesc : ∀ m ≤ i + 1, rs (m + 1) < n := fun m hm ↦ by
              induction m with
              | zero => exact hrs1_lt
              | succ m ihm => exact (hstep m (by omega)).2.trans (ihm (by omega))
            exact absurd (h1lt.trans (hdesc i (by omega))) (by omega)
          have hmul : (qs[i]'(by omega) + 1) * rs (i + 2) < n := by
            have := Nat.mul_le_mul_left (qs[i]'(by omega)) h1lt; nlinarith
          by_contra hge
          have hle_mul : qs[i + 1]'(by omega) * rs (i + 2) ≤ qs[i]'(by omega) * rs (i + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have hexp : (qs[i]'(by omega) + 1) * rs (i + 2) =
              qs[i]'(by omega) * rs (i + 2) + rs (i + 2) := by ring
          omega
      have hchain_le := List.IsChain.imp (fun _ _ h ↦ h.le) hchain
      have hlast_le : qs[j - 2]'(by omega) ≤ t := by
        obtain ⟨hleq, hllt⟩ := hstep (j - 2) (by omega)
        rw [show j - 2 + 2 = j by omega, hrsj] at hleq hllt
        have hq_pos : 1 ≤ qs[j - 2]'(by omega) :=
          hp.pos.trans_le (head_le_last_of_isChain_le hchain_le (m := j - 2) (by omega))
        have hlt_q : qs[j - 2]'(by omega) + 1 < t + 2 :=
          Nat.lt_of_mul_lt_mul_right (by nlinarith : (qs[j - 2]'(by omega) + 1) * r < (t + 2) * r)
        omega
      have hle_t : ∀ q ∈ p :: qs, q ≤ t := le_of_isChain_le_last hchain_le (List.cons_ne_nil p qs)
        (by rw [getLast_cons_eq (m := j - 2) (by omega)]; exact hlast_le)
      refine ⟨(p, qs), (mem_pierceData_iff hj).mpr ⟨hp, hlen, hchain, hle_t⟩, ?_⟩
      refine forward_congruence_of_nat_chain (Or.inl rfl) hj hlen hrsj (r0 := (n - rs 1) / p) ?_ ?_
      · have hz : (p : ℤ) * (((n - rs 1) / p : ℕ) : ℤ) = ((n - rs 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd_p
        rw [hz, Nat.cast_sub hrs1_lt.le, one_mul]
      · intro k hk
        have hz : (qs[k] : ℤ) * (rs (k + 1) : ℤ) + (rs (k + 2) : ℤ) = (n : ℤ) := by
          exact_mod_cast (hstep k hk).1.symm
        linarith
    · rintro ⟨⟨p, qs⟩, hd, hmod⟩
      rw [mem_pierceData_iff hj] at hd
      obtain ⟨hp, hlen, hchain, hle_t⟩ := hd
      have hlen_pqs : (p :: qs).length = j := by simp [hlen]; omega
      have hpos_pqs := pos_of_mem_isChain_le hp.pos (List.IsChain.imp (fun _ _ h ↦ h.le) hchain)
      have hmod' :
          (r : ℤ) ≡ coeffA (p :: qs).tail 1 * (n : ℤ) [ZMOD (((p :: qs).prod : ℕ) : ℤ)] := by
        simpa [pierceCoeff_def, tupleMod_def] using hmod
      obtain ⟨rZ, hrZ_last, hrZ_step, hrZ_mod⟩ :=
        backward_congruence_propagation (eps := 1) (n := (n : ℤ)) (rLast := (r : ℤ))
          (Or.inl rfl) hpos_pqs hmod'
      rw [hlen_pqs] at hrZ_last
      have hdec : ∀ m ≤ j - 1, 0 < rZ (j - m) ∧
          (1 ≤ m → 0 < rZ (j - m + 1) ∧ rZ (j - m + 1) < rZ (j - m)) := fun m hm ↦ by
        induction m with
        | zero =>
          rw [Nat.sub_zero, hrZ_last]
          exact ⟨Int.natCast_pos.mpr hr_pos, fun h ↦ absurd h (by omega)⟩
        | succ m ih =>
          obtain ⟨hpos_prev, hgt_prev⟩ := ih (by omega)
          set k := j - (m + 1)
          have hk_lt : k < (p :: qs).length := by omega
          have hk1 : k + 1 = j - m := by omega
          have hstep_k := hrZ_step k hk_lt
          have hqk_pos : (0 : ℤ) < ((p :: qs)[k]'hk_lt : ℕ) :=
            Int.natCast_pos.mpr (hpos_pqs _ (List.getElem_mem hk_lt))
          have hpos_k1 : 0 < rZ (k + 1) := by rwa [hk1]
          have hgt : rZ (k + 1) < rZ k := by
            rcases m with _ | m
            · have hle_qk : ((p :: qs)[k]'hk_lt : ℕ) ≤ t := hle_t _ (List.getElem_mem hk_lt)
              have hrZ_k1 : rZ (k + 1) = (r : ℤ) := by rw [hk1, Nat.sub_zero, hrZ_last]
              rw [hrZ_k1] at hstep_k ⊢
              have h2 : (((p :: qs)[k]'hk_lt : ℕ) + 1 : ℤ) * (r : ℤ) < (n : ℤ) := by
                exact_mod_cast (Nat.mul_le_mul_right r (by omega)).trans_lt hr_hi
              nlinarith
            · have hk1_lt : k + 1 < (p :: qs).length := by omega
              have hstep_k1 := hrZ_step (k + 1) hk1_lt
              have hlt_q : (((p :: qs)[k]'hk_lt : ℕ) : ℤ) + 1 ≤
                  (((p :: qs)[k + 1]'hk1_lt : ℕ) : ℤ) := by
                exact_mod_cast List.isChain_iff_getElem.mp hchain k (by omega)
              have hpos_k2 : 0 < rZ (k + 1 + 1) := by
                have := (hgt_prev (by omega)).1; rwa [show j - (m + 1) = k + 1 by omega] at this
              nlinarith
          exact ⟨by linarith, fun _ ↦ ⟨hpos_k1, hgt⟩⟩
      have hrZ_pos : ∀ i, 1 ≤ i → i ≤ j → 0 < rZ i := fun i hi1 hij ↦ by
        have h := (hdec (j - i) (by omega)).1; rwa [Nat.sub_sub_self hij] at h
      have hrZ_gt : ∀ i, 1 ≤ i → i < j → rZ (i + 1) < rZ i := fun i hi1 hij ↦ by
        have h := ((hdec (j - i) (by omega)).2 (by omega)).2; rwa [Nat.sub_sub_self hij.le] at h
      have hrZ_ge_r : ∀ i, 1 ≤ i → i ≤ j → (r : ℤ) ≤ rZ i := fun i hi1 hij ↦ by
        induction hdiff : j - i generalizing i with
        | zero => rw [show i = j by omega, hrZ_last]
        | succ d ih =>
          have := hrZ_gt i hi1 (by omega); have := ih (i + 1) (by omega) (by omega) (by omega)
          omega
      let rN : ℕ → ℕ := fun i ↦ (rZ i).toNat
      have hrN_coe : ∀ i, 1 ≤ i → i ≤ j → (rN i : ℤ) = rZ i :=
        fun i hi1 hij ↦ Int.toNat_of_nonneg (hrZ_pos i hi1 hij).le
      have hrN_step : ∀ k (hk : 1 ≤ k) (hk' : k < j),
          n = ((p :: qs)[k]'(by omega)) * rN k + rN (k + 1) ∧ rN (k + 1) < rN k := fun k hk hk' ↦ by
        have hs := hrZ_step k (by omega); have hgt := hrZ_gt k hk hk'
        have hc1 := hrN_coe k hk hk'.le; have hc2 := hrN_coe (k + 1) (by omega) (by omega)
        exact ⟨by exact_mod_cast (show (n : ℤ) = (((p :: qs)[k]'(by omega) : ℕ) : ℤ) * (rN k : ℤ) +
            (rN (k + 1) : ℤ) by rw [hc1, hc2]; linarith),
          by exact_mod_cast (show (rN (k + 1) : ℤ) < (rN k : ℤ) by linarith)⟩
      have hrN1_in_S1 : rN 1 ∈ pierceRemainderSet n 1 := by
        obtain ⟨h1eq, h1lt⟩ := hrN_step 1 le_rfl (by omega)
        have hq2_gt_p : p < (p :: qs)[1]'(by omega) := by
          simpa using List.isChain_iff_getElem.mp hchain 0 (by omega)
        have hrN1_lt : rN 1 < n := by
          have hrN2_pos : 0 < rN 2 := by
            have := hrZ_pos 2 (by omega) (by omega); have := hrN_coe 2 (by omega) (by omega); omega
          nlinarith [h1eq, hp.two_le]
        rw [mem_pierceRemainderSet_one_iff hrN1_lt]
        refine ⟨p, hp, ?_, ?_⟩
        · have hmod1 := hrZ_mod 1 le_rfl (by omega)
          rw [show (p :: qs).take 1 = [p] from rfl, List.tail_cons, coeffA_nil, one_mul,
            List.prod_cons, List.prod_nil, mul_one, Int.modEq_iff_dvd] at hmod1
          rw [← Int.natCast_dvd_natCast, Nat.cast_sub hrN1_lt.le, hrN_coe 1 le_rfl hj]
          exact hmod1
        · have hr_gt_t : t < r := Nat.lt_of_mul_lt_mul_right
            (by rw [mul_comm r]; exact hn.trans_lt hr_lo : t * (t + 2) < r * (t + 2))
          have hp_lt_r : p < r := (hle_t p (by simp)).trans_lt hr_gt_t
          have hr_le_rN2 : r ≤ rN 2 := by
            have := hrZ_ge_r 2 (by omega) (by omega); have := hrN_coe 2 (by omega) (by omega); omega
          have hmul_q : (p + 1) * rN 1 ≤ (p :: qs)[1]'(by omega) * rN 1 :=
            Nat.mul_le_mul_right _ hq2_gt_p
          have h1 : (p + 1) * rN 1 = p * rN 1 + rN 1 := by ring
          have h2 : p * (rN 1 + 1) = p * rN 1 + p := by ring
          change n = (p :: qs)[1]'(by omega) * rN 1 + rN 2 at h1eq
          omega
      have hrN_mem : ∀ k, 1 ≤ k → k ≤ j → rN k ∈ pierceRemainderSet n k := fun k hk1 hkj ↦ by
        induction k, hk1 using Nat.le_induction with
        | base => exact hrN1_in_S1
        | succ k hk1 ih =>
          rw [mem_pierceRemainderSet_succ]
          have hst := hrN_step k hk1 (by omega)
          refine ⟨rN k, ih (by omega), by omega, ?_⟩
          conv_lhs => rw [hst.1, mul_comm, add_comm]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hst.2]
      have hrNj : rN j = r := by
        have := hrN_coe j hj le_rfl; rw [hrZ_last] at this; exact_mod_cast this
      exact hrNj ▸ hrN_mem j hj le_rfl

/-- Band congruence criterion for $S_j(n)$ on the half-open band $I_t(n)$ away from the upper
endpoint $r = n / (t + 1)$. -/
theorem mem_pierceRemainderSet_iff_of_mem_pierceBand_ne_endpoint {j t n r : ℕ}
    (hj : 1 ≤ j) (ht : j + 1 ≤ t) (hn : t * (t + 2) ≤ n) (hr : r ∈ pierceBand n t)
    (hnot : (t + 1) * r ≠ n) :
    r ∈ pierceRemainderSet n j ↔
      ∃ d ∈ pierceData j t, (r : ℤ) ≡ pierceCoeff d * (n : ℤ) [ZMOD tupleMod d] := by
  rw [mem_pierceBand_iff] at hr
  exact mem_pierceRemainderSet_iff_of_mem_pierceBandOpen hj ht hn
    (mem_pierceBandOpen_iff.mpr ⟨hr.1, lt_of_le_of_ne hr.2 hnot⟩)

/-- Band congruence criterion for Engel iterated remainder sets $T_j(n)$ on the open band
$J_t^\circ(n)$: for $j \ge 1$, $t \ge 2$, and $n \ge 1$, an element $r \in J_t^\circ(n)$ lies in
$T_j(n)$ if and only if $r \equiv A_E(d) n \pmod{m(d)}$ for some $d \in \mathcal{D}_E(j, t)$. -/
theorem mem_engelRemainderSet_iff_of_mem_engelBandOpen {j t n r : ℕ}
    (hj : 1 ≤ j) (ht : 2 ≤ t) (hn : 1 ≤ n) (hr : r ∈ engelBandOpen n t) :
    r ∈ engelRemainderSet n j ↔
      ∃ d ∈ engelData j t, (r : ℤ) ≡ engelCoeff d * (n : ℤ) [ZMOD tupleMod d] := by
  rw [mem_engelBandOpen_iff ht] at hr; obtain ⟨hr_lo, hr_hi⟩ := hr
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by subst hr0; simp at hr_lo
  have hr_lt_n : r < n :=
    lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right r (show 1 ≤ t - 1 by omega)) hr_hi
  rcases Nat.eq_or_lt_of_le hj with rfl | hj2
  · rw [mem_engelRemainderSet_one_iff hr_lt_n]
    constructor
    · rintro ⟨p, hp, hdvd, hle⟩
      have hpr : (p - 1) * r + r = p * r := by
        calc (p - 1) * r + r = (p - 1 + 1) * r := by ring
          _ = p * r := by rw [Nat.sub_add_cancel hp.pos]
      have hpt : p ≤ t := by
        have h1 : (p - 1) * r < n := by nlinarith [hp.two_le]
        have : p - 1 < t := Nat.lt_of_mul_lt_mul_right (h1.trans hr_lo); omega
      refine ⟨(p, []), (mem_engelData_iff le_rfl).mpr
        ⟨hp, rfl, List.isChain_singleton p, by simpa using hpt⟩, ?_⟩
      rw [engelCoeff_nil, neg_one_mul, tupleMod_nil, Int.modEq_iff_dvd]
      have hdvdZ : (p : ℤ) ∣ (n : ℤ) + (r : ℤ) := by exact_mod_cast hdvd
      obtain ⟨c, hc⟩ := hdvdZ; exact ⟨-c, by linarith⟩
    · rintro ⟨⟨p, qs⟩, hd, hmod⟩
      rw [mem_engelData_iff le_rfl] at hd; obtain ⟨hp, hlen, _, hle_t⟩ := hd
      obtain rfl : qs = [] := List.eq_nil_of_length_eq_zero hlen
      rw [engelCoeff_nil, neg_one_mul, tupleMod_nil, Int.modEq_iff_dvd] at hmod
      have hpt : p ≤ t := hle_t p (by simp)
      have hdvd : p ∣ n + r := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_add]
        obtain ⟨c, hc⟩ := hmod; exact ⟨-c, by linarith⟩
      have hlt_sub : (p - 1) * r < n := (Nat.mul_le_mul_right r (by omega)).trans_lt hr_hi
      have hpr : (p - 1) * r + r = p * r := by
        calc (p - 1) * r + r = (p - 1 + 1) * r := by ring
          _ = p * r := by rw [Nat.sub_add_cancel hp.pos]
      have hdvd_diff : p ∣ n - (p - 1) * r := by
        rw [show n - (p - 1) * r = (n + r) - p * r by omega]; exact Nat.dvd_sub hdvd ⟨r, rfl⟩
      have hp_le_diff : p ≤ n - (p - 1) * r := Nat.le_of_dvd (by omega) hdvd_diff
      have hpr2 : p * (r + 1) = p * r + p := by ring
      exact ⟨p, hp, hdvd, by omega⟩
  · constructor
    · intro hrT
      obtain ⟨qs, rs, hlen, hrs1, hrsj, hstep⟩ := exists_engel_chain hj hn hrT
      have hrs1_lt : rs 1 < n := mem_engelRemainderSet_lt_n hn hrs1
      obtain ⟨p, hp, hdvd_p, hle_p⟩ := (mem_engelRemainderSet_one_iff hrs1_lt).mp hrs1
      have hlen_pqs : (p :: qs).length = j := by simp [hlen]; omega
      have hchain : List.IsChain (· ≤ ·) (p :: qs) := by
        rw [List.isChain_iff_getElem]; intro i hi; have hi' : i + 1 < j := by omega
        rcases i with _ | i
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          obtain ⟨h0eq, h0lt⟩ := hstep 0 (by omega); by_contra hgt
          have := Nat.mul_le_mul_right (rs 1 + 1) (show qs[0]'(by omega) + 1 ≤ p by omega)
          nlinarith
        · simp only [List.getElem_cons_succ]
          obtain ⟨h1eq, h1lt⟩ := hstep i (by omega); obtain ⟨h2eq, h2lt⟩ := hstep (i + 1) (by omega)
          by_contra hgt
          have := Nat.mul_le_mul_right (rs (i + 1))
            (show qs[i + 1]'(by omega) + 1 ≤ qs[i]'(by omega) by omega)
          nlinarith
      have hlast_le : qs[j - 2]'(by omega) ≤ t := by
        obtain ⟨hleq, hllt⟩ := hstep (j - 2) (by omega)
        rw [show j - 2 + 2 = j by omega, hrsj] at hleq hllt
        have hq_ge : 1 ≤ qs[j - 2]'(by omega) :=
          hp.pos.trans_le (head_le_last_of_isChain_le hchain (m := j - 2) (by omega))
        have hqr : (qs[j - 2]'(by omega) - 1) * r + r = qs[j - 2]'(by omega) * r := by
          calc (qs[j - 2]'(by omega) - 1) * r + r = (qs[j - 2]'(by omega) - 1 + 1) * r := by ring
            _ = qs[j - 2]'(by omega) * r := by rw [Nat.sub_add_cancel hq_ge]
        have : qs[j - 2]'(by omega) - 1 < t :=
          Nat.lt_of_mul_lt_mul_right (by nlinarith : (qs[j - 2]'(by omega) - 1) * r < t * r)
        omega
      have hle_t : ∀ q ∈ p :: qs, q ≤ t := le_of_isChain_le_last hchain (List.cons_ne_nil p qs)
        (by rw [getLast_cons_eq (m := j - 2) (by omega)]; exact hlast_le)
      refine ⟨(p, qs), (mem_engelData_iff hj).mpr ⟨hp, hlen, hchain, hle_t⟩, ?_⟩
      refine forward_congruence_of_nat_chain (Or.inr rfl) hj hlen hrsj (r0 := (n + rs 1) / p) ?_ ?_
      · have hz : (p : ℤ) * (((n + rs 1) / p : ℕ) : ℤ) = (n : ℤ) + (rs 1 : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd_p
        linarith
      · intro k hk
        have hz : (qs[k] : ℤ) * (rs (k + 1) : ℤ) = (n : ℤ) + (rs (k + 2) : ℤ) := by
          exact_mod_cast (hstep k hk).1
        linarith
    · rintro ⟨⟨p, qs⟩, hd, hmod⟩
      rw [mem_engelData_iff hj] at hd; obtain ⟨hp, hlen, hchain, hle_t⟩ := hd
      have hlen_pqs : (p :: qs).length = j := by simp [hlen]; omega
      have hpos_pqs := pos_of_mem_isChain_le hp.pos hchain
      have hmod' :
          (r : ℤ) ≡ coeffA (p :: qs).tail (-1) * (n : ℤ) [ZMOD (((p :: qs).prod : ℕ) : ℤ)] := by
        simpa [engelCoeff_def, tupleMod_def] using hmod
      obtain ⟨rZ, hrZ_last, hrZ_step, _⟩ :=
        backward_congruence_propagation (eps := -1) (n := (n : ℤ)) (rLast := (r : ℤ))
          (Or.inr rfl) hpos_pqs hmod'
      rw [hlen_pqs] at hrZ_last
      have hdec : ∀ m ≤ j, 0 < rZ (j - m) ∧ (1 ≤ m → rZ (j - m + 1) < rZ (j - m)) := fun m hm ↦ by
        induction m with
        | zero =>
          rw [Nat.sub_zero, hrZ_last]
          exact ⟨Int.natCast_pos.mpr hr_pos, fun h ↦ absurd h (by omega)⟩
        | succ m ih =>
          obtain ⟨hpos_prev, hgt_prev⟩ := ih (by omega); set k := j - (m + 1)
          have hk_lt : k < (p :: qs).length := by omega
          have hk1 : k + 1 = j - m := by omega
          have hstep_k := hrZ_step k hk_lt
          have hqk_pos : (0 : ℤ) < ((p :: qs)[k]'hk_lt : ℕ) :=
            Int.natCast_pos.mpr (hpos_pqs _ (List.getElem_mem hk_lt))
          have hpos_k1 : 0 < rZ (k + 1) := by rwa [hk1]
          have hgt : rZ (k + 1) < rZ k := by
            rcases m with _ | m
            · have hle_qk : ((p :: qs)[k]'hk_lt : ℕ) ≤ t := hle_t _ (List.getElem_mem hk_lt)
              have hrZ_k1 : rZ (k + 1) = (r : ℤ) := by rw [hk1, Nat.sub_zero, hrZ_last]
              rw [hrZ_k1] at hstep_k ⊢
              have hge1 : 1 ≤ (p :: qs)[k]'hk_lt := hpos_pqs _ (List.getElem_mem hk_lt)
              have hlt_n : (((p :: qs)[k]'hk_lt : ℕ) - 1 : ℤ) * (r : ℤ) < (n : ℤ) := by
                rw [show (((p :: qs)[k]'hk_lt : ℕ) : ℤ) - 1 =
                  (((p :: qs)[k]'hk_lt - 1 : ℕ) : ℤ) by rw [Nat.cast_sub hge1, Nat.cast_one]]
                exact_mod_cast (Nat.mul_le_mul_right r (by omega)).trans_lt hr_hi
              nlinarith
            · have hk1_lt : k + 1 < (p :: qs).length := by omega
              have hstep_k1 := hrZ_step (k + 1) hk1_lt
              have hle_q : (((p :: qs)[k]'hk_lt : ℕ) : ℤ) ≤
                  (((p :: qs)[k + 1]'hk1_lt : ℕ) : ℤ) := by
                exact_mod_cast List.isChain_iff_getElem.mp hchain k (by omega)
              have hgt_m : rZ (k + 1 + 1) < rZ (k + 1) := by
                have := hgt_prev (by omega); rwa [show j - (m + 1) = k + 1 by omega] at this
              nlinarith
          exact ⟨by linarith, fun _ ↦ hgt⟩
      have hrZ_pos : ∀ i, i ≤ j → 0 < rZ i := fun i hij ↦ by
        have h := (hdec (j - i) (by omega)).1; rwa [Nat.sub_sub_self hij] at h
      have hrZ_gt : ∀ i, i < j → rZ (i + 1) < rZ i := fun i hij ↦ by
        have h := (hdec (j - i) (by omega)).2 (by omega); rwa [Nat.sub_sub_self hij.le] at h
      let rN : ℕ → ℕ := fun i ↦ (rZ i).toNat
      have hrN_coe : ∀ i, i ≤ j → (rN i : ℤ) = rZ i :=
        fun i hij ↦ Int.toNat_of_nonneg (hrZ_pos i hij).le
      have hrN_step : ∀ k (hk : k < j),
          ((p :: qs)[k]'(by omega)) * rN k = n + rN (k + 1) ∧ rN (k + 1) < rN k := fun k hk ↦ by
        have hs := hrZ_step k (by omega); have hgt := hrZ_gt k hk
        have hc1 := hrN_coe k hk.le; have hc2 := hrN_coe (k + 1) hk
        exact ⟨by exact_mod_cast (show (((p :: qs)[k]'(by omega) : ℕ) : ℤ) * (rN k : ℤ) =
            (n : ℤ) + (rN (k + 1) : ℤ) by rw [hc1, hc2]; linarith),
          by exact_mod_cast (show (rN (k + 1) : ℤ) < (rN k : ℤ) by linarith)⟩
      have hrN_mem : ∀ k, k ≤ j → rN k ∈ engelRemainderSet n k := fun k hkj ↦ by
        induction k with
        | zero =>
          rw [engelRemainderSet_zero, Finset.mem_Icc]
          have h0 := hrN_step 0 (by omega); simp only [List.getElem_cons_zero] at h0
          have hrN0_lt : rN 0 < n := by nlinarith [h0.1, h0.2, hp.two_le]
          omega
        | succ k ih =>
          rw [mem_engelRemainderSet_succ]; have hst := hrN_step k (by omega)
          exact ⟨rN k, ih (by omega), by omega, (engelMod_eq_of_mul_sub hst.2 hst.1).symm⟩
      have hrNj : rN j = r := by
        have := hrN_coe j le_rfl; rw [hrZ_last] at this; exact_mod_cast this
      exact hrNj ▸ hrN_mem j le_rfl

/-- Band congruence criterion for $T_j(n)$ on the half-open band $J_t(n)$ away from the upper
endpoint $r = n / (t - 1)$. -/
theorem mem_engelRemainderSet_iff_of_mem_engelBand_ne_endpoint {j t n r : ℕ}
    (hj : 1 ≤ j) (ht : 2 ≤ t) (hn : 1 ≤ n) (hr : r ∈ engelBand n t)
    (hnot : (t - 1) * r ≠ n) :
    r ∈ engelRemainderSet n j ↔
      ∃ d ∈ engelData j t, (r : ℤ) ≡ engelCoeff d * (n : ℤ) [ZMOD tupleMod d] := by
  rw [mem_engelBand_iff ht] at hr
  exact mem_engelRemainderSet_iff_of_mem_engelBandOpen hj ht hn
    ((mem_engelBandOpen_iff ht).mpr ⟨hr.1, lt_of_le_of_ne hr.2 hnot⟩)

/-!
### Moduli, residue unions, local densities, and interval counts
-/

/-- The global Pierce modulus $M_P(j, t) = \mathrm{lcm}\{m(d) : d \in \mathcal{D}_P(j, t)\}$
(equal to $1$ when $\mathcal{D}_P(j, t) = \varnothing$). -/
def pierceModulus (j t : ℕ) : ℕ := (pierceData j t).lcm tupleMod

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceModulus`. -/
theorem pierceModulus_def (j t : ℕ) : pierceModulus j t = (pierceData j t).lcm tupleMod := rfl

/-- The global Engel modulus $M_E(j, t) = \mathrm{lcm}\{m(d) : d \in \mathcal{D}_E(j, t)\}$
(equal to $1$ when $\mathcal{D}_E(j, t) = \varnothing$). -/
def engelModulus (j t : ℕ) : ℕ := (engelData j t).lcm tupleMod

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelModulus`. -/
theorem engelModulus_def (j t : ℕ) : engelModulus j t = (engelData j t).lcm tupleMod := rfl

/-- For every `d ∈ pierceData j t`, `tupleMod d ∣ pierceModulus j t`. -/
theorem tupleMod_dvd_pierceModulus {j t : ℕ} {d : ℕ × List ℕ} (hd : d ∈ pierceData j t) :
    tupleMod d ∣ pierceModulus j t := Finset.dvd_lcm hd

/-- For every `d ∈ engelData j t`, `tupleMod d ∣ engelModulus j t`. -/
theorem tupleMod_dvd_engelModulus {j t : ℕ} {d : ℕ × List ℕ} (hd : d ∈ engelData j t) :
    tupleMod d ∣ engelModulus j t := Finset.dvd_lcm hd

/-- The global Pierce modulus `pierceModulus j t` is strictly positive for all `j, t`. -/
theorem pierceModulus_pos (j t : ℕ) : 0 < pierceModulus j t :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ hd ↦ (tupleMod_pos_of_mem_pierceData hd).ne')

/-- The global Engel modulus `engelModulus j t` is strictly positive for all `j, t`. -/
theorem engelModulus_pos (j t : ℕ) : 0 < engelModulus j t :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ hd ↦ (tupleMod_pos_of_mem_engelData hd).ne')

instance instNeZeroPierceModulus (j t : ℕ) : NeZero (pierceModulus j t) :=
  ⟨(pierceModulus_pos j t).ne'⟩

instance instNeZeroEngelModulus (j t : ℕ) : NeZero (engelModulus j t) :=
  ⟨(engelModulus_pos j t).ne'⟩

/-- The Pierce residue union
$U_{j,t}^{(P)}(a) = \bigcup_{d \in \mathcal{D}_P(j,t)} \{x \in \mathbb{Z}/M_P(j,t)\mathbb{Z} :
x \equiv A_P(d) a \pmod{m(d)}\}$. -/
def pierceResidueUnion (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    Finset (ZMod (pierceModulus j t)) :=
  Finset.univ.filter fun x : ZMod (pierceModulus j t) ↦
    ∃ d ∈ pierceData j t, (ZMod.val x : ℤ) ≡ (ZMod.val a : ℤ) * pierceCoeff d [ZMOD tupleMod d]

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceResidueUnion`. -/
theorem pierceResidueUnion_def (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    pierceResidueUnion j t a = Finset.univ.filter fun x : ZMod (pierceModulus j t) ↦
      ∃ d ∈ pierceData j t,
        (ZMod.val x : ℤ) ≡ (ZMod.val a : ℤ) * pierceCoeff d [ZMOD tupleMod d] := rfl

/-- Membership characterization for `pierceResidueUnion j t a`. -/
@[simp, grind =]
theorem mem_pierceResidueUnion_iff {j t : ℕ} {a x : ZMod (pierceModulus j t)} :
    x ∈ pierceResidueUnion j t a ↔
      ∃ d ∈ pierceData j t,
        (ZMod.val x : ℤ) ≡ (ZMod.val a : ℤ) * pierceCoeff d [ZMOD tupleMod d] := by
  simp [pierceResidueUnion_def]

/-- The Engel residue union
$U_{j,t}^{(E)}(a) = \bigcup_{d \in \mathcal{D}_E(j,t)} \{x \in \mathbb{Z}/M_E(j,t)\mathbb{Z} :
x \equiv A_E(d) a \pmod{m(d)}\}$. -/
def engelResidueUnion (j t : ℕ) (a : ZMod (engelModulus j t)) :
    Finset (ZMod (engelModulus j t)) :=
  Finset.univ.filter fun x : ZMod (engelModulus j t) ↦
    ∃ d ∈ engelData j t, (ZMod.val x : ℤ) ≡ (ZMod.val a : ℤ) * engelCoeff d [ZMOD tupleMod d]

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelResidueUnion`. -/
theorem engelResidueUnion_def (j t : ℕ) (a : ZMod (engelModulus j t)) :
    engelResidueUnion j t a = Finset.univ.filter fun x : ZMod (engelModulus j t) ↦
      ∃ d ∈ engelData j t,
        (ZMod.val x : ℤ) ≡ (ZMod.val a : ℤ) * engelCoeff d [ZMOD tupleMod d] := rfl

/-- Membership characterization for `engelResidueUnion j t a`. -/
@[simp, grind =]
theorem mem_engelResidueUnion_iff {j t : ℕ} {a x : ZMod (engelModulus j t)} :
    x ∈ engelResidueUnion j t a ↔
      ∃ d ∈ engelData j t,
        (ZMod.val x : ℤ) ≡ (ZMod.val a : ℤ) * engelCoeff d [ZMOD tupleMod d] := by
  simp [engelResidueUnion_def]

/-- The Pierce local density $D_{j,t}^{(P)}(a) = |U_{j,t}^{(P)}(a)| / M_P(j, t)$. -/
noncomputable def pierceLocalDensity (j t : ℕ) (a : ZMod (pierceModulus j t)) : ℝ :=
  ((pierceResidueUnion j t a).card : ℝ) / pierceModulus j t

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceLocalDensity`. -/
theorem pierceLocalDensity_def (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    pierceLocalDensity j t a = ((pierceResidueUnion j t a).card : ℝ) / pierceModulus j t := rfl

/-- The Engel local density $D_{j,t}^{(E)}(a) = |U_{j,t}^{(E)}(a)| / M_E(j, t)$. -/
noncomputable def engelLocalDensity (j t : ℕ) (a : ZMod (engelModulus j t)) : ℝ :=
  ((engelResidueUnion j t a).card : ℝ) / engelModulus j t

/-- Definitional unfolding of `Papers.arxiv_2609_24412.engelLocalDensity`. -/
theorem engelLocalDensity_def (j t : ℕ) (a : ZMod (engelModulus j t)) :
    engelLocalDensity j t a = ((engelResidueUnion j t a).card : ℝ) / engelModulus j t := rfl

/-- Nonnegativity of `pierceLocalDensity`. -/
theorem pierceLocalDensity_nonneg (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    0 ≤ pierceLocalDensity j t a := by rw [pierceLocalDensity_def]; positivity

/-- Upper bound `pierceLocalDensity j t a ≤ 1`. -/
theorem pierceLocalDensity_le_one (j t : ℕ) (a : ZMod (pierceModulus j t)) :
    pierceLocalDensity j t a ≤ 1 := by
  rw [pierceLocalDensity_def, div_le_one (Nat.cast_pos.mpr (pierceModulus_pos j t))]
  exact_mod_cast (Finset.card_le_univ (pierceResidueUnion j t a)).trans_eq (ZMod.card _)

/-- Nonnegativity of `engelLocalDensity`. -/
theorem engelLocalDensity_nonneg (j t : ℕ) (a : ZMod (engelModulus j t)) :
    0 ≤ engelLocalDensity j t a := by rw [engelLocalDensity_def]; positivity

/-- Upper bound `engelLocalDensity j t a ≤ 1`. -/
theorem engelLocalDensity_le_one (j t : ℕ) (a : ZMod (engelModulus j t)) :
    engelLocalDensity j t a ≤ 1 := by
  rw [engelLocalDensity_def, div_le_one (Nat.cast_pos.mpr (engelModulus_pos j t))]
  exact_mod_cast (Finset.card_le_univ (engelResidueUnion j t a)).trans_eq (ZMod.card _)

private theorem zmod_natCast_modEq_of_dvd {M m : ℕ} (hM : 0 < M) (hdvd : m ∣ M) (r : ℕ) :
    ((ZMod.val (r : ZMod M) : ℕ) : ℤ) ≡ (r : ℤ) [ZMOD m] := by
  have : NeZero M := ⟨hM.ne'⟩; rw [ZMod.val_natCast, Int.modEq_iff_dvd]; obtain ⟨c, rfl⟩ := hdvd
  have hz : (r : ℤ) = (m : ℤ) * (c : ℤ) * (r / (m * c) : ℕ) + ((r % (m * c) : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod r (m * c)).symm
  exact ⟨(c : ℤ) * (r / (m * c) : ℕ), by linarith⟩

private theorem zmod_eq_of_nat_modEq {M : ℕ} {a b : ℕ}
    (h : (a : ℤ) ≡ (b : ℤ) [ZMOD M]) : (a : ZMod M) = (b : ZMod M) := by
  simpa using (ZMod.intCast_eq_intCast_iff (a : ℤ) (b : ℤ) M).mpr h

private theorem modEq_zmod_coeff_iff {M m : ℕ} [NeZero M] (hdvd : m ∣ M) (a : ℤ) (r n : ℕ) :
    ((r : ℤ) ≡ a * (n : ℤ) [ZMOD m]) ↔
      ((ZMod.val (r : ZMod M) : ℤ) ≡ (ZMod.val (n : ZMod M) : ℤ) * a [ZMOD m]) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hr_mod := zmod_natCast_modEq_of_dvd hM hdvd r
  have hmul : (ZMod.val (n : ZMod M) : ℤ) * a ≡ a * (n : ℤ) [ZMOD m] := by
    rw [mul_comm a]; exact (zmod_natCast_modEq_of_dvd hM hdvd n).mul_right a
  exact ⟨fun h ↦ hr_mod.trans (h.trans hmul.symm), fun h ↦ hr_mod.symm.trans (h.trans hmul)⟩

private theorem abs_band_card_div_sub_le_of_union {M n : ℕ} [NeZero M] (hn : 0 < n)
    (B BOpen S : Finset ℕ) (U : Finset (ZMod M)) (c : ℝ) (hsdiff : (B \ BOpen).card ≤ 1)
    (hchar : ∀ r ∈ BOpen, r ∈ S ↔ (r : ZMod M) ∈ U)
    (hprog : ∀ x : ZMod M,
      |((B.filter (fun r : ℕ ↦ (r : ℤ) ≡ (ZMod.val x : ℤ) [ZMOD M])).card : ℝ) -
        (n : ℝ) / ((M : ℝ) * c)| ≤ 2) :
    |((S ∩ B).card : ℝ) / (n : ℝ) - ((U.card : ℝ) / M) / c| ≤ (2 * (M : ℝ) + 1) / (n : ℝ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let A : Finset ℕ := B.filter (fun r ↦ (r : ZMod M) ∈ U)
  have hdiff1 : |((S ∩ B).card : ℝ) - (A.card : ℝ)| ≤ 1 := by
    have hsub1 : S ∩ B ⊆ A ∪ (B \ BOpen) := fun r hr ↦ by
      rw [Finset.mem_inter] at hr
      by_cases hro : r ∈ BOpen
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr.2, (hchar r hro).mp hr.1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr.2, hro⟩)
    have hsub2 : A ⊆ (S ∩ B) ∪ (B \ BOpen) := fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      by_cases hro : r ∈ BOpen
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(hchar r hro).mpr hr.2, hr.1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hr.1, hro⟩)
    have hc1 : ((S ∩ B).card : ℝ) ≤ (A.card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub1).trans ((Finset.card_union_le _ _).trans (by omega))
    have hc2 : (A.card : ℝ) ≤ ((S ∩ B).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
    rw [abs_le]; constructor <;> linarith
  have hA_eq :
      A = U.biUnion (fun x ↦ B.filter (fun r : ℕ ↦ (r : ℤ) ≡ (ZMod.val x : ℤ) [ZMOD M])) := by
    ext r; simp only [A, Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨fun ⟨hrB, hrU⟩ ↦ ⟨(r : ZMod M), hrU, hrB,
      (zmod_natCast_modEq_of_dvd hM dvd_rfl r).symm⟩, fun ⟨x, hxU, hrB, hmod⟩ ↦ ⟨hrB, ?_⟩⟩
    rwa [show (r : ZMod M) = x by rw [← ZMod.natCast_zmod_val x]; exact zmod_eq_of_nat_modEq hmod]
  have hdisj : Set.PairwiseDisjoint (U : Set (ZMod M))
      (fun x ↦ B.filter (fun r : ℕ ↦ (r : ℤ) ≡ (ZMod.val x : ℤ) [ZMOD M])) :=
    fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun r hrx hry ↦ by
      rw [Finset.mem_filter] at hrx hry
      exact hxy (by
        rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
        exact zmod_eq_of_nat_modEq (hrx.2.symm.trans hry.2))
  have hsum_err :
      |(A.card : ℝ) - (U.card : ℝ) * ((n : ℝ) / ((M : ℝ) * c))| ≤ 2 * (U.card : ℝ) := by
    rw [hA_eq, Finset.card_biUnion hdisj, Nat.cast_sum,
      show (U.card : ℝ) * ((n : ℝ) / ((M : ℝ) * c)) = ∑ _x ∈ U, (n : ℝ) / ((M : ℝ) * c) by simp,
      ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ ↦ hprog x).trans (by simp [mul_comm]))
  have hU_le : (U.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.card_le_univ U).trans_eq (ZMod.card M)
  have hSB_err :
      |((S ∩ B).card : ℝ) - (U.card : ℝ) * ((n : ℝ) / ((M : ℝ) * c))| ≤ 2 * (M : ℝ) + 1 :=
    (abs_sub_le _ (A.card : ℝ) _).trans (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv_eq :
      ((S ∩ B).card : ℝ) / (n : ℝ) - ((U.card : ℝ) / M) / c =
        (((S ∩ B).card : ℝ) - (U.card : ℝ) * ((n : ℝ) / ((M : ℝ) * c))) / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    by_cases hc : c = 0
    · subst hc; simp
    · field_simp
  rw [hdiv_eq, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right hSB_err hn_pos.le

private theorem isBigO_one_div_of_abs_le {f : ℕ → ℝ} {C : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ n, N ≤ n → |f n| ≤ C / (n : ℝ)) :
    f =O[Filter.atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos), mul_one_div]
  exact h n hn

/-- Quantitative band-counting estimate for $S_j(n) \cap I_t(n)$: for $1 \le j$, $j + 1 \le t$,
and $t(t + 2) \le n$, the normalized count $|S_j(n) \cap I_t(n)| / n$ differs from
$D_{j,t}^{(P)}(n \bmod M_P(j, t)) / ((t + 1)(t + 2))$ by at most
$(2 M_P(j, t) + 1) / n$. -/
theorem abs_pierceBand_card_div_sub_le {j t n : ℕ}
    (hj : 1 ≤ j) (ht : j + 1 ≤ t) (hn : t * (t + 2) ≤ n) :
    |((pierceRemainderSet n j ∩ pierceBand n t).card : ℝ) / (n : ℝ) -
        pierceLocalDensity j t (n : ZMod (pierceModulus j t)) /
          (((t : ℝ) + 1) * ((t : ℝ) + 2))| ≤
      (2 * (pierceModulus j t : ℝ) + 1) / (n : ℝ) := by
  have hM_pos : 0 < pierceModulus j t := pierceModulus_pos j t
  rw [pierceLocalDensity_def]
  refine abs_band_card_div_sub_le_of_union (by nlinarith) (pierceBand n t) (pierceBandOpen n t)
    (pierceRemainderSet n j) (pierceResidueUnion j t (n : ZMod (pierceModulus j t)))
    (((t : ℝ) + 1) * ((t : ℝ) + 2)) (card_sdiff_pierceBandOpen_le n t) (fun r hr ↦ ?_) (fun x ↦ ?_)
  · rw [mem_pierceRemainderSet_iff_of_mem_pierceBandOpen hj ht hn hr, mem_pierceResidueUnion_iff]
    exact exists_congr fun d ↦ and_congr_right fun hd ↦
      modEq_zmod_coeff_iff (tupleMod_dvd_pierceModulus hd) (pierceCoeff d) r n
  · simpa [mul_assoc] using
      abs_card_pierceBand_filter_modEq_sub_le (n := n) (t := t) hM_pos (ZMod.val x)

/-- Asymptotic band-counting lemma for $S_j(n) \cap I_t(n)$: for fixed $1 \le j$ and
$j + 1 \le t$, $|S_j(n) \cap I_t(n)| / n = D_{j,t}^{(P)}(n \bmod M_P(j,t)) / ((t+1)(t+2))
+ O_{j,t}(1/n)$ as $n \to \infty$. -/
theorem isBigO_pierceBand_card_div_sub {j t : ℕ} (hj : 1 ≤ j) (ht : j + 1 ≤ t) :
    (fun n : ℕ ↦ ((pierceRemainderSet n j ∩ pierceBand n t).card : ℝ) / (n : ℝ) -
        pierceLocalDensity j t (n : ZMod (pierceModulus j t)) /
          (((t : ℝ) + 1) * ((t : ℝ) + 2))) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
  isBigO_one_div_of_abs_le (N := t * (t + 2)) (by nlinarith) fun _ hn ↦
    abs_pierceBand_card_div_sub_le hj ht hn

/-- Quantitative band-counting estimate for $T_j(n) \cap J_t(n)$: for $1 \le j$, $2 \le t$,
and $1 \le n$, the normalized count $|T_j(n) \cap J_t(n)| / n$ differs from
$D_{j,t}^{(E)}(n \bmod M_E(j, t)) / (t(t - 1))$ by at most $(2 M_E(j, t) + 1) / n$. -/
theorem abs_engelBand_card_div_sub_le {j t n : ℕ}
    (hj : 1 ≤ j) (ht : 2 ≤ t) (hn : 1 ≤ n) :
    |((engelRemainderSet n j ∩ engelBand n t).card : ℝ) / (n : ℝ) -
        engelLocalDensity j t (n : ZMod (engelModulus j t)) /
          ((t : ℝ) * ((t : ℝ) - 1))| ≤
      (2 * (engelModulus j t : ℝ) + 1) / (n : ℝ) := by
  have hM_pos : 0 < engelModulus j t := engelModulus_pos j t
  rw [engelLocalDensity_def]
  refine abs_band_card_div_sub_le_of_union hn (engelBand n t) (engelBandOpen n t)
    (engelRemainderSet n j) (engelResidueUnion j t (n : ZMod (engelModulus j t)))
    ((t : ℝ) * ((t : ℝ) - 1)) (card_sdiff_engelBandOpen_le ht) (fun r hr ↦ ?_) (fun x ↦ ?_)
  · rw [mem_engelRemainderSet_iff_of_mem_engelBandOpen hj ht hn hr, mem_engelResidueUnion_iff]
    exact exists_congr fun d ↦ and_congr_right fun hd ↦
      modEq_zmod_coeff_iff (tupleMod_dvd_engelModulus hd) (engelCoeff d) r n
  · simpa [mul_assoc] using
      abs_card_engelBand_filter_modEq_sub_le (n := n) (t := t) ht hM_pos (ZMod.val x)

/-- Asymptotic band-counting lemma for $T_j(n) \cap J_t(n)$: for fixed $1 \le j$ and
$2 \le t$, $|T_j(n) \cap J_t(n)| / n = D_{j,t}^{(E)}(n \bmod M_E(j,t)) / (t(t-1))
+ O_{j,t}(1/n)$ as $n \to \infty$. -/
theorem isBigO_engelBand_card_div_sub {j t : ℕ} (hj : 1 ≤ j) (ht : 2 ≤ t) :
    (fun n : ℕ ↦ ((engelRemainderSet n j ∩ engelBand n t).card : ℝ) / (n : ℝ) -
        engelLocalDensity j t (n : ZMod (engelModulus j t)) /
          ((t : ℝ) * ((t : ℝ) - 1))) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
  isBigO_one_div_of_abs_le (N := 1) le_rfl fun _ hn ↦ abs_engelBand_card_div_sub_le hj ht hn

end Papers.arxiv_2609_24412
