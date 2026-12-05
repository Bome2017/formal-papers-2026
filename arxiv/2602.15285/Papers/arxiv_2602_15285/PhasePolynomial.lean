module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Khoruzhii, Patrick Gelß, Sebastian
   Pokutta, "Tensor Decomposition for Non-Clifford Gate Minimization", arXiv:2602.15285,
   https://arxiv.org/abs/2602.15285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15285.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Phase Polynomials, Gate Correspondence, and Hadamard Conjugation

Formalization of Sec. 2 and the cubic phase equivalence of Sec. 3 / Appendix A of
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`).

## Main results

* `Papers.arxiv_2602_15285.xor_int_expand`, `Papers.arxiv_2602_15285.parity_int_expand`,
  `Papers.arxiv_2602_15285.parity_zmod8_expand`: XOR-to-arithmetic expansion
  `x_i ⊕ x_j = x_i + x_j - 2 x_i x_j` and modulo-8 degree-3 truncation (`main.tex`
  Eqs. `eq:xor-expand`, `eq:weighted-poly`).
* `Papers.arxiv_2602_15285.gateSynthPhase_cliffordEquiv_iff_sigTensor_eq`: two CNOT+`T`
  phase operators are diagonal-Clifford-equivalent iff their signature tensors coincide
  (`main.tex` §§2–3).
* `Papers.arxiv_2602_15285.cs_three_t_identity`,
  `Papers.arxiv_2602_15285.ccz_seven_t_identity`,
  `Papers.arxiv_2602_15285.phaseUnitary_four_cubic`,
  `Papers.arxiv_2602_15285.toffoli_eq_hadamard_ccz_hadamard`: 3-`T` synthesis of `CS`,
  7-`T` synthesis of `CCZ`, pure cubic action `(-1)^{f₃(x)}`, and exact Hadamard conjugation
  between `Toffoli` and `CCZ` (`main.tex` §2).
* `Papers.arxiv_2602_15285.cubicPhase_cliffordEquiv_iff_altTensor_eq`: pure cubic phase
  equivalence is governed exactly by `Alt(T)` (`main.tex` §3, App. A).
-/

public section

namespace Papers.arxiv_2602_15285

open Cslib Cslib.Quantum Matrix

/-! ### XOR Expansion and Modulo-8 Truncation (`main.tex` §2) -/

/-- Exact integer expansion of XOR (`main.tex` Eq. `eq:xor-expand`):
`x_i ⊕ x_j = x_i + x_j - 2 x_i x_j`. -/
theorem xor_int_expand (a b : ZMod 2) :
    zmod2ToInt (a + b) = zmod2ToInt a + zmod2ToInt b - 2 * zmod2ToInt a * zmod2ToInt b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Modulo-8 expansion of XOR (`main.tex` Eq. `eq:xor-expand`). -/
theorem xor_zmod8_expand (a b : ZMod 2) :
    zmod2ToZMod8 (a + b) =
      zmod2ToZMod8 a + zmod2ToZMod8 b - 2 * zmod2ToZMod8 a * zmod2ToZMod8 b := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Exact integer expansion of a parity of arbitrarily many bits (`main.tex` §2):
`⨁_{i ∈ s} v_i = ∑_{∅ ≠ t ⊆ s} (-2)^{|t|-1} ∏_{i ∈ t} v_i`. -/
theorem parity_int_expand {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ZMod 2) :
    zmod2ToInt (∑ i ∈ s, v i) =
      ∑ t ∈ s.powerset.erase ∅, (-2 : ℤ) ^ (t.card - 1) * ∏ i ∈ t, zmod2ToInt (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, xor_int_expand, ih]
    set S₀ : Finset (Finset (Fin n)) := s.powerset.erase ∅
    set S₁ : Finset (Finset (Fin n)) := S₀.image (insert a)
    have hdisj_a_S0 : {a} ∉ S₀ := fun hmem ↦
      ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hmem) (Finset.mem_singleton_self a))
    have hdisj_a_S1 : {a} ∉ S₁ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hta⟩
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht)
      have hba : b = a := Finset.mem_singleton.mp (hta ▸ Finset.mem_insert_of_mem hb)
      subst hba
      exact ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht) hb)
    have hdisj_S0_S1 : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro t ht0 ht1
      rcases Finset.mem_image.mp ht1 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht0) (Finset.mem_insert_self a u))
    have hpart : (insert a s).powerset.erase ∅ = insert {a} (S₀ ∪ S₁) := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_insert, Finset.mem_union,
        S₀, S₁, Finset.mem_image]
      constructor
      · rintro ⟨ht0, htsub⟩
        by_cases hat : a ∈ t
        · by_cases htsing : t = {a}
          · exact Or.inl htsing
          · refine Or.inr (Or.inr ⟨t.erase a, ⟨?_, ?_⟩, Finset.insert_erase hat⟩)
            · intro hemp
              apply htsing
              ext b
              simp only [Finset.mem_singleton]
              refine ⟨fun hb ↦ ?_, fun hba ↦ hba ▸ hat⟩
              by_contra hba
              have hmem : b ∈ t.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
              rw [hemp] at hmem
              exact Finset.notMem_empty b hmem
            · intro b hb
              have hb' := Finset.mem_erase.mp hb
              exact (Finset.mem_insert.mp (htsub hb'.2)).resolve_left hb'.1
        · refine Or.inr (Or.inl ⟨ht0, fun b hb ↦ ?_⟩)
          exact (Finset.mem_insert.mp (htsub hb)).resolve_left (fun hba ↦ hat (hba ▸ hb))
      · rintro (rfl | ⟨ht0, htsub⟩ | ⟨u, ⟨_, husub⟩, rfl⟩)
        · exact ⟨Finset.singleton_ne_empty a, Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_self a s)⟩
        · exact ⟨ht0, htsub.trans (Finset.subset_insert a s)⟩
        · exact ⟨Finset.insert_ne_empty a u, Finset.insert_subset_insert a husub⟩
    rw [hpart, Finset.sum_insert (by simp [hdisj_a_S0, hdisj_a_S1]),
      Finset.sum_union hdisj_S0_S1]
    have hsing : (-2 : ℤ) ^ (({a} : Finset (Fin n)).card - 1) *
        ∏ i ∈ ({a} : Finset (Fin n)), zmod2ToInt (v i) = zmod2ToInt (v a) := by simp
    have hS1 : ∑ t ∈ S₁, (-2 : ℤ) ^ (t.card - 1) * ∏ i ∈ t, zmod2ToInt (v i) =
        -(2 * zmod2ToInt (v a) *
          ∑ t ∈ S₀, (-2 : ℤ) ^ (t.card - 1) * ∏ i ∈ t, zmod2ToInt (v i)) := by
      rw [Finset.sum_image, Finset.mul_sum, ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hat : a ∉ t := fun h ↦
          ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht) h)
        have htpos : 1 ≤ t.card :=
          Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht))
        rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat]
        have hexp : t.card + 1 - 1 = (t.card - 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have hat₁ : a ∉ t₁ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht₁) h)
        have hat₂ : a ∉ t₂ := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht₂) h)
        simpa [Finset.erase_insert hat₁, Finset.erase_insert hat₂] using
          congrArg (fun u ↦ u.erase a) heq
    rw [hsing, hS1]
    ring

/-- Modulo-8 truncation of any parity sum (`main.tex` Eq. `eq:weighted-poly`):
all degree `≥ 4` terms vanish because `(-2)^3 ≡ 0 (mod 8)`. -/
theorem parity_zmod8_expand {n : ℕ} (s : Finset (Fin n)) (v : Fin n → ZMod 2) :
    zmod2ToZMod8 (∑ i ∈ s, v i) =
      (∑ i ∈ s, zmod2ToZMod8 (v i)) -
      2 * (∑ i ∈ s, ∑ j ∈ s, if i < j then zmod2ToZMod8 (v i * v j) else 0) +
      4 * (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
        if i < j ∧ j < k then zmod2ToZMod8 (v i * v j * v k) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, xor_zmod8_expand, ih]
    set z : Fin n → ZMod 8 := fun i ↦ zmod2ToZMod8 (v i)
    set p1 : ZMod 8 := ∑ i ∈ s, z i
    set p2 : ZMod 8 := ∑ i ∈ s, ∑ j ∈ s, if i < j then z i * z j else 0
    set p3 : ZMod 8 := ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i < j ∧ j < k then z i * z j * z k else 0
    have hzmul2 : ∀ i j, zmod2ToZMod8 (v i * v j) = z i * z j :=
      fun i j ↦ zmod2ToZMod8_mul (v i) (v j)
    have hzmul3 : ∀ i j k, zmod2ToZMod8 (v i * v j * v k) = z i * z j * z k := fun i j k ↦ by
      rw [zmod2ToZMod8_mul, zmod2ToZMod8_mul]
    simp_rw [hzmul2, hzmul3]
    have h1 : (∑ i ∈ insert a s, z i) = z a + p1 := Finset.sum_insert ha
    have h2 : (∑ i ∈ insert a s, ∑ j ∈ insert a s, if i < j then z i * z j else 0) =
        z a * p1 + p2 := by
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [lt_irrefl, ite_false, zero_add]
      have hsplit : ∀ i ∈ s,
          (∑ j ∈ insert a s, if i < j then z i * z j else 0) =
            (if i < a then z i * z a else 0) + ∑ j ∈ s, if i < j then z i * z j else 0 :=
        fun i _ ↦ Finset.sum_insert ha
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hpair : (∑ j ∈ s, if a < j then z a * z j else 0) +
          (∑ i ∈ s, if i < a then z i * z a else 0) = z a * p1 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases lt_or_gt_of_ne (fun h ↦ ha (h ▸ hj) : a ≠ j) with hlt | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · simp [hgt, not_lt.mpr (le_of_lt hgt), mul_comm]
      linear_combination hpair
    have h3 : (∑ i ∈ insert a s, ∑ j ∈ insert a s, ∑ k ∈ insert a s,
        if i < j ∧ j < k then z i * z j * z k else 0) = z a * p2 + p3 := by
      rw [Finset.sum_insert ha]
      have hfirst : (∑ j ∈ insert a s, ∑ k ∈ insert a s,
          if a < j ∧ j < k then z a * z j * z k else 0) =
          ∑ j ∈ s, ∑ k ∈ s, if a < j ∧ j < k then z a * z j * z k else 0 := by
        rw [Finset.sum_insert ha]
        simp only [lt_irrefl, false_and, ite_false, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_insert ha]
        have : ¬ (a < j ∧ j < a) := fun h ↦ lt_asymm h.1 h.2
        simp [this]
      have hrest : ∀ i ∈ s,
          (∑ j ∈ insert a s, ∑ k ∈ insert a s,
            if i < j ∧ j < k then z i * z j * z k else 0) =
          (∑ k ∈ s, if i < a ∧ a < k then z i * z a * z k else 0) +
          (∑ j ∈ s, if i < j ∧ j < a then z i * z j * z a else 0) +
          (∑ j ∈ s, ∑ k ∈ s, if i < j ∧ j < k then z i * z j * z k else 0) := by
        intro i _
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [lt_irrefl, and_false, ite_false, zero_add]
        have hinner : ∀ j ∈ s,
            (∑ k ∈ insert a s, if i < j ∧ j < k then z i * z j * z k else 0) =
            (if i < j ∧ j < a then z i * z j * z a else 0) +
            ∑ k ∈ s, if i < j ∧ j < k then z i * z j * z k else 0 :=
          fun j _ ↦ Finset.sum_insert ha
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, add_assoc]
      rw [hfirst, Finset.sum_congr rfl hrest, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have htri : (∑ j ∈ s, ∑ k ∈ s, if a < j ∧ j < k then z a * z j * z k else 0) +
          (∑ i ∈ s, ∑ k ∈ s, if i < a ∧ a < k then z i * z a * z k else 0) +
          (∑ i ∈ s, ∑ j ∈ s, if i < j ∧ j < a then z i * z j * z a else 0) = z a * p2 := by
        simp only [p2, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
        have hja : a ≠ j := fun h ↦ ha (h ▸ hj)
        by_cases hij : i < j
        · rcases lt_or_gt_of_ne hia with hai | hia'
          · have hni : ¬ i < a := not_lt.mpr (le_of_lt hai)
            have hnj : ¬ j < a := not_lt.mpr (le_of_lt (lt_trans hai hij))
            simp only [hij, hai, hni, hnj, and_self, false_and, and_false, ite_true, ite_false,
              add_zero]
            ring
          · rcases lt_or_gt_of_ne hja with haj | hja'
            · have hna : ¬ a < i := not_lt.mpr (le_of_lt hia')
              have hnj : ¬ j < a := not_lt.mpr (le_of_lt haj)
              simp only [hij, hia', haj, hna, hnj, and_self, false_and, and_false, ite_true,
                ite_false, zero_add, add_zero]
              ring
            · have hna : ¬ a < i := not_lt.mpr (le_of_lt hia')
              have hnj : ¬ a < j := not_lt.mpr (le_of_lt hja')
              simp only [hij, hja', hna, hnj, and_self, false_and, and_false, ite_true, ite_false,
                zero_add]
              ring
        · have h2' : ¬ (i < a ∧ a < j) := fun h ↦ hij (lt_trans h.1 h.2)
          simp only [hij, h2', and_false, false_and, ite_false, add_zero, mul_zero]
      linear_combination htri
    rw [h1, h2, h3]
    have h8 : (8 : ZMod 8) = 0 := rfl
    linear_combination -(z a * p3) * h8

/-! ### Diagonal Clifford Equivalence and Signature Tensors (`main.tex` §§2–3) -/

private lemma zmod8_two_neg_c1 (c : ZMod 4) :
    2 * ((-c).val : ZMod 8) = -(2 * (c.val : ZMod 8)) := by
  fin_cases c <;> decide

private lemma zmod8_two_add_c1 (c d : ZMod 4) :
    2 * ((c + d).val : ZMod 8) = 2 * (c.val : ZMod 8) + 2 * (d.val : ZMod 8) := by
  fin_cases c <;> fin_cases d <;> decide

private lemma zmod8_four_neg (b : ZMod 2) :
    -(4 * zmod2ToZMod8 b) = 4 * zmod2ToZMod8 b := by
  fin_cases b <;> decide

private lemma zmod8_four_add (a b : ZMod 2) :
    4 * zmod2ToZMod8 (a + b) = 4 * zmod2ToZMod8 a + 4 * zmod2ToZMod8 b := by
  fin_cases a <;> fin_cases b <;> decide

theorem cliffordPhaseEquiv_refl {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 8) :
    CliffordPhaseEquiv f f := by
  rw [cliffordPhaseEquiv_iff, isDiagonalCliffordPhase_iff]
  exact ⟨0, 0, 0, fun x ↦ by simp⟩

theorem cliffordPhaseEquiv_symm {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 8}
    (h : CliffordPhaseEquiv f g) : CliffordPhaseEquiv g f := by
  rw [cliffordPhaseEquiv_iff, isDiagonalCliffordPhase_iff] at h ⊢
  rcases h with ⟨c₀, c₁, c₂, hfg⟩
  refine ⟨-c₀, fun i ↦ -c₁ i, c₂, fun x ↦ ?_⟩
  have hdiff : g x - f x = -(f x - g x) := by ring
  rw [hdiff, hfg x]
  simp only [neg_add]
  congr 1
  · congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zmod8_two_neg_c1]
    ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · exact zmod8_four_neg _
    · simp

theorem cliffordPhaseEquiv_trans {n : ℕ} {f g h : (Fin n → ZMod 2) → ZMod 8}
    (hfg : CliffordPhaseEquiv f g) (hgh : CliffordPhaseEquiv g h) :
    CliffordPhaseEquiv f h := by
  rw [cliffordPhaseEquiv_iff, isDiagonalCliffordPhase_iff] at hfg hgh ⊢
  rcases hfg with ⟨c₀, c₁, c₂, h1⟩
  rcases hgh with ⟨d₀, d₁, d₂, h2⟩
  refine ⟨c₀ + d₀, fun i ↦ c₁ i + d₁ i, fun i j ↦ c₂ i j + d₂ i j, fun x ↦ ?_⟩
  have hsplit : f x - h x = (f x - g x) + (g x - h x) := by ring
  rw [hsplit, h1 x, h2 x]
  have hsum1 : (∑ i : Fin n, 2 * ((c₁ i + d₁ i).val : ZMod 8) * zmod2ToZMod8 (x i)) =
      (∑ i : Fin n, 2 * ((c₁ i).val : ZMod 8) * zmod2ToZMod8 (x i)) +
      (∑ i : Fin n, 2 * ((d₁ i).val : ZMod 8) * zmod2ToZMod8 (x i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zmod8_two_add_c1]
    ring
  have hsum2 : (∑ i : Fin n, ∑ j : Fin n,
        if i < j then 4 * zmod2ToZMod8 ((c₂ i j + d₂ i j) * x i * x j) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then 4 * zmod2ToZMod8 (d₂ i j * x i * x j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hdist : (c₂ i j + d₂ i j) * x i * x j = c₂ i j * x i * x j + d₂ i j * x i * x j := by
        ring
      rw [hdist, zmod8_four_add]
    · simp
  rw [hsum1, hsum2]
  ring

private lemma zmod8_sum_to_parity_step (a b : ZMod 2) (k : ZMod 4) :
    ∃ k' : ZMod 4, zmod2ToZMod8 a + (zmod2ToZMod8 b + 2 * (k.val : ZMod 8)) =
      zmod2ToZMod8 (a + b) + 2 * (k'.val : ZMod 8) := by
  fin_cases a <;> fin_cases b <;> fin_cases k
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩

private lemma zmod8_sum_to_parity {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    ∃ k : ZMod 4, (∑ q ∈ s, zmod2ToZMod8 (a q)) =
      zmod2ToZMod8 (∑ q ∈ s, a q) + 2 * (k.val : ZMod 8) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert q s hq ih =>
    rcases ih with ⟨k, hk⟩
    rw [Finset.sum_insert hq, Finset.sum_insert hq, hk]
    exact zmod8_sum_to_parity_step (a q) (∑ r ∈ s, a r) k

private lemma zmod8_neg_two_of_parity (b : ZMod 2) (k : ZMod 4) :
    ∃ d : ZMod 2, -(2 * (zmod2ToZMod8 b + 2 * (k.val : ZMod 8))) =
      2 * zmod2ToZMod8 b + 4 * zmod2ToZMod8 d := by
  fin_cases b <;> fin_cases k
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

private lemma zmod8_neg_two_sum_to_two_parity {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    ∃ d : ZMod 2, -(2 * ∑ q ∈ s, zmod2ToZMod8 (a q)) =
      2 * zmod2ToZMod8 (∑ q ∈ s, a q) + 4 * zmod2ToZMod8 d := by
  rcases zmod8_sum_to_parity s a with ⟨k, hk⟩
  rw [hk]
  exact zmod8_neg_two_of_parity (∑ q ∈ s, a q) k

private lemma zmod8_four_sum_eq_four_parity {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    4 * (∑ q ∈ s, zmod2ToZMod8 (a q)) = 4 * zmod2ToZMod8 (∑ q ∈ s, a q) := by
  rcases zmod8_sum_to_parity s a with ⟨k, hk⟩
  rw [hk]
  have h8 : (8 : ZMod 8) = 0 := rfl
  linear_combination (k.val : ZMod 8) * h8

/-- Every gate synthesis phase function `f_A` is diagonal-Clifford-equivalent to the weighted
cubic polynomial `f₁ + 2 f₂ + 4 f₃` whose linear, quadratic, and cubic coefficients are
read directly from the signature tensor `sigTensor A` (`main.tex` Eqs. `eq:weighted-poly`,
`eq:signature-tensor`). -/
theorem gateSynthPhase_cliffordEquiv_weightedPhasePoly {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    CliffordPhaseEquiv (gateSynthPhase A)
      (weightedPhasePoly (fun i ↦ sigTensor A i i i) (fun i j ↦ sigTensor A i i j)
        (sigTensor A)) := by
  rw [cliffordPhaseEquiv_iff, isDiagonalCliffordPhase_iff]
  have hlin : ∀ i : Fin n, ∃ k : ZMod 4,
      (∑ q : Fin r, zmod2ToZMod8 (A q i)) =
        zmod2ToZMod8 (sigTensor A i i i) + 2 * (k.val : ZMod 8) := fun i ↦ by
    rw [sigTensor_diag]
    exact zmod8_sum_to_parity Finset.univ (fun q ↦ A q i)
  have hquad : ∀ i j : Fin n, ∃ b : ZMod 2,
      -(2 * ∑ q : Fin r, zmod2ToZMod8 (A q i * A q j)) =
        2 * zmod2ToZMod8 (sigTensor A i i j) + 4 * zmod2ToZMod8 b := fun i j ↦ by
    rw [sigTensor_pair]
    exact zmod8_neg_two_sum_to_two_parity Finset.univ (fun q ↦ A q i * A q j)
  choose c₁ hc₁ using hlin
  choose c₂ hc₂ using hquad
  refine ⟨0, c₁, c₂, fun x ↦ ?_⟩
  have hexp : gateSynthPhase A x =
      (∑ i : Fin n, (∑ q : Fin r, zmod2ToZMod8 (A q i)) * zmod2ToZMod8 (x i)) -
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then
        (∑ q : Fin r, zmod2ToZMod8 (A q i * A q j)) * zmod2ToZMod8 (x i * x j) else 0) +
      4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then
        (∑ q : Fin r, zmod2ToZMod8 (A q i * A q j * A q k)) *
          zmod2ToZMod8 (x i * x j * x k) else 0) := by
    rw [gateSynthPhase_apply]
    have hrow : ∀ q : Fin r,
        zmod2ToZMod8 (∑ i : Fin n, A q i * x i) =
          (∑ i : Fin n, zmod2ToZMod8 (A q i) * zmod2ToZMod8 (x i)) -
          2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then
            zmod2ToZMod8 (A q i * A q j) * zmod2ToZMod8 (x i * x j) else 0) +
          4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then
            zmod2ToZMod8 (A q i * A q j * A q k) * zmod2ToZMod8 (x i * x j * x k) else 0) := by
      intro q
      rw [parity_zmod8_expand Finset.univ (fun i ↦ A q i * x i)]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ zmod2ToZMod8_mul _ _
        · congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · have : A q i * x i * (A q j * x j) = (A q i * A q j) * (x i * x j) := by ring
            rw [this, zmod2ToZMod8_mul]
          · rfl
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · have : A q i * x i * (A q j * x j) * (A q k * x k) =
              (A q i * A q j * A q k) * (x i * x j * x k) := by ring
          rw [this, zmod2ToZMod8_mul]
        · rfl
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs
        · exact (Finset.sum_mul _ _ _).symm
        · simp
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · exact (Finset.sum_mul _ _ _).symm
      · simp
  rw [hexp, weightedPhasePoly_apply]
  have h1 : (∑ i : Fin n, (∑ q : Fin r, zmod2ToZMod8 (A q i)) * zmod2ToZMod8 (x i)) -
      (∑ i : Fin n, zmod2ToZMod8 (sigTensor A i i i * x i)) =
      ∑ i : Fin n, 2 * ((c₁ i).val : ZMod 8) * zmod2ToZMod8 (x i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc₁ i, zmod2ToZMod8_mul]
    ring
  have h2 : -(2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then
        (∑ q : Fin r, zmod2ToZMod8 (A q i * A q j)) * zmod2ToZMod8 (x i * x j) else 0)) -
      2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then
        zmod2ToZMod8 (sigTensor A i i j * x i * x j) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hmul : zmod2ToZMod8 (sigTensor A i i j * x i * x j) =
          zmod2ToZMod8 (sigTensor A i i j) * zmod2ToZMod8 (x i * x j) := by
        rw [mul_assoc, zmod2ToZMod8_mul]
      have hmul2 : zmod2ToZMod8 (c₂ i j * x i * x j) =
          zmod2ToZMod8 (c₂ i j) * zmod2ToZMod8 (x i * x j) := by
        rw [mul_assoc, zmod2ToZMod8_mul]
      rw [hmul, hmul2]
      linear_combination zmod2ToZMod8 (x i * x j) * hc₂ i j
    · simp
  have h3 : 4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then
        (∑ q : Fin r, zmod2ToZMod8 (A q i * A q j * A q k)) *
          zmod2ToZMod8 (x i * x j * x k) else 0) =
      4 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then
        zmod2ToZMod8 (sigTensor A i j k * x i * x j * x k) else 0) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · have hmul : zmod2ToZMod8 (sigTensor A i j k * x i * x j * x k) =
          zmod2ToZMod8 (sigTensor A i j k) * zmod2ToZMod8 (x i * x j * x k) := by
        rw [mul_assoc, mul_assoc, zmod2ToZMod8_mul, ← mul_assoc]
      rw [hmul, ← mul_assoc, ← mul_assoc, sigTensor_apply, zmod8_four_sum_eq_four_parity]
    · simp
  linear_combination h1 + h2 + h3

private lemma eval_single_sum {n : ℕ} (i₀ : Fin n) (f : Fin n → ZMod 2) :
    (∑ i : Fin n, zmod2ToZMod8 (f i * (Pi.single i₀ (1 : ZMod 2) : Fin n → ZMod 2) i)) =
      zmod2ToZMod8 (f i₀) := by
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private lemma zmod8_linear_eq_of_cliff (a b : ZMod 2) (c : ZMod 4)
    (h : zmod2ToZMod8 a - zmod2ToZMod8 b = 2 * (c.val : ZMod 8)) :
    a = b ∧ 2 * (c.val : ZMod 8) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first | exact ⟨rfl, by decide⟩ | exact absurd h (by decide)

private lemma zmod8_quad_eq_of_cliff (a b c : ZMod 2)
    (h : 2 * zmod2ToZMod8 a - 2 * zmod2ToZMod8 b = 4 * zmod2ToZMod8 c) :
    a = b ∧ 4 * zmod2ToZMod8 c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first | exact ⟨rfl, by decide⟩ | exact absurd h (by decide)

private lemma zmod8_cubic_eq_of_zero (a b : ZMod 2)
    (h : 4 * zmod2ToZMod8 a - 4 * zmod2ToZMod8 b = 0) : a = b := by
  fin_cases a <;> fin_cases b
  all_goals first | rfl | exact absurd h (by decide)

/-- Exact uniqueness of `(f₁, f₂, f₃)` modulo diagonal Clifford phase operators (`main.tex` §2). -/
theorem weightedPhasePoly_cliffordEquiv_iff {n : ℕ}
    (L L' : Fin n → ZMod 2) (Q Q' : Fin n → Fin n → ZMod 2)
    (T T' : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    CliffordPhaseEquiv (weightedPhasePoly L Q T) (weightedPhasePoly L' Q' T') ↔
      (∀ i, L i = L' i) ∧ (∀ i j, i < j → Q i j = Q' i j) ∧
        (∀ i j k, i < j → j < k → T i j k = T' i j k) := by
  constructor
  · intro hce
    rw [cliffordPhaseEquiv_iff, isDiagonalCliffordPhase_iff] at hce
    rcases hce with ⟨c₀, c₁, c₂, h⟩
    have hc0 : c₀ = 0 := by
      have h0 := h 0
      simp [weightedPhasePoly_apply] at h0
      exact h0.symm
    subst hc0
    have hL : ∀ i, L i = L' i ∧ 2 * ((c₁ i).val : ZMod 8) = 0 := by
      intro i₀
      let e : Fin n → ZMod 2 := Pi.single i₀ 1
      have hi := h e
      have hq_zero : ∀ (M : Fin n → Fin n → ZMod 2),
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j then zmod2ToZMod8 (M i j * e i * e j) else 0) = 0 := by
        intro M
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · by_cases hi0 : i = i₀
          · subst hi0; simp [e, Pi.single_eq_of_ne (ne_of_gt hij)]
          · simp [e, Pi.single_eq_of_ne hi0]
        · rfl
      have hq4_zero : (∑ i : Fin n, ∑ j : Fin n,
          if i < j then 4 * zmod2ToZMod8 (c₂ i j * e i * e j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · by_cases hi0 : i = i₀
          · subst hi0; simp [e, Pi.single_eq_of_ne (ne_of_gt hij)]
          · simp [e, Pi.single_eq_of_ne hi0]
        · rfl
      have ht_zero : ∀ (U : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)),
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then
            zmod2ToZMod8 (U i j k * e i * e j * e k) else 0) = 0 := by
        intro U
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hijk
        · by_cases hi0 : i = i₀
          · subst hi0; simp [e, Pi.single_eq_of_ne (ne_of_gt hijk.1)]
          · simp [e, Pi.single_eq_of_ne hi0]
        · rfl
      have hc1_eval : (∑ i : Fin n, 2 * ((c₁ i).val : ZMod 8) * zmod2ToZMod8 (e i)) =
          2 * ((c₁ i₀).val : ZMod 8) := by
        rw [Finset.sum_eq_single i₀]
        · simp [e]
        · intro i _ hne; simp [e, Pi.single_eq_of_ne hne]
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      simp only [weightedPhasePoly_apply, hq_zero, hq4_zero, ht_zero, hc1_eval,
        mul_zero, add_zero, zero_add] at hi
      simp only [e, eval_single_sum] at hi
      exact zmod8_linear_eq_of_cliff (L i₀) (L' i₀) (c₁ i₀) hi
    have hL' : ∀ i, L i = L' i := fun i ↦ (hL i).1
    have hc1 : ∀ i, 2 * ((c₁ i).val : ZMod 8) = 0 := fun i ↦ (hL i).2
    have hQ : ∀ i j, i < j → Q i j = Q' i j ∧ 4 * zmod2ToZMod8 (c₂ i j) = 0 := by
      intro i₀ j₀ hij₀
      let x : Fin n → ZMod 2 := Pi.single i₀ 1 + Pi.single j₀ 1
      have hx : ∀ t : Fin n, x t = if t = i₀ ∨ t = j₀ then 1 else 0 := by
        intro t
        simp only [x, Pi.add_apply]
        by_cases hti : t = i₀
        · subst hti; simp [Pi.single_eq_of_ne (ne_of_lt hij₀)]
        · by_cases htj : t = j₀
          · subst htj; simp [hti]
          · simp [hti, htj]
      have hx2 : ∀ (M : Fin n → Fin n → ZMod 2),
          (∑ i : Fin n, ∑ j : Fin n, if i < j then zmod2ToZMod8 (M i j * x i * x j) else 0) =
            zmod2ToZMod8 (M i₀ j₀) := by
        intro M
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [hij₀, hx]
          · intro j _ hjne
            split_ifs with hij
            · simp [hx j, hjne, ne_of_gt hij]
            · rfl
          · intro hm; exact absurd (Finset.mem_univ j₀) hm
        · intro i _ hine
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hij
          · by_cases hij0 : i = j₀
            · subst hij0
              simp [hx j, ne_of_gt (lt_trans hij₀ hij), ne_of_gt hij]
            · simp [hx i, hine, hij0]
          · rfl
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      have hx2_4 : (∑ i : Fin n, ∑ j : Fin n,
          if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0) =
            4 * zmod2ToZMod8 (c₂ i₀ j₀) := by
        have hpull : (∑ i : Fin n, ∑ j : Fin n,
            if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0) =
            4 * (∑ i : Fin n, ∑ j : Fin n,
              if i < j then zmod2ToZMod8 (c₂ i j * x i * x j) else 0) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hpull, hx2 c₂]
      have hx3 : ∀ (U : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)),
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i < j ∧ j < k then zmod2ToZMod8 (U i j k * x i * x j * x k) else 0) = 0 := by
        intro U
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hijk
        · by_cases hi : i = i₀ ∨ i = j₀
          · by_cases hj : j = i₀ ∨ j = j₀
            · by_cases hk : k = i₀ ∨ k = j₀
              · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
                  rcases hk with rfl | rfl <;> omega
              · simp [hx k, hk]
            · simp [hx j, hj]
          · simp [hx i, hi]
        · rfl
      have hxy := h x
      simp only [weightedPhasePoly_apply, hL', hc1, zero_mul, Finset.sum_const_zero, zero_add,
        hx2, hx2_4, hx3, mul_zero, add_zero] at hxy
      have hsub : (∑ i : Fin n, zmod2ToZMod8 (L' i * x i)) + 2 * zmod2ToZMod8 (Q i₀ j₀) -
          ((∑ i : Fin n, zmod2ToZMod8 (L' i * x i)) + 2 * zmod2ToZMod8 (Q' i₀ j₀)) =
          2 * zmod2ToZMod8 (Q i₀ j₀) - 2 * zmod2ToZMod8 (Q' i₀ j₀) := by ring
      rw [hsub] at hxy
      exact zmod8_quad_eq_of_cliff (Q i₀ j₀) (Q' i₀ j₀) (c₂ i₀ j₀) hxy
    have hQ' : ∀ i j, i < j → Q i j = Q' i j := fun i j hij ↦ (hQ i j hij).1
    have hc2 : ∀ i j, i < j → 4 * zmod2ToZMod8 (c₂ i j) = 0 := fun i j hij ↦ (hQ i j hij).2
    have hT : ∀ i j k, i < j → j < k → T i j k = T' i j k := by
      intro i₀ j₀ k₀ hij₀ hjk₀
      have hik₀ : i₀ < k₀ := lt_trans hij₀ hjk₀
      let x : Fin n → ZMod 2 := Pi.single i₀ 1 + Pi.single j₀ 1 + Pi.single k₀ 1
      have hx : ∀ t : Fin n, x t = if t = i₀ ∨ t = j₀ ∨ t = k₀ then 1 else 0 := by
        intro t
        simp only [x, Pi.add_apply]
        by_cases hti : t = i₀
        · subst hti
          simp [Pi.single_eq_of_ne (ne_of_lt hij₀), Pi.single_eq_of_ne (ne_of_lt hik₀)]
        · by_cases htj : t = j₀
          · subst htj; simp [hti, Pi.single_eq_of_ne (ne_of_lt hjk₀)]
          · by_cases htk : t = k₀
            · subst htk; simp [hti, htj]
            · simp [hti, htj, htk]
      have hx3 : ∀ (U : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)),
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i < j ∧ j < k then zmod2ToZMod8 (U i j k * x i * x j * x k) else 0) =
            zmod2ToZMod8 (U i₀ j₀ k₀) := by
        intro U
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · rw [Finset.sum_eq_single k₀]
            · simp [hij₀, hjk₀, hx]
            · intro k _ hkne
              split_ifs with hijk
              · simp [hx k, ne_of_gt (lt_trans hijk.1 hijk.2), ne_of_gt hijk.2, hkne]
              · rfl
            · intro hm; exact absurd (Finset.mem_univ k₀) hm
          · intro j _ hjne
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            split_ifs with hijk
            · by_cases hj3 : j = k₀
              · subst hj3
                simp [hx k, ne_of_gt (lt_trans hijk.1 hijk.2),
                  ne_of_gt (lt_trans hjk₀ hijk.2), ne_of_gt hijk.2]
              · simp [hx j, ne_of_gt hijk.1, hjne, hj3]
            · rfl
          · intro hm; exact absurd (Finset.mem_univ j₀) hm
        · intro i _ hine
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          split_ifs with hijk
          · by_cases hi : i = i₀ ∨ i = j₀ ∨ i = k₀
            · by_cases hj : j = i₀ ∨ j = j₀ ∨ j = k₀
              · by_cases hk : k = i₀ ∨ k = j₀ ∨ k = k₀
                · rcases hi with rfl | rfl | rfl
                  · exact absurd rfl hine
                  · rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> omega
                  · rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> omega
                · simp [hx k, hk]
              · simp [hx j, hj]
            · simp [hx i, hi]
          · rfl
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      have hxyz := h x
      have hc2_zero : (∑ i : Fin n, ∑ j : Fin n,
          if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · rw [mul_assoc, zmod2ToZMod8_mul, ← mul_assoc, hc2 i j hij, zero_mul]
        · rfl
      have hQsum : (∑ i : Fin n, ∑ j : Fin n,
            if i < j then zmod2ToZMod8 (Q i j * x i * x j) else 0) =
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j then zmod2ToZMod8 (Q' i j * x i * x j) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hij
        · rw [hQ' i j hij]
        · rfl
      simp only [weightedPhasePoly_apply, hL', hc1, zero_mul, Finset.sum_const_zero,
        hc2_zero, hQsum, hx3, add_zero] at hxyz
      have hsub : (∑ i : Fin n, zmod2ToZMod8 (L' i * x i)) +
          2 * (∑ i : Fin n, ∑ j : Fin n,
            if i < j then zmod2ToZMod8 (Q' i j * x i * x j) else 0) +
          4 * zmod2ToZMod8 (T i₀ j₀ k₀) -
          ((∑ i : Fin n, zmod2ToZMod8 (L' i * x i)) +
          2 * (∑ i : Fin n, ∑ j : Fin n,
            if i < j then zmod2ToZMod8 (Q' i j * x i * x j) else 0) +
          4 * zmod2ToZMod8 (T' i₀ j₀ k₀)) =
          4 * zmod2ToZMod8 (T i₀ j₀ k₀) - 4 * zmod2ToZMod8 (T' i₀ j₀ k₀) := by ring
      rw [hsub] at hxyz
      exact zmod8_cubic_eq_of_zero (T i₀ j₀ k₀) (T' i₀ j₀ k₀) hxyz
    exact ⟨hL', hQ', hT⟩
  · rintro ⟨hL, hQ, hT⟩
    have heq : weightedPhasePoly L Q T = weightedPhasePoly L' Q' T' := by
      funext x
      simp only [weightedPhasePoly_apply]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [hL i]
        · congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hij
          · rw [hQ i j hij]
          · rfl
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hijk
        · rw [hT i j k hijk.1 hijk.2]
        · rfl
    rw [heq]
    exact cliffordPhaseEquiv_refl _

/-- Two gate synthesis matrices `A` and `A'` yield diagonal-Clifford-equivalent phase operators
if and only if they have the same signature tensor (`main.tex` §§2–3). -/
theorem gateSynthPhase_cliffordEquiv_iff_sigTensor_eq {r r' n : ℕ}
    (A : Matrix (Fin r) (Fin n) (ZMod 2)) (A' : Matrix (Fin r') (Fin n) (ZMod 2)) :
    CliffordPhaseEquiv (gateSynthPhase A) (gateSynthPhase A') ↔ sigTensor A = sigTensor A' := by
  have hA := gateSynthPhase_cliffordEquiv_weightedPhasePoly A
  have hA' := gateSynthPhase_cliffordEquiv_weightedPhasePoly A'
  have hiff : CliffordPhaseEquiv (gateSynthPhase A) (gateSynthPhase A') ↔
      CliffordPhaseEquiv
        (weightedPhasePoly (fun i ↦ sigTensor A i i i) (fun i j ↦ sigTensor A i i j) (sigTensor A))
        (weightedPhasePoly (fun i ↦ sigTensor A' i i i) (fun i j ↦ sigTensor A' i i j)
          (sigTensor A')) :=
    ⟨fun h ↦ cliffordPhaseEquiv_trans (cliffordPhaseEquiv_symm hA) (cliffordPhaseEquiv_trans h hA'),
     fun h ↦ cliffordPhaseEquiv_trans hA (cliffordPhaseEquiv_trans h (cliffordPhaseEquiv_symm hA'))⟩
  rw [hiff, weightedPhasePoly_cliffordEquiv_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext i j k
    have hsymA := sigTensor_swap12 A
    have hsymA2 := sigTensor_swap23 A
    have hsymA' := sigTensor_swap12 A'
    have hsymA'2 := sigTensor_swap23 A'
    have hpair : ∀ a b, sigTensor A a a b = sigTensor A' a a b := by
      intro a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact h2 a b hab
      · exact h1 a
      · rw [sigTensor_pair, sigTensor_pair]
        have hcomm : ∀ {m} (M : Matrix (Fin m) (Fin n) (ZMod 2)),
            (∑ q : Fin m, M q a * M q b) = ∑ q : Fin m, M q b * M q a := fun M ↦
          Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
        rw [hcomm A, hcomm A', ← sigTensor_pair, ← sigTensor_pair]
        exact h2 b a hba
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact h3 i j k hij hjk
      · rw [hsymA, hsymA2, hsymA', hsymA'2]; exact hpair j i
      · rcases lt_trichotomy i k with hik | rfl | hki
        · rw [hsymA2, hsymA'2]; exact h3 i k j hik hkj
        · rw [hsymA2, hsymA'2]; exact hpair i j
        · rw [hsymA2, hsymA, hsymA'2, hsymA']; exact h3 k i j hki hij
    · exact hpair i k
    · rcases lt_trichotomy i k with hik | rfl | hki
      · rw [hsymA, hsymA']; exact h3 j i k hji hik
      · rw [hsymA2, hsymA'2]; exact hpair i j
      · rcases lt_trichotomy j k with hjk | rfl | hkj
        · rw [hsymA, hsymA2, hsymA', hsymA'2]; exact h3 j k i hjk hki
        · rw [hsymA, hsymA2, hsymA', hsymA'2]; exact hpair j i
        · rw [hsymA, hsymA2, hsymA, hsymA', hsymA'2, hsymA']; exact h3 k j i hkj hji
  · intro heq
    rw [heq]
    exact ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-! ### `CS` (3 `T`), `CCZ` (7 `T`), Pure Cubic Action, and Hadamard Conjugation (`main.tex` §2) -/

/-- Exact 3-`T`/`T†` realization of the `CS` phase `2 a b` (`main.tex` §2). -/
theorem cs_three_t_identity (a b : ZMod 2) :
    zmod2ToZMod8 a + zmod2ToZMod8 b - zmod2ToZMod8 (a + b) = 2 * zmod2ToZMod8 (a * b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Exact 7-`T`/`T†` realization of the `CCZ` phase `4 a b c` (`main.tex` §2). -/
theorem ccz_seven_t_identity (a b c : ZMod 2) :
    zmod2ToZMod8 a + zmod2ToZMod8 b + zmod2ToZMod8 c -
      zmod2ToZMod8 (a + b) - zmod2ToZMod8 (a + c) - zmod2ToZMod8 (b + c) +
      zmod2ToZMod8 (a + b + c) =
    4 * zmod2ToZMod8 (a * b * c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma phaseFactor_four_mul (b : ZMod 2) :
    phaseFactor (4 * zmod2ToZMod8 b) = (-1 : ℂ) ^ b.val := by
  fin_cases b
  · have h0 : (0 : ZMod 2).val = 0 := rfl
    change phaseFactor (4 * zmod2ToZMod8 0) = (-1 : ℂ) ^ (0 : ZMod 2).val
    rw [zmod2ToZMod8_zero, mul_zero, phaseFactor_zero, h0, pow_zero]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    change phaseFactor (4 * zmod2ToZMod8 1) = (-1 : ℂ) ^ (1 : ZMod 2).val
    rw [zmod2ToZMod8_one, mul_one, phaseFactor_four, h1, pow_one]

/-- For a pure cubic phase polynomial `f = 4 f₃`, the phase operator acts as
`U_{4 f₃} |x⟩ = (-1)^{f₃(x)} |x⟩` (`main.tex` §2). -/
theorem phaseUnitary_four_cubic {n : ℕ} (f₃ : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → Bool) :
    unitaryEquiv (phaseUnitary fun y ↦ 4 * zmod2ToZMod8 (f₃ y)) (ket x) =
      ((-1 : ℂ) ^ (f₃ (bitVecEquiv n x)).val) • ket x := by
  rw [phaseUnitary_eval_ket, phaseFactor_four_mul]

/-- Embedding placing a single-qubit gate on target qubit `2` of a 3-qubit register. -/
private def wire2Emb : Fin 1 ↪ Fin 3 :=
  ⟨fun _ ↦ (2 : Fin 3), fun a b _ ↦ Subsingleton.elim a b⟩

/-- Hadamard gate placed on target qubit `2` of a 3-qubit register. -/
noncomputable def targetHadamard3 : Gate 3 :=
  place wire2Emb Gate.hadamard

/-- Exact Hadamard conjugation identity between Toffoli and `CCZ` (`main.tex` §2):
`Toffoli_{ab → c} = (I_a ⊗ I_b ⊗ H_c) · CCZ_{abc} · (I_a ⊗ I_b ⊗ H_c)`. -/
theorem toffoli_eq_hadamard_ccz_hadamard :
    Gate.toffoli = targetHadamard3 * cczGate * targetHadamard3 := by
  apply Subtype.ext
  ext y x
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hH : ∀ a b : Fin 3 → Bool,
      (targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) a b =
        if a 0 = b 0 ∧ a 1 = b 1 then
          (if a 2 && b 2 then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro a b
    rw [targetHadamard3, place_apply]
    have hwire : wire2Emb 0 = (2 : Fin 3) := rfl
    have hcond : (∀ j : Fin 3, (¬ ∃ i : Fin 1, wire2Emb i = j) → a j = b j) ↔
        (a 0 = b 0 ∧ a 1 = b 1) := by
      constructor
      · intro h
        exact ⟨h 0 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide)),
               h 1 (by rintro ⟨i, hi⟩; fin_cases i; exact absurd hi (by decide))⟩
      · rintro ⟨h0, h1⟩ j hj
        fin_cases j
        · exact h0
        · exact h1
        · exact absurd ⟨0, rfl⟩ hj
    simp only [hcond, Gate.hadamard_apply, Function.comp_apply, hwire]
  have hmul : ((targetHadamard3 * cczGate * targetHadamard3 : Gate 3) :
      Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      ∑ z : Fin 3 → Bool,
        (targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
        (if z 0 && z 1 && z 2 then (-1 : ℂ) else 1) *
        (targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, cczGate_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw; simp [hw]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  rw [hmul]
  have htof : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
    have htof_eval : (Gate.toffoli : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
        if y = Function.update x 2 (x 2 ^^ (x 0 && x 1)) then 1 else 0 := by
      unfold Gate.toffoli Gate.ofInvolutive
      rw [Gate.ofPerm_apply]
      rfl
    rw [htof_eval]
    have heq : (y = Function.update x 2 (x 2 ^^ (x 0 && x 1))) ↔
        (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = (x 2 ^^ (x 0 && x 1))) := by
      refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
      · simpa [Function.update] using congrFun h 0
      · simpa [Function.update] using congrFun h 1
      · simpa [Function.update] using congrFun h 2
      · funext i
        fin_cases i
        · simpa [Function.update] using h0
        · simpa [Function.update] using h1
        · simpa [Function.update] using h2
    simp only [heq]
  rw [htof]
  by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
  · rcases h01 with ⟨h0, h1⟩
    let z₀ : Fin 3 → Bool := Function.update x 2 false
    let z₁ : Fin 3 → Bool := Function.update x 2 true
    have hsum2 : (∑ z : Fin 3 → Bool,
        (targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z *
        (if z 0 && z 1 && z 2 then (-1 : ℂ) else 1) *
        (targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z x) =
        ((targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z₀ *
          (if z₀ 0 && z₀ 1 && z₀ 2 then (-1 : ℂ) else 1) *
          (targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z₀ x) +
        ((targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y z₁ *
          (if z₁ 0 && z₁ 1 && z₁ 2 then (-1 : ℂ) else 1) *
          (targetHadamard3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) z₁ x) := by
      have hne : z₀ ≠ z₁ := fun h ↦ by
        have := congrFun h 2
        simp [z₀, z₁] at this
      rw [← Finset.sum_subset (Finset.subset_univ ({z₀, z₁} : Finset (Fin 3 → Bool)))]
      · rw [Finset.sum_pair hne]
      · intro z _ hz
        rw [hH y z, hH z x]
        by_cases hz01 : z 0 = x 0 ∧ z 1 = x 1
        · exfalso
          apply hz
          cases hz2 : z 2
          · refine Finset.mem_insert.mpr (Or.inl ?_)
            funext i
            fin_cases i
            · simpa [z₀] using hz01.1
            · simpa [z₀] using hz01.2
            · simpa [z₀] using hz2
          · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
            funext i
            fin_cases i
            · simpa [z₁] using hz01.1
            · simpa [z₁] using hz01.2
            · simpa [z₁] using hz2
        · simp [hz01]
    rw [hsum2, hH y z₀, hH z₀ x, hH y z₁, hH z₁ x]
    have hz₀_0 : z₀ 0 = x 0 := rfl
    have hz₀_1 : z₀ 1 = x 1 := rfl
    have hz₀_2 : z₀ 2 = false := rfl
    have hz₁_0 : z₁ 0 = x 0 := rfl
    have hz₁_1 : z₁ 1 = x 1 := rfl
    have hz₁_2 : z₁ 2 = true := rfl
    simp only [h0, h1, hz₀_0, hz₀_1, hz₀_2, hz₁_0, hz₁_1, hz₁_2, and_self, ite_true, true_and]
    set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hs2 : s * s = 1 / 2 := hsqrt
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> cases hy2 : y 2 <;>
      simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false, one_mul, mul_one, neg_mul, mul_neg, neg_neg] <;>
      first | (linear_combination -2 * hs2) | (linear_combination 2 * hs2) | ring
  · have h01' : ¬ (y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = (x 2 ^^ (x 0 && x 1))) :=
      fun h ↦ h01 ⟨h.1, h.2.1⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01']
    symm
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [hH y z, hH z x]
    by_cases hyz : y 0 = z 0 ∧ y 1 = z 1
    · have hzx : ¬ (z 0 = x 0 ∧ z 1 = x 1) := fun h ↦
        h01 ⟨hyz.1.trans h.1, hyz.2.trans h.2⟩
      simp [hzx]
    · simp [hyz]

/-! ### Cubic Phase Equivalence via `Alt(T)` (`main.tex` §3, App. A) -/

private lemma zmod8_four_mul_eq_two_c1 (t x : ZMod 2) :
    4 * zmod2ToZMod8 (t * x) =
      2 * ((if t = 1 then (2 : ZMod 4) else 0).val : ZMod 8) * zmod2ToZMod8 x := by
  fin_cases t <;> fin_cases x <;> decide

/-- Any cubic phase polynomial `4 f₃(T)` is diagonal-Clifford-equivalent to `4` times the
strictly cubic polynomial of `Alt(T)` (`main.tex` §3, App. A). -/
theorem cubicPhase_cliffordEquiv_altTensor {n : ℕ}
    (T : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    CliffordPhaseEquiv
      (fun x ↦ 4 * zmod2ToZMod8 (cubicPoly T x))
      (fun x ↦ 4 * zmod2ToZMod8 (strictCubicPoly (altTensor T) x)) := by
  rw [cliffordPhaseEquiv_iff, isDiagonalCliffordPhase_iff]
  let c₁ : Fin n → ZMod 4 := fun i ↦ if T i i i = 1 then 2 else 0
  let c₂ : Fin n → Fin n → ZMod 2 := fun i j ↦
    T i i j + T i j i + T j i i + T j j i + T j i j + T i j j
  refine ⟨0, c₁, c₂, fun x ↦ ?_⟩
  have hcubic : cubicPoly T x =
      (∑ i : Fin n, T i i i * x i) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then c₂ i j * x i * x j else 0) +
      strictCubicPoly (altTensor T) x := by
    simp only [cubicPoly_apply, strictCubicPoly_apply, altTensor_apply]
    have hsplit : ∀ i j k : Fin n,
        T i j k * x i * x j * x k =
          (if i = j ∧ j = k then T i j k * x i else 0) +
          (if i = j ∧ i < k then T i j k * x i * x k else 0) +
          (if i = k ∧ i < j then T i j k * x i * x j else 0) +
          (if j = k ∧ j < i then T i j k * x j * x i else 0) +
          (if i = j ∧ k < i then T i j k * x k * x i else 0) +
          (if i = k ∧ j < i then T i j k * x j * x i else 0) +
          (if j = k ∧ i < j then T i j k * x i * x j else 0) +
          (if i < j ∧ j < k then T i j k * x i * x j * x k else 0) +
          (if i < k ∧ k < j then T i j k * x i * x k * x j else 0) +
          (if j < k ∧ k < i then T i j k * x j * x k * x i else 0) +
          (if j < i ∧ i < k then T i j k * x j * x i * x k else 0) +
          (if k < i ∧ i < j then T i j k * x k * x i * x j else 0) +
          (if k < j ∧ j < i then T i j k * x k * x j * x i else 0) := by
      intro i j k
      rcases lt_trichotomy i j with hij | hij | hji <;>
        rcases lt_trichotomy j k with hjk | hjk | hkj
      · have hik : i < k := lt_trans hij hjk
        simp [hij, hjk, ne_of_lt hij, ne_of_lt hjk, ne_of_lt hik,
          not_lt.mpr (le_of_lt hij), not_lt.mpr (le_of_lt hjk), not_lt.mpr (le_of_lt hik)]
      · subst hjk
        simp [hij, ne_of_lt hij, not_lt.mpr (le_of_lt hij), mul_assoc, zmod2_mul_self]
      · rcases lt_trichotomy i k with hik | hik | hki
        · simp only [hij, hkj, hik, ne_of_lt hij, ne_of_gt hkj, ne_of_lt hik,
            not_lt.mpr (le_of_lt hij), not_lt.mpr (le_of_lt hkj), not_lt.mpr (le_of_lt hik),
            false_and, and_false, and_self, ite_false, ite_true, zero_add, add_zero]
          ring
        · subst hik
          simp only [hij, ne_of_lt hij, ne_of_gt hij, not_lt.mpr (le_of_lt hij),
            lt_irrefl, false_and, and_false, and_self, ite_false, ite_true, zero_add, add_zero]
          have : T i j i * x i * x j * x i = T i j i * (x i * x i) * x j := by ring
          rw [this, zmod2_mul_self]
        · simp only [hij, hkj, hki, ne_of_lt hij, ne_of_gt hkj, ne_of_gt hki,
            not_lt.mpr (le_of_lt hij), not_lt.mpr (le_of_lt hkj), not_lt.mpr (le_of_lt hki),
            false_and, and_false, and_self, ite_false, ite_true, zero_add, add_zero]
          ring
      · subst hij
        simp only [hjk, ne_of_lt hjk, not_lt.mpr (le_of_lt hjk),
          lt_irrefl, true_and, false_and, and_false, ite_false, ite_true, zero_add, add_zero]
        have : T i i k * x i * x i * x k = T i i k * (x i * x i) * x k := by ring
        rw [this, zmod2_mul_self]
      · subst hij; subst hjk
        simp only [lt_irrefl, true_and, and_false, ite_false, ite_true, add_zero]
        have : T i i i * x i * x i * x i = T i i i * (x i * x i) * x i := by ring
        rw [this, zmod2_mul_self, mul_assoc, zmod2_mul_self]
      · subst hij
        simp only [hkj, ne_of_gt hkj, not_lt.mpr (le_of_lt hkj),
          lt_irrefl, true_and, false_and, and_false, ite_false, ite_true, zero_add, add_zero]
        have : T i i k * x i * x i * x k = T i i k * x k * (x i * x i) := by ring
        rw [this, zmod2_mul_self]
      · rcases lt_trichotomy i k with hik | hik | hki
        · simp only [hji, hjk, hik, ne_of_gt hji, ne_of_lt hjk, ne_of_lt hik,
            not_lt.mpr (le_of_lt hji), not_lt.mpr (le_of_lt hjk), not_lt.mpr (le_of_lt hik),
            false_and, and_false, and_self, ite_false, ite_true, zero_add, add_zero]
          ring
        · subst hik
          simp only [hji, ne_of_gt hji, ne_of_lt hji, not_lt.mpr (le_of_lt hji),
            lt_irrefl, true_and, false_and, and_false, ite_false, ite_true, zero_add, add_zero]
          have : T i j i * x i * x j * x i = T i j i * x j * (x i * x i) := by ring
          rw [this, zmod2_mul_self]
        · simp only [hji, hjk, hki, ne_of_gt hji, ne_of_lt hjk, ne_of_gt hki,
            not_lt.mpr (le_of_lt hji), not_lt.mpr (le_of_lt hjk), not_lt.mpr (le_of_lt hki),
            false_and, and_false, and_self, ite_false, ite_true, zero_add, add_zero]
          ring
      · subst hjk
        simp only [hji, ne_of_gt hji, not_lt.mpr (le_of_lt hji),
          lt_irrefl, true_and, false_and, and_false, ite_false, ite_true, zero_add, add_zero]
        have : T i j j * x i * x j * x j = T i j j * (x j * x j) * x i := by ring
        rw [this, zmod2_mul_self]
      · have hki : k < i := lt_trans hkj hji
        simp only [hji, hkj, hki, ne_of_gt hji, ne_of_gt hkj, ne_of_gt hki,
          not_lt.mpr (le_of_lt hji), not_lt.mpr (le_of_lt hkj), not_lt.mpr (le_of_lt hki),
          false_and, and_false, and_self, ite_false, ite_true, zero_add, add_zero]
        ring
    trans (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          ((if i = j ∧ j = k then T i j k * x i else 0) +
          (if i = j ∧ i < k then T i j k * x i * x k else 0) +
          (if i = k ∧ i < j then T i j k * x i * x j else 0) +
          (if j = k ∧ j < i then T i j k * x j * x i else 0) +
          (if i = j ∧ k < i then T i j k * x k * x i else 0) +
          (if i = k ∧ j < i then T i j k * x j * x i else 0) +
          (if j = k ∧ i < j then T i j k * x i * x j else 0) +
          (if i < j ∧ j < k then T i j k * x i * x j * x k else 0) +
          (if i < k ∧ k < j then T i j k * x i * x k * x j else 0) +
          (if j < k ∧ k < i then T i j k * x j * x k * x i else 0) +
          (if j < i ∧ i < k then T i j k * x j * x i * x k else 0) +
          (if k < i ∧ i < j then T i j k * x k * x i * x j else 0) +
          (if k < j ∧ j < i then T i j k * x k * x j * x i else 0)))
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ hsplit i j k
    simp only [Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j ∧ j = k then T i j k * x i else 0) = ∑ i : Fin n, T i i i * x i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hq1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j ∧ i < k then T i j k * x i * x k else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then T i i j * x i * x j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hq2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = k ∧ i < j then T i j k * x i * x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then T i j i * x i * x j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hq3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if j = k ∧ j < i then T i j k * x j * x i else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then T j i i * x i * x j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hq4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = j ∧ k < i then T i j k * x k * x i else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then T j j i * x i * x j else 0 := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i = j ∧ k < i then T i j k * x k * x i else 0) =
          ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
            if i = j ∧ k < i then T i j k * x k * x i else 0 := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              if i = j ∧ k < i then T i j k * x k * x i else 0)
              = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
                  if i = j ∧ k < i then T i j k * x k * x i else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                  if i = j ∧ k < i then T i j k * x k * x i else 0 := Finset.sum_comm
          _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
                  if i = j ∧ k < i then T i j k * x k * x i else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have hq5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i = k ∧ j < i then T i j k * x j * x i else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then T j i j * x i * x j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have hq6 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if j = k ∧ i < j then T i j k * x i * x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then T i j j * x i * x j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hc_ikj : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < k ∧ k < j then T i j k * x i * x k * x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T i k j * x i * x j * x k else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hc_jki : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if j < k ∧ k < i then T i j k * x j * x k * x i else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T k i j * x i * x j * x k else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hc_jik : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if j < i ∧ i < k then T i j k * x j * x i * x k else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T j i k * x i * x j * x k else 0 :=
      Finset.sum_comm
    have hc_kij : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if k < i ∧ i < j then T i j k * x k * x i * x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T j k i * x i * x j * x k else 0 := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if k < i ∧ i < j then T i j k * x k * x i * x j else 0) =
          ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            if k < i ∧ i < j then T i j k * x k * x i * x j else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
    have hc_kji : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if k < j ∧ j < i then T i j k * x k * x j * x i else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T k j i * x i * x j * x k else 0 := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if k < j ∧ j < i then T i j k * x k * x j * x i else 0) =
          ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
            if k < j ∧ j < i then T i j k * x k * x j * x i else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hdiag, hq1, hq2, hq3, hq4, hq5, hq6, hc_ikj, hc_jki, hc_jik, hc_kij, hc_kji]
    have hqsum : (∑ i : Fin n, ∑ j : Fin n, if i < j then T i i j * x i * x j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then T i j i * x i * x j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then T j i i * x i * x j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then T j j i * x i * x j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then T j i j * x i * x j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then T i j j * x i * x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then c₂ i j * x i * x j else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · simp only [c₂]; ring
      · simp
    have hcsum : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T i j k * x i * x j * x k else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T i k j * x i * x j * x k else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T k i j * x i * x j * x k else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T j i k * x i * x j * x k else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T j k i * x i * x j * x k else 0) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then T k j i * x i * x j * x k else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then
            (T i j k + T i k j + T j k i + T j i k + T k i j + T k j i) * x i * x j * x k
          else 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · ring
      · simp
    linear_combination hqsum + hcsum
  rw [hcubic, zmod8_four_add, zmod8_four_add]
  have hcancel : ∀ a b c : ZMod 8, a + b + c - c = a + b := fun a b c ↦ by ring
  rw [hcancel, zero_add]
  have h4lin : 4 * zmod2ToZMod8 (∑ i : Fin n, T i i i * x i) =
      ∑ i : Fin n, 2 * ((c₁ i).val : ZMod 8) * zmod2ToZMod8 (x i) := by
    rw [← zmod8_four_sum_eq_four_parity, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ zmod8_four_mul_eq_two_c1 (T i i i) (x i)
  have h4quad : 4 * zmod2ToZMod8 (∑ i : Fin n, ∑ j : Fin n,
      if i < j then c₂ i j * x i * x j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then 4 * zmod2ToZMod8 (c₂ i j * x i * x j) else 0 := by
    rw [← zmod8_four_sum_eq_four_parity, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← zmod8_four_sum_eq_four_parity, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [h4lin, h4quad]

/-- Two pure cubic phase operators `U_{4 f₃(T)}` and `U_{4 f₃(T')}` are
diagonal-Clifford-equivalent if and only if `Alt(T) = Alt(T')` (`main.tex` §3, App. A). -/
theorem cubicPhase_cliffordEquiv_iff_altTensor_eq {n : ℕ}
    (T T' : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)) :
    CliffordPhaseEquiv
      (fun x ↦ 4 * zmod2ToZMod8 (cubicPoly T x))
      (fun x ↦ 4 * zmod2ToZMod8 (cubicPoly T' x)) ↔
      altTensor T = altTensor T' := by
  have hT := cubicPhase_cliffordEquiv_altTensor T
  have hT' := cubicPhase_cliffordEquiv_altTensor T'
  have hstrict : ∀ (S : Tensor (ZMod 2) (Fin n) (Fin n) (Fin n)),
      (fun x ↦ 4 * zmod2ToZMod8 (strictCubicPoly S x)) = weightedPhasePoly 0 0 S := by
    intro S
    funext x
    simp only [weightedPhasePoly_apply, strictCubicPoly_apply, Pi.zero_apply, zero_mul,
      zmod2ToZMod8_zero, ite_self, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
    rw [← zmod8_four_sum_eq_four_parity, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← zmod8_four_sum_eq_four_parity, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← zmod8_four_sum_eq_four_parity, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have hiff : CliffordPhaseEquiv
      (fun x ↦ 4 * zmod2ToZMod8 (cubicPoly T x))
      (fun x ↦ 4 * zmod2ToZMod8 (cubicPoly T' x)) ↔
      CliffordPhaseEquiv (weightedPhasePoly 0 0 (altTensor T))
        (weightedPhasePoly 0 0 (altTensor T')) := by
    rw [← hstrict (altTensor T), ← hstrict (altTensor T')]
    exact
      ⟨fun h ↦ cliffordPhaseEquiv_trans (cliffordPhaseEquiv_symm hT)
        (cliffordPhaseEquiv_trans h hT'),
       fun h ↦ cliffordPhaseEquiv_trans hT
        (cliffordPhaseEquiv_trans h (cliffordPhaseEquiv_symm hT'))⟩
  rw [hiff, weightedPhasePoly_cliffordEquiv_iff]
  constructor
  · rintro ⟨_, _, h3⟩
    have hA := altTensor_isAltTensor T
    have hA' := altTensor_isAltTensor T'
    funext i j k
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact h3 i j k hij hjk
      · rw [hA.diag23, hA'.diag23]
      · rcases lt_trichotomy i k with hik | rfl | hki
        · rw [hA.swap23, hA'.swap23]; exact h3 i k j hik hkj
        · rw [hA.diag13, hA'.diag13]
        · rw [hA.swap23, hA.swap12, hA'.swap23, hA'.swap12]; exact h3 k i j hki hij
    · rw [hA.diag12, hA'.diag12]
    · rcases lt_trichotomy i k with hik | rfl | hki
      · rw [hA.swap12, hA'.swap12]; exact h3 j i k hji hik
      · rw [hA.diag13, hA'.diag13]
      · rcases lt_trichotomy j k with hjk | rfl | hkj
        · rw [hA.swap12, hA.swap23, hA'.swap12, hA'.swap23]; exact h3 j k i hjk hki
        · rw [hA.diag23, hA'.diag23]
        · rw [hA.swap13, hA'.swap13]; exact h3 k j i hkj hji
  · intro heq
    rw [heq]
    exact ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

end Papers.arxiv_2602_15285
