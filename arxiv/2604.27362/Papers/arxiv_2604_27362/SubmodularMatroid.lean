module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "A note on the parameter
   $\ell$ in Buchbinder--Feldman's deterministic submodular matroid algorithm",
   arXiv:2604.27362, https://arxiv.org/abs/2604.27362. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27362.Defs
public import Papers.arxiv_2604_27362.PolyaSzego
public import Papers.arxiv_2604_27362.SharpBound
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import TauCeti.Order.Lattice.Submodular

import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buchbinder--Feldman Proposition 1.1 and Propositions 2 & 5 (`arXiv:2604.27362`, §§1--4)

This module proves Buchbinder--Feldman's idealized non-oblivious local search guarantee
(`\eqref{eq:bf-guarantee}`, [BF24, Proposition 1.1]) unconditionally under standard Lean axioms
using `Mathlib`'s `Matroid`, `CslibFrontier`'s `IsSubmodular`, and `PaperLib`'s Brualdi basis
exchange bijection (`PaperLib.Combinatorics.Matroid.BasisExchange`), and deduces Propositions 2
and 5 of Shisheng Li's note (`arXiv:2604.27362`).

## Main results

- `Papers.arxiv_2604_27362.isSubmodular_iff_tauCeti`: equivalence between
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and `TauCeti.IsSubmodular` on `Finset α → ℝ`.
- `Papers.arxiv_2604_27362.exists_bfLocalOpt`: every finite matroid admits a locally optimal
  $\ell$-bucket base partition for `bfPotential f` whenever $\ell \ge 1$.
- `Papers.arxiv_2604_27362.bf_localOpt_guarantee`: **Equation (1)** (`\eqref{eq:bf-guarantee}`,
  [BF24, Proposition 1.1]): for any monotone submodular $f$ and locally optimal base partition $P$,
  $f(S_{[\ell]}) \ge (1 - (1 + 1/\ell)^{-\ell}) \cdot f(\mathrm{OPT}) +
  (1 + 1/\ell)^{-\ell} \cdot f(\emptyset)$.
- `Papers.arxiv_2604_27362.prop_ps`, `Papers.arxiv_2604_27362.exists_prop_ps`:
  **Proposition 2** (`\label{prop:ps}`, `main.tex:288-300`).
- `Papers.arxiv_2604_27362.prop_sharp_guarantee`, `Papers.arxiv_2604_27362.exists_prop_sharp`,
  `Papers.arxiv_2604_27362.ellStar_le_iff_bf_guarantee`:
  **Proposition 5** (`\label{prop:sharp}`, `main.tex:394-412`), paired with the real/integer
  asymptotic estimates in `Papers.arxiv_2604_27362.SharpBound`.
- `Papers.arxiv_2604_27362.nonvacuity_submodular_matroid_witness`: unconditional non-degenerate
  joint witness on `Matroid.unif 2 3` with a nonlinear monotone submodular weighted-coverage
  function.
-/

public section

namespace Papers.arxiv_2604_27362

open Cslib.Algorithms.Lean.Submodular (IsSubmodular marginalGain weightedCoverage
  isSubmodular_weightedCoverage monotone_weightedCoverage weightedCoverage_empty)

/-! ## Bridge between `CslibFrontier` and `TauCeti` submodularity -/

/-- `Cslib.Algorithms.Lean.Submodular.IsSubmodular` coincides with `TauCeti.IsSubmodular` on
`Finset α → ℝ`. -/
theorem isSubmodular_iff_tauCeti {α : Type*} [DecidableEq α] {f : Finset α → ℝ} :
    IsSubmodular f ↔ TauCeti.IsSubmodular f := by
  rw [TauCeti.isSubmodular_def]
  rfl

/-! ## Existence of a locally optimal $\ell$-bucket base partition -/

section Existence

variable {α : Type*} [DecidableEq α]

/-- Every finite matroid `M` admits a locally optimal $\ell$-bucket base partition for any
objective `f : Finset α → ℝ` and any $\ell \ge 1$. -/
theorem exists_bfLocalOpt {M : Matroid α} [M.Finite] (f : Finset α → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ P : BasePartition M ℓ, IsBFLocalOpt f P := by
  classical
  have hfin_E : M.E.Finite := M.ground_finite
  let Efin : Finset α := hfin_E.toFinset
  have hfin_BP : Finite (BasePartition M ℓ) := by
    let emb : BasePartition M ℓ → (Fin ℓ → {s : Finset α // s ∈ Efin.powerset}) :=
      fun P i ↦ ⟨P.bucket i, Finset.mem_powerset.mpr fun x hx ↦
        hfin_E.mem_toFinset.mpr (P.isBase_total.subset_ground (P.bucket_subset_total i hx))⟩
    have hinj : Function.Injective emb := by
      intro P Q hPQ
      ext i x
      have hi := congr_arg Subtype.val (congr_fun hPQ i)
      exact Finset.ext_iff.mp hi x
    exact Finite.of_injective emb hinj
  have hne_BP : Nonempty (BasePartition M ℓ) := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBfin : B.Finite := M.set_finite B hB.subset_ground
    let i0 : Fin ℓ := ⟨0, hℓ⟩
    refine ⟨{
      bucket := fun i ↦ if i = i0 then hBfin.toFinset else ∅
      pairwise_disjoint := by
        intro i j hij
        by_cases hi : i = i0
        · simp only [hi, show j ≠ i0 from fun hj ↦ hij (hi.trans hj.symm), ↓reduceIte]
          exact Finset.disjoint_empty_right _
        · simp only [hi, ↓reduceIte]
          exact Finset.disjoint_empty_left _
      isBase_union := by
        have hunion :
            (Finset.univ.biUnion (fun i : Fin ℓ ↦ if i = i0 then hBfin.toFinset else ∅)) =
              hBfin.toFinset := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi⟩
            split_ifs at hi with h
            · exact hi
            · exact absurd hi (Finset.notMem_empty x)
          · intro hx
            exact ⟨i0, by simp [hx]⟩
        rw [hunion, Set.Finite.coe_toFinset]
        exact hB
    }⟩
  obtain ⟨P, hPmax⟩ := Finite.exists_max (bfPotential f : BasePartition M ℓ → ℝ)
  exact ⟨P, isBFLocalOpt_iff.mpr fun j u hu k v hv hbase ↦ hPmax (P.swap hu k hv hbase)⟩

end Existence

/-! ## Proof of Buchbinder--Feldman [BF24, Proposition 1.1] (`\eqref{eq:bf-guarantee}`) -/

section BFGuarantee

variable {α : Type*} [DecidableEq α]

private lemma sum_drop_le_diff_of_disjoint {f : Finset α → ℝ} (hf : IsSubmodular f)
    {T U : Finset α} (hdisj : Disjoint T U) :
    ∑ u ∈ U, (f (T ∪ U) - f ((T ∪ U).erase u)) ≤ f (T ∪ U) - f T := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hdisj' : Disjoint T U :=
      Finset.disjoint_of_subset_right (Finset.subset_insert a U) hdisj
    have haT : a ∉ T := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self a U)
    have haTU : a ∉ T ∪ U := by
      rw [Finset.mem_union]
      push Not
      exact ⟨haT, ha⟩
    have hunion : T ∪ insert a U = insert a (T ∪ U) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [Finset.sum_insert ha, hunion]
    have herase_a : (insert a (T ∪ U)).erase a = T ∪ U := Finset.erase_insert haTU
    rw [herase_a]
    have hstep :
        ∑ u ∈ U, (f (insert a (T ∪ U)) - f ((insert a (T ∪ U)).erase u)) ≤
          ∑ u ∈ U, (f (T ∪ U) - f ((T ∪ U).erase u)) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have huTU : u ∈ T ∪ U := Finset.mem_union_right T hu
      have hsub : (T ∪ U).erase u ⊆ (insert a (T ∪ U)).erase u :=
        Finset.erase_subset_erase u (Finset.subset_insert a (T ∪ U))
      have hunot : u ∉ (insert a (T ∪ U)).erase u := Finset.notMem_erase u _
      have hmg := hf.marginalGain_le u hsub hunot
      have h1 : insert u ((T ∪ U).erase u) = T ∪ U := Finset.insert_erase huTU
      have h2 : insert u ((insert a (T ∪ U)).erase u) = insert a (T ∪ U) :=
        Finset.insert_erase (Finset.mem_insert_of_mem huTU)
      simpa [marginalGain, h1, h2] using hmg
    linarith [ih hdisj']

private lemma bfWeight_recurrence {ℓ b : ℕ} (hb1 : 1 ≤ b) (hb2 : b < ℓ) :
    ((ℓ : ℝ) + 1) * (b : ℝ) * bfWeight ℓ b =
      (ℓ : ℝ) * ((ℓ - b : ℕ) : ℝ) * bfWeight ℓ (b + 1) := by
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (Nat.zero_lt_one) (le_trans hb1 (le_of_lt hb2))
  have hb_le : b ≤ ℓ := le_of_lt hb2
  have hb1_le : b + 1 ≤ ℓ := hb2
  rw [bfWeight_of_mem_Icc hb1 hb_le, bfWeight_of_mem_Icc (Nat.le_add_left 1 b) hb1_le,
    Nat.add_sub_cancel]
  have hchoose_nat : (ℓ - 1).choose b * b = (ℓ - 1).choose (b - 1) * (ℓ - b) := by
    have h := Nat.choose_succ_right_eq (ℓ - 1) (b - 1)
    have hb_eq : b - 1 + 1 = b := Nat.sub_add_cancel hb1
    have hsub_eq : ℓ - 1 - (b - 1) = ℓ - b := by omega
    rw [hb_eq, hsub_eq] at h
    exact h
  have hchoose : (((ℓ - 1).choose b : ℕ) : ℝ) * (b : ℝ) =
      (((ℓ - 1).choose (b - 1) : ℕ) : ℝ) * ((ℓ - b : ℕ) : ℝ) := by
    exact_mod_cast hchoose_nat
  have hc1_pos : (0 : ℝ) < ((ℓ - 1).choose (b - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : b - 1 ≤ ℓ - 1)
  have hc2_pos : (0 : ℝ) < ((ℓ - 1).choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : b ≤ ℓ - 1)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hℓpos
  have hpow : (1 + 1 / (ℓ : ℝ)) ^ b = (1 + 1 / (ℓ : ℝ)) ^ (b - 1) * (1 + 1 / (ℓ : ℝ)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ]
  rw [hpow]
  have h1ℓ : 1 + 1 / (ℓ : ℝ) = ((ℓ : ℝ) + 1) / (ℓ : ℝ) := by
    field_simp
  rw [h1ℓ]
  have hc1_ne : ((ℓ - 1).choose (b - 1) : ℝ) ≠ 0 := ne_of_gt hc1_pos
  have hc2_ne : ((ℓ - 1).choose b : ℝ) ≠ 0 := ne_of_gt hc2_pos
  field_simp
  nlinarith [hchoose]

private lemma sum_card_mul_bfWeight {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card =
      (ℓ : ℝ) * ((1 + 1 / (ℓ : ℝ)) ^ ℓ - 1) := by
  have hpart :
      ∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card =
        ∑ b ∈ Finset.range (ℓ + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard b,
            (A.card : ℝ) * bfWeight ℓ A.card := by
    have hbi :
        (Finset.univ : Finset (Finset (Fin ℓ))) =
          (Finset.range (ℓ + 1)).biUnion
            (fun b ↦ (Finset.univ : Finset (Fin ℓ)).powersetCard b) := by
      ext A
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨A.card, Nat.lt_succ_of_le (by simpa using A.card_le_univ), rfl⟩
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    intro b₁ _ b₂ _ hne
    change Disjoint ((Finset.univ : Finset (Fin ℓ)).powersetCard b₁)
      ((Finset.univ : Finset (Fin ℓ)).powersetCard b₂)
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have h1 := (Finset.mem_powersetCard.mp hA1).2
    have h2 := (Finset.mem_powersetCard.mp hA2).2
    exact hne (h1.symm.trans h2)
  rw [hpart]
  have hinner : ∀ b ∈ Finset.range (ℓ + 1),
      ∑ A ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard b, (A.card : ℝ) * bfWeight ℓ A.card =
        (ℓ.choose b : ℝ) * ((b : ℝ) * bfWeight ℓ b) := by
    intro b _
    have hconst : ∀ A ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard b,
        (A.card : ℝ) * bfWeight ℓ A.card = (b : ℝ) * bfWeight ℓ b := by
      intro A hA
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hterm : ∀ k ∈ Finset.range ℓ,
      (ℓ.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * bfWeight ℓ (k + 1)) =
        (1 + 1 / (ℓ : ℝ)) ^ k := by
    intro k hk
    have hk_lt : k < ℓ := Finset.mem_range.mp hk
    have hk1_le : k + 1 ≤ ℓ := hk_lt
    rw [bfWeight_of_mem_Icc (Nat.succ_pos k) hk1_le]
    simp only [Nat.succ_sub_one]
    have hchoose_nat : ℓ.choose (k + 1) * (k + 1) = ℓ * (ℓ - 1).choose k := by
      have h := Nat.add_one_mul_choose_eq (ℓ - 1) k
      have hℓ_eq : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
      rw [hℓ_eq] at h
      exact h.symm
    have hchoose : (ℓ.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (ℓ : ℝ) * ((ℓ - 1).choose k : ℝ) := by
      exact_mod_cast hchoose_nat
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ
    have hcpos : (0 : ℝ) < ((ℓ - 1).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ ℓ - 1)
    have hne : (ℓ : ℝ) * ((ℓ - 1).choose k : ℝ) ≠ 0 := ne_of_gt (mul_pos hℓpos hcpos)
    calc
      (ℓ.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) *
          (((ℓ : ℝ) * ((ℓ - 1).choose k : ℝ))⁻¹ * (1 + 1 / (ℓ : ℝ)) ^ k))
        = ((ℓ.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            (((ℓ : ℝ) * ((ℓ - 1).choose k : ℝ))⁻¹ * (1 + 1 / (ℓ : ℝ)) ^ k) := by ring
      _ = ((ℓ : ℝ) * ((ℓ - 1).choose k : ℝ)) *
            (((ℓ : ℝ) * ((ℓ - 1).choose k : ℝ))⁻¹ * (1 + 1 / (ℓ : ℝ)) ^ k) := by rw [hchoose]
      _ = (1 + 1 / (ℓ : ℝ)) ^ k := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hne1 : (1 + 1 / (ℓ : ℝ)) ≠ 1 := by
    intro h
    have : 1 / (ℓ : ℝ) = 0 := by linarith
    exact ne_of_gt (one_div_pos.mpr hℓpos) this
  rw [geom_sum_eq hne1]
  have hden : 1 + 1 / (ℓ : ℝ) - 1 = 1 / (ℓ : ℝ) := by ring
  rw [hden]
  have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
  field_simp

private lemma sum_erase_reindex {ℓ : ℕ} (g : Finset (Fin ℓ) → ℝ) :
    ∑ A : Finset (Fin ℓ), ∑ j ∈ A, bfWeight ℓ A.card * g (A.erase j) =
      ∑ B : Finset (Fin ℓ), ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1) * g B := by
  have hlhs :
      ∑ A : Finset (Fin ℓ), ∑ j ∈ A, bfWeight ℓ A.card * g (A.erase j) =
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin ℓ) × Fin ℓ)).filter (fun p ↦ p.2 ∈ p.1),
          bfWeight ℓ p.1.card * g (p.1.erase p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have hrhs :
      ∑ B : Finset (Fin ℓ), ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1) * g B =
        ∑ q ∈ (Finset.univ : Finset (Finset (Fin ℓ) × Fin ℓ)).filter (fun q ↦ q.2 ∉ q.1),
          bfWeight ℓ (q.1.card + 1) * g q.1 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    congr 1
    have hcard : (Finset.univ.filter (fun j : Fin ℓ ↦ j ∉ B)).card = ℓ - B.card := by
      have hset : Finset.univ.filter (fun j : Fin ℓ ↦ j ∉ B) = Finset.univ \ B := by
        ext j; simp
      rw [hset, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard.symm
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ (p.1.erase p.2, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Finset.notMem_erase p.2 p.1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Prod.mk.inj heq with ⟨her, hj⟩
    ext1
    · rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, her, hj]
    · exact hj
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(insert q.2 q.1, q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_insert_self q.2 q.1
    · ext1
      · exact Finset.erase_insert hq
      · rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hcard : (p.1.erase p.2).card + 1 = p.1.card := by
      rw [Finset.card_erase_of_mem hp]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p.2, hp⟩)
    rw [hcard]

private lemma bf_swap_sub_ge {M : Matroid α} {ℓ : ℕ} {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f)
    (P : BasePartition M ℓ) {j : Fin ℓ} {u : α} (hu : u ∈ P.bucket j)
    (k : Fin ℓ) {v : α} (hv : v = u ∨ v ∉ P.total)
    (hbase : M.IsBase (insert v ((P.total : Set α) \ {u})))
    (A : Finset (Fin ℓ)) :
    (if k ∈ A then f (insert v (P.subsetUnion A)) - f (P.subsetUnion A) else 0) -
      (if j ∈ A then f (P.subsetUnion A) - f ((P.subsetUnion A).erase u) else 0) ≤
    f ((P.swap hu k hv hbase).subsetUnion A) - f (P.subsetUnion A) := by
  rw [P.swap_subsetUnion hu k hv hbase A]
  set S : Finset α := P.subsetUnion A
  by_cases hkA : k ∈ A <;> by_cases hjA : j ∈ A <;> simp only [hkA, hjA, ↓reduceIte]
  · have huS : u ∈ S := P.mem_subsetUnion.mpr ⟨j, hjA, hu⟩
    rcases hv with rfl | hv_not
    · have h1 : insert v (S.erase v) = S := Finset.insert_erase huS
      have h2 : insert v S = S := Finset.insert_eq_of_mem huS
      rw [h1, h2]
      have hle : f (S.erase v) ≤ f S := hmono (Finset.erase_subset v S)
      linarith
    · have hvS : v ∉ S := fun h ↦ hv_not (P.subsetUnion_subset_total A h)
      have hvu : v ≠ u := fun h ↦ hv_not (h ▸ P.bucket_subset_total j hu)
      have hsub := hf S (insert v (S.erase u))
      have hunion : S ∪ insert v (S.erase u) = insert v S := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (hx | rfl | ⟨_, hx⟩)
          · exact Or.inr hx
          · exact Or.inl rfl
          · exact Or.inr hx
        · rintro (rfl | hx)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hx
      have hinter : S ∩ insert v (S.erase u) = S.erase u := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxS, rfl | ⟨hxu, _⟩⟩
          · exact absurd hxS hvS
          · exact ⟨hxu, hxS⟩
        · rintro ⟨hxu, hxS⟩
          exact ⟨hxS, Or.inr ⟨hxu, hxS⟩⟩
      rw [hunion, hinter] at hsub
      linarith
  · linarith
  · linarith
  · linarith

/-- **Buchbinder--Feldman [BF24, Proposition 1.1]** (`\eqref{eq:bf-guarantee}`,
`main.tex:91-95, 184-188`):
Let $f \colon 2^N \to \mathbb{R}$ be monotone submodular on a finite matroid $\mathcal{M}$, and let
$P$ be any locally optimal $\ell$-bucket base partition ($\ell \ge 1$) for the non-oblivious
potential `bfPotential f`. Then for every independent set $\mathrm{OPT}$ of $\mathcal{M}$,
$$f(S_{[\ell]}) \ge \bigl(1 - (1 + 1/\ell)^{-\ell}\bigr) \cdot f(\mathrm{OPT}) +
(1 + 1/\ell)^{-\ell} \cdot f(\emptyset).$$ -/
theorem bf_localOpt_guarantee {M : Matroid α} [M.Finite] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {P : BasePartition M ℓ} (hopt : IsBFLocalOpt f P)
    {OPT : Finset α} (hOPT : M.Indep (OPT : Set α)) :
    (1 - phi ℓ) * f OPT + phi ℓ * f ∅ ≤ f P.total := by
  classical
  -- Step 1: Extend OPT to a base B_opt of M and build Brualdi's bijection π : P.total ≃ B_opt
  obtain ⟨Bopt_set, hBopt_base, hOPT_sub⟩ := hOPT.exists_isBase_superset
  have hBopt_fin : Bopt_set.Finite := M.set_finite Bopt_set hBopt_base.subset_ground
  let Bopt : Finset α := hBopt_fin.toFinset
  have hBopt_coe : (Bopt : Set α) = Bopt_set := hBopt_fin.coe_toFinset
  have hOPT_le : f OPT ≤ f Bopt := by
    apply hmono
    intro x hx
    exact hBopt_fin.mem_toFinset.mpr (hOPT_sub hx)
  have hdiff_fin : ((P.total : Set α) \ Bopt_set).Finite :=
    (P.total.finite_toSet).sdiff
  obtain ⟨φ, hφ_base⟩ := P.isBase_total.exists_exchange_equiv hBopt_base hdiff_fin
  -- Extend φ by the identity on P.total ∩ Bopt to obtain π : α → α bijecting P.total onto Bopt
  let π : α → α := fun u ↦
    if hu : u ∈ (P.total : Set α) \ Bopt_set then (φ ⟨u, hu⟩ : α) else u
  have hπ_mem : ∀ {u}, u ∈ Bopt_set → π u = u := by
    intro u hmem
    have hnot : u ∉ (P.total : Set α) \ Bopt_set := fun h ↦ h.2 hmem
    dsimp only [π]
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hπ_diff : ∀ {u} (hu : u ∈ (P.total : Set α) \ Bopt_set), π u = (φ ⟨u, hu⟩ : α) := by
    intro u hu
    dsimp only [π]
    simp [hu]
  have hπ_prop : ∀ u ∈ P.total,
      (π u = u ∨ π u ∉ P.total) ∧ M.IsBase (insert (π u) ((P.total : Set α) \ {u})) := by
    intro u hu
    by_cases hmem : u ∈ Bopt_set
    · rw [hπ_mem hmem]
      refine ⟨Or.inl rfl, ?_⟩
      have hins' : insert u ((P.total : Set α) \ {u}) = (P.total : Set α) := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hx, _⟩)
          · exact hu
          · exact hx
        · intro hx
          by_cases hxu : x = u
          · exact Or.inl hxu
          · exact Or.inr ⟨hx, hxu⟩
      rw [hins']
      exact P.isBase_total
    · have hdiff : u ∈ (P.total : Set α) \ Bopt_set := ⟨hu, hmem⟩
      rw [hπ_diff hdiff]
      refine ⟨Or.inr ?_, hφ_base ⟨u, hdiff⟩⟩
      exact (φ ⟨u, hdiff⟩).2.2
  have hπ_bij : ∀ (g : α → ℝ), ∑ u ∈ P.total, g (π u) = ∑ v ∈ Bopt, g v := by
    intro g
    refine Finset.sum_bij (fun u _ ↦ π u) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u hu
      by_cases hmem : u ∈ Bopt_set
      · rw [hπ_mem hmem]
        exact hBopt_fin.mem_toFinset.mpr hmem
      · have hdiff : u ∈ (P.total : Set α) \ Bopt_set := ⟨hu, hmem⟩
        rw [hπ_diff hdiff]
        exact hBopt_fin.mem_toFinset.mpr (φ ⟨u, hdiff⟩).2.1
    · intro u₁ hu₁ u₂ hu₂ heq
      by_cases h1 : u₁ ∈ Bopt_set <;> by_cases h2 : u₂ ∈ Bopt_set
      · rw [hπ_mem h1, hπ_mem h2] at heq
        exact heq
      · have hd2 : u₂ ∈ (P.total : Set α) \ Bopt_set := ⟨hu₂, h2⟩
        rw [hπ_mem h1, hπ_diff hd2] at heq
        exact absurd (heq ▸ hu₁) (φ ⟨u₂, hd2⟩).2.2
      · have hd1 : u₁ ∈ (P.total : Set α) \ Bopt_set := ⟨hu₁, h1⟩
        rw [hπ_diff hd1, hπ_mem h2] at heq
        exact absurd (heq.symm ▸ hu₂) (φ ⟨u₁, hd1⟩).2.2
      · have hd1 : u₁ ∈ (P.total : Set α) \ Bopt_set := ⟨hu₁, h1⟩
        have hd2 : u₂ ∈ (P.total : Set α) \ Bopt_set := ⟨hu₂, h2⟩
        rw [hπ_diff hd1, hπ_diff hd2] at heq
        have hsub : φ ⟨u₁, hd1⟩ = φ ⟨u₂, hd2⟩ := Subtype.ext heq
        exact congr_arg Subtype.val (φ.injective hsub)
    · intro v hv
      have hv_set : v ∈ Bopt_set := hBopt_fin.mem_toFinset.mp hv
      by_cases hvP : v ∈ (P.total : Set α)
      · exact ⟨v, hvP, hπ_mem hv_set⟩
      · have hv_diff : v ∈ Bopt_set \ (P.total : Set α) := ⟨hv_set, hvP⟩
        let u := φ.symm ⟨v, hv_diff⟩
        refine ⟨u.1, u.2.1, ?_⟩
        rw [hπ_diff u.2]
        exact congr_arg Subtype.val (φ.apply_symm_apply ⟨v, hv_diff⟩)
  -- Step 2: Apply local optimality for every bucket j, element u ∈ P.bucket j, and target k
  have hsingle : ∀ (k j : Fin ℓ) (u : α) (hu : u ∈ P.bucket j),
      ∑ A : Finset (Fin ℓ),
        (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
            f (P.subsetUnion A)) else 0) ≤
      ∑ A : Finset (Fin ℓ),
        (if j ∈ A then bfWeight ℓ A.card * (f (P.subsetUnion A) -
            f ((P.subsetUnion A).erase u)) else 0) := by
    intro k j u hu
    have hpr := hπ_prop u (P.bucket_subset_total j hu)
    have hloc := isBFLocalOpt_iff.mp hopt j u hu k (π u) hpr.1 hpr.2
    have hsum_le :
        ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
            ((if k ∈ A then f (insert (π u) (P.subsetUnion A)) - f (P.subsetUnion A) else 0) -
             (if j ∈ A then f (P.subsetUnion A) - f ((P.subsetUnion A).erase u) else 0)) ≤
          bfPotential f (P.swap hu k hpr.1 hpr.2) - bfPotential f P := by
      rw [bfPotential_sub]
      refine Finset.sum_le_sum fun A _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (bf_swap_sub_ge hf hmono P hu k hpr.1 hpr.2 A) (bfWeight_nonneg ℓ A.card)
    have h0 :
        ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
            ((if k ∈ A then f (insert (π u) (P.subsetUnion A)) - f (P.subsetUnion A) else 0) -
             (if j ∈ A then f (P.subsetUnion A) - f ((P.subsetUnion A).erase u) else 0)) ≤ 0 :=
      le_trans hsum_le (sub_nonpos.mpr hloc)
    have hsplit :
        ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
            ((if k ∈ A then f (insert (π u) (P.subsetUnion A)) - f (P.subsetUnion A) else 0) -
             (if j ∈ A then f (P.subsetUnion A) - f ((P.subsetUnion A).erase u) else 0)) =
        (∑ A : Finset (Fin ℓ),
          (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
              f (P.subsetUnion A)) else 0)) -
        (∑ A : Finset (Fin ℓ),
          (if j ∈ A then bfWeight ℓ A.card * (f (P.subsetUnion A) -
              f ((P.subsetUnion A).erase u)) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      split_ifs <;> ring
    linarith
  -- Step 3: Sum over all k ∈ Fin ℓ, j ∈ Fin ℓ, and u ∈ P.bucket j
  have hsum_all :
      ∑ k : Fin ℓ, ∑ j : Fin ℓ, ∑ u ∈ P.bucket j,
        ∑ A : Finset (Fin ℓ),
          (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
              f (P.subsetUnion A)) else 0) ≤
      ∑ k : Fin ℓ, ∑ j : Fin ℓ, ∑ u ∈ P.bucket j,
        ∑ A : Finset (Fin ℓ),
          (if j ∈ A then bfWeight ℓ A.card * (f (P.subsetUnion A) -
              f ((P.subsetUnion A).erase u)) else 0) := by
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact Finset.sum_le_sum fun u hu ↦ hsingle k j u hu
  -- Step 4: Lower-bound the LHS using submodularity + monotonicity + Brualdi bijection
  have hlhs_ge :
      ∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card * (f Bopt - f (P.subsetUnion A)) ≤
      ∑ k : Fin ℓ, ∑ j : Fin ℓ, ∑ u ∈ P.bucket j,
        ∑ A : Finset (Fin ℓ),
          (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
              f (P.subsetUnion A)) else 0) := by
    have hdisj_total : ∀ (g : α → ℝ),
        ∑ j : Fin ℓ, ∑ u ∈ P.bucket j, g u = ∑ u ∈ P.total, g u :=
      P.sum_buckets_eq_sum_total
    have hlhs_eq :
        (∑ k : Fin ℓ, ∑ j : Fin ℓ, ∑ u ∈ P.bucket j,
          ∑ A : Finset (Fin ℓ),
            (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
                f (P.subsetUnion A)) else 0)) =
        ∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card *
          (∑ v ∈ Bopt, marginalGain f (P.subsetUnion A) v) := by
      calc
        _ = ∑ k : Fin ℓ, ∑ A : Finset (Fin ℓ),
              ∑ j : Fin ℓ, ∑ u ∈ P.bucket j,
                (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
                    f (P.subsetUnion A)) else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ A : Finset (Fin ℓ), ∑ k : Fin ℓ,
              ∑ u ∈ P.total,
                (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
                    f (P.subsetUnion A)) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            exact hdisj_total _
        _ = ∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card *
              (∑ v ∈ Bopt, marginalGain f (P.subsetUnion A) v) := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            have hinner : ∀ k : Fin ℓ,
                (∑ u ∈ P.total,
                  (if k ∈ A then bfWeight ℓ A.card * (f (insert (π u) (P.subsetUnion A)) -
                      f (P.subsetUnion A)) else 0)) =
                if k ∈ A then bfWeight ℓ A.card * (∑ v ∈ Bopt, marginalGain f (P.subsetUnion A) v)
                else 0 := by
              intro k
              by_cases hk : k ∈ A
              · simp only [hk, ↓reduceIte, ← Finset.mul_sum]
                congr 1
                exact hπ_bij (fun v ↦ f (insert v (P.subsetUnion A)) - f (P.subsetUnion A))
              · simp [hk]
            simp_rw [hinner]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
            congr 1
            have hfilt : (Finset.univ.filter (fun k : Fin ℓ ↦ k ∈ A)).card = A.card := by
              congr 1; ext k; simp
            exact_mod_cast hfilt
    rw [hlhs_eq]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    have hmg := hf.sub_le_sum_marginalGain_full_of_monotone hmono (P.subsetUnion A) Bopt
    exact mul_le_mul_of_nonneg_left hmg (mul_nonneg (Nat.cast_nonneg _) (bfWeight_nonneg ℓ A.card))
  -- Step 5: Upper-bound the RHS using telescoping drop-sums and reindexing
  have hrhs_le :
      (∑ k : Fin ℓ, ∑ j : Fin ℓ, ∑ u ∈ P.bucket j,
        ∑ A : Finset (Fin ℓ),
          (if j ∈ A then bfWeight ℓ A.card * (f (P.subsetUnion A) -
              f ((P.subsetUnion A).erase u)) else 0)) ≤
      (ℓ : ℝ) * ∑ B : Finset (Fin ℓ),
        ((B.card : ℝ) * bfWeight ℓ B.card - ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1)) *
          f (P.subsetUnion B) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ℓ)
    have hreord :
        (∑ j : Fin ℓ, ∑ u ∈ P.bucket j,
          ∑ A : Finset (Fin ℓ),
            (if j ∈ A then bfWeight ℓ A.card * (f (P.subsetUnion A) -
                f ((P.subsetUnion A).erase u)) else 0)) =
        ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
          ∑ j ∈ A, ∑ u ∈ P.bucket j, (f (P.subsetUnion A) - f ((P.subsetUnion A).erase u)) := by
      calc
        _ = ∑ j : Fin ℓ, ∑ A : Finset (Fin ℓ), ∑ u ∈ P.bucket j,
              (if j ∈ A then bfWeight ℓ A.card * (f (P.subsetUnion A) -
                  f ((P.subsetUnion A).erase u)) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ A : Finset (Fin ℓ), ∑ j : Fin ℓ,
              (if j ∈ A then bfWeight ℓ A.card *
                ∑ u ∈ P.bucket j, (f (P.subsetUnion A) - f ((P.subsetUnion A).erase u))
              else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ A
            · simp only [hj, ↓reduceIte, ← Finset.mul_sum]
            · simp [hj]
        _ = ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
              ∑ j ∈ A, ∑ u ∈ P.bucket j, (f (P.subsetUnion A) - f ((P.subsetUnion A).erase u)) := by
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hfilt : Finset.univ.filter (fun j : Fin ℓ ↦ j ∈ A) = A := by ext j; simp
            rw [hfilt]
    rw [hreord]
    have hdrop :
        (∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
          ∑ j ∈ A, ∑ u ∈ P.bucket j, (f (P.subsetUnion A) - f ((P.subsetUnion A).erase u))) ≤
        ∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
          ∑ j ∈ A, (f (P.subsetUnion A) - f (P.subsetUnion (A.erase j))) := by
      refine Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left ?_ (bfWeight_nonneg ℓ A.card)
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have heq := P.subsetUnion_eq_erase_union hj
      have hdisj := P.disjoint_subsetUnion_erase_bucket (A := A) j
      simpa [← heq] using sum_drop_le_diff_of_disjoint hf hdisj
    refine le_trans hdrop (le_of_eq ?_)
    have hsplit :
        (∑ A : Finset (Fin ℓ), bfWeight ℓ A.card *
          ∑ j ∈ A, (f (P.subsetUnion A) - f (P.subsetUnion (A.erase j)))) =
        (∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card * f (P.subsetUnion A)) -
        (∑ A : Finset (Fin ℓ), ∑ j ∈ A, bfWeight ℓ A.card * f (P.subsetUnion (A.erase j))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit, sum_erase_reindex (fun B ↦ f (P.subsetUnion B)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ by ring
  -- Step 6: Combine LHS and RHS and collapse the telescoping sum over B
  have hcomb :
      (∑ B : Finset (Fin ℓ), (B.card : ℝ) * bfWeight ℓ B.card) * f Bopt ≤
      ∑ B : Finset (Fin ℓ),
        (((ℓ : ℝ) + 1) * (B.card : ℝ) * bfWeight ℓ B.card -
          (ℓ : ℝ) * ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1)) * f (P.subsetUnion B) := by
    have hchain := le_trans (le_trans hlhs_ge hsum_all) hrhs_le
    have hlhs_split :
        (∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card * (f Bopt - f (P.subsetUnion A))) =
        (∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card) * f Bopt -
        (∑ A : Finset (Fin ℓ), (A.card : ℝ) * bfWeight ℓ A.card * f (P.subsetUnion A)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ ↦ by ring
    have hrhs_add :
        (ℓ : ℝ) * (∑ B : Finset (Fin ℓ),
          ((B.card : ℝ) * bfWeight ℓ B.card - ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1)) *
            f (P.subsetUnion B)) +
        (∑ B : Finset (Fin ℓ), (B.card : ℝ) * bfWeight ℓ B.card * f (P.subsetUnion B)) =
        ∑ B : Finset (Fin ℓ),
          (((ℓ : ℝ) + 1) * (B.card : ℝ) * bfWeight ℓ B.card -
            (ℓ : ℝ) * ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1)) * f (P.subsetUnion B) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B _ ↦ by ring
    linarith
  -- Evaluate the RHS sum: only B = ∅ and B = Finset.univ survive
  have hrhs_collapse :
      (∑ B : Finset (Fin ℓ),
        (((ℓ : ℝ) + 1) * (B.card : ℝ) * bfWeight ℓ B.card -
          (ℓ : ℝ) * ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1)) * f (P.subsetUnion B)) =
      (ℓ : ℝ) * (1 + 1 / (ℓ : ℝ)) ^ ℓ * f P.total - (ℓ : ℝ) * f ∅ := by
    have hne_pair : (∅ : Finset (Fin ℓ)) ≠ Finset.univ := by
      intro h
      have hcard := congr_arg Finset.card h
      simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hzero : ∀ B : Finset (Fin ℓ), B ≠ ∅ → B ≠ Finset.univ →
        (((ℓ : ℝ) + 1) * (B.card : ℝ) * bfWeight ℓ B.card -
          (ℓ : ℝ) * ((ℓ - B.card : ℕ) : ℝ) * bfWeight ℓ (B.card + 1)) *
            f (P.subsetUnion B) = 0 := by
      intro B hB0 hBu
      have hb1 : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0)
      have hb2 : B.card < ℓ := by
        have hle : B.card ≤ ℓ := by simpa using B.card_le_univ
        have hne : B.card ≠ ℓ := fun hcard ↦ hBu (Finset.eq_univ_of_card B (by simpa using hcard))
        omega
      rw [bfWeight_recurrence hb1 hb2, sub_self, zero_mul]
    rw [Finset.sum_eq_add (∅ : Finset (Fin ℓ)) Finset.univ hne_pair
      (fun B _ h ↦ hzero B h.1 h.2) (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
    have hterm_empty :
        (((ℓ : ℝ) + 1) * ((∅ : Finset (Fin ℓ)).card : ℝ) * bfWeight ℓ (∅ : Finset (Fin ℓ)).card -
          (ℓ : ℝ) * ((ℓ - (∅ : Finset (Fin ℓ)).card : ℕ) : ℝ) *
            bfWeight ℓ ((∅ : Finset (Fin ℓ)).card + 1)) * f (P.subsetUnion ∅) =
        -((ℓ : ℝ) * f ∅) := by
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, Nat.sub_zero, zero_add,
        bfWeight_one hℓ, BasePartition.subsetUnion_empty]
      field_simp
      ring
    have hterm_univ :
        (((ℓ : ℝ) + 1) * ((Finset.univ : Finset (Fin ℓ)).card : ℝ) *
            bfWeight ℓ (Finset.univ : Finset (Fin ℓ)).card -
          (ℓ : ℝ) * ((ℓ - (Finset.univ : Finset (Fin ℓ)).card : ℕ) : ℝ) *
            bfWeight ℓ ((Finset.univ : Finset (Fin ℓ)).card + 1)) * f (P.subsetUnion Finset.univ) =
        (ℓ : ℝ) * (1 + 1 / (ℓ : ℝ)) ^ ℓ * f P.total := by
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.cast_zero, mul_zero,
        bfWeight_self hℓ, BasePartition.subsetUnion_univ]
      have hpow : (1 + 1 / (ℓ : ℝ)) ^ ℓ = (1 + 1 / (ℓ : ℝ)) ^ (ℓ - 1) * (1 + 1 / (ℓ : ℝ)) := by
        calc
          (1 + 1 / (ℓ : ℝ)) ^ ℓ = (1 + 1 / (ℓ : ℝ)) ^ (ℓ - 1 + 1) := by rw [Nat.sub_add_cancel hℓ]
          _ = (1 + 1 / (ℓ : ℝ)) ^ (ℓ - 1) * (1 + 1 / (ℓ : ℝ)) := pow_succ _ _
      rw [hpow]
      field_simp
      ring
    rw [hterm_empty, hterm_univ]
    ring
  rw [sum_card_mul_bfWeight hℓ, hrhs_collapse] at hcomb
  -- Step 7: Divide by ℓ * (1 + 1 / ℓ)^ℓ > 0 and replace f Bopt with f OPT
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ
  have hpow_pos : 0 < (1 + 1 / (ℓ : ℝ)) ^ ℓ := by positivity
  have h1_le_pow : 1 ≤ (1 + 1 / (ℓ : ℝ)) ^ ℓ := one_le_pow₀ (by linarith [one_div_pos.mpr hℓpos])
  have hOPT_step :
      (ℓ : ℝ) * ((1 + 1 / (ℓ : ℝ)) ^ ℓ - 1) * f OPT ≤
      (ℓ : ℝ) * ((1 + 1 / (ℓ : ℝ)) ^ ℓ - 1) * f Bopt :=
    mul_le_mul_of_nonneg_left hOPT_le (mul_nonneg (le_of_lt hℓpos) (sub_nonneg.mpr h1_le_pow))
  have hineq := le_trans hOPT_step hcomb
  have hden_pos : 0 < (ℓ : ℝ) * (1 + 1 / (ℓ : ℝ)) ^ ℓ := mul_pos hℓpos hpow_pos
  have hdiv := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr (le_of_lt hden_pos))
  rw [phi_nat_eq_inv_pow]
  have hlhs_alg :
      ((ℓ : ℝ) * (1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹ *
          ((ℓ : ℝ) * ((1 + 1 / (ℓ : ℝ)) ^ ℓ - 1) * f OPT) =
        (1 - ((1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹) * f OPT := by
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
    have hpne : (1 + 1 / (ℓ : ℝ)) ^ ℓ ≠ 0 := ne_of_gt hpow_pos
    field_simp
  have hrhs_alg :
      ((ℓ : ℝ) * (1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹ *
          ((ℓ : ℝ) * (1 + 1 / (ℓ : ℝ)) ^ ℓ * f P.total - (ℓ : ℝ) * f ∅) =
        f P.total - ((1 + 1 / (ℓ : ℝ)) ^ ℓ)⁻¹ * f ∅ := by
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓpos
    have hpne : (1 + 1 / (ℓ : ℝ)) ^ ℓ ≠ 0 := ne_of_gt hpow_pos
    field_simp
  linarith

/-! ## Proposition 2 and Proposition 5 -/

/-- **Proposition 2** (`\label{prop:ps}`, `main.tex:288-300`):
Let $f \colon 2^N \to \mathbb{R}_{\ge 0}$ be non-negative monotone submodular, $\mathcal{M}$ a
finite matroid, and $\varepsilon > 0$. Setting $\ell = \lceil 1/(2e\varepsilon) \rceil$ in
Buchbinder--Feldman's idealized non-oblivious local search guarantees
$f(S_{[\ell]}) \ge (1 - 1/e - \varepsilon) \cdot f(\mathrm{OPT})$ for every independent set
$\mathrm{OPT}$ of $\mathcal{M}$. -/
theorem prop_ps {M : Matroid α} [M.Finite] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf_nonneg : ∀ S, 0 ≤ f S)
    {ε : ℝ} (hε : 0 < ε)
    {P : BasePartition M (ellPS ε)} (hopt : IsBFLocalOpt f P)
    {OPT : Finset α} (hOPT : M.Indep (OPT : Set α)) :
    (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ f P.total := by
  have hℓ : 1 ≤ ellPS ε := one_le_ellPS hε
  have hbf := bf_localOpt_guarantee hf hmono hℓ hopt hOPT
  have hphi : phi (ellPS ε) ≤ (Real.exp 1)⁻¹ + ε := phi_ellPS_le hε
  have hphi_pos : 0 < phi (ellPS ε) :=
    phi_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hf0 : 0 ≤ phi (ellPS ε) * f ∅ := mul_nonneg (le_of_lt hphi_pos) (hf_nonneg ∅)
  have hopt_step : (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ (1 - phi (ellPS ε)) * f OPT :=
    mul_le_mul_of_nonneg_right (by linarith) (hf_nonneg OPT)
  linarith

/-- Existence form of **Proposition 2**: unconditionally produces a locally
optimal base partition at $\ell = \lceil 1/(2e\varepsilon) \rceil$ whose base $S_{[\ell]}$
achieves $f(S_{[\ell]}) \ge (1 - 1/e - \varepsilon) \cdot f(\mathrm{OPT})$ simultaneously for all
independent sets $\mathrm{OPT}$ of `M`. -/
theorem exists_prop_ps {M : Matroid α} [M.Finite] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf_nonneg : ∀ S, 0 ≤ f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : BasePartition M (ellPS ε), IsBFLocalOpt f P ∧
      ∀ OPT : Finset α, M.Indep (OPT : Set α) →
        (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ f P.total := by
  obtain ⟨P, hP⟩ := exists_bfLocalOpt (M := M) f (one_le_ellPS hε)
  exact ⟨P, hP, fun OPT hOPT ↦ prop_ps hf hmono hf_nonneg hε hP hOPT⟩

/-- **Proposition 5 (guarantee at $\ell_\star(\varepsilon)$)** (`\label{prop:sharp}`,
`main.tex:394-406`):
Setting $\ell = \ell_\star(\varepsilon)$ in Buchbinder--Feldman's local search guarantees
$f(S_{[\ell]}) \ge (1 - 1/e - \varepsilon) \cdot f(\mathrm{OPT})$ for every independent set
$\mathrm{OPT}$ of $\mathcal{M}$. -/
theorem prop_sharp_guarantee {M : Matroid α} [M.Finite] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf_nonneg : ∀ S, 0 ≤ f S)
    {ε : ℝ} (hε : 0 < ε)
    {P : BasePartition M (ellStar ε)} (hopt : IsBFLocalOpt f P)
    {OPT : Finset α} (hOPT : M.Indep (OPT : Set α)) :
    (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ f P.total := by
  have hℓ : 1 ≤ ellStar ε := one_le_ellStar hε
  have hbf := bf_localOpt_guarantee hf hmono hℓ hopt hOPT
  have hphi : phi (ellStar ε) ≤ (Real.exp 1)⁻¹ + ε := phi_ellStar_le hε
  have hphi_pos : 0 < phi (ellStar ε) :=
    phi_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ)
  have hf0 : 0 ≤ phi (ellStar ε) * f ∅ := mul_nonneg (le_of_lt hphi_pos) (hf_nonneg ∅)
  have hopt_step : (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ (1 - phi (ellStar ε)) * f OPT :=
    mul_le_mul_of_nonneg_right (by linarith) (hf_nonneg OPT)
  linarith

/-- Existence form of **Proposition 5**: unconditionally produces a locally
optimal base partition at $\ell = \ell_\star(\varepsilon)$ achieving the $(1 - 1/e - \varepsilon)$
guarantee for all independent sets `OPT` of `M`. -/
theorem exists_prop_sharp {M : Matroid α} [M.Finite] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf_nonneg : ∀ S, 0 ≤ f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : BasePartition M (ellStar ε), IsBFLocalOpt f P ∧
      ∀ OPT : Finset α, M.Indep (OPT : Set α) →
        (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ f P.total := by
  obtain ⟨P, hP⟩ := exists_bfLocalOpt (M := M) f (one_le_ellStar hε)
  exact ⟨P, hP, fun OPT hOPT ↦ prop_sharp_guarantee hf hmono hf_nonneg hε hP hOPT⟩

/-- Characterization of $\ell_\star(\varepsilon)$ from **Proposition 5** (`main.tex:401-406`):
for any $\varepsilon > 0$ and integer $\ell \ge 1$, $\ell_\star(\varepsilon) \le \ell$ if and only
if the Buchbinder--Feldman guarantee `(1 - phi ℓ) * f OPT + phi ℓ * f ∅` uniformly implies
`(1 - e⁻¹ - ε) * f OPT` for all non-negative monotone submodular objectives and finite matroids. -/
theorem ellStar_le_iff_bf_guarantee.{u} {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ellStar ε ≤ ℓ ↔
      ∀ {α : Type u} [DecidableEq α] (M : Matroid α) [M.Finite] (f : Finset α → ℝ),
        IsSubmodular f → Monotone f → (∀ S, 0 ≤ f S) →
        ∀ OPT : Finset α, M.Indep (OPT : Set α) →
          (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ (1 - phi ℓ) * f OPT + phi ℓ * f ∅ := by
  constructor
  · intro hle α _ M _ f _ _ hf_nonneg OPT _
    have hphi_le : phi ℓ ≤ (Real.exp 1)⁻¹ + ε := by
      have h1 := phi_ellStar_le hε
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact h1
      · have hpos1 : (0 : ℝ) < (ellStar ε : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_ellStar hε)
        have hpos2 : (0 : ℝ) < (ℓ : ℝ) := by
          exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ
        have hanti := strictAntiOn_phi hpos1 hpos2 (by exact_mod_cast hlt)
        linarith
    have hphi_pos : 0 < phi ℓ := phi_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hℓ)
    have hf0 : 0 ≤ phi ℓ * f ∅ := mul_nonneg (le_of_lt hphi_pos) (hf_nonneg ∅)
    have hopt_step : (1 - (Real.exp 1)⁻¹ - ε) * f OPT ≤ (1 - phi ℓ) * f OPT :=
      mul_le_mul_of_nonneg_right (by linarith) (hf_nonneg OPT)
    linarith
  · intro hall
    let a0 : ULift.{u} (Fin 1) := ULift.up 0
    let M : Matroid (ULift.{u} (Fin 1)) := Matroid.unifOn Set.univ 1
    let f : Finset (ULift.{u} (Fin 1)) → ℝ := fun S ↦ (S.card : ℝ)
    have hf_sub : IsSubmodular f := by
      intro A B
      dsimp only [f]
      exact_mod_cast le_of_eq (Finset.card_union_add_card_inter A B)
    have hf_mono : Monotone f := fun A B hAB ↦ by
      dsimp only [f]
      exact_mod_cast Finset.card_le_card hAB
    have hf_nonneg : ∀ S, 0 ≤ f S := fun S ↦ Nat.cast_nonneg _
    have hOPT_ind : M.Indep (({a0} : Finset (ULift.{u} (Fin 1))) : Set (ULift.{u} (Fin 1))) := by
      dsimp only [M]
      rw [Matroid.unifOn_indep_iff]
      refine ⟨Set.subset_univ _, ?_⟩
      simp
    have hspec := hall M f hf_sub hf_mono hf_nonneg {a0} hOPT_ind
    simp only [f, Finset.card_singleton, Nat.cast_one, Finset.card_empty, Nat.cast_zero,
      mul_one, mul_zero, add_zero] at hspec
    exact ellStar_le_of_phi_le hε hℓ (by linarith)

/-! ## Unconditional non-degenerate joint-hypothesis witness -/

/-- Unconditional non-degenerate joint witness for `prop_ps` and `prop_sharp_guarantee`:
on the rank-2 uniform matroid $U_{2,3}$ (`Matroid.unif 2 3`), the weighted coverage function
covering $\{0,1\}, \{1,2\}, \{0,2\} \subseteq \mathrm{Fin}\ 3$ with unit weights is strictly
nonlinear ($f(\{0,1\}) = 3 < 4 = f(\{0\}) + f(\{1\})$), non-negative, monotone, and submodular,
and admits a locally optimal base partition $P$ at $\ell_{\mathrm{PS}}(1/10) = \ell_\star(1/10) = 2$
achieving the $(1 - e^{-1} - 1/10)$-approximation guarantee against $\mathrm{OPT} = \{0, 1\}$. -/
theorem nonvacuity_submodular_matroid_witness :
    ∃ (M : Matroid (Fin 3)) (_ : M.Finite) (f : Finset (Fin 3) → ℝ)
      (P : BasePartition M (ellPS (1 / 10))) (OPT : Finset (Fin 3)),
      IsSubmodular f ∧ Monotone f ∧ (∀ S, 0 ≤ f S) ∧
      f ({0, 1} : Finset (Fin 3)) < f {0} + f {1} ∧
      M.Indep (OPT : Set (Fin 3)) ∧
      IsBFLocalOpt f P ∧
      (1 - (Real.exp 1)⁻¹ - 1 / 10) * f OPT ≤ f P.total := by
  let M : Matroid (Fin 3) := Matroid.unif 2 3
  let cover : Fin 3 → Finset (Fin 3) := fun i ↦
    match i with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {1, 2}
    | ⟨2, _⟩ => {0, 2}
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let f : Finset (Fin 3) → ℝ := weightedCoverage cover w
  have hw : ∀ u : Fin 3, (0 : ℝ) ≤ w u := fun _ ↦ zero_le_one
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage cover hw
  have hf_mono : Monotone f := monotone_weightedCoverage cover hw
  have hf_nonneg : ∀ S, 0 ≤ f S := fun S ↦ by
    have h0 : f ∅ = 0 := weightedCoverage_empty cover w
    have hle : f ∅ ≤ f S := hf_mono (Finset.empty_subset S)
    linarith
  have hnonlin : f ({0, 1} : Finset (Fin 3)) < f {0} + f {1} := by
    have h01 : f ({0, 1} : Finset (Fin 3)) = 3 := by
      change (∑ u ∈ ({0, 1} : Finset (Fin 3)).biUnion cover, (1 : ℝ)) = 3
      have hbi : ({0, 1} : Finset (Fin 3)).biUnion cover = Finset.univ := by decide
      rw [hbi]
      norm_num
    have h0 : f {0} = 2 := by
      change (∑ u ∈ ({0} : Finset (Fin 3)).biUnion cover, (1 : ℝ)) = 2
      have hbi : ({0} : Finset (Fin 3)).biUnion cover = {0, 1} := by decide
      rw [hbi]
      norm_num
    have h1 : f {1} = 2 := by
      change (∑ u ∈ ({1} : Finset (Fin 3)).biUnion cover, (1 : ℝ)) = 2
      have hbi : ({1} : Finset (Fin 3)).biUnion cover = {1, 2} := by decide
      rw [hbi]
      norm_num
    linarith
  have hOPT_ind : M.Indep (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    dsimp only [M]
    rw [Matroid.unif_def, Matroid.unifOn_indep_iff]
    refine ⟨Set.subset_univ _, ?_⟩
    have hcard : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)).encard = 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      decide
    rw [hcard]
    exact le_rfl
  obtain ⟨P, hPopt, hPguar⟩ := exists_prop_ps (M := M) hf_sub hf_mono hf_nonneg
    (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨M, inferInstance, f, P, {0, 1}, hf_sub, hf_mono, hf_nonneg, hnonlin, hOPT_ind,
    hPopt, hPguar {0, 1} hOPT_ind⟩

end BFGuarantee

end Papers.arxiv_2604_27362
