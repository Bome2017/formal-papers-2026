module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28954.Multipartite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Disjunctive Grid Compression and Clique Encoding

This module formalizes Section 5.2 (`main.tex:630-658`), Appendix D.2 (`main.tex:811-872`), and
Appendix E (`main.tex:874-886`) of *Near-Optimal Encodings of Cardinality Constraints*
(`arXiv:2603.28954`):

* **Lemma `lem:disjointgridcompression3`** (`main.tex:653-655, 813-822`):
  deterministic Reed–Solomon construction of a `(k - 1)`-cover-free family `ℋ` of `q`-subsets of
  `Fin ℓ` (`ℓ = q²`, `q = Θ(k log_k n)`) with `|ℋ| ≥ ⌈√(n k log_k n)⌉`.
* **Lemma `lem-dis-grid-unsat`** (`lem:disjointgridcompression1`, `main.tex:825-830`):
  unsatisfiability of the disjunctive grid compression encoding when more than `k` inputs are true.
* **Lemma `lem-dis-grid-sat`** (`lem:disjointgridcompression2`, `main.tex:834-848`):
  satisfiability of the disjunctive grid compression encoding when at most `k` inputs are true.
* **Theorem `thm:disjunctive-compression`** (`main.tex:213-215, 853-872`):
  CNF encoding of `AtMost_k(x₁, ..., xₙ)` using `2n + O(√(n k³ (log_k n)³))` clauses and
  `O(√(n k³ (log_k n)³))` auxiliary variables.
* **Theorem `thm:am1-clique`** (`main.tex:377-379, 874-886`):
  clique-based CNF encoding of `AtMostOne(x₁, ..., xₙ)` using
  `2n + 2√(2n) + O(n^{1/4} (log n)^{3/2})` clauses and
  `√(2n) + O(n^{1/4} (log n)^{3/2})` auxiliary variables.

## Main definitions

* `Papers.arxiv_2603_28954.IsCoverFree`
* `Papers.arxiv_2603_28954.DisjunctiveGridAux`
* `Papers.arxiv_2603_28954.disjunctiveGridCNF`

## Main results

* `Papers.arxiv_2603_28954.lem_reed_solomon_cover_free`
* `Papers.arxiv_2603_28954.lem_disjunctive_grid_compression_unsat`
* `Papers.arxiv_2603_28954.lem_disjunctive_grid_compression_sat`
* `Papers.arxiv_2603_28954.thm_disjunctive_compression`
* `Papers.arxiv_2603_28954.thm_am1_clique`
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Cover-Free Families and Reed–Solomon Construction (`lem:disjointgridcompression3`) -/

/-- A finite set family `ℋ` is `r`-cover-free if no member `H ∈ ℋ` is contained in the union of at
most `r` other members of `ℋ` (`main.tex:652`). -/
def IsCoverFree {α : Type*} [DecidableEq α] (r : ℕ) (ℋ : Finset (Finset α)) : Prop :=
  ∀ H ∈ ℋ, ∀ 𝒢 ⊆ ℋ.erase H, 𝒢.card ≤ r → ¬ (H ⊆ 𝒢.biUnion id)

/-- Explicit Reed–Solomon `(k - 1)`-cover-free family over `GF(2^r)²` for `2 ≤ k ≤ n`. -/
theorem reed_solomon_cover_free_explicit {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ∃ (q : ℕ) (ℋ : Finset (Finset (Fin (q * q)))),
      (k : ℝ) * Real.logb k n ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 4 * (k : ℝ) * Real.logb k n ∧
      (∀ H ∈ ℋ, H.card = q) ∧
      IsCoverFree (k - 1) ℋ ∧
      n ≤ ℋ.card ∧
      Real.sqrt ((n : ℝ) * (k : ℝ) * Real.logb k n) ≤ (ℋ.card : ℝ) := by
  have hk1R : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hkposR : (0 : ℝ) < (k : ℝ) := by positivity
  have hnposR : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb (k : ℝ) (n : ℝ) := by
    rw [← Real.logb_self_eq_one hk1R]
    exact Real.logb_le_logb_of_le hk1R hkposR (by exact_mod_cast hn)
  let L : ℕ := Nat.ceil (Real.logb (k : ℝ) (n : ℝ))
  have hL_ge : Real.logb (k : ℝ) (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := le_trans hlog_ge1 hL_ge
    exact_mod_cast this
  have hL_le : (L : ℝ) ≤ 2 * Real.logb (k : ℝ) (n : ℝ) := by
    have hlt : (L : ℝ) < Real.logb (k : ℝ) (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hn_le_kL : n ≤ k ^ L := by
    have h1 : (n : ℝ) ≤ (k : ℝ) ^ (L : ℝ) :=
      (Real.logb_le_iff_le_rpow hk1R hnposR).mp hL_ge
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  let r : ℕ := Nat.clog 2 (k * L)
  have hkL_gt1 : 1 < k * L := by nlinarith
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (k * L)
    rw [show Nat.clog 2 (k * L) = 0 from hr0, pow_zero] at hle
    omega
  let q : ℕ := 2 ^ r
  have hq_ge : k * L ≤ q := Nat.le_pow_clog (by norm_num : 1 < 2) (k * L)
  have hq_lt : q < 2 * (k * L) := by
    have hpred : 2 ^ r.pred < k * L := Nat.pow_pred_clog_lt_self 2 hkL_gt1
    have hpow : q = 2 * 2 ^ r.pred := by
      have hsucc : r = r.pred + 1 := (Nat.succ_pred_eq_of_pos hr_pos).symm
      conv_lhs => rw [show q = 2 ^ r from rfl, hsucc, pow_succ, mul_comm]
    omega
  have hq_ge_R : (k : ℝ) * Real.logb k n ≤ (q : ℝ) := by
    have h1 : ((k * L : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    push_cast at h1
    have h2 : (k : ℝ) * Real.logb k n ≤ (k : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hL_ge (by positivity)
    linarith
  have hq_le_R : (q : ℝ) ≤ 4 * (k : ℝ) * Real.logb k n := by
    have h1 : (q : ℝ) ≤ 2 * ((k : ℝ) * (L : ℝ)) := by
      have : (q : ℝ) < (2 * (k * L) : ℕ) := by exact_mod_cast hq_lt
      push_cast at this
      linarith
    have h2 : (k : ℝ) * (L : ℝ) ≤ (k : ℝ) * (2 * Real.logb k n) :=
      mul_le_mul_of_nonneg_left hL_le (by positivity)
    linarith
  -- Choose degree bound `d = ⌈q / (k - 1)⌉ = (q - 1) / (k - 1) + 1`.
  let d : ℕ := (q - 1) / (k - 1) + 1
  have hq_ge_k : k ≤ q := le_trans (by nlinarith) hq_ge
  have hd_ge2 : 2 ≤ d := by
    have : 1 ≤ (q - 1) / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hd_geL : L ≤ d := by
    have hmul : L * (k - 1) ≤ q - 1 := by
      have hsplit : L * (k - 1) + L = k * L := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk1]
        ring
      omega
    have hdiv : L ≤ (q - 1) / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega
  have hd_le_q : d ≤ q := by
    have hdiv : (q - 1) / (k - 1) ≤ q - 1 := Nat.div_le_self _ _
    omega
  have hkd_lt : (k - 1) * (d - 1) < q := by
    have hd1 : d - 1 = (q - 1) / (k - 1) := by omega
    rw [hd1]
    have hle := Nat.mul_div_le (q - 1) (k - 1)
    omega
  -- Construct the Reed–Solomon graph family over `F := GaloisField 2 r`.
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 r
  let : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  have hcardF : Fintype.card F = q := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card (p := 2) (n := r) (by omega)
  let eF : F × F ≃ Fin (q * q) :=
    (Fintype.equivFin (F × F)).trans (finCongr (by rw [Fintype.card_prod, hcardF]))
  let polyOf (c : Fin d → F) : Polynomial F :=
    ∑ i : Fin d, Polynomial.monomial i.val (c i)
  have hcoeff : ∀ (c : Fin d → F) (i : Fin d), (polyOf c).coeff i.val = c i := by
    intro c i
    change (Polynomial.lcoeff F i.val) (∑ j : Fin d, Polynomial.monomial j.val (c j)) = c i
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdeg_le : ∀ c : Fin d → F, (polyOf c).natDegree ≤ d - 1 := by
    intro c
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  let graphOf (c : Fin d → F) : Finset (Fin (q * q)) :=
    Finset.univ.image fun x : F => eF (x, (polyOf c).eval x)
  have hgraph_card : ∀ c : Fin d → F, (graphOf c).card = q := by
    intro c
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, hcardF]
    · intro x y hxy
      exact congrArg Prod.fst (eF.injective hxy)
  have hinter_le : ∀ c₁ c₂ : Fin d → F, c₁ ≠ c₂ → (graphOf c₁ ∩ graphOf c₂).card ≤ d - 1 := by
    intro c₁ c₂ hne
    let p : Polynomial F := polyOf c₁ - polyOf c₂
    have hp0 : p ≠ 0 := by
      intro h0
      apply hne
      funext i
      have hci : p.coeff i.val = 0 := by rw [h0]; simp
      simp only [p, Polynomial.coeff_sub, hcoeff] at hci
      exact sub_eq_zero.mp hci
    have hpdeg : p.natDegree ≤ d - 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_le c₁) (hdeg_le c₂))
    let Z : Finset F := (graphOf c₁ ∩ graphOf c₂).image fun u => (eF.symm u).1
    have hZ_card : Z.card = (graphOf c₁ ∩ graphOf c₂).card := by
      refine Finset.card_image_of_injOn fun u hu v hv huv => ?_
      have hu1 := (Finset.mem_inter.mp hu).1
      have hv1 := (Finset.mem_inter.mp hv).1
      simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hv1
      obtain ⟨x, rfl⟩ := hu1
      obtain ⟨y, rfl⟩ := hv1
      simp only [Equiv.symm_apply_apply] at huv
      subst huv
      rfl
    have hZ_sub : Z ⊆ p.roots.toFinset := by
      intro x hx
      simp only [Z, Finset.mem_image, Finset.mem_inter] at hx
      obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hx
      simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2
      obtain ⟨x₁, rfl⟩ := hu1
      obtain ⟨x₂, hx₂⟩ := hu2
      have hpair := eF.injective hx₂
      have hx12 : x₂ = x₁ := congrArg Prod.fst hpair
      have heval : (polyOf c₂).eval x₁ = (polyOf c₁).eval x₁ := by
        simpa [hx12] using congrArg Prod.snd hpair
      rw [Equiv.symm_apply_apply, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
        Polynomial.IsRoot, Polynomial.eval_sub, heval, sub_self]
    calc
      (graphOf c₁ ∩ graphOf c₂).card = Z.card := hZ_card.symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hZ_sub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ d - 1 := hpdeg
  have hgraph_inj : Function.Injective graphOf := by
    intro c₁ c₂ heq
    by_contra hne
    have hle := hinter_le c₁ c₂ hne
    rw [heq, Finset.inter_self, hgraph_card] at hle
    omega
  let ℋ : Finset (Finset (Fin (q * q))) := Finset.univ.image graphOf
  have hℋ_card : ℋ.card = q ^ d := by
    rw [Finset.card_image_of_injective _ hgraph_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, hcardF]
  have hℋ_uniform : ∀ H ∈ ℋ, H.card = q := by
    intro H hH
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hH
    exact hgraph_card c
  have hℋ_cf : IsCoverFree (k - 1) ℋ := by
    intro H hH 𝒢 h𝒢 hcard hcov
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hH
    have hsub : graphOf c ⊆ 𝒢.biUnion fun G => graphOf c ∩ G := by
      intro u hu
      have hu' := hcov hu
      simp only [Finset.mem_biUnion, id_eq] at hu' ⊢
      obtain ⟨G, hG, huG⟩ := hu'
      exact ⟨G, hG, Finset.mem_inter.mpr ⟨hu, huG⟩⟩
    have hsum : (graphOf c).card ≤ ∑ G ∈ 𝒢, (graphOf c ∩ G).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hterm : ∀ G ∈ 𝒢, (graphOf c ∩ G).card ≤ d - 1 := by
      intro G hG
      have hG' := h𝒢 hG
      rw [Finset.mem_erase] at hG'
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hG'.2
      exact hinter_le c c' (fun h => hG'.1 (congrArg graphOf h.symm))
    have hbound : ∑ G ∈ 𝒢, (graphOf c ∩ G).card ≤ 𝒢.card * (d - 1) := by
      calc
        ∑ G ∈ 𝒢, (graphOf c ∩ G).card ≤ ∑ _G ∈ 𝒢, (d - 1) := Finset.sum_le_sum hterm
        _ = 𝒢.card * (d - 1) := by simp
    have hbound2 : 𝒢.card * (d - 1) ≤ (k - 1) * (d - 1) := Nat.mul_le_mul_right _ hcard
    rw [hgraph_card] at hsum
    omega
  have hn_le_ℋ : n ≤ ℋ.card := by
    rw [hℋ_card]
    calc
      n ≤ k ^ L := hn_le_kL
      _ ≤ q ^ L := Nat.pow_le_pow_left hq_ge_k L
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd_geL
  have hsqrt_le : Real.sqrt ((n : ℝ) * (k : ℝ) * Real.logb k n) ≤ (ℋ.card : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hq2_le : q * q ≤ ℋ.card := by
      rw [hℋ_card, ← sq]
      exact Nat.pow_le_pow_right (by omega) hd_ge2
    have h1 : (n : ℝ) ≤ (ℋ.card : ℝ) := by exact_mod_cast hn_le_ℋ
    have h2 : (q : ℝ) * (q : ℝ) ≤ (ℋ.card : ℝ) := by exact_mod_cast hq2_le
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have h3 : (k : ℝ) * Real.logb k n ≤ (ℋ.card : ℝ) := by nlinarith
    have hprod : (n : ℝ) * ((k : ℝ) * Real.logb k n) ≤ (ℋ.card : ℝ) * (ℋ.card : ℝ) :=
      mul_le_mul h1 h3 (by positivity) (by positivity)
    linarith [sq (ℋ.card : ℝ)]
  exact ⟨q, ℋ, hq_ge_R, hq_le_R, hℋ_uniform, hℋ_cf, hn_le_ℋ, hsqrt_le⟩

/-- **Lemma `lem:disjointgridcompression3`** (`main.tex:653-655, 813-822`):
For all `2 ≤ k ≤ n`, there exists `q = Θ(k log_k n)` and a `(k - 1)`-cover-free family `ℋ` of
`q`-subsets of `Fin (q²)` with `|ℋ| ≥ ⌈√(n k log_k n)⌉`. -/
theorem lem_reed_solomon_cover_free :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k n : ℕ, 2 ≤ k → k ≤ n →
      ∃ (q : ℕ) (ℋ : Finset (Finset (Fin (q * q)))),
        c₁ * ((k : ℝ) * Real.logb k n) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ c₂ * ((k : ℝ) * Real.logb k n) ∧
        (∀ H ∈ ℋ, H.card = q) ∧
        IsCoverFree (k - 1) ℋ ∧
        Real.sqrt ((n : ℝ) * (k : ℝ) * Real.logb k n) ≤ (ℋ.card : ℝ) := by
  refine ⟨1, 4, by norm_num, by norm_num, fun k n hk hn => ?_⟩
  obtain ⟨q, ℋ, hlo, hhi, hunif, hcf, -, hsq⟩ := reed_solomon_cover_free_explicit hk hn
  exact ⟨q, ℋ, by linarith, by linarith, hunif, hcf, hsq⟩

/-! ### Disjunctive Grid Compression CNF Construction (`main.tex:584-658`) -/

/-- Column incidence list `{ j ∈ Fin m | p ∈ H j }` for target column `p : Fin ℓ`. -/
def invColList {m ℓ : ℕ} (H : Fin m → Finset (Fin ℓ)) (p : Fin ℓ) : List (Fin m) :=
  (List.finRange m).filter fun j => decide (p ∈ H j)

/-- Auxiliary variable index type for the disjunctive grid compression encoding:
compressed grid `L_{i,p}`, occupancy bits `c_j`, overload bits `ov_p`, auxiliary variables
for the `AtMost_k(L)` encoding, and per-target-column sequential counter variables for
`ov_p ∨ AtMostOne({c_j | p ∈ H_j})`. -/
inductive DisjunctiveGridAux (h m ℓ : ℕ) (H : Fin m → Finset (Fin ℓ)) (mAMK : ℕ) : Type
  | grid (i : Fin h) (p : Fin ℓ)
  | occ (j : Fin m)
  | over (p : Fin ℓ)
  | amk (a : Fin mAMK)
  | ovAmo (p : Fin ℓ) (a : Fin (invColList H p).length)
  deriving DecidableEq

/-- `DisjunctiveGridAux` is finite. -/
instance instFintypeDisjunctiveGridAux (h m ℓ : ℕ) (H : Fin m → Finset (Fin ℓ)) (mAMK : ℕ) :
    Fintype (DisjunctiveGridAux h m ℓ H mAMK) :=
  Fintype.ofEquiv
    (((Fin h × Fin ℓ) ⊕ (Fin m ⊕ Fin ℓ)) ⊕ (Fin mAMK ⊕ Σ p : Fin ℓ, Fin (invColList H p).length))
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (i, p)) => .grid i p
        | Sum.inl (Sum.inr (Sum.inl j)) => .occ j
        | Sum.inl (Sum.inr (Sum.inr p)) => .over p
        | Sum.inr (Sum.inl a) => .amk a
        | Sum.inr (Sum.inr ⟨p, a⟩) => .ovAmo p a
      invFun := fun x => match x with
        | .grid i p => Sum.inl (Sum.inl (i, p))
        | .occ j => Sum.inl (Sum.inr (Sum.inl j))
        | .over p => Sum.inl (Sum.inr (Sum.inr p))
        | .amk a => Sum.inr (Sum.inl a)
        | .ovAmo p a => Sum.inr (Sum.inr ⟨p, a⟩)
      left_inv := fun x => by rcases x with (⟨_, _⟩ | (_ | _)) | (_ | ⟨_, _⟩) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Exact cardinality of `DisjunctiveGridAux`. -/
theorem card_disjunctiveGridAux (h m ℓ : ℕ) (H : Fin m → Finset (Fin ℓ)) (mAMK : ℕ) :
    Fintype.card (DisjunctiveGridAux h m ℓ H mAMK) =
      h * ℓ + m + ℓ + mAMK + ∑ p : Fin ℓ, (invColList H p).length := by
  let e : DisjunctiveGridAux h m ℓ H mAMK ≃
      (((Fin h × Fin ℓ) ⊕ (Fin m ⊕ Fin ℓ)) ⊕
        (Fin mAMK ⊕ Σ p : Fin ℓ, Fin (invColList H p).length)) :=
    { toFun := fun x => match x with
        | .grid i p => Sum.inl (Sum.inl (i, p))
        | .occ j => Sum.inl (Sum.inr (Sum.inl j))
        | .over p => Sum.inl (Sum.inr (Sum.inr p))
        | .amk a => Sum.inr (Sum.inl a)
        | .ovAmo p a => Sum.inr (Sum.inr ⟨p, a⟩)
      invFun := fun x => match x with
        | Sum.inl (Sum.inl (i, p)) => .grid i p
        | Sum.inl (Sum.inr (Sum.inl j)) => .occ j
        | Sum.inl (Sum.inr (Sum.inr p)) => .over p
        | Sum.inr (Sum.inl a) => .amk a
        | Sum.inr (Sum.inr ⟨p, a⟩) => .ovAmo p a
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with (⟨_, _⟩ | (_ | _)) | (_ | ⟨_, _⟩) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  omega

/-- Double-counting identity: `∑_p |invColList H p| = ∑_j |H j|`. -/
private theorem sum_invColList_length {m ℓ : ℕ} (H : Fin m → Finset (Fin ℓ)) :
    ∑ p : Fin ℓ, (invColList H p).length = ∑ j : Fin m, (H j).card := by
  have hp : ∀ p : Fin ℓ, (invColList H p).length =
      (Finset.univ.filter fun j : Fin m => p ∈ H j).card := by
    intro p
    have hnd : (invColList H p).Nodup := (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext j; simp [invColList]
  calc
    ∑ p : Fin ℓ, (invColList H p).length
        = ∑ p : Fin ℓ, (Finset.univ.filter fun j : Fin m => p ∈ H j).card :=
          Finset.sum_congr rfl fun p _ => hp p
    _ = ∑ p : Fin ℓ, ∑ j : Fin m, if p ∈ H j then 1 else 0 :=
          Finset.sum_congr rfl fun p _ => by rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ j : Fin m, ∑ p : Fin ℓ, if p ∈ H j then 1 else 0 := Finset.sum_comm
    _ = ∑ j : Fin m, (H j).card := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext p; simp

/-- The disjunctive grid compression CNF encoding (`main.tex:590-599, 637-647`), combining:
1. `(6)` `AtMost_k(L_{i,p})` via `φAMK`,
2. `(7)` `¬M_{i,j} ∨ c_j`,
3. `(11)` `¬M_{i,j} ∨ ⋁_{p ∈ H_j} L_{i,p}`,
4. `(12)` `ov_p ∨ AtMostOne({c_j | p ∈ H_j})`,
5. `(13)` `¬L_{i,p} ∨ ¬ov_p`. -/
def disjunctiveGridCNF (n h m ℓ : ℕ) (hm : 0 < m) (hnm : n ≤ h * m)
    (H : Fin m → Finset (Fin ℓ)) (mAMK : ℕ)
    (φAMK : CNF (Fin (h * ℓ) ⊕ Fin mAMK)) :
    CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK) :=
  let rowOf (idx : Fin n) : Fin h :=
    ⟨idx.val / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt (mul_comm h m ▸ hnm))⟩
  let colOf (idx : Fin n) : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
  let lVar (i : Fin h) (p : Fin ℓ) : Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK :=
    Sum.inr (.grid i p)
  let cVar (j : Fin m) : Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK := Sum.inr (.occ j)
  let ovVar (p : Fin ℓ) : Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK := Sum.inr (.over p)
  let eGrid : Fin (h * ℓ) ≃ Fin h × Fin ℓ := finProdFinEquiv.symm
  let amkClauses : CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK) :=
    φAMK.relabel
      (Sum.elim (fun idx => lVar (eGrid idx).1 (eGrid idx).2) (fun a => Sum.inr (.amk a)))
  let occClauses : CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK) :=
    (List.finRange n).map fun idx => [(Sum.inl idx, false), (cVar (colOf idx), true)]
  let copyClauses : CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK) :=
    (List.finRange n).map fun idx =>
      (Sum.inl idx, false) ::
        (((List.finRange ℓ).filter fun p => decide (p ∈ H (colOf idx))).map fun p =>
          (lVar (rowOf idx) p, true))
  let overloadClauses : CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK) :=
    (List.finRange ℓ).flatMap fun p =>
      let js := invColList H p
      gatedCNF (ovVar p, true)
        ((seqCounterAMO js.length).relabel
          (Sum.elim (fun idx => cVar (js[idx.val]'idx.isLt)) (fun a => Sum.inr (.ovAmo p a))))
  let removeClauses : CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK) :=
    (List.finRange h).flatMap fun i =>
      (List.finRange ℓ).map fun p => [(lVar i p, false), (ovVar p, false)]
  amkClauses ++ occClauses ++ copyClauses ++ overloadClauses ++ removeClauses

/-- Clause count upper bound for `disjunctiveGridCNF`. -/
theorem length_disjunctiveGridCNF_le (n h m ℓ : ℕ) (hm : 0 < m) (hnm : n ≤ h * m)
    (H : Fin m → Finset (Fin ℓ)) (mAMK : ℕ) (φAMK : CNF (Fin (h * ℓ) ⊕ Fin mAMK)) :
    (disjunctiveGridCNF n h m ℓ hm hnm H mAMK φAMK).length ≤
      2 * n + φAMK.length + h * ℓ + 3 * ∑ j : Fin m, (H j).card := by
  unfold disjunctiveGridCNF
  simp only [List.length_append, List.length_map, List.length_finRange, CNF.relabel]
  have hov : ((List.finRange ℓ).flatMap fun p : Fin ℓ =>
      gatedCNF (Sum.inr (.over p), true)
        ((seqCounterAMO (invColList H p).length).relabel
          (Sum.elim (fun idx => Sum.inr (.occ ((invColList H p)[idx.val]'idx.isLt)))
            (fun a => Sum.inr (.ovAmo p a))) :
          CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK))).length ≤
      3 * ∑ j : Fin m, (H j).card := by
    rw [List.length_flatMap, ← sum_invColList_length H]
    have hsum : ∑ p : Fin ℓ, (seqCounterAMO (invColList H p).length).length ≤
        3 * ∑ p : Fin ℓ, (invColList H p).length := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => length_seqCounterAMO_le _
    have hlist : ((List.finRange ℓ).map fun p : Fin ℓ =>
        (gatedCNF (Sum.inr (.over p), true)
          ((seqCounterAMO (invColList H p).length).relabel
            (Sum.elim (fun idx => Sum.inr (.occ ((invColList H p)[idx.val]'idx.isLt)))
              (fun a => Sum.inr (.ovAmo p a))) :
            CNF (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK))).length).sum =
        ∑ p : Fin ℓ, (seqCounterAMO (invColList H p).length).length := by
      simp only [length_gatedCNF, CNF.relabel, List.length_map]
      exact (Fin.sum_univ_def _).symm
    omega
  have hrem : ((List.finRange h).flatMap fun i : Fin h =>
      (List.finRange ℓ).map fun p : Fin ℓ =>
        ([(Sum.inr (.grid i p), false), (Sum.inr (.over p), false)] :
          Clause (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK))).length = h * ℓ := by
    rw [List.length_flatMap]
    have hrep : ((List.finRange h).map fun i : Fin h =>
        ((List.finRange ℓ).map fun p : Fin ℓ =>
          ([(Sum.inr (.grid i p), false), (Sum.inr (.over p), false)] :
            Clause (Fin n ⊕ DisjunctiveGridAux h m ℓ H mAMK))).length) =
        List.replicate h ℓ := by
      apply List.ext_getElem <;> simp
    rw [hrep, List.sum_replicate, smul_eq_mul]
  dsimp only [CNF.relabel] at hov
  omega

/-- **Lemma `lem-dis-grid-unsat`** (`lem:disjointgridcompression1`, `main.tex:825-830`):
The disjunctive grid compression encoding for `AtMost_k(x₁, ..., xₙ)` is unsatisfiable whenever
more than `k` input variables are set to `true`. -/
theorem lem_disjunctive_grid_compression_unsat (n k h m ℓ : ℕ) (hm : 0 < m) (hnm : n ≤ h * m)
    (H : Fin m → Finset (Fin ℓ)) (mAMK : ℕ) (φAMK : CNF (Fin (h * ℓ) ⊕ Fin mAMK))
    (hAMK : Encodes (atMostK k (h * ℓ)) φAMK)
    (τ : Fin n → Bool) (hgt : k < (Finset.univ.filter fun i : Fin n => τ i = true).card) :
    ∀ σ : DisjunctiveGridAux h m ℓ H mAMK → Bool,
      (disjunctiveGridCNF n h m ℓ hm hnm H mAMK φAMK).eval (Sum.elim τ σ) = false := by
  intro σ
  by_contra hne
  have hsat : (disjunctiveGridCNF n h m ℓ hm hnm H mAMK φAMK).eval (Sum.elim τ σ) = true := by
    cases h : (disjunctiveGridCNF n h m ℓ hm hnm H mAMK φAMK).eval (Sum.elim τ σ)
    · exact absurd h hne
    · rfl
  unfold disjunctiveGridCNF at hsat
  simp only [CNF.eval_append, Bool.and_eq_true] at hsat
  obtain ⟨⟨⟨⟨hamk, hocc⟩, hcopy⟩, hov⟩, hrem⟩ := hsat
  rw [CNF.eval_map_eq_true_iff] at hocc hcopy
  rw [CNF.eval_flatMap_eq_true_iff] at hov hrem
  let rowOf (idx : Fin n) : Fin h :=
    ⟨idx.val / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt (mul_comm h m ▸ hnm))⟩
  let colOf (idx : Fin n) : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
  -- Every true input variable forces its column occupancy variable `c_j = true`.
  have hocc_imp : ∀ idx : Fin n, τ idx = true → σ (.occ (colOf idx)) = true := by
    intro idx hτ
    have h1 := hocc idx (List.mem_finRange idx)
    rcases (Clause.eval_eq_true_iff _ _).mp h1 with ⟨l, hl, hval⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp_all [colOf]
  -- Every true input variable forces `L_{rowOf idx, p} = true` for some `p ∈ H (colOf idx)`.
  have hcopy_imp : ∀ idx : Fin n, τ idx = true →
      ∃ p ∈ H (colOf idx), σ (.grid (rowOf idx) p) = true := by
    intro idx hτ
    have h1 := hcopy idx (List.mem_finRange idx)
    rcases (Clause.eval_eq_true_iff _ _).mp h1 with ⟨l, hl, hval⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · simp [hτ] at hval
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl'
      simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hp
      exact ⟨p, hp, by simpa using hval⟩
  -- Every true `L_{i,p}` forces `ov_p = false`.
  have hrem_imp : ∀ (i : Fin h) (p : Fin ℓ), σ (.grid i p) = true → σ (.over p) = false := by
    intro i p hL
    have hi := hrem i (List.mem_finRange i)
    rw [CNF.eval_map_eq_true_iff] at hi
    have hp := hi p (List.mem_finRange p)
    rcases (Clause.eval_eq_true_iff _ _).mp hp with ⟨l, hl, hval⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp_all
  -- When `ov_p = false`, at most one `j` with `p ∈ H j` has `c_j = true`.
  have hov_imp : ∀ (p : Fin ℓ) (j₁ j₂ : Fin m),
      σ (.over p) = false → p ∈ H j₁ → p ∈ H j₂ →
      σ (.occ j₁) = true → σ (.occ j₂) = true → j₁ = j₂ := by
    intro p j₁ j₂ hov0 hp1 hp2 hc1 hc2
    have hp := hov p (List.mem_finRange p)
    rw [eval_gatedCNF_eq_true_iff] at hp
    have hhp : ((seqCounterAMO (invColList H p).length).relabel
        (Sum.elim (fun idx => Sum.inr (.occ ((invColList H p)[idx.val]'idx.isLt)))
          (fun a => Sum.inr (.ovAmo p a)))).eval (Sum.elim τ σ) = true := by
      rcases hp with hgate | hok
      · have : σ (.over p) = true := by simpa [Literal.eval] using hgate
        rw [hov0] at this
        exact Bool.noConfusion this
      · exact hok
    rw [CNF.eval_relabel] at hhp
    let js := invColList H p
    have hamo : atMostOne js.length (fun a => σ (.occ (js[a.val]'a.isLt))) = true := by
      refine (encodes_iff.mp (encodes_seqCounterAMO js.length) _).mpr
        ⟨fun a => σ (.ovAmo p a), ?_⟩
      have hcomp : Sum.elim τ σ ∘
          Sum.elim (fun idx : Fin js.length => Sum.inr (.occ (js[idx.val]'idx.isLt)))
            (fun a => Sum.inr (.ovAmo p a)) =
          Sum.elim (fun a : Fin js.length => σ (.occ (js[a.val]'a.isLt)))
            (fun a => σ (.ovAmo p a)) := by
        funext w; cases w <;> rfl
      rw [← hcomp]
      exact hhp
    have hj1_mem : j₁ ∈ js := List.mem_filter.mpr ⟨List.mem_finRange j₁, by simpa using hp1⟩
    have hj2_mem : j₂ ∈ js := List.mem_filter.mpr ⟨List.mem_finRange j₂, by simpa using hp2⟩
    obtain ⟨a₁, ha₁⟩ := List.mem_iff_getElem.mp hj1_mem
    obtain ⟨a₂, ha₂⟩ := List.mem_iff_getElem.mp hj2_mem
    obtain ⟨ha₁lt, ha₁eq⟩ := ha₁
    obtain ⟨ha₂lt, ha₂eq⟩ := ha₂
    have heq := (atMostOne_eq_true_iff.mp hamo) ⟨a₁, ha₁lt⟩ ⟨a₂, ha₂lt⟩
      (by simpa [ha₁eq] using hc1) (by simpa [ha₂eq] using hc2)
    have haeq : a₁ = a₂ := congrArg Fin.val heq
    subst haeq
    rw [← ha₁eq, ← ha₂eq]
  -- Extract `atMostK k (h * ℓ)` on the compressed grid `L`.
  have hgrid_amk : atMostK k (h * ℓ)
      (fun idx => σ (.grid (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) = true := by
    rw [CNF.eval_relabel] at hamk
    refine (encodes_iff.mp hAMK _).mpr ⟨fun a => σ (.amk a), ?_⟩
    have hcomp : Sum.elim τ σ ∘
        Sum.elim (fun idx : Fin (h * ℓ) =>
            Sum.inr (.grid (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2))
          (fun a => Sum.inr (.amk a)) =
        Sum.elim (fun idx => σ (.grid (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2))
          (fun a => σ (.amk a)) := by
      funext w; cases w <;> rfl
    rw [← hcomp]
    exact hamk
  -- Map each true input `idx` to a distinct true cell `(rowOf idx, p(idx))` in `L`.
  let T : Finset (Fin n) := Finset.univ.filter fun idx : Fin n => τ idx = true
  have hpick : ∀ idx : Fin n, ∃ p : Fin ℓ,
      τ idx = true → p ∈ H (colOf idx) ∧ σ (.grid (rowOf idx) p) = true := fun idx => by
    by_cases hτ : τ idx = true
    · obtain ⟨p, hp, hL⟩ := hcopy_imp idx hτ
      exact ⟨p, fun _ => ⟨hp, hL⟩⟩
    · by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        have : n = 0 := by
          by_contra hn0
          have hTpos : 0 < T.card := by change k < T.card at hgt; omega
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hTpos
          obtain ⟨p, -, -⟩ := hcopy_imp i (Finset.mem_filter.mp hi).2
          exact Fin.elim0 p
        subst this
        exact Fin.elim0 idx
      · exact ⟨⟨0, Nat.pos_of_ne_zero hℓ0⟩, fun h => absurd h hτ⟩
  choose pOf hpOf using hpick
  let f : Fin n → Fin (h * ℓ) := fun idx => finProdFinEquiv (rowOf idx, pOf idx)
  have hf_inj : Set.InjOn f (T : Set (Fin n)) := by
    intro a ha b hb hfab
    have ha' : τ a = true := (Finset.mem_filter.mp ha).2
    have hb' : τ b = true := (Finset.mem_filter.mp hb).2
    have hpair : (rowOf a, pOf a) = (rowOf b, pOf b) := finProdFinEquiv.injective hfab
    have hrow : rowOf a = rowOf b := congrArg Prod.fst hpair
    have hp : pOf a = pOf b := congrArg Prod.snd hpair
    have hpa := hpOf a ha'
    have hpb := hpOf b hb'
    have hov0 : σ (.over (pOf a)) = false := hrem_imp (rowOf a) (pOf a) hpa.2
    have hcol : colOf a = colOf b :=
      hov_imp (pOf a) (colOf a) (colOf b) hov0 hpa.1 (hp ▸ hpb.1)
        (hocc_imp a ha') (hocc_imp b hb')
    have hr' : a.val / m = b.val / m := congrArg Fin.val hrow
    have hc' : a.val % m = b.val % m := congrArg Fin.val hcol
    exact Fin.ext (by
      have ea := Nat.div_add_mod a.val m
      have eb := Nat.div_add_mod b.val m
      nlinarith)
  have hf_mem : T.image f ⊆ Finset.univ.filter (fun idx : Fin (h * ℓ) =>
      σ (.grid (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) = true) := by
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hu
    have hτ : τ idx = true := (Finset.mem_filter.mp hidx).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Equiv.symm_apply_apply]
    exact (hpOf idx hτ).2
  have hle_k := atMostK_eq_true_iff.mp hgrid_amk
  have hcard_eq : (T.image f).card = T.card := Finset.card_image_of_injOn hf_inj
  have hcard_le := Finset.card_le_card hf_mem
  change k < T.card at hgt
  omega

/-- **Lemma `lem-dis-grid-sat`** (`lem:disjointgridcompression2`, `main.tex:834-848`):
Assuming `H` is an injective `(k - 1)`-cover-free family of sets, the disjunctive grid compression
encoding is satisfiable whenever at most `k` input variables are set to `true`. -/
theorem lem_disjunctive_grid_compression_sat (n k h m ℓ : ℕ) (hm : 0 < m) (hnm : n ≤ h * m)
    (H : Fin m → Finset (Fin ℓ)) (hH_inj : Function.Injective H)
    (hH_cf : IsCoverFree (k - 1) (Finset.univ.image H))
    (mAMK : ℕ) (φAMK : CNF (Fin (h * ℓ) ⊕ Fin mAMK))
    (hAMK : Encodes (atMostK k (h * ℓ)) φAMK)
    (τ : Fin n → Bool) (hle : (Finset.univ.filter fun i : Fin n => τ i = true).card ≤ k) :
    ∃ σ : DisjunctiveGridAux h m ℓ H mAMK → Bool,
      (disjunctiveGridCNF n h m ℓ hm hnm H mAMK φAMK).eval (Sum.elim τ σ) = true := by
  let rowOf (idx : Fin n) : Fin h :=
    ⟨idx.val / m, Nat.div_lt_of_lt_mul (lt_of_lt_of_le idx.isLt (mul_comm h m ▸ hnm))⟩
  let colOf (idx : Fin n) : Fin m := ⟨idx.val % m, Nat.mod_lt idx.val hm⟩
  let T : Finset (Fin n) := Finset.univ.filter fun idx : Fin n => τ idx = true
  let J : Finset (Fin m) := T.image colOf
  have hJ_card : J.card ≤ k := Finset.card_image_le.trans hle
  -- By the `(k - 1)`-cover-free property, every occupied column `j ∈ J` has a private target
  -- column `p(j) ∈ H j` that belongs to no `H j'` for `j' ∈ J \ {j}`.
  have hex_priv : ∀ j : Fin m, j ∈ J → ∃ p ∈ H j, ∀ j' ∈ J, j' ≠ j → p ∉ H j' := by
    intro j hj
    let 𝒢 : Finset (Finset (Fin ℓ)) := (J.erase j).image H
    have hH_mem : H j ∈ Finset.univ.image H := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have h𝒢_sub : 𝒢 ⊆ (Finset.univ.image H).erase (H j) := by
      intro G hG
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hG
      rw [Finset.mem_erase] at hj' ⊢
      exact ⟨fun h => hj'.1 (hH_inj h), Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩⟩
    have h𝒢_card : 𝒢.card ≤ k - 1 := by
      have h1 : 𝒢.card ≤ (J.erase j).card := Finset.card_image_le
      have h2 : (J.erase j).card = J.card - 1 := Finset.card_erase_of_mem hj
      omega
    have hnot := hH_cf (H j) hH_mem 𝒢 h𝒢_sub h𝒢_card
    rw [Finset.not_subset] at hnot
    obtain ⟨p, hpHj, hpnot⟩ := hnot
    refine ⟨p, hpHj, fun j' hj' hne hpHj' => hpnot ?_⟩
    exact Finset.mem_biUnion.mpr
      ⟨H j', Finset.mem_image.mpr ⟨j', Finset.mem_erase.mpr ⟨hne, hj'⟩, rfl⟩, hpHj'⟩
  -- Pick `optCol j : Option (Fin ℓ)` for each `j ∈ J`.
  have hchooseOpt : ∀ j : Fin m, ∃ opt : Option (Fin ℓ),
      ∀ hj : j ∈ J, ∃ p : Fin ℓ, opt = some p ∧ p ∈ H j ∧ ∀ j' ∈ J, j' ≠ j → p ∉ H j' := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨p, hp1, hp2⟩ := hex_priv j hj
      exact ⟨some p, fun _ => ⟨p, rfl, hp1, hp2⟩⟩
    · exact ⟨none, fun h => absurd h hj⟩
  choose optCol hoptCol using hchooseOpt
  -- Define auxiliary assignments for `c`, `L`, and `ov`.
  let cAssign : Fin m → Bool := fun j => decide (j ∈ J)
  let LAssign : Fin h × Fin ℓ → Bool := fun ip =>
    decide (∃ idx ∈ T, rowOf idx = ip.1 ∧ optCol (colOf idx) = some ip.2)
  let ovAssign : Fin ℓ → Bool := fun p =>
    decide (¬ ∃ j ∈ J, optCol j = some p)
  -- Check `atMostK k (h * ℓ)` on `LAssign ∘ finProdFinEquiv.symm`.
  have hL_amk : atMostK k (h * ℓ) (fun idx => LAssign (finProdFinEquiv.symm idx)) = true := by
    rw [atMostK_eq_true_iff]
    let S := Finset.univ.filter fun idx : Fin (h * ℓ) => LAssign (finProdFinEquiv.symm idx) = true
    let g : Fin n → Finset (Fin (h * ℓ)) := fun idx =>
      match optCol (colOf idx) with
      | none => ∅
      | some p => {finProdFinEquiv (rowOf idx, p)}
    have hS_sub : S ⊆ T.biUnion g := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, LAssign, decide_eq_true_eq] at hu
      obtain ⟨idx, hidx, hrow, hopt⟩ := hu
      refine Finset.mem_biUnion.mpr ⟨idx, hidx, ?_⟩
      simp only [g, hopt, Finset.mem_singleton]
      have hpair : finProdFinEquiv.symm u = (rowOf idx, (finProdFinEquiv.symm u).2) :=
        Prod.ext hrow.symm rfl
      have : u = finProdFinEquiv (rowOf idx, (finProdFinEquiv.symm u).2) := by
        rw [← hpair, Equiv.apply_symm_apply]
      exact this
    have hcard_le : S.card ≤ T.card := by
      calc
        S.card ≤ (T.biUnion g).card := Finset.card_le_card hS_sub
        _ ≤ ∑ idx ∈ T, (g idx).card := Finset.card_biUnion_le
        _ ≤ ∑ _idx ∈ T, 1 := Finset.sum_le_sum fun idx _ => by
            dsimp only [g]; cases optCol (colOf idx) <;> simp
        _ = T.card := by simp
    exact hcard_le.trans hle
  obtain ⟨amkAssign, hamkSat⟩ := (encodes_iff.mp hAMK _).mp hL_amk
  -- For each `p : Fin ℓ` with `ovAssign p = false`, at most one `c_j` in `invColList H p` is true.
  have hov_amo : ∀ p : Fin ℓ, ∃ σp : Fin (invColList H p).length → Bool,
      ovAssign p = false →
        (seqCounterAMO (invColList H p).length).eval
          (Sum.elim (fun a : Fin (invColList H p).length =>
            cAssign ((invColList H p)[a.val]'a.isLt)) σp) = true := by
    intro p
    by_cases hov0 : ovAssign p = false
    · have hamo : atMostOne (invColList H p).length
          (fun a => cAssign ((invColList H p)[a.val]'a.isLt)) = true := by
        rw [atMostOne_eq_true_iff]
        intro a₁ a₂ h₁ h₂
        simp only [cAssign, decide_eq_true_eq] at h₁ h₂
        simp only [ovAssign, decide_eq_false_iff_not, not_not] at hov0
        obtain ⟨j₀, hj₀, hopt0⟩ := hov0
        obtain ⟨p₀, hp0eq, -, hpriv⟩ := hoptCol j₀ hj₀
        have hp_eq : p₀ = p := Option.some.inj (hp0eq.symm.trans hopt0)
        subst hp_eq
        have hj1_mem : (invColList H p₀)[a₁.val]'a₁.isLt ∈ invColList H p₀ := List.getElem_mem _
        have hj2_mem : (invColList H p₀)[a₂.val]'a₂.isLt ∈ invColList H p₀ := List.getElem_mem _
        simp only [invColList, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
          true_and] at hj1_mem hj2_mem
        have h1eq : (invColList H p₀)[a₁.val]'a₁.isLt = j₀ := by
          by_contra hne
          exact hpriv _ h₁ hne hj1_mem
        have h2eq : (invColList H p₀)[a₂.val]'a₂.isLt = j₀ := by
          by_contra hne
          exact hpriv _ h₂ hne hj2_mem
        have hnd : (invColList H p₀).Nodup := (List.nodup_finRange m).filter _
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (h1eq.trans h2eq.symm))
      obtain ⟨σp, hσp⟩ := (encodes_iff.mp (encodes_seqCounterAMO _) _).mp hamo
      exact ⟨σp, fun _ => hσp⟩
    · exact ⟨fun _ => false, fun h => absurd h hov0⟩
  choose ovAmoAssign hovAmoSat using hov_amo
  -- Assemble the full auxiliary assignment `σ`.
  let σ : DisjunctiveGridAux h m ℓ H mAMK → Bool := fun v =>
    match v with
    | .grid i p => LAssign (i, p)
    | .occ j => cAssign j
    | .over p => ovAssign p
    | .amk a => amkAssign a
    | .ovAmo p a => ovAmoAssign p a
  refine ⟨σ, ?_⟩
  unfold disjunctiveGridCNF
  simp only [CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- (6) `AtMost_k(L)`
    rw [CNF.eval_relabel]
    have hcomp : Sum.elim τ σ ∘
        Sum.elim (fun idx : Fin (h * ℓ) =>
            Sum.inr (.grid (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2))
          (fun a => Sum.inr (.amk a)) =
        Sum.elim (fun idx => LAssign (finProdFinEquiv.symm idx)) amkAssign := by
      funext w; cases w <;> rfl
    rw [hcomp]
    exact hamkSat
  · -- (7) `¬M_{i,j} ∨ c_j`
    rw [CNF.eval_map_eq_true_iff]
    intro idx _
    rw [Clause.eval_eq_true_iff]
    cases hτ : τ idx with
    | false => exact ⟨(Sum.inl idx, false), by simp, by simp [hτ]⟩
    | true =>
      refine ⟨(Sum.inr (.occ (colOf idx)), true), by simp [colOf], ?_⟩
      simp only [Sum.elim_inr, σ, cAssign, decide_eq_true_eq]
      exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hτ⟩, rfl⟩
  · -- (11) `¬M_{i,j} ∨ ⋁_{p ∈ H_j} L_{i,p}`
    rw [CNF.eval_map_eq_true_iff]
    intro idx _
    rw [Clause.eval_eq_true_iff]
    cases hτ : τ idx with
    | false => exact ⟨(Sum.inl idx, false), List.mem_cons_self, by simp [hτ]⟩
    | true =>
      have hidxT : idx ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hτ⟩
      have hcolJ : colOf idx ∈ J := Finset.mem_image.mpr ⟨idx, hidxT, rfl⟩
      obtain ⟨p, hopt, hpH, -⟩ := hoptCol (colOf idx) hcolJ
      refine ⟨(Sum.inr (.grid (rowOf idx) p), true), ?_, ?_⟩
      · refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, ?_, rfl⟩)
        exact List.mem_filter.mpr ⟨List.mem_finRange p, by simpa [colOf] using hpH⟩
      · simp only [Sum.elim_inr, σ, LAssign, decide_eq_true_eq]
        exact ⟨idx, hidxT, rfl, hopt⟩
  · -- (12) `ov_p ∨ AtMostOne({c_j | p ∈ H_j})`
    rw [CNF.eval_flatMap_eq_true_iff]
    intro p _
    rw [eval_gatedCNF_eq_true_iff]
    cases hovp : ovAssign p with
    | true => left; simp [Literal.eval, σ, hovp]
    | false =>
      right
      rw [CNF.eval_relabel]
      have hcomp : Sum.elim τ σ ∘
          Sum.elim (fun idx : Fin (invColList H p).length =>
              Sum.inr (.occ ((invColList H p)[idx.val]'idx.isLt)))
            (fun a => Sum.inr (.ovAmo p a)) =
          Sum.elim (fun a : Fin (invColList H p).length =>
              cAssign ((invColList H p)[a.val]'a.isLt)) (ovAmoAssign p) := by
        funext w; cases w <;> rfl
      rw [hcomp]
      exact hovAmoSat p hovp
  · -- (13) `¬L_{i,p} ∨ ¬ov_p`
    rw [CNF.eval_flatMap_eq_true_iff]
    intro i _
    rw [CNF.eval_map_eq_true_iff]
    intro p _
    rw [Clause.eval_eq_true_iff]
    cases hL : LAssign (i, p) with
    | false => exact ⟨(Sum.inr (.grid i p), false), by simp, by simp [σ, hL]⟩
    | true =>
      refine ⟨(Sum.inr (.over p), false), by simp, ?_⟩
      simp only [LAssign, decide_eq_true_eq] at hL
      obtain ⟨idx, hidx, -, hopt⟩ := hL
      have hj : colOf idx ∈ J := Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
      change ovAssign p = false
      simp only [ovAssign, decide_eq_false_iff_not, not_not]
      exact ⟨colOf idx, hj, hopt⟩

/-! ### Theorem `thm:disjunctive-compression` (`main.tex:213-215, 853-872`) -/

/-- **Theorem `thm:disjunctive-compression`** (`main.tex:213-215, 853-872`):
For all `2 ≤ k` and `n : ℕ`, there exists a CNF encoding of `AtMost_k(x₁, ..., xₙ)` using
`2n + O(√(n k³ (log_k n)³))` clauses and `O(√(n k³ (log_k n)³))` auxiliary variables. -/
theorem thm_disjunctive_compression :
    ∃ C : ℝ, 0 < C ∧ ∀ k n : ℕ, 2 ≤ k →
      ∃ (m : ℕ) (φ : CNF (Fin n ⊕ Fin m)),
        Encodes (atMostK k n) φ ∧
        (φ.length : ℝ) ≤
          2 * (n : ℝ) + C * Real.sqrt ((n : ℝ) * (k : ℝ) ^ 3 * (Real.logb k n) ^ 3) ∧
        (m : ℝ) ≤ C * Real.sqrt ((n : ℝ) * (k : ℝ) ^ 3 * (Real.logb k n) ^ 3) := by
  refine ⟨600, by norm_num, fun k n hk => ?_⟩
  by_cases hnk : n < k
  · -- When `n < k`, `AtMost_k(x₁, ..., xₙ)` is identically true.
    refine ⟨0, [], ?_, ?_, ?_⟩
    · rw [encodes_iff]
      intro τ
      rw [atMostK_eq_true_iff]
      simp only [CNF.eval_nil, exists_const, iff_true]
      exact (Finset.card_le_univ _).trans (by simp; omega)
    · have h0 : 0 ≤ Real.sqrt ((n : ℝ) * (k : ℝ) ^ 3 * (Real.logb k n) ^ 3) := Real.sqrt_nonneg _
      simp only [List.length_nil, Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp only [Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · have hkn : k ≤ n := by omega
    have hk1R : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hkposR : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb (k : ℝ) (n : ℝ) := by
      rw [← Real.logb_self_eq_one hk1R]
      exact Real.logb_le_logb_of_le hk1R hkposR (by exact_mod_cast hkn)
    set Lr : ℝ := Real.logb (k : ℝ) (n : ℝ)
    set S : ℝ := Real.sqrt ((n : ℝ) * (k : ℝ) ^ 3 * Lr ^ 3)
    have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
    by_cases hsmall : (n : ℝ) ≤ (k : ℝ) ^ 3 * Lr ^ 3
    · -- Small regime: linear encoding has `≤ 16n` clauses and `≤ 3n` aux vars, and `n ≤ S`.
      obtain ⟨mLin, φLin, hEncLin, hLenLin, hAuxLin⟩ := exists_linear_amk_encoding k n
      have hn_le_S : (n : ℝ) ≤ S := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have h1 : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((k : ℝ) ^ 3 * Lr ^ 3) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        linarith [sq (n : ℝ)]
      refine ⟨mLin, φLin, hEncLin, ?_, ?_⟩
      · have hcl : (φLin.length : ℝ) ≤ 16 * (n : ℝ) := by exact_mod_cast hLenLin
        linarith
      · have hmR : (mLin : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hAuxLin
        linarith
    · -- Asymptotic regime: `(k : ℝ)^3 * Lr^3 < (n : ℝ)`.
      push Not at hsmall
      obtain ⟨q, ℋ, hq_lo, hq_hi, hℋ_unif, hℋ_cf, -, hℋ_sq⟩ :=
        reed_solomon_cover_free_explicit hk hkn
      let ℓ : ℕ := q * q
      let m : ℕ := Nat.ceil (Real.sqrt ((n : ℝ) * (k : ℝ) * Lr))
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith
      have hm_ge : Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) ≤ (m : ℝ) := Nat.le_ceil _
      have hm_le : (m : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) := by
        have hlt : (m : ℝ) < Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) + 1 :=
          Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
        linarith
      have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by linarith) hm_ge
        exact_mod_cast this
      have hm_le_ℋ : m ≤ ℋ.card := Nat.ceil_le.mpr hℋ_sq
      -- Select `m` distinct sets `H : Fin m → Finset (Fin ℓ)` from `ℋ`.
      let eℋ : ℋ ≃ Fin ℋ.card := Fintype.equivFinOfCardEq (Fintype.card_coe ℋ)
      let H : Fin m → Finset (Fin ℓ) := fun j => (eℋ.symm (Fin.castLE hm_le_ℋ j)).1
      have hH_inj : Function.Injective H := by
        intro a b hab
        have hsub : eℋ.symm (Fin.castLE hm_le_ℋ a) = eℋ.symm (Fin.castLE hm_le_ℋ b) :=
          Subtype.ext hab
        have hfin := eℋ.symm.injective hsub
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      have hH_sub : Finset.univ.image H ⊆ ℋ := by
        intro G hG
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
        exact (eℋ.symm (Fin.castLE hm_le_ℋ j)).2
      have hH_cf : IsCoverFree (k - 1) (Finset.univ.image H) := by
        intro G hG 𝒢 h𝒢 hcard
        refine hℋ_cf G (hH_sub hG) 𝒢 ?_ hcard
        intro X hX
        have hX' := h𝒢 hX
        rw [Finset.mem_erase] at hX' ⊢
        exact ⟨hX'.1, hH_sub hX'.2⟩
      have hH_card : ∀ j : Fin m, (H j).card = q := fun j =>
        hℋ_unif (H j) (eℋ.symm (Fin.castLE hm_le_ℋ j)).2
      let h : ℕ := (n + m - 1) / m
      have hnm : n ≤ h * m := by
        have hdiv : m * h + (n + m - 1) % m = n + m - 1 := Nat.div_add_mod (n + m - 1) m
        rw [mul_comm] at hdiv
        have hmod := Nat.mod_lt (n + m - 1) hm_pos
        omega
      obtain ⟨mAMK, φAMK, hAMK_enc, hAMK_len, hAMK_aux⟩ := exists_linear_amk_encoding k (h * ℓ)
      let φ0 := disjunctiveGridCNF n h m ℓ hm_pos hnm H mAMK φAMK
      have henc0 : Encodes (atMostK k n) φ0 := by
        rw [encodes_iff]
        intro τ
        rw [atMostK_eq_true_iff]
        constructor
        · exact lem_disjunctive_grid_compression_sat n k h m ℓ hm_pos hnm H hH_inj hH_cf
            mAMK φAMK hAMK_enc τ
        · rintro ⟨σ, hσ⟩
          by_contra hgt
          push Not at hgt
          have hfalse := lem_disjunctive_grid_compression_unsat n k h m ℓ hm_pos hnm H
            mAMK φAMK hAMK_enc τ hgt σ
          rw [hfalse] at hσ
          exact Bool.false_ne_true hσ
      -- Relabel auxiliary variables to `Fin mTot`.
      let mTot : ℕ := Fintype.card (DisjunctiveGridAux h m ℓ H mAMK)
      let eAux : DisjunctiveGridAux h m ℓ H mAMK ≃ Fin mTot := Fintype.equivFin _
      let φ := relabelEnc (Equiv.refl (Fin n)) eAux φ0
      have henc : Encodes (atMostK k n) φ := encodes_relabelEnc (Equiv.refl _) eAux henc0
      -- Bound all numeric quantities in terms of `S = √(n k³ Lr³)`.
      have hsumH : ∑ j : Fin m, (H j).card = m * q := by
        simp [hH_card]
      have hmq_le : (m : ℝ) * (q : ℝ) ≤ 8 * S := by
        have hmul : (m : ℝ) * (q : ℝ) ≤
            (2 * Real.sqrt ((n : ℝ) * (k : ℝ) * Lr)) * (4 * (k : ℝ) * Lr) :=
          mul_le_mul hm_le hq_hi (by positivity) (by positivity)
        have hsqS : Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) * ((k : ℝ) * Lr) = S := by
          have h1 : (k : ℝ) * Lr = Real.sqrt (((k : ℝ) * Lr) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
          rw [h1, ← Real.sqrt_mul (by positivity)]
          congr 1; ring
        linarith
      have hℓ_le : (ℓ : ℝ) ≤ 16 * S := by
        have hq2 : (ℓ : ℝ) ≤ (4 * (k : ℝ) * Lr) * (4 * (k : ℝ) * Lr) := by
          have h1 : (ℓ : ℝ) = (q : ℝ) * (q : ℝ) := by simp [ℓ]
          rw [h1]
          exact mul_le_mul hq_hi hq_hi (by positivity) (by positivity)
        have hk2_le_k3 : ((k : ℝ) * Lr) ^ 2 ≤ (k : ℝ) ^ 3 * Lr ^ 3 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
          have hkl1 : (1 : ℝ) ≤ (k : ℝ) * Lr := by nlinarith
          have : ((k : ℝ) * Lr) ^ 2 * 1 ≤ ((k : ℝ) * Lr) ^ 2 * ((k : ℝ) * Lr) :=
            mul_le_mul_of_nonneg_left hkl1 (by positivity)
          linarith
        have hk3_le_S : (k : ℝ) ^ 3 * Lr ^ 3 ≤ S := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have : ((k : ℝ) ^ 3 * Lr ^ 3) * ((k : ℝ) ^ 3 * Lr ^ 3) ≤
              (n : ℝ) * ((k : ℝ) ^ 3 * Lr ^ 3) :=
            mul_le_mul_of_nonneg_right (le_of_lt hsmall) (by positivity)
          linarith [sq ((k : ℝ) ^ 3 * Lr ^ 3)]
        nlinarith
      have hh_le : (h : ℝ) ≤ (n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) + 1 := by
        have hdiv : h ≤ n / m + 1 := by
          have : n + m - 1 ≤ n + m := by omega
          have h1 : h ≤ (n + m) / m := Nat.div_le_div_right this
          rw [Nat.add_div_right _ hm_pos] at h1
          exact h1
        have hdivR : (h : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1 := by
          have h1 : (h : ℝ) ≤ ((n / m : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
          have h2 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := Nat.cast_div_le
          linarith
        have hmono : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hm_ge
        linarith
      have hhℓ_le : (h : ℝ) * (ℓ : ℝ) ≤ 32 * S := by
        have h1 : (h : ℝ) * (ℓ : ℝ) ≤
            ((n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) + 1) * (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_right hh_le (by positivity)
        have hq2 : (ℓ : ℝ) ≤ 16 * ((k : ℝ) ^ 2 * Lr ^ 2) := by
          have : (ℓ : ℝ) = (q : ℝ) * (q : ℝ) := by simp [ℓ]
          rw [this]
          have := mul_le_mul hq_hi hq_hi (by positivity) (by positivity)
          linarith
        have hmain : ((n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ) * Lr)) * (ℓ : ℝ) ≤ 16 * S := by
          have hstep1 : ((n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ) * Lr)) * (ℓ : ℝ) ≤
              ((n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ) * Lr)) * (16 * ((k : ℝ) ^ 2 * Lr ^ 2)) :=
            mul_le_mul_of_nonneg_left hq2 (by positivity)
          have hident : ((n : ℝ) / Real.sqrt ((n : ℝ) * (k : ℝ) * Lr)) *
              ((k : ℝ) ^ 2 * Lr ^ 2) = S := by
            have hsq_pos : 0 < Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) := by linarith
            rw [div_mul_eq_mul_div, div_eq_iff hsq_pos.ne']
            have hprod : S * Real.sqrt ((n : ℝ) * (k : ℝ) * Lr) =
                Real.sqrt (((n : ℝ) * (k : ℝ) ^ 2 * Lr ^ 2) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
              congr 1; ring
            rw [hprod, Real.sqrt_sq (by positivity)]
            ring
          linarith
        linarith
      have hm_le_mq : (m : ℝ) ≤ (m : ℝ) * (q : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          have : 1 ≤ q := by
            have h1 : (1 : ℝ) ≤ (k : ℝ) * Lr := by nlinarith
            have h2 : (1 : ℝ) ≤ (q : ℝ) := le_trans h1 hq_lo
            exact_mod_cast h2
          exact_mod_cast this
        nlinarith
      refine ⟨mTot, φ, henc, ?_, ?_⟩
      · have hlen0 : φ0.length ≤ 2 * n + φAMK.length + h * ℓ + 3 * ∑ j : Fin m, (H j).card :=
          length_disjunctiveGridCNF_le n h m ℓ hm_pos hnm H mAMK φAMK
        have hlen : φ.length ≤ 2 * n + 17 * (h * ℓ) + 3 * (m * q) := by
          have hφeq : φ.length = φ0.length := length_relabelEnc _ _ _
          rw [hsumH] at hlen0
          omega
        have hlenR : (φ.length : ℝ) ≤ 2 * (n : ℝ) + 17 * ((h : ℝ) * (ℓ : ℝ)) +
            3 * ((m : ℝ) * (q : ℝ)) := by
          have : (φ.length : ℝ) ≤ ((2 * n + 17 * (h * ℓ) + 3 * (m * q) : ℕ) : ℝ) := by
            exact_mod_cast hlen
          push_cast at this
          exact this
        linarith
      · have hmcard : mTot = h * ℓ + m + ℓ + mAMK + m * q := by
          simp only [mTot, card_disjunctiveGridAux, sum_invColList_length, hsumH]
        have hmTot_le : mTot ≤ 4 * (h * ℓ) + m + ℓ + m * q := by omega
        have hmR :
            (mTot : ℝ) ≤ 4 * ((h : ℝ) * (ℓ : ℝ)) + (m : ℝ) + (ℓ : ℝ) + (m : ℝ) * (q : ℝ) := by
          have : (mTot : ℝ) ≤ ((4 * (h * ℓ) + m + ℓ + m * q : ℕ) : ℝ) := by
            exact_mod_cast hmTot_le
          push_cast at this
          exact this
        linarith

/-! ### Theorem `thm:am1-clique` — Clique Encoding for `AtMostOne` (`main.tex:377-379, 874-886`) -/

/-- **Theorem `thm:am1-clique`** (`main.tex:377-379, 874-886`):
There exists an encoding for `AtMostOne(x₁, ..., xₙ)` using
`2n + 2√(2n) + O(n^{1/4} (log n)^{3/2})` clauses and
`√(2n) + O(n^{1/4} (log n)^{3/2})` auxiliary variables. -/
theorem thm_am1_clique :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ∃ (m : ℕ) (φ : CNF (Fin n ⊕ Fin m)),
        Encodes (atMostOne n) φ ∧
        (φ.length : ℝ) ≤
          2 * (n : ℝ) + 2 * Real.sqrt (2 * n) +
            C * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((3 : ℝ) / 2) ∧
        (m : ℝ) ≤
          Real.sqrt (2 * n) +
            C * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀pos, hDGC⟩ := thm_disjunctive_compression
  refine ⟨16 + 84 * C₀, by positivity, fun n => ?_⟩
  by_cases hn2 : n < 2
  · -- For `n ≤ 1`, `AtMostOne(x₁, ..., xₙ)` is identically true.
    refine ⟨0, [], ?_, ?_, ?_⟩
    · rw [encodes_iff]
      intro τ
      rw [atMostOne_eq_true_iff]
      simp only [CNF.eval_nil, exists_const, iff_true]
      intro i j _ _
      exact Fin.ext (by omega)
    · have hlog0 : Real.log (n : ℝ) = 0 := by
        interval_cases n <;> simp
      have hterm : (16 + 84 * C₀) * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((3 : ℝ) / 2) = 0 := by
        rw [hlog0, Real.zero_rpow (by norm_num)]; ring
      rw [hterm]
      simp only [List.length_nil, Nat.cast_zero]
      positivity
    · have hlog0 : Real.log (n : ℝ) = 0 := by
        interval_cases n <;> simp
      have hterm : (16 + 84 * C₀) * (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((3 : ℝ) / 2) = 0 := by
        rw [hlog0, Real.zero_rpow (by norm_num)]; ring
      rw [hterm]
      simp only [Nat.cast_zero]
      positivity
  · have hn_ge2 : 2 ≤ n := by omega
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    let p : ℕ := Nat.ceil (Real.sqrt (2 * (n : ℝ))) + 1
    have hsq2n_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    have hp_ge : Real.sqrt (2 * (n : ℝ)) + 1 ≤ (p : ℝ) := by
      push_cast [p]; linarith [Nat.le_ceil (Real.sqrt (2 * (n : ℝ)))]
    have hp_le : (p : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 2 := by
      push_cast [p]; linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (n : ℝ)))]
    have hedge_card : n ≤ Fintype.card (MultipartiteEdge p 1) := by
      rw [card_multipartiteEdge, mul_one, mul_one]
      have hdiv : 2 ∣ p * (p - 1) := Nat.even_mul_pred_self p |>.two_dvd
      have hp1 : Real.sqrt (2 * (n : ℝ)) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : p - 1 = Nat.ceil (Real.sqrt (2 * (n : ℝ))) := by simp [p]
        rw [this]; exact Nat.le_ceil _
      have hreal : 2 * (n : ℝ) ≤ ((p * (p - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        calc
          2 * (n : ℝ) = Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * (n : ℝ)) :=
            (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ (p : ℝ) * ((p - 1 : ℕ) : ℝ) :=
            mul_le_mul (by linarith) hp1 (Real.sqrt_nonneg _) (by linarith)
      have hnat : 2 * n ≤ p * (p - 1) := by exact_mod_cast hreal
      obtain ⟨t, ht⟩ := hdiv
      rw [ht] at hnat ⊢
      have : 2 * t / 2 = t := Nat.mul_div_right t (by norm_num)
      rw [this]; omega
    let edgeOf : Fin n → MultipartiteEdge p 1 :=
      fun i => (Fintype.equivFin (MultipartiteEdge p 1)).symm (Fin.castLE hedge_card i)
    have hedgeOf_inj : Function.Injective edgeOf := by
      intro a b h
      have h1 := (Fintype.equivFin (MultipartiteEdge p 1)).symm.injective h
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    -- Apply disjunctive grid compression for `AtMostTwo(v₁, ..., v_p)`.
    obtain ⟨mAMT, φAMT, hAMT_enc, hAMT_len, hAMT_aux⟩ := hDGC 2 p le_rfl
    let edgeClauses : CNF (Fin n ⊕ (Fin p ⊕ Fin mAMT)) :=
      (List.finRange n).flatMap fun i =>
        [ [(Sum.inl i, false), (Sum.inr (Sum.inl (edgeOf i).fst.1), true)],
          [(Sum.inl i, false), (Sum.inr (Sum.inl (edgeOf i).snd.1), true)] ]
    let amtClauses : CNF (Fin n ⊕ (Fin p ⊕ Fin mAMT)) :=
      φAMT.relabel (Sum.elim (fun v => Sum.inr (Sum.inl v)) (fun a => Sum.inr (Sum.inr a)))
    let φ0 : CNF (Fin n ⊕ (Fin p ⊕ Fin mAMT)) := edgeClauses ++ amtClauses
    have henc0 : Encodes (atMostOne n) φ0 := by
      rw [encodes_iff]
      intro τ
      rw [atMostOne_eq_true_iff]
      constructor
      · intro hamo
        let vAssign : Fin p → Bool := fun v =>
          decide (∃ i : Fin n, τ i = true ∧ ((edgeOf i).fst.1 = v ∨ (edgeOf i).snd.1 = v))
        have hv_amt : atMostK 2 p vAssign = true := by
          rw [atMostK_eq_true_iff]
          by_cases hex : ∃ i : Fin n, τ i = true
          · obtain ⟨i₀, hi₀⟩ := hex
            have hsub : (Finset.univ.filter fun v : Fin p => vAssign v = true) ⊆
                {(edgeOf i₀).fst.1, (edgeOf i₀).snd.1} := by
              intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, vAssign,
                decide_eq_true_eq] at hv
              obtain ⟨i, hi, hiv⟩ := hv
              have heq := hamo i i₀ hi hi₀
              subst heq
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hiv with rfl | rfl
              · left; rfl
              · right; rfl
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · push Not at hex
            have hemp : (Finset.univ.filter fun v : Fin p => vAssign v = true) = ∅ := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, vAssign, decide_eq_true_eq, not_exists]
              intro i h
              exact hex i h.1
            rw [hemp]; simp
        obtain ⟨σAMT, hσAMT⟩ := (encodes_iff.mp hAMT_enc vAssign).mp hv_amt
        refine ⟨Sum.elim vAssign σAMT, ?_⟩
        simp only [φ0, CNF.eval_append, Bool.and_eq_true]
        constructor
        · rw [CNF.eval_flatMap_eq_true_iff]
          intro i _
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true]
          constructor
          · rw [Clause.eval_eq_true_iff]
            cases hτ : τ i with
            | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτ]⟩
            | true =>
              refine ⟨(Sum.inr (Sum.inl (edgeOf i).fst.1), true), by simp, ?_⟩
              simp only [Sum.elim_inr, Sum.elim_inl, vAssign, decide_eq_true_eq]
              exact ⟨i, hτ, Or.inl rfl⟩
          · rw [Clause.eval_eq_true_iff]
            cases hτ : τ i with
            | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτ]⟩
            | true =>
              refine ⟨(Sum.inr (Sum.inl (edgeOf i).snd.1), true), by simp, ?_⟩
              simp only [Sum.elim_inr, Sum.elim_inl, vAssign, decide_eq_true_eq]
              exact ⟨i, hτ, Or.inr rfl⟩
        · rw [CNF.eval_relabel]
          have hcomp : Sum.elim τ (Sum.elim vAssign σAMT) ∘
              Sum.elim (fun v => Sum.inr (Sum.inl v)) (fun a => Sum.inr (Sum.inr a)) =
              Sum.elim vAssign σAMT := by
            funext w; cases w <;> rfl
          rw [hcomp]
          exact hσAMT
      · rintro ⟨σ, hσ⟩ a b ha hb
        simp only [φ0, CNF.eval_append, Bool.and_eq_true] at hσ
        obtain ⟨hedge, hamt⟩ := hσ
        rw [CNF.eval_flatMap_eq_true_iff] at hedge
        let vVal : Fin p → Bool := fun v => σ (Sum.inl v)
        have he_imp : ∀ i : Fin n, τ i = true →
            vVal (edgeOf i).fst.1 = true ∧ vVal (edgeOf i).snd.1 = true := by
          intro i hi
          have h := hedge i (List.mem_finRange i)
          simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true] at h
          constructor
          · rcases (Clause.eval_eq_true_iff _ _).mp h.1 with ⟨l, hl, hval⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp_all [vVal]
          · rcases (Clause.eval_eq_true_iff _ _).mp h.2 with ⟨l, hl, hval⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> simp_all [vVal]
        have hv_amt : atMostK 2 p vVal = true := by
          rw [CNF.eval_relabel] at hamt
          refine (encodes_iff.mp hAMT_enc vVal).mpr ⟨fun r => σ (Sum.inr r), ?_⟩
          have hcomp : Sum.elim τ σ ∘
              Sum.elim (fun v => Sum.inr (Sum.inl v)) (fun r => Sum.inr (Sum.inr r)) =
              Sum.elim vVal (fun r => σ (Sum.inr r)) := by
            funext w; cases w <;> rfl
          rw [hcomp] at hamt
          exact hamt
        have hv_le2 : (Finset.univ.filter fun v : Fin p => vVal v = true).card ≤ 2 :=
          atMostK_eq_true_iff.mp hv_amt
        have hv_amt2 : ∀ a b c : Fin p, a ≠ b → a ≠ c → b ≠ c →
            ¬ (vVal a = true ∧ vVal b = true ∧ vVal c = true) := by
          intro v₁ v₂ v₃ h12 h13 h23 ⟨hv1, hv2, hv3⟩
          have hsub : ({v₁, v₂, v₃} : Finset (Fin p)) ⊆
              Finset.univ.filter fun v : Fin p => vVal v = true := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hv with rfl | rfl | rfl <;> assumption
          have hcard3 : ({v₁, v₂, v₃} : Finset (Fin p)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
            simp [h12, h13]
          have := hcard3 ▸ Finset.card_le_card hsub
          omega
        have ha1 := (he_imp a ha).1
        have ha2 := (he_imp a ha).2
        have hb1 := (he_imp b hb).1
        have hb2 := (he_imp b hb).2
        set u1 := (edgeOf a).fst.1
        set u2 := (edgeOf a).snd.1
        set w1 := (edgeOf b).fst.1
        set w2 := (edgeOf b).snd.1
        have hu12 : u1 < u2 := (edgeOf a).part_lt
        have hw12 : w1 < w2 := (edgeOf b).part_lt
        have hw1_in : w1 = u1 ∨ w1 = u2 := by
          by_contra hnot
          push Not at hnot
          exact hv_amt2 u1 u2 w1 (ne_of_lt hu12) (Ne.symm hnot.1) (Ne.symm hnot.2) ⟨ha1, ha2, hb1⟩
        have hw2_in : w2 = u1 ∨ w2 = u2 := by
          by_contra hnot
          push Not at hnot
          exact hv_amt2 u1 u2 w2 (ne_of_lt hu12) (Ne.symm hnot.1) (Ne.symm hnot.2) ⟨ha1, ha2, hb2⟩
        have hp1 : w1 = u1 := by
          rcases hw1_in with h1 | h1 <;> rcases hw2_in with h2 | h2
          · exact h1
          · exact h1
          · exfalso; rw [h1, h2] at hw12; exact lt_asymm hu12 hw12
          · exfalso; rw [h1, h2] at hw12; exact lt_irrefl _ hw12
        have hp2 : w2 = u2 := by
          rcases hw2_in with h2 | h2
          · exfalso; rw [hp1, h2] at hw12; exact lt_irrefl _ hw12
          · exact h2
        have hf1 : (edgeOf a).fst = (edgeOf b).fst :=
          Prod.ext hp1.symm (Subsingleton.elim _ _)
        have hf2 : (edgeOf a).snd = (edgeOf b).snd :=
          Prod.ext hp2.symm (Subsingleton.elim _ _)
        exact hedgeOf_inj (MultipartiteEdge.ext hf1 hf2)
    let eAux : Fin p ⊕ Fin mAMT ≃ Fin (p + mAMT) := finSumFinEquiv
    let φ := relabelEnc (Equiv.refl (Fin n)) eAux φ0
    have henc : Encodes (atMostOne n) φ := encodes_relabelEnc (Equiv.refl _) eAux henc0
    -- Asymptotic bounds in terms of `T := n^{1/4} * (log n)^{3/2}`.
    set T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((3 : ℝ) / 2)
    have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn_ge : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hn14_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hT_ge : (1 : ℝ) / 4 ≤ T := by
      have h1 : ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) ≤ (Real.log n) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by norm_num) hlogn_ge (by norm_num)
      have h2 : (1 : ℝ) / 4 ≤ ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2) := by
        rw [show ((1 : ℝ) / 4 : ℝ) = ((1 : ℝ) / 2) ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have h3 : (1 : ℝ) / 4 ≤ (Real.log n) ^ ((3 : ℝ) / 2) := le_trans h2 h1
      have : (1 : ℝ) * ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((3 : ℝ) / 2) :=
        mul_le_mul hn14_ge1 h3 (by norm_num) (by positivity)
      linarith
    have hp_le_4sq : (p : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsqn : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      linarith
    have hlogb_le : Real.logb (2 : ℝ) (p : ℝ) ≤ 6 * Real.log (n : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp_le_n3 : (p : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
        have hsqn_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have h4n_le : 4 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        linarith
      have hlogp : Real.log (p : ℝ) ≤ 3 * Real.log (n : ℝ) := by
        have h1 := Real.log_le_log hp_pos hp_le_n3
        rw [Real.log_pow] at h1
        simpa using h1
      rw [← Real.log_div_log]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      nlinarith
    have hsqrt_p_le :
        Real.sqrt ((p : ℝ) * (2 : ℝ) ^ 3 * (Real.logb (2 : ℝ) (p : ℝ)) ^ 3) ≤ 84 * T := by
      have hT_nonneg : 0 ≤ T := by positivity
      rw [Real.sqrt_le_left (by positivity)]
      have hp_rpow : (p : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rwa [Real.sqrt_eq_rpow] at hp_le_4sq
      have hlogb_nonneg : 0 ≤ Real.logb (2 : ℝ) (p : ℝ) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hcub : (Real.logb (2 : ℝ) (p : ℝ)) ^ 3 ≤ (6 * Real.log (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlogb_nonneg hlogb_le 3
      have hprod : (p : ℝ) * (2 : ℝ) ^ 3 * (Real.logb (2 : ℝ) (p : ℝ)) ^ 3 ≤
          (4 * (n : ℝ) ^ ((1 : ℝ) / 2)) * 8 * (216 * (Real.log (n : ℝ)) ^ 3) := by
        have h1 : (p : ℝ) * (2 : ℝ) ^ 3 ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 2)) * 8 := by linarith
        have h2 : (Real.logb (2 : ℝ) (p : ℝ)) ^ 3 ≤ 216 * (Real.log (n : ℝ)) ^ 3 := by
          linarith [show (6 * Real.log (n : ℝ)) ^ 3 = 216 * (Real.log (n : ℝ)) ^ 3 by ring]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hTsq : T ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3 := by
        have h1 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [sq, ← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]; norm_num
        have h2 : ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 = (Real.log (n : ℝ)) ^ 3 := by
          rw [sq, ← Real.rpow_add hlogn_pos]
          norm_num
        calc
          T ^ 2 = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 := by
            simp only [T]; ring
          _ = (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (n : ℝ)) ^ 3 := by rw [h1, h2]
      have hTsq_nonneg : 0 ≤ T ^ 2 := sq_nonneg T
      nlinarith
    have hlen_edge : edgeClauses.length = 2 * n := by
      simp only [edgeClauses, List.length_flatMap]
      have hrep : ((List.finRange n).map fun i : Fin n =>
          ([[(Sum.inl i, false), (Sum.inr (Sum.inl (edgeOf i).fst.1), true)],
            [(Sum.inl i, false), (Sum.inr (Sum.inl (edgeOf i).snd.1), true)]] :
            CNF (Fin n ⊕ (Fin p ⊕ Fin mAMT))).length) = List.replicate n 2 := by
        apply List.ext_getElem <;> simp
      rw [hrep, List.sum_replicate, smul_eq_mul, mul_comm]
    refine ⟨p + mAMT, φ, henc, ?_, ?_⟩
    · have hlen : (φ.length : ℝ) = 2 * (n : ℝ) + (φAMT.length : ℝ) := by
        have hnat : φ.length = 2 * n + φAMT.length := by
          rw [length_relabelEnc]
          simp [φ0, CNF.relabel, amtClauses, List.length_append, hlen_edge]
        exact_mod_cast hnat
      rw [hlen]
      have hAMT_len' : (φAMT.length : ℝ) ≤ 2 * (p : ℝ) + C₀ * (84 * T) := by
        have h1 : (φAMT.length : ℝ) ≤
            2 * (p : ℝ) + C₀ * Real.sqrt ((p : ℝ) * (2 : ℝ) ^ 3 * (Real.logb 2 p) ^ 3) := by
          simpa using hAMT_len
        nlinarith
      nlinarith
    · have hAMT_aux' : (mAMT : ℝ) ≤ C₀ * (84 * T) := by
        have h1 : (mAMT : ℝ) ≤
            C₀ * Real.sqrt ((p : ℝ) * (2 : ℝ) ^ 3 * (Real.logb 2 p) ^ 3) := by
          simpa using hAMT_aux
        nlinarith
      push_cast
      nlinarith

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-vacuity witness: there exists a nontrivial `n = 8` propagation-complete `AtMostOne`
encoding. -/
theorem nonvacuity_propagationComplete_atMostOne :
    ∃ (m : ℕ) (φ : CNF (Fin 8 ⊕ Fin m)), IsPropagationComplete (atMostOne 8) φ :=
  ⟨8, seqCounterAMO 8, isPropagationComplete_seqCounterAMO 8⟩

/-- Non-vacuity witness: there exists a nontrivial `2`-cover-free family of uniform subsets with
at least `9` members. -/
theorem nonvacuity_coverFree :
    ∃ (q : ℕ) (ℋ : Finset (Finset (Fin (q * q)))),
      3 ≤ q ∧ 9 ≤ ℋ.card ∧ (∀ H ∈ ℋ, H.card = q) ∧ IsCoverFree 2 ℋ := by
  obtain ⟨q, ℋ, hq_lo, -, hunif, hcf, hcard, -⟩ :=
    reed_solomon_cover_free_explicit (k := 3) (n := 9) (by omega) (by omega)
  have hlog : Real.logb (3 : ℝ) (9 : ℝ) = 2 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hq3 : 3 ≤ q := by
    have : (3 : ℝ) * 2 ≤ (q : ℝ) := by simpa [hlog] using hq_lo
    have : (3 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨q, ℋ, hq3, hcard, hunif, hcf⟩

end Papers.arxiv_2603_28954
