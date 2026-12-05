module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Rishav Gupta, Li Zeyong,
   "Hardness Amplification for (Sparse) LPN", arXiv:2605.10056,
   https://arxiv.org/abs/2605.10056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10056.LPNDefs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic

/-!
# Decodability of Approximate-Sparse LPN

This module formalizes Section 2.5 (`prelims.tex:369-466`) of
"Hardness Amplification for (Sparse) LPN" (`arXiv:2605.10056`).

## Main results

* `Papers.arxiv_2605_10056.ber_inner_product_eq`, `ber_inner_product_ge`,
  `ber_inner_product_counterexample`: exact binary sparse inner-product parity probability,
  repaired lower bound under $2\sigma \le n$, and counterexample at $(n, \sigma) = (3, 2)$
  (`prelims.tex:373-384`, Lemma `lem:ber_inner_product`).
* `Papers.arxiv_2605_10056.general_support_eq`, `general_support_ge`: $q$-ary sparse
  inner-product non-vanishing probability (`prelims.tex:385-397`, Lemma `general_support`).
* `Papers.arxiv_2605_10056.decode_sparse_binary`, `Papers.arxiv_2605_10056.decode_sparse_field`:
  unique decoding for approximate-sparse LPN over $\mathbb{F}_2$ and $\mathbb{F}_q$
  (`prelims.tex:400-465`, Lemmas `decode_sparse` and `decode_sparse_q`).
-/

public section

namespace Papers.arxiv_2605_10056

open Real Matrix Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Inner-Product Non-Vanishing for Sparse Bernoulli Vectors -/

/-- Restricting an i.i.d. vector of length `n` along an injective coordinate map `e : Fin k ↪ Fin n`
yields an i.i.d. vector of length `k`. -/
private theorem iid_map_restrict {α : Type*} [Finite α]
    (μ : PMF α) {n k : ℕ} (e : Fin k ↪ Fin n) :
    (PMF.iid μ n).map (fun v j ↦ v (e j)) = PMF.iid μ k := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S : Finset (Fin n) := Finset.univ.map e
  ext w
  rw [PMF.map_apply, tsum_fintype, PMF.iid_apply]
  let fiberEquiv : {v : Fin n → α // w = fun j ↦ v (e j)} ≃ ({i : Fin n // i ∉ S} → α) :=
    { toFun := fun v i ↦ v.1 i.1
      invFun := fun g ↦
        ⟨fun i ↦ if h : i ∈ S then
            w (Classical.choose (Finset.mem_map.mp h))
          else g ⟨i, h⟩, by
          funext j
          have hj : e j ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
          simp only [hj, ↓reduceDIte]
          have hch := (Classical.choose_spec (Finset.mem_map.mp hj)).2
          rw [e.injective hch]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        funext i
        by_cases h : i ∈ S
        · simp only [h, ↓reduceDIte]
          have hch := (Classical.choose_spec (Finset.mem_map.mp h)).2
          have hv2 : w (Classical.choose (Finset.mem_map.mp h)) =
              v.1 (e (Classical.choose (Finset.mem_map.mp h))) :=
            congrFun v.2 (Classical.choose (Finset.mem_map.mp h))
          rw [hv2, hch]
        · simp [h]
      right_inv := fun g ↦ by
        funext i
        simp [i.2] }
  trans (∑ v ∈ Finset.univ.filter (fun b : Fin n → α ↦ w = fun j ↦ b (e j)), PMF.iid μ n v)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : w = fun j ↦ b (e j) <;> simp [h]
  rw [← Finset.sum_coe_sort]
  have hrew : (∑ v : {v : Fin n → α // v ∈ Finset.univ.filter (fun b ↦ w = fun j ↦ b (e j))},
      PMF.iid μ n v.1) =
      ∑ v : {v : Fin n → α // w = fun j ↦ v (e j)}, PMF.iid μ n v.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦ by simp) _ _ fun _ ↦ rfl
  rw [hrew]
  have hprod_split : ∀ v : {v : Fin n → α // w = fun j ↦ v (e j)},
      PMF.iid μ n v.1 =
        (∏ j : Fin k, μ (w j)) * ∏ i : {i : Fin n // i ∉ S}, μ (v.1 i.1) := fun v ↦ by
    rw [PMF.iid_apply, ← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact congrArg μ (congrFun v.2 j).symm
    · rw [← Finset.prod_coe_sort]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl
  simp_rw [hprod_split, ← Finset.mul_sum]
  have hcompl_sum : (∑ v : {v : Fin n → α // w = fun j ↦ v (e j)},
      ∏ i : {i : Fin n // i ∉ S}, μ (v.1 i.1)) = 1 := by
    rw [Fintype.sum_equiv fiberEquiv
        (fun v ↦ ∏ i : {i : Fin n // i ∉ S}, μ (v.1 i.1))
        (fun g ↦ ∏ i : {i : Fin n // i ∉ S}, μ (g i)) (fun _ ↦ rfl),
      ← Fintype.prod_sum]
    have h1 : ∑ a : α, μ a = 1 := by
      simpa [tsum_fintype] using μ.tsum_coe
    simp [h1]
  rw [hcompl_sum, mul_one]

/-- Exact distribution of the inner product $\langle a, u \rangle$ for $a \sim \mathrm{Ber}(p)^n$
over $\mathbb{F}_2$: it follows $\mathrm{Ber}(\theta_{\|u\|_0}(p))$. -/
theorem bernoulliZMod2_dotProduct_law {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (u : Fin n → ZMod 2) :
    (PMF.iid (bernoulliZMod2 p h0 h1) n).map (fun a ↦ dotProduct a u) =
      bernoulliZMod2 (theta (hammingNorm u) p)
        (theta_mem_Icc (hammingNorm u) h0 h1).1 (theta_mem_Icc (hammingNorm u) h0 h1).2 := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ u i ≠ 0
  have hScard : S.card = hammingNorm u := rfl
  let eS : Fin (hammingNorm u) ≃ {i : Fin n // i ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let e : Fin (hammingNorm u) ↪ Fin n :=
    ⟨fun j ↦ (eS j).1, fun j₁ j₂ h ↦ eS.injective (Subtype.ext h)⟩
  have hdot : ∀ a : Fin n → ZMod 2,
      dotProduct a u = ∑ j : Fin (hammingNorm u), a (e j) := fun a ↦ by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_coe_sort]
      refine (Fintype.sum_equiv eS _ _ fun j ↦ ?_).symm
      have hu1 : u (eS j).1 = 1 := by
        have hne : u (eS j).1 ≠ 0 := (Finset.mem_filter.mp (eS j).2).2
        exact ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (u (eS j).1)).resolve_left hne
      rw [hu1, mul_one]
      rfl
    · intro i _ hi
      have h0u : u i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0u]
  have hcomp : (fun a : Fin n → ZMod 2 ↦ dotProduct a u) =
      (fun x : Fin (hammingNorm u) → ZMod 2 ↦ ∑ j, x j) ∘ (fun a j ↦ a (e j)) := by
    funext a
    exact hdot a
  rw [hcomp, ← PMF.map_comp, iid_map_restrict, sum_bernoulliZMod2_eq]

/-- Lemma `lem:ber_inner_product` (exact equality, `prelims.tex:373-384`): for
$a \sim \mathrm{Ber}(\sigma / n)^n$ and any $u \in \mathbb{F}_2^n$,
$\Pr[\langle a, u \rangle \neq 0] = (1 - (1 - 2\sigma / n)^{\|u\|_0}) / 2$. -/
theorem ber_inner_product_eq {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n) (u : Fin n → ZMod 2) :
    ((approxSparseRowDistBinary n σ hn hσ).toOuterMeasure {a | dotProduct a u ≠ 0}).toReal =
      (1 - (1 - 2 * ((σ : ℝ) / n)) ^ hammingNorm u) / 2 := by
  have hpre : {a : Fin n → ZMod 2 | dotProduct a u ≠ 0} =
      (fun a ↦ dotProduct a u) ⁻¹' {1} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    have hz : dotProduct a u = 0 ∨ dotProduct a u = 1 :=
      (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (dotProduct a u)
    rcases hz with h | h <;> simp [h]
  rw [hpre, ← PMF.toOuterMeasure_map_apply, approxSparseRowDistBinary_map,
    bernoulliZMod2_dotProduct_law, PMF.toOuterMeasure_apply_singleton,
    bernoulliZMod2_toReal_one]
  rfl

/-- Lemma `lem:ber_inner_product` (repaired lower bound, `prelims.tex:373-384`): under the sharp
hypothesis $2\sigma \le n$, for every nonzero $u \in \mathbb{F}_2^n$,
$\Pr[\langle a, u \rangle \neq 0] \ge \sigma / n$. -/
theorem ber_inner_product_ge {n σ : ℕ} (hn : 0 < n) (h2σ : 2 * σ ≤ n)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    (σ : ℝ) / n ≤
      ((approxSparseRowDistBinary n σ hn (by omega)).toOuterMeasure
        {a | dotProduct a u ≠ 0}).toReal := by
  rw [ber_inner_product_eq]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_le : 2 * ((σ : ℝ) / n) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hn0]
    exact_mod_cast h2σ
  have hbase0 : 0 ≤ 1 - 2 * ((σ : ℝ) / n) := by linarith
  have hbase1 : 1 - 2 * ((σ : ℝ) / n) ≤ 1 := by
    have : 0 ≤ 2 * ((σ : ℝ) / n) := by positivity
    linarith
  have hℓ : 1 ≤ hammingNorm u := by
    have hpos : 0 < hammingNorm u := by
      rw [hammingNorm_pos_iff]
      exact hu
    omega
  have hpow : (1 - 2 * ((σ : ℝ) / n)) ^ hammingNorm u ≤ 1 - 2 * ((σ : ℝ) / n) := by
    calc (1 - 2 * ((σ : ℝ) / n)) ^ hammingNorm u
        ≤ (1 - 2 * ((σ : ℝ) / n)) ^ 1 := pow_le_pow_of_le_one hbase0 hbase1 hℓ
      _ = 1 - 2 * ((σ : ℝ) / n) := pow_one _
  linarith

/-- Counterexample showing that the inequality $\Pr[\langle a, u \rangle \neq 0] \ge \sigma / n$
in `lem:ber_inner_product` (`prelims.tex:373-376`) fails when $2\sigma > n$: for $n = 3$,
$\sigma = 2$, and $u = (1, 1, 0) \in \mathbb{F}_2^3$, the probability equals $4/9 < 2/3$. -/
theorem ber_inner_product_counterexample :
    ∃ (u : Fin 3 → ZMod 2), u ≠ 0 ∧
      ((approxSparseRowDistBinary 3 2 (by omega) (by omega)).toOuterMeasure
        {a | dotProduct a u ≠ 0}).toReal < (2 : ℝ) / 3 := by
  refine ⟨![1, 1, 0], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    revert h0; decide
  · rw [ber_inner_product_eq]
    have hnorm : hammingNorm (![1, 1, 0] : Fin 3 → ZMod 2) = 2 := by decide
    rw [hnorm]
    norm_num

/-- Coordinatewise pushforward of `PMF.iid` by per-coordinate functions `g i` when each `g i`
preserves `μ`. -/
private theorem iid_map_coordwise {α : Type*} [Finite α] {k : ℕ}
    (μ : PMF α) (g : Fin k → α → α) (hg : ∀ i, μ.map (g i) = μ) :
    (PMF.iid μ k).map (fun x i ↦ g i (x i)) = PMF.iid μ k := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.iid_apply]
  trans (∑ x : Fin k → α, ∏ i : Fin k, if y i = g i (x i) then μ (x i) else 0)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · rw [PMF.iid_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : y i = g i (x i) := congrFun h i
      simp [hi]
    · have hex : ∃ i : Fin k, y i ≠ g i (x i) := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h' ↦ absurd h' hi₀)
  rw [← Fintype.prod_sum (fun i a ↦ if y i = g i a then μ a else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := congrArg (fun p : PMF α ↦ p (y i)) (hg i)
  rw [PMF.map_apply, tsum_fintype] at hi
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hi
  by_cases h : y i = g i x <;> simp [h]

/-- Exact distribution of the inner product $\langle a, u \rangle$ for
$a \sim \mathrm{Ber}_q(\alpha)^n$ over a finite field `F`: it follows
$\mathrm{Ber}_q(\phi_{\|u\|_0}(\alpha))$. -/
theorem bernoulliField_dotProduct_law {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (u : Fin n → F) :
    (PMF.iid (bernoulliField F α h0 h1) n).map (fun a ↦ dotProduct a u) =
      bernoulliField F (phi (hammingNorm u) α)
        (phi_mem_Icc (hammingNorm u) h0 h1).1 (phi_mem_Icc (hammingNorm u) h0 h1).2 := by
  set S : Finset (Fin n) := Finset.univ.filter fun i ↦ u i ≠ 0
  have hScard : S.card = hammingNorm u := rfl
  let eS : Fin (hammingNorm u) ≃ {i : Fin n // i ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let e : Fin (hammingNorm u) ↪ Fin n :=
    ⟨fun j ↦ (eS j).1, fun j₁ j₂ h ↦ eS.injective (Subtype.ext h)⟩
  have hdot : ∀ a : Fin n → F,
      dotProduct a u = ∑ j : Fin (hammingNorm u), u (e j) * a (e j) := fun a ↦ by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_coe_sort]
      refine (Fintype.sum_equiv eS _ _ fun j ↦ ?_).symm
      rw [mul_comm]
      rfl
    · intro i _ hi
      have h0u : u i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0u]
  have hcomp : (fun a : Fin n → F ↦ dotProduct a u) =
      (fun x : Fin (hammingNorm u) → F ↦ ∑ j, x j) ∘
        ((fun x j ↦ u (e j) * x j) ∘ (fun a j ↦ a (e j))) := by
    funext a
    exact hdot a
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, iid_map_restrict]
  have hscale :
      (PMF.iid (bernoulliField F α h0 h1) (hammingNorm u)).map
        (fun x j ↦ u (e j) * x j) =
      PMF.iid (bernoulliField F α h0 h1) (hammingNorm u) := by
    refine iid_map_coordwise _ (fun j x ↦ u (e j) * x) fun j ↦ ?_
    have hne : u (e j) ≠ 0 := (Finset.mem_filter.mp (eS j).2).2
    exact bernoulliField_map_mul_left h0 h1 hne
  rw [hscale, sum_bernoulliField_eq]

/-- Lemma `general_support` (exact equality, `prelims.tex:385-397`): for
$a \sim \mathrm{Ber}_q\big(\frac{q\sigma}{(q - 1)n}\big)^n$ and any $u \in \mathbb{F}_q^n$,
$\Pr[\langle a, u \rangle \neq 0] = (1 - 1/q)(1 - (1 - \frac{q\sigma}{(q-1)n})^{\|u\|_0})$. -/
theorem general_support_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n σ : ℕ} (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n) (u : Fin n → F) :
    ((approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ).toOuterMeasure
        {a | dotProduct a u ≠ 0}).toReal =
      (1 - 1 / (Fintype.card F : ℝ)) *
        (1 - (1 - (Fintype.card F : ℝ) * (σ : ℝ) /
          (((Fintype.card F : ℝ) - 1) * (n : ℝ))) ^ hammingNorm u) := by
  have hpre : {a : Fin n → F | dotProduct a u ≠ 0} =
      (fun a ↦ dotProduct a u) ⁻¹' {x | x ≠ 0} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, approxSparseRowDistField_map,
    bernoulliField_dotProduct_law, bernoulliField_prob_ne_zero]
  rfl

/-- Lemma `general_support` (lower bound, `prelims.tex:385-397`): for every nonzero
$u \in \mathbb{F}_q^n$, $\Pr[\langle a, u \rangle \neq 0] \ge \sigma / n$. -/
theorem general_support_ge {F : Type} [Field F] [Fintype F]
    {n σ : ℕ} (hn : 0 < n)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n)
    {u : Fin n → F} (hu : u ≠ 0) :
    (σ : ℝ) / n ≤
      ((approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ).toOuterMeasure
        {a | dotProduct a u ≠ 0}).toReal := by
  classical
  rw [general_support_eq]
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hsub_pos : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr hq1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set α : ℝ := (q : ℝ) * (σ : ℝ) / (((q : ℝ) - 1) * (n : ℝ))
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    rw [div_le_one (mul_pos hsub_pos hn0)]
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hσ
  have hℓ : 1 ≤ hammingNorm u := by
    have hpos : 0 < hammingNorm u := by rw [hammingNorm_pos_iff]; exact hu
    omega
  have hpow : (1 - α) ^ hammingNorm u ≤ 1 - α := by
    calc (1 - α) ^ hammingNorm u
        ≤ (1 - α) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hℓ
      _ = 1 - α := pow_one _
  have h1mq : 0 ≤ 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    linarith
  have hprod : (1 - 1 / (q : ℝ)) * α = (σ : ℝ) / n := by
    dsimp [α]
    field_simp [hq_pos.ne', hsub_pos.ne', hn0.ne']
  calc (σ : ℝ) / n = (1 - 1 / (q : ℝ)) * α := hprod.symm
    _ = (1 - 1 / (q : ℝ)) * (1 - (1 - α)) := by ring
    _ ≤ (1 - 1 / (q : ℝ)) * (1 - (1 - α) ^ hammingNorm u) :=
        mul_le_mul_of_nonneg_left (by linarith) h1mq

/-! ### Unique Decoding for Approximate-Sparse LPN -/

/-- Joint law of `(A, e) ↦ (i ↦ (A i, e i))` under independent `lpnMatrixPMF rowDist m` and
`PMF.iid errDist m` is i.i.d. of the product distribution `rowDist.bind (errDist.map (·, ·))`. -/
private theorem matrix_err_prod_iid {F : Type} [Finite F] {m n : ℕ}
    (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    ((lpnMatrixPMF rowDist m).bind fun A ↦
      (PMF.iid errDist m).map fun e ↦
        (fun i : Fin m ↦ (A i, e i))) =
      PMF.iid
        (rowDist.bind fun a ↦ errDist.map fun x ↦ (a, x)) m := by
  classical
  have : Fintype F := Fintype.ofFinite F
  ext z
  have hpair : ∀ (a : Fin n → F) (x : F),
      (rowDist.bind fun a' ↦ errDist.map fun x' ↦ (a', x')) (a, x) = rowDist a * errDist x := by
    intro a x
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'
        have hne : ¬((a, x) = (a, x')) := fun h ↦ hx' (by injection h with _ heq; exact heq.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ ha'
      have hz0 : (errDist.map fun x' ↦ (a', x')) (a, x) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun x' _ ↦ ?_
        have hne : ¬((a, x) = (a', x')) := fun h ↦ ha' (by injection h with h1; exact h1.symm)
        simp [hne]
      simp [hz0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [PMF.iid_apply, PMF.bind_apply, tsum_fintype]
  let A₀ : Matrix (Fin m) (Fin n) F := Matrix.of fun i ↦ (z i).1
  let e₀ : Fin m → F := fun i ↦ (z i).2
  rw [Finset.sum_eq_single A₀]
  · rw [lpnMatrixPMF_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single e₀]
    · have hz_eq : z = fun i ↦ (A₀ i, e₀ i) := by
        funext i; ext <;> rfl
      rw [PMF.iid_apply]
      simp only [hz_eq, ↓reduceIte]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hpair]
    · intro e _ he
      have hne : ¬(z = fun i ↦ (A₀ i, e i)) := fun h ↦ he (by
        funext i; exact (congrArg Prod.snd (congrFun h i)).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro A _ hA
    have hz0 : ((PMF.iid errDist m).map fun e i ↦ (A i, e i)) z = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hne : ¬(z = fun i ↦ (A i, e i)) := fun h ↦ hA (by
        ext i j
        have hi := congrArg Prod.fst (congrFun h i)
        exact congrFun hi.symm j)
      simp [hne]
    simp [hz0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For a single row `a` and independent binary noise `e ~ Ber(η)`,
$\Pr[\langle a, u \rangle + e \neq 0] = \eta + (1 - 2\eta) \Pr[\langle a, u \rangle \neq 0]$. -/
private theorem row_err_prob_binary {n : ℕ} (rowDist : PMF (Fin n → ZMod 2))
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (u : Fin n → ZMod 2) :
    ((rowDist.bind fun a ↦ (bernoulliZMod2 η h0 h1).map fun x ↦ (a, x)).toOuterMeasure
        {p | dotProduct p.1 u + p.2 ≠ 0}).toReal =
      η + (1 - 2 * η) * (rowDist.toOuterMeasure {a | dotProduct a u ≠ 0}).toReal := by
  classical
  set μ := rowDist.bind fun a ↦ (bernoulliZMod2 η h0 h1).map fun x ↦ (a, x)
  rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  have hpair : ∀ (a : Fin n → ZMod 2) (x : ZMod 2),
      (μ (a, x)).toReal = (rowDist a).toReal * (bernoulliZMod2 η h0 h1 x).toReal := fun a x ↦ by
    have hEq : μ (a, x) = rowDist a * bernoulliZMod2 η h0 h1 x := by
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
      · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'
          have hne : ¬((a, x) = (a, x')) := fun h ↦ hx' (by injection h with _ heq; exact heq.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        have hz : ((bernoulliZMod2 η h0 h1).map fun x' ↦ (a', x')) (a, x) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun x' _ ↦ ?_
          have hne : ¬((a, x) = (a', x')) := fun h ↦ ha' (by injection h with h1; exact h1.symm)
          simp [hne]
        simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq, ENNReal.toReal_mul]
  have hinner : ∀ a : Fin n → ZMod 2,
      (∑ x : ZMod 2, if (a, x) ∈ {p : (Fin n → ZMod 2) × ZMod 2 | dotProduct p.1 u + p.2 ≠ 0}
        then (μ (a, x)).toReal else 0) =
      (rowDist a).toReal * (if dotProduct a u ≠ 0 then 1 - η else η) := fun a ↦ by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [Set.mem_ofPred_eq, hpair, bernoulliZMod2_toReal_zero, bernoulliZMod2_toReal_one]
    have hz : dotProduct a u = 0 ∨ dotProduct a u = 1 :=
      (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (dotProduct a u)
    rcases hz with h | h
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h, h10]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h, h10, h11]
  trans (∑ a : Fin n → ZMod 2, (rowDist a).toReal * (if dotProduct a u ≠ 0 then 1 - η else η))
  · refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_congr rfl fun y _ ↦ ?_).trans (hinner a)
    by_cases h : dotProduct a u + y = 0 <;> simp [h]
  have hsplit : ∀ a : Fin n → ZMod 2,
      (rowDist a).toReal * (if dotProduct a u ≠ 0 then 1 - η else η) =
        (rowDist a).toReal * η +
          (1 - 2 * η) *
            (if a ∈ {a | dotProduct a u ≠ 0} then (rowDist a).toReal else 0) :=
    fun a ↦ by
    by_cases h : dotProduct a u = 0
    · simp [h]
    · simp [h]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [PMF.sum_toReal rowDist, one_mul, PMF.toOuterMeasure_apply_toReal]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : dotProduct i u = 0 <;> simp [h]

/-- For a single row `a` and independent $q$-ary noise `e ~ Ber_q(η)`,
$\Pr[\langle a, u \rangle + e \neq 0] = (1 - 1/q)\eta +
(1 - \eta)\Pr[\langle a, u \rangle \neq 0]$. -/
private theorem row_err_prob_field {F : Type} [Field F] [Fintype F] {n : ℕ}
    (rowDist : PMF (Fin n → F)) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (u : Fin n → F) :
    ((rowDist.bind fun a ↦ (bernoulliField F η h0 h1).map fun x ↦ (a, x)).toOuterMeasure
        {p | dotProduct p.1 u + p.2 ≠ 0}).toReal =
      (1 - 1 / (Fintype.card F : ℝ)) * η +
        (1 - η) * (rowDist.toOuterMeasure {a | dotProduct a u ≠ 0}).toReal := by
  classical
  set μ := rowDist.bind fun a ↦ (bernoulliField F η h0 h1).map fun x ↦ (a, x)
  set η' : ℝ := (1 - 1 / (Fintype.card F : ℝ)) * η
  rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  have hpair : ∀ (a : Fin n → F) (x : F),
      (μ (a, x)).toReal = (rowDist a).toReal * (bernoulliField F η h0 h1 x).toReal := fun a x ↦ by
    have hEq : μ (a, x) = rowDist a * bernoulliField F η h0 h1 x := by
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
      · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'
          have hne : ¬((a, x) = (a, x')) := fun h ↦ hx' (by injection h with _ heq; exact heq.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'
        have hz : ((bernoulliField F η h0 h1).map fun x' ↦ (a', x')) (a, x) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun x' _ ↦ ?_
          have hne : ¬((a, x) = (a', x')) := fun h ↦ ha' (by injection h with h1; exact h1.symm)
          simp [hne]
        simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hEq, ENNReal.toReal_mul]
  have hinner : ∀ a : Fin n → F,
      (∑ x : F, if (a, x) ∈ {p : (Fin n → F) × F | dotProduct p.1 u + p.2 ≠ 0}
        then (μ (a, x)).toReal else 0) =
      (rowDist a).toReal * (if dotProduct a u ≠ 0 then 1 - η / Fintype.card F else η') := fun a ↦ by
    have hsum1 : ∑ x : F, (bernoulliField F η h0 h1 x).toReal = 1 :=
      PMF.sum_toReal (bernoulliField F η h0 h1)
    have hfilt :
        (∑ x : F, if (a, x) ∈ {p : (Fin n → F) × F | dotProduct p.1 u + p.2 ≠ 0}
          then (μ (a, x)).toReal else 0) =
        (rowDist a).toReal *
          (1 - (bernoulliField F η h0 h1 (-dotProduct a u)).toReal) := by
      have heq : (∑ x : F, if (a, x) ∈ {p : (Fin n → F) × F | dotProduct p.1 u + p.2 ≠ 0}
          then (μ (a, x)).toReal else 0) =
          (rowDist a).toReal *
            ∑ x : F, if x ≠ -dotProduct a u then (bernoulliField F η h0 h1 x).toReal else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hiff : dotProduct a u + x ≠ 0 ↔ x ≠ -dotProduct a u := by
          constructor <;> intro h heq <;> apply h
          · rw [heq, add_neg_cancel]
          · exact eq_neg_of_add_eq_zero_right heq
        by_cases hx : x ≠ -dotProduct a u
        · have hx' : dotProduct a u + x ≠ 0 := hiff.mpr hx
          simp [hx, hx', hpair]
        · have hx' : ¬(dotProduct a u + x ≠ 0) := fun h ↦ hx (hiff.mp h)
          simp [hx, hx']
      rw [heq]
      congr 1
      have herase := Finset.add_sum_erase Finset.univ
        (fun x : F ↦ (bernoulliField F η h0 h1 x).toReal) (Finset.mem_univ (-dotProduct a u))
      rw [hsum1] at herase
      have hfeq : (∑ x : F, if x ≠ -dotProduct a u then
          (bernoulliField F η h0 h1 x).toReal else 0) =
          ∑ x ∈ Finset.univ.erase (-dotProduct a u), (bernoulliField F η h0 h1 x).toReal := by
        rw [← Finset.sum_filter]
        congr 1
        ext x; simp
      rw [hfeq]
      linarith
    rw [hfilt]
    congr 1
    by_cases h : dotProduct a u = 0
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, neg_zero, bernoulliField_toReal_zero]
      dsimp [η']
      ring
    · have hneg : -dotProduct a u ≠ 0 := neg_ne_zero.mpr h
      rw [bernoulliField_toReal_ne_zero h0 h1 hneg]
      simp [h]
  trans (∑ a : Fin n → F,
      (rowDist a).toReal * (if dotProduct a u ≠ 0 then 1 - η / Fintype.card F else η'))
  · refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_congr rfl fun y _ ↦ ?_).trans (hinner a)
    by_cases h : dotProduct a u + y = 0 <;> simp [h]
  have hsplit : ∀ a : Fin n → F,
      (rowDist a).toReal * (if dotProduct a u ≠ 0 then 1 - η / Fintype.card F else η') =
        (rowDist a).toReal * η' +
          (1 - η) * (if a ∈ {a | dotProduct a u ≠ 0} then (rowDist a).toReal else 0) := fun a ↦ by
    have hdiff : 1 - η / (Fintype.card F : ℝ) - η' = 1 - η := by dsimp [η']; ring
    by_cases h : dotProduct a u = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      rw [← hdiff]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [PMF.sum_toReal rowDist, one_mul, PMF.toOuterMeasure_apply_toReal]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : dotProduct i u = 0 <;> simp [h]

/-- Lemma `decode_sparse` (`prelims.tex:400-437`): for a binary approximate-sparse LPN instance
with $2\sigma \le n$, $\eta \in [0, 1/8)$, $c = 1/4 - \eta$, and $m \ge 48 n^3 / \sigma^2$,
the true secret `s` satisfies $\|b - A s\|_0 < (\eta + c\sigma / n) m$ while every other vector
`v ≠ s` satisfies $\|b - A v\|_0 > (\eta + c\sigma / n) m$, with probability at least
$1 - 2^{-(2n - 1)}$. In particular `s` is the unique vector satisfying either `<` or `≤` the
threshold. -/
theorem decode_sparse_binary {m n σ : ℕ} (hn : 0 < n) (hσ0 : 0 < σ) (h2σ : 2 * σ ≤ n)
    {η : ℝ} (hη0 : 0 ≤ η) (hη8 : η < 1 / 8)
    (hm : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) ≤ m) :
    let c : ℝ := 1 / 4 - η
    let τ : ℝ := (η + c * ((σ : ℝ) / n)) * m
    1 - ((2 : ℝ) ^ (2 * n - 1))⁻¹ ≤
      ((lpnSampleDist m n (approxSparseRowDistBinary n σ hn (by omega))
          (bernoulliZMod2 η hη0 (by linarith))).toOuterMeasure
        {t | (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ t.2.1) : ℝ) < τ ∧
          ∀ v : Fin n → ZMod 2, v ≠ t.2.1 →
            τ < (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ)}).toReal := by
  classical
  intro c τ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : (0 : ℝ) < σ := Nat.cast_pos.mpr hσ0
  have hσ_le : (σ : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * σ ≤ n := by exact_mod_cast h2σ
    linarith
  have hc_gt : (1 / 8 : ℝ) < c := by dsimp [c]; linarith
  have hσ2m : 48 * (n : ℝ) ≤ ((σ : ℝ) / n) ^ 2 * m := by
    have hmul := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ ((σ : ℝ) / n) ^ 2 by positivity)
    have hsimp : ((σ : ℝ) / n) ^ 2 * (48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2)) = 48 * (n : ℝ) := by
      field_simp [hn_pos.ne', hσ_pos.ne']
    linarith
  have hm_pos : (0 : ℝ) < m := by
    have : (0 : ℝ) < 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) := by positivity
    linarith
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  set rowDist := approxSparseRowDistBinary n σ hn (by omega)
  set errDist := bernoulliZMod2 η hη0 (by linarith)
  set μ := lpnSampleDist m n rowDist errDist
  set G : Set (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    {t | (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ t.2.1) : ℝ) < τ ∧
      ∀ v : Fin n → ZMod 2, v ≠ t.2.1 →
        τ < (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ)}
  set B_err : Set (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    {t | τ ≤ (hammingNorm t.2.2 : ℝ)}
  set B_u : (Fin n → ZMod 2) →
      Set (Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    fun u ↦ {t | (hammingNorm (t.1 *ᵥ u + t.2.2) : ℝ) ≤ τ}
  have hsub : Gᶜ ⊆ B_err ∪ ⋃ u ∈ (Finset.univ.erase (0 : Fin n → ZMod 2)), B_u u := by
    intro ⟨A, s, e⟩ hmem
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    apply hmem
    refine ⟨?_, ?_⟩
    · have hid : (A *ᵥ s + e) - A *ᵥ s = e := by abel
      rw [hid]
      exact lt_of_not_ge hnot.1
    · intro v hvs
      have hne : s - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvs)
      have hnotu : ¬ ((hammingNorm (A *ᵥ (s - v) + e) : ℝ) ≤ τ) :=
        hnot.2 (s - v) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      have hid : (A *ᵥ s + e) - A *ᵥ v = A *ᵥ (s - v) + e := by
        rw [Matrix.mulVec_sub]; abel
      rw [hid]
      exact lt_of_not_ge hnotu
  have hB_err : (μ.toOuterMeasure B_err).toReal ≤ ((4 : ℝ) ^ n)⁻¹ := by
    have hB_err_eq : B_err = {t | t.2.2 ∈ {e | τ ≤ (hammingNorm e : ℝ)}} := rfl
    rw [hB_err_eq, lpnSampleDist_measure_err]
    rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · have hτ_pos : 0 < τ := by dsimp [τ, c]; positivity
      have hzero : (PMF.iid errDist m).toOuterMeasure
          {e | τ ≤ (hammingNorm e : ℝ)} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro e
        by_cases he : e ∈ {e : Fin m → ZMod 2 | τ ≤ (hammingNorm e : ℝ)}
        · simp only [Set.indicator_of_mem he]
          have hne0 : e ≠ 0 := by
            intro h0e
            have hle : τ ≤ (hammingNorm e : ℝ) := he
            rw [h0e, hammingNorm_zero, Nat.cast_zero] at hle
            linarith
          have hex : ∃ i : Fin m, e i ≠ 0 := by
            by_contra hall; push Not at hall; exact hne0 (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          have he1 : e i₀ = 1 :=
            ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (e i₀)).resolve_left hi₀
          rw [PMF.iid_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [errDist, he1])
        · simp [he]
      rw [hzero, ENNReal.toReal_zero]
      positivity
    · have hpi : PMF.iid errDist m = PMF.pi (fun _ : Fin m ↦ errDist) := PMF.iid_eq_pi _ m
      let X : Fin m → ZMod 2 → ℝ := fun _ a ↦ if a ≠ 0 then 1 else 0
      have hX : ∀ i a, a ∈ errDist.support → X i a ∈ Set.Icc 0 1 := by
        intro _ a _; by_cases ha : a = 0 <;> simp [X, ha]
      have hμe : ∑ i : Fin m, ∑ a : ZMod 2, (errDist a).toReal * X i a ≤ η * m := by
        have h1 : ∀ i : Fin m, ∑ a : ZMod 2, (errDist a).toReal * X i a = η := fun _ ↦ by
          have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
          rw [huniv, Finset.sum_pair (by decide)]
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [X, errDist, h10, hη0]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_comm]
      set δ : ℝ := c * ((σ : ℝ) / n) / η
      have hδ0 : 0 ≤ δ := by positivity
      have hch := chernoff_upper (fun _ : Fin m ↦ errDist) X hX hμe hδ0
      have hset : {e : Fin m → ZMod 2 | τ ≤ (hammingNorm e : ℝ)} =
          {e : Fin m → ZMod 2 | (1 + δ) * (η * (m : ℝ)) ≤ ∑ i : Fin m, X i (e i)} := by
        ext e
        simp only [Set.mem_ofPred_eq, X, hammingNorm, Finset.sum_boole]
        have hτeq : τ = (1 + δ) * (η * (m : ℝ)) := by
          dsimp [τ, δ]
          field_simp [hη_pos.ne']
        rw [hτeq]
      rw [hpi, hset]
      refine hch.trans ?_
      have hexp_ge : 2 * Real.log 2 * (n : ℝ) ≤ δ ^ 2 * (η * (m : ℝ)) / (2 + δ) := by
        have hden : 2 * η + c * ((σ : ℝ) / n) < 3 / 8 := by dsimp [c]; nlinarith
        have hden_pos : 0 < 2 * η + c * ((σ : ℝ) / n) := by positivity
        have hrew : δ ^ 2 * (η * (m : ℝ)) / (2 + δ) =
            c ^ 2 * (((σ : ℝ) / n) ^ 2 * (m : ℝ)) / (2 * η + c * ((σ : ℝ) / n)) := by
          dsimp [δ]
          field_simp [hη_pos.ne', hden_pos.ne']
        rw [hrew]
        have hc2 : (1 / 64 : ℝ) ≤ c ^ 2 := by nlinarith
        have hnum : 48 * (n : ℝ) * (1 / 64) ≤ c ^ 2 * (((σ : ℝ) / n) ^ 2 * (m : ℝ)) := by
          nlinarith
        have hquot : 2 * (n : ℝ) ≤ c ^ 2 * (((σ : ℝ) / n) ^ 2 * (m : ℝ)) /
            (2 * η + c * ((σ : ℝ) / n)) := by
          rw [le_div_iff₀ hden_pos]
          nlinarith
        nlinarith
      calc Real.exp (-(δ ^ 2 * (η * (m : ℝ)) / (2 + δ)))
          ≤ Real.exp (-(2 * Real.log 2 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = ((4 : ℝ) ^ n)⁻¹ := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [Real.exp_neg, h4, ← pow_mul, ← Real.rpow_natCast,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 2; push_cast; ring
  have hB_u : ∀ u ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      (μ.toOuterMeasure (B_u u)).toReal ≤ Real.exp (-(6 * (n : ℝ))) := by
    intro u hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    set pairDist := rowDist.bind fun a ↦ errDist.map fun x ↦ (a, x)
    have hmap_u : μ.toOuterMeasure (B_u u) =
        (PMF.iid pairDist m).toOuterMeasure
          {z | (hammingNorm (fun i : Fin m ↦ dotProduct (z i).1 u + (z i).2) : ℝ) ≤ τ} := by
      have hpre : B_u u = (fun t : Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) ×
          (Fin m → ZMod 2) ↦ (fun i : Fin m ↦ (t.1 i, t.2.2 i))) ⁻¹'
          {z | (hammingNorm (fun i : Fin m ↦ dotProduct (z i).1 u + (z i).2) : ℝ) ≤ τ} := by
        ext ⟨A, s, e⟩
        have hvec : A *ᵥ u + e = fun i : Fin m ↦ dotProduct (A i) u + e i := by
          funext i; rfl
        simp [B_u, hvec]
      rw [hpre, ← PMF.toOuterMeasure_map_apply]
      have hlaw : μ.map (fun t i ↦ (t.1 i, t.2.2 i)) = PMF.iid pairDist m := by
        have hcomp : (fun t : Matrix (Fin m) (Fin n) (ZMod 2) × (Fin n → ZMod 2) ×
            (Fin m → ZMod 2) ↦ fun i : Fin m ↦ (t.1 i, t.2.2 i)) =
            (fun p : Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2) ↦
              fun i : Fin m ↦ (p.1 i, p.2 i)) ∘ (fun t ↦ (t.1, t.2.2)) := rfl
        rw [hcomp, ← PMF.map_comp, lpnSampleDist_map_A_e, PMF.map_bind]
        simpa [PMF.map_comp, Function.comp_def] using matrix_err_prod_iid rowDist errDist
      rw [hlaw]
    rw [hmap_u]
    set p : ℝ := (rowDist.toOuterMeasure {a | dotProduct a u ≠ 0}).toReal
    have hp_ge : (σ : ℝ) / n ≤ p := ber_inner_product_ge hn h2σ hu0
    have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
    have hp_le1 : p ≤ 1 := by
      have hadd := PMF.toOuterMeasure_toReal_add_compl rowDist {a | dotProduct a u ≠ 0}
      linarith [ENNReal.toReal_nonneg (a := rowDist.toOuterMeasure {a | dotProduct a u ≠ 0}ᶜ)]
    set μ₁ : ℝ := η + (1 - 2 * η) * p
    have hμ₁_pos : 0 < μ₁ := by
      have h12 : 0 < 1 - 2 * η := by linarith
      dsimp [μ₁]; linarith [mul_pos h12 hp_pos]
    have hμ₁_le1 : μ₁ ≤ 1 := by
      have hmul : (1 - 2 * η) * p ≤ (1 - 2 * η) * 1 :=
        mul_le_mul_of_nonneg_left hp_le1 (by linarith)
      dsimp [μ₁]; linarith
    have hgap : p / 2 ≤ (1 - 2 * η) * p - c * ((σ : ℝ) / n) := by
      have hc0 : 0 ≤ c := by linarith
      have hcmul : c * ((σ : ℝ) / n) ≤ c * p := mul_le_mul_of_nonneg_left hp_ge hc0
      dsimp [c] at hcmul ⊢
      have hcoef : (1 / 2 : ℝ) * p ≤ (3 / 4 - η) * p :=
        mul_le_mul_of_nonneg_right (by linarith) hp_pos.le
      linarith
    set δ : ℝ := ((1 - 2 * η) * p - c * ((σ : ℝ) / n)) / μ₁
    have hδ0 : 0 ≤ δ := by dsimp [δ]; exact div_nonneg (by linarith) hμ₁_pos.le
    let X : Fin m → (Fin n → ZMod 2) × ZMod 2 → ℝ :=
      fun _ ax ↦ if dotProduct ax.1 u + ax.2 ≠ 0 then 1 else 0
    have hX : ∀ i ax, ax ∈ pairDist.support → X i ax ∈ Set.Icc 0 1 := by
      intro _ ax _; by_cases h : dotProduct ax.1 u + ax.2 = 0 <;> simp [X, h]
    have hμ_exp : μ₁ * m ≤ ∑ i : Fin m, ∑ ax, (pairDist ax).toReal * X i ax := by
      have h1 : ∀ i : Fin m, ∑ ax, (pairDist ax).toReal * X i ax = μ₁ := fun i ↦ by
        have heq : ∑ ax, (pairDist ax).toReal * X i ax =
            (pairDist.toOuterMeasure {ax | dotProduct ax.1 u + ax.2 ≠ 0}).toReal := by
          rw [PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun ax _ ↦ ?_
          by_cases h : dotProduct ax.1 u + ax.2 = 0 <;> simp [X, h]
        rw [heq]
        exact row_err_prob_binary rowDist hη0 (by linarith) u
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm]
    have hch := chernoff_lower (fun _ : Fin m ↦ pairDist) X hX hμ_exp hδ0
    have hset :
        {z : Fin m → (Fin n → ZMod 2) × ZMod 2 |
          (hammingNorm (fun i : Fin m ↦ dotProduct (z i).1 u + (z i).2) : ℝ) ≤ τ} =
        {z | ∑ i : Fin m, X i (z i) ≤ (1 - δ) * (μ₁ * (m : ℝ))} := by
      ext z
      simp only [Set.mem_ofPred_eq, X, hammingNorm, Finset.sum_boole]
      have hτeq : τ = (1 - δ) * (μ₁ * (m : ℝ)) := by
        dsimp only [δ]
        rw [show (1 - ((1 - 2 * η) * p - c * ((σ : ℝ) / n)) / μ₁) * (μ₁ * (m : ℝ)) =
            (μ₁ - ((1 - 2 * η) * p - c * ((σ : ℝ) / n))) * (m : ℝ) by
          field_simp [hμ₁_pos.ne']]
        dsimp only [τ, μ₁]
        ring
      rw [hτeq]
    have hpi : PMF.iid pairDist m = PMF.pi (fun _ : Fin m ↦ pairDist) := PMF.iid_eq_pi _ m
    rw [hpi, hset]
    refine hch.trans ?_
    apply Real.exp_le_exp.mpr
    have hrew : δ ^ 2 * (μ₁ * (m : ℝ)) / 2 =
        ((1 - 2 * η) * p - c * ((σ : ℝ) / n)) ^ 2 * (m : ℝ) / (2 * μ₁) := by
      dsimp [δ]
      field_simp [hμ₁_pos.ne']
    rw [hrew]
    have hsq : (p / 2) ^ 2 ≤ ((1 - 2 * η) * p - c * ((σ : ℝ) / n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have hp2 : ((σ : ℝ) / n) ^ 2 ≤ p ^ 2 :=
      pow_le_pow_left₀ (by positivity) hp_ge 2
    have h1 : 6 * (n : ℝ) ≤ ((σ : ℝ) / n) ^ 2 * (m : ℝ) / 8 := by linarith
    have h2 : ((σ : ℝ) / n) ^ 2 * (m : ℝ) / 8 ≤ (p / 2) ^ 2 * (m : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right hp2 hm_pos.le
      linarith [show (p / 2) ^ 2 * (m : ℝ) / 2 = p ^ 2 * (m : ℝ) / 8 by ring]
    have h3 : (p / 2) ^ 2 * (m : ℝ) / 2 ≤
        ((1 - 2 * η) * p - c * ((σ : ℝ) / n)) ^ 2 * (m : ℝ) / (2 * μ₁) := by
      rw [le_div_iff₀ (by positivity)]
      calc (p / 2) ^ 2 * (m : ℝ) / 2 * (2 * μ₁)
          = (p / 2) ^ 2 * (m : ℝ) * μ₁ := by ring
        _ ≤ (p / 2) ^ 2 * (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hμ₁_le1 (by positivity)
        _ = (p / 2) ^ 2 * (m : ℝ) := mul_one _
        _ ≤ ((1 - 2 * η) * p - c * ((σ : ℝ) / n)) ^ 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hm_pos.le
    linarith
  have hcompl : (μ.toOuterMeasure Gᶜ).toReal ≤ ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
    have h1 := MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub
    have h2 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure)
      B_err (⋃ u ∈ (Finset.univ.erase (0 : Fin n → ZMod 2)), B_u u)
    have h3 := MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure)
      (Finset.univ.erase (0 : Fin n → ZMod 2)) B_u
    have hsum_top : (∑ u ∈ Finset.univ.erase (0 : Fin n → ZMod 2), μ.toOuterMeasure (B_u u)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, hsum_top⟩)
      (h1.trans (h2.trans (add_le_add le_rfl h3)))
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) hsum_top,
      ENNReal.toReal_sum (fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _)] at hto
    have hcard : ((Finset.univ.erase (0 : Fin n → ZMod 2)).card : ℝ) ≤ (2 : ℝ) ^ n := by
      have hle : (Finset.univ.erase (0 : Fin n → ZMod 2)).card ≤ Fintype.card (Fin n → ZMod 2) :=
        Finset.card_le_univ _
      have hcf : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [hcf] at hle
      exact_mod_cast hle
    have hsum_u : ∑ u ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (μ.toOuterMeasure (B_u u)).toReal ≤
        ((4 : ℝ) ^ n)⁻¹ := by
      calc ∑ u ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (μ.toOuterMeasure (B_u u)).toReal
          ≤ ∑ _u ∈ Finset.univ.erase (0 : Fin n → ZMod 2), Real.exp (-(6 * (n : ℝ))) :=
            Finset.sum_le_sum hB_u
        _ = ((Finset.univ.erase (0 : Fin n → ZMod 2)).card : ℝ) * Real.exp (-(6 * (n : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ n * Real.exp (-(6 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        _ = Real.exp ((Real.log 2 - 6) * (n : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) n, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
              ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp (-(2 * Real.log 2 * (n : ℝ))) := Real.exp_le_exp.mpr (by
            have h1 := mul_le_mul_of_nonneg_right
              (show Real.log 2 - 6 ≤ -(2 * Real.log 2) by linarith) hn_pos.le
            linarith)
        _ = ((4 : ℝ) ^ n)⁻¹ := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [Real.exp_neg, h4, ← pow_mul, ← Real.rpow_natCast,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 2; push_cast; ring
    have hpow2 : ((4 : ℝ) ^ n)⁻¹ + ((4 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
      have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      have h4 : (4 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * n - 1) := by
        calc (4 : ℝ) ^ n = ((2 : ℝ) ^ (2 : ℕ)) ^ n := by norm_num
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ ((2 * n - 1) + 1) := by rw [← h2n]
          _ = 2 * (2 : ℝ) ^ (2 * n - 1) := by rw [pow_succ]; ring
      rw [h4]
      have hne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
      field_simp [hne]
      ring
    linarith
  have hadd := PMF.toOuterMeasure_toReal_add_compl μ G
  linarith

/-- Lemma `decode_sparse_q` (`prelims.tex:440-465`): for a $q$-ary approximate-sparse LPN instance
over a finite field `F` ($q = |F| \ge 2$) with $q\sigma \le (q - 1)n$, $\eta \in [0, 1/8)$,
$c = 1/4 - \eta$, and $m \ge 48 (n^3 / \sigma^2) \ln q$, the true secret `s` satisfies
$\|b - A s\|_0 < \tau$ while every other vector `v ≠ s` satisfies $\|b - A v\|_0 > \tau$, where
$\tau = ((1 - 1/q)\eta + c \sigma / n) m$, with probability at least $1 - 2^{-(2n - 1)}$. -/
theorem decode_sparse_field {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m n σ : ℕ} (hn : 0 < n) (hσ0 : 0 < σ)
    (hσ : Fintype.card F * σ ≤ (Fintype.card F - 1) * n)
    {η : ℝ} (hη0 : 0 ≤ η) (hη8 : η < 1 / 8)
    (hm : 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log (Fintype.card F) ≤ m) :
    let c : ℝ := 1 / 4 - η
    let τ : ℝ := ((1 - 1 / (Fintype.card F : ℝ)) * η + c * ((σ : ℝ) / n)) * m
    1 - ((2 : ℝ) ^ (2 * n - 1))⁻¹ ≤
      ((lpnSampleDist m n (approxSparseRowDistField F n σ Fintype.one_lt_card hn hσ)
          (bernoulliField F η hη0 (by linarith))).toOuterMeasure
        {t | (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ t.2.1) : ℝ) < τ ∧
          ∀ v : Fin n → F, v ≠ t.2.1 →
            τ < (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ)}).toReal := by
  classical
  intro c τ
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq2_real : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hlogq_ge : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2_real
  have hlogq_pos : 0 < Real.log q := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogq_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : (0 : ℝ) < σ := Nat.cast_pos.mpr hσ0
  have hσ_le1 : (σ : ℝ) / n ≤ 1 := by
    have hle : σ ≤ n := by
      have h1 : q * σ ≤ q * n := hσ.trans (Nat.mul_le_mul_right n (Nat.sub_le q 1))
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    exact (div_le_one hn_pos).mpr (by exact_mod_cast hle)
  have hc_gt : (1 / 8 : ℝ) < c := by dsimp [c]; linarith
  have h1mq_pos : 0 < 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2_real
    linarith
  have h1mq_le1 : 1 - 1 / (q : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
    linarith
  have hσ2m : 48 * (n : ℝ) * Real.log q ≤ ((σ : ℝ) / n) ^ 2 * m := by
    have hmul := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ ((σ : ℝ) / n) ^ 2 by positivity)
    have hsimp : ((σ : ℝ) / n) ^ 2 * (48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log q) =
        48 * (n : ℝ) * Real.log q := by
      field_simp [hn_pos.ne', hσ_pos.ne']
    linarith
  have hm_pos : (0 : ℝ) < m := by
    have : (0 : ℝ) < 48 * ((n : ℝ) ^ 3 / (σ : ℝ) ^ 2) * Real.log q := by positivity
    linarith
  set η' : ℝ := (1 - 1 / (q : ℝ)) * η
  set rowDist := approxSparseRowDistField F n σ hq2 hn hσ
  set errDist := bernoulliField F η hη0 (by linarith)
  set μ := lpnSampleDist m n rowDist errDist
  set G : Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    {t | (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ t.2.1) : ℝ) < τ ∧
      ∀ v : Fin n → F, v ≠ t.2.1 →
        τ < (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ)}
  set B_err : Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    {t | τ ≤ (hammingNorm t.2.2 : ℝ)}
  set B_u : (Fin n → F) →
      Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    fun u ↦ {t | (hammingNorm (t.1 *ᵥ u + t.2.2) : ℝ) ≤ τ}
  have hsub : Gᶜ ⊆ B_err ∪ ⋃ u ∈ (Finset.univ.erase (0 : Fin n → F)), B_u u := by
    intro ⟨A, s, e⟩ hmem
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    apply hmem
    refine ⟨?_, ?_⟩
    · have hid : (A *ᵥ s + e) - A *ᵥ s = e := by abel
      rw [hid]
      exact lt_of_not_ge hnot.1
    · intro v hvs
      have hne : s - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvs)
      have hnotu : ¬ ((hammingNorm (A *ᵥ (s - v) + e) : ℝ) ≤ τ) :=
        hnot.2 (s - v) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      have hid : (A *ᵥ s + e) - A *ᵥ v = A *ᵥ (s - v) + e := by
        rw [Matrix.mulVec_sub]; abel
      rw [hid]
      exact lt_of_not_ge hnotu
  have hB_err : (μ.toOuterMeasure B_err).toReal ≤ ((4 : ℝ) ^ n)⁻¹ := by
    have hB_err_eq : B_err = {t | t.2.2 ∈ {e | τ ≤ (hammingNorm e : ℝ)}} := rfl
    rw [hB_err_eq, lpnSampleDist_measure_err]
    rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · have hτ_pos : 0 < τ := by dsimp [τ, c]; positivity
      have hzero : (PMF.iid errDist m).toOuterMeasure
          {e | τ ≤ (hammingNorm e : ℝ)} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro e
        by_cases he : e ∈ {e : Fin m → F | τ ≤ (hammingNorm e : ℝ)}
        · simp only [Set.indicator_of_mem he]
          have hne0 : e ≠ 0 := by
            intro h0e
            have hle : τ ≤ (hammingNorm e : ℝ) := he
            rw [h0e, hammingNorm_zero, Nat.cast_zero] at hle
            linarith
          have hex : ∃ i : Fin m, e i ≠ 0 := by
            by_contra hall; push Not at hall; exact hne0 (funext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          rw [PMF.iid_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          dsimp [errDist]
          rw [bernoulliField_apply]
          simp [hi₀]
        · simp [he]
      rw [hzero, ENNReal.toReal_zero]
      positivity
    · have hη'_pos : 0 < η' := mul_pos h1mq_pos hη_pos
      have hη'_le : η' ≤ η := by dsimp [η']; nlinarith
      have hpi : PMF.iid errDist m = PMF.pi (fun _ : Fin m ↦ errDist) := PMF.iid_eq_pi _ m
      let X : Fin m → F → ℝ := fun _ a ↦ if a ≠ 0 then 1 else 0
      have hX : ∀ i a, a ∈ errDist.support → X i a ∈ Set.Icc 0 1 := by
        intro _ a _; by_cases ha : a = 0 <;> simp [X, ha]
      have hμe : ∑ i : Fin m, ∑ a : F, (errDist a).toReal * X i a ≤ η' * m := by
        have h1 : ∀ i : Fin m, ∑ a : F, (errDist a).toReal * X i a = η' := fun i ↦ by
          have heq : ∑ a : F, (errDist a).toReal * X i a =
              (errDist.toOuterMeasure {x | x ≠ 0}).toReal := by
            rw [PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : a = 0 <;> simp [X, ha]
          rw [heq]
          exact bernoulliField_prob_ne_zero hη0 (by linarith)
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_comm]
      set δ : ℝ := c * ((σ : ℝ) / n) / η'
      have hδ0 : 0 ≤ δ := by positivity
      have hch := chernoff_upper (fun _ : Fin m ↦ errDist) X hX hμe hδ0
      have hset : {e : Fin m → F | τ ≤ (hammingNorm e : ℝ)} =
          {e : Fin m → F | (1 + δ) * (η' * (m : ℝ)) ≤ ∑ i : Fin m, X i (e i)} := by
        ext e
        simp only [Set.mem_ofPred_eq, X, hammingNorm, Finset.sum_boole]
        have hτeq : τ = (1 + δ) * (η' * (m : ℝ)) := by
          dsimp only [δ]
          rw [show (1 + c * ((σ : ℝ) / n) / η') * (η' * (m : ℝ)) =
              (η' + c * ((σ : ℝ) / n)) * (m : ℝ) by
            field_simp [hη'_pos.ne']]
        rw [hτeq]
      rw [hpi, hset]
      refine hch.trans ?_
      have hexp_ge : 2 * Real.log 2 * (n : ℝ) ≤ δ ^ 2 * (η' * (m : ℝ)) / (2 + δ) := by
        have hden : 2 * η' + c * ((σ : ℝ) / n) < 3 / 8 := by
          have hcσ : c * ((σ : ℝ) / n) ≤ c * 1 := mul_le_mul_of_nonneg_left hσ_le1 (by linarith)
          dsimp [c] at hcσ ⊢
          linarith
        have hden_pos : 0 < 2 * η' + c * ((σ : ℝ) / n) := by positivity
        have hrew : δ ^ 2 * (η' * (m : ℝ)) / (2 + δ) =
            c ^ 2 * (((σ : ℝ) / n) ^ 2 * (m : ℝ)) / (2 * η' + c * ((σ : ℝ) / n)) := by
          dsimp [δ]
          field_simp [hη'_pos.ne', hden_pos.ne']
        rw [hrew]
        have hc2 : (1 / 64 : ℝ) ≤ c ^ 2 := by
          calc (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 := by norm_num
            _ ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc_gt.le 2
        have hnum : (1 / 64 : ℝ) * (48 * (n : ℝ) * Real.log q) ≤
            c ^ 2 * (((σ : ℝ) / n) ^ 2 * (m : ℝ)) :=
          mul_le_mul hc2 hσ2m (by positivity) (by positivity)
        have hquot : 2 * (n : ℝ) * Real.log q ≤
            c ^ 2 * (((σ : ℝ) / n) ^ 2 * (m : ℝ)) / (2 * η' + c * ((σ : ℝ) / n)) := by
          rw [le_div_iff₀ hden_pos]
          calc 2 * (n : ℝ) * Real.log q * (2 * η' + c * ((σ : ℝ) / n))
              ≤ 2 * (n : ℝ) * Real.log q * (3 / 8) :=
                mul_le_mul_of_nonneg_left hden.le (by positivity)
            _ = (1 / 64 : ℝ) * (48 * (n : ℝ) * Real.log q) := by ring
            _ ≤ c ^ 2 * (((σ : ℝ) / n) ^ 2 * (m : ℝ)) := hnum
        have hlog_cmp : 2 * Real.log 2 * (n : ℝ) ≤ 2 * (n : ℝ) * Real.log q := by
          have := mul_le_mul_of_nonneg_left hlogq_ge (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
          linarith
        exact hlog_cmp.trans hquot
      calc Real.exp (-(δ ^ 2 * (η' * (m : ℝ)) / (2 + δ)))
          ≤ Real.exp (-(2 * Real.log 2 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = ((4 : ℝ) ^ n)⁻¹ := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [Real.exp_neg, h4, ← pow_mul, ← Real.rpow_natCast,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 2; push_cast; ring
  have hB_u : ∀ u ∈ Finset.univ.erase (0 : Fin n → F),
      (μ.toOuterMeasure (B_u u)).toReal ≤ Real.exp (-(6 * (n : ℝ) * Real.log q)) := by
    intro u hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    set pairDist := rowDist.bind fun a ↦ errDist.map fun x ↦ (a, x)
    have hmap_u : μ.toOuterMeasure (B_u u) =
        (PMF.iid pairDist m).toOuterMeasure
          {z | (hammingNorm (fun i : Fin m ↦ dotProduct (z i).1 u + (z i).2) : ℝ) ≤ τ} := by
      have hpre : B_u u = (fun t : Matrix (Fin m) (Fin n) F × (Fin n → F) ×
          (Fin m → F) ↦ (fun i : Fin m ↦ (t.1 i, t.2.2 i))) ⁻¹'
          {z | (hammingNorm (fun i : Fin m ↦ dotProduct (z i).1 u + (z i).2) : ℝ) ≤ τ} := by
        ext ⟨A, s, e⟩
        have hvec : A *ᵥ u + e = fun i : Fin m ↦ dotProduct (A i) u + e i := by
          funext i; rfl
        simp [B_u, hvec]
      rw [hpre, ← PMF.toOuterMeasure_map_apply]
      have hlaw : μ.map (fun t i ↦ (t.1 i, t.2.2 i)) = PMF.iid pairDist m := by
        have hcomp : (fun t : Matrix (Fin m) (Fin n) F × (Fin n → F) ×
            (Fin m → F) ↦ fun i : Fin m ↦ (t.1 i, t.2.2 i)) =
            (fun p : Matrix (Fin m) (Fin n) F × (Fin m → F) ↦
              fun i : Fin m ↦ (p.1 i, p.2 i)) ∘ (fun t ↦ (t.1, t.2.2)) := rfl
        rw [hcomp, ← PMF.map_comp, lpnSampleDist_map_A_e, PMF.map_bind]
        simpa [PMF.map_comp, Function.comp_def] using matrix_err_prod_iid rowDist errDist
      rw [hlaw]
    rw [hmap_u]
    set p : ℝ := (rowDist.toOuterMeasure {a | dotProduct a u ≠ 0}).toReal
    have hp_ge : (σ : ℝ) / n ≤ p := general_support_ge hn hσ hu0
    have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
    have hp_le1 : p ≤ 1 := by
      have hadd := PMF.toOuterMeasure_toReal_add_compl rowDist {a | dotProduct a u ≠ 0}
      linarith [ENNReal.toReal_nonneg (a := rowDist.toOuterMeasure {a | dotProduct a u ≠ 0}ᶜ)]
    set μ₁ : ℝ := η' + (1 - η) * p
    have hη'_nonneg : 0 ≤ η' := mul_nonneg h1mq_pos.le hη0
    have hη'_le' : η' ≤ η := by
      dsimp [η']
      have := mul_le_mul_of_nonneg_right h1mq_le1 hη0
      linarith
    have hμ₁_pos : 0 < μ₁ := by
      have h1η : 0 < 1 - η := by linarith
      dsimp [μ₁]; linarith [mul_pos h1η hp_pos]
    have hμ₁_le1 : μ₁ ≤ 1 := by
      have hmul : (1 - η) * p ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left hp_le1 (by linarith)
      dsimp [μ₁]; linarith
    have hgap : p / 2 ≤ (1 - η) * p - c * ((σ : ℝ) / n) := by
      have hc0 : 0 ≤ c := by linarith
      have hcmul : c * ((σ : ℝ) / n) ≤ c * p := mul_le_mul_of_nonneg_left hp_ge hc0
      dsimp [c] at hcmul ⊢
      have hcoef : (1 / 2 : ℝ) * p ≤ (3 / 4 : ℝ) * p :=
        mul_le_mul_of_nonneg_right (by norm_num) hp_pos.le
      linarith
    set δ : ℝ := ((1 - η) * p - c * ((σ : ℝ) / n)) / μ₁
    have hδ0 : 0 ≤ δ := by dsimp [δ]; exact div_nonneg (by linarith) hμ₁_pos.le
    let X : Fin m → (Fin n → F) × F → ℝ :=
      fun _ ax ↦ if dotProduct ax.1 u + ax.2 ≠ 0 then 1 else 0
    have hX : ∀ i ax, ax ∈ pairDist.support → X i ax ∈ Set.Icc 0 1 := by
      intro _ ax _; by_cases h : dotProduct ax.1 u + ax.2 = 0 <;> simp [X, h]
    have hμ_exp : μ₁ * m ≤ ∑ i : Fin m, ∑ ax, (pairDist ax).toReal * X i ax := by
      have h1 : ∀ i : Fin m, ∑ ax, (pairDist ax).toReal * X i ax = μ₁ := fun i ↦ by
        have heq : ∑ ax, (pairDist ax).toReal * X i ax =
            (pairDist.toOuterMeasure {ax | dotProduct ax.1 u + ax.2 ≠ 0}).toReal := by
          rw [PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun ax _ ↦ ?_
          by_cases h : dotProduct ax.1 u + ax.2 = 0 <;> simp [X, h]
        rw [heq]
        exact row_err_prob_field rowDist hη0 (by linarith) u
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm]
    have hch := chernoff_lower (fun _ : Fin m ↦ pairDist) X hX hμ_exp hδ0
    have hset :
        {z : Fin m → (Fin n → F) × F |
          (hammingNorm (fun i : Fin m ↦ dotProduct (z i).1 u + (z i).2) : ℝ) ≤ τ} =
        {z | ∑ i : Fin m, X i (z i) ≤ (1 - δ) * (μ₁ * (m : ℝ))} := by
      ext z
      simp only [Set.mem_ofPred_eq, X, hammingNorm, Finset.sum_boole]
      have hτeq : τ = (1 - δ) * (μ₁ * (m : ℝ)) := by
        dsimp only [δ]
        rw [show (1 - ((1 - η) * p - c * ((σ : ℝ) / n)) / μ₁) * (μ₁ * (m : ℝ)) =
            (μ₁ - ((1 - η) * p - c * ((σ : ℝ) / n))) * (m : ℝ) by
          field_simp [hμ₁_pos.ne']]
        dsimp only [τ, μ₁, η']
        ring
      rw [hτeq]
    have hpi : PMF.iid pairDist m = PMF.pi (fun _ : Fin m ↦ pairDist) := PMF.iid_eq_pi _ m
    rw [hpi, hset]
    refine hch.trans ?_
    apply Real.exp_le_exp.mpr
    have hrew : δ ^ 2 * (μ₁ * (m : ℝ)) / 2 =
        ((1 - η) * p - c * ((σ : ℝ) / n)) ^ 2 * (m : ℝ) / (2 * μ₁) := by
      dsimp [δ]
      field_simp [hμ₁_pos.ne']
    rw [hrew]
    have hsq : (p / 2) ^ 2 ≤ ((1 - η) * p - c * ((σ : ℝ) / n)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgap 2
    have hp2 : ((σ : ℝ) / n) ^ 2 ≤ p ^ 2 :=
      pow_le_pow_left₀ (by positivity) hp_ge 2
    have h1 : 6 * (n : ℝ) * Real.log q ≤ ((σ : ℝ) / n) ^ 2 * (m : ℝ) / 8 := by linarith
    have h2 : ((σ : ℝ) / n) ^ 2 * (m : ℝ) / 8 ≤ (p / 2) ^ 2 * (m : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right hp2 hm_pos.le
      linarith [show (p / 2) ^ 2 * (m : ℝ) / 2 = p ^ 2 * (m : ℝ) / 8 by ring]
    have h3 : (p / 2) ^ 2 * (m : ℝ) / 2 ≤
        ((1 - η) * p - c * ((σ : ℝ) / n)) ^ 2 * (m : ℝ) / (2 * μ₁) := by
      rw [le_div_iff₀ (by positivity)]
      calc (p / 2) ^ 2 * (m : ℝ) / 2 * (2 * μ₁)
          = (p / 2) ^ 2 * (m : ℝ) * μ₁ := by ring
        _ ≤ (p / 2) ^ 2 * (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hμ₁_le1 (by positivity)
        _ = (p / 2) ^ 2 * (m : ℝ) := mul_one _
        _ ≤ ((1 - η) * p - c * ((σ : ℝ) / n)) ^ 2 * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hm_pos.le
    linarith
  have hcompl : (μ.toOuterMeasure Gᶜ).toReal ≤ ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
    have h1 := MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub
    have h2 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure)
      B_err (⋃ u ∈ (Finset.univ.erase (0 : Fin n → F)), B_u u)
    have h3 := MeasureTheory.measure_biUnion_finset_le (μ := μ.toOuterMeasure)
      (Finset.univ.erase (0 : Fin n → F)) B_u
    have hsum_top : (∑ u ∈ Finset.univ.erase (0 : Fin n → F), μ.toOuterMeasure (B_u u)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, hsum_top⟩)
      (h1.trans (h2.trans (add_le_add le_rfl h3)))
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) hsum_top,
      ENNReal.toReal_sum (fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _)] at hto
    have hcard : ((Finset.univ.erase (0 : Fin n → F)).card : ℝ) ≤ (q : ℝ) ^ n := by
      have hle : (Finset.univ.erase (0 : Fin n → F)).card ≤ Fintype.card (Fin n → F) :=
        Finset.card_le_univ _
      have hcf : Fintype.card (Fin n → F) = q ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin]
      rw [hcf] at hle
      exact_mod_cast hle
    have hsum_u : ∑ u ∈ Finset.univ.erase (0 : Fin n → F), (μ.toOuterMeasure (B_u u)).toReal ≤
        ((4 : ℝ) ^ n)⁻¹ := by
      calc ∑ u ∈ Finset.univ.erase (0 : Fin n → F), (μ.toOuterMeasure (B_u u)).toReal
          ≤ ∑ _u ∈ Finset.univ.erase (0 : Fin n → F), Real.exp (-(6 * (n : ℝ) * Real.log q)) :=
            Finset.sum_le_sum hB_u
        _ = ((Finset.univ.erase (0 : Fin n → F)).card : ℝ) *
              Real.exp (-(6 * (n : ℝ) * Real.log q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) ^ n * Real.exp (-(6 * (n : ℝ) * Real.log q)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        _ = Real.exp (-(5 * (n : ℝ) * Real.log q)) := by
            rw [← Real.rpow_natCast (q : ℝ) n, Real.rpow_def_of_pos hq_pos, ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp (-(2 * Real.log 2 * (n : ℝ))) := Real.exp_le_exp.mpr (by
            have h1 : 2 * Real.log 2 * (n : ℝ) ≤ 5 * (n : ℝ) * Real.log q := by
              have hle := mul_le_mul_of_nonneg_left hlogq_ge
                (show (0 : ℝ) ≤ 5 * (n : ℝ) by positivity)
              have h25 : 2 * (n : ℝ) * Real.log 2 ≤ 5 * (n : ℝ) * Real.log 2 :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le
              linarith
            linarith)
        _ = ((4 : ℝ) ^ n)⁻¹ := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [Real.exp_neg, h4, ← pow_mul, ← Real.rpow_natCast,
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 2; push_cast; ring
    have hpow2 : ((4 : ℝ) ^ n)⁻¹ + ((4 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (2 * n - 1))⁻¹ := by
      have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      have h4 : (4 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * n - 1) := by
        calc (4 : ℝ) ^ n = ((2 : ℝ) ^ (2 : ℕ)) ^ n := by norm_num
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]
          _ = (2 : ℝ) ^ ((2 * n - 1) + 1) := by rw [← h2n]
          _ = 2 * (2 : ℝ) ^ (2 * n - 1) := by rw [pow_succ]; ring
      rw [h4]
      have hne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
      field_simp [hne]
      ring
    linarith
  have hadd := PMF.toOuterMeasure_toReal_add_compl μ G
  linarith

end Papers.arxiv_2605_10056
