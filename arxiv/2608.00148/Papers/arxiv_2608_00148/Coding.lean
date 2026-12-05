module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert J. Kunsch, Marcin Wnuk, "Sharp
   bounds for non-adaptive randomized approximation of high-dimensional vectors",
   arXiv:2608.00148, https://arxiv.org/abs/2608.00148, DOI:
   https://doi.org/10.1016/j.jco.2026.102100. Original paper copyright (c) 2027 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.Statistics.HighDimensional.SparsePacking
import Mathlib.Data.Nat.Choose.Sum

/-!
# Coding Theory and Sparse Ternary Vector Packings

Combinatorial, metric, second-moment, and Gilbert–Varshamov packing properties of $k$-sparse
ternary sign vectors $W_k^m \subseteq \{-1, 0, 1\}^m$ equipped with $\ell_p^m$ norms, proved in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00148.sparseTernarySet`, `sparseTernarySet_def`, `mem_sparseTernarySet`,
  `card_sparseTernarySet`, `sparseTernarySet_nonempty_iff`: the finite set $W_k^m$ of $k$-sparse
  ternary vectors in $\{-1, 0, 1\}^m$ with exact cardinality $\binom{m}{k} 2^k$.
- `Papers.arxiv_2608_00148.norm_toLp_of_mem_sparseTernarySet`,
  `norm_sub_ge_of_mem_sparseTernarySet_of_hammingDist`: exact $\ell_p$ norm $k^{1/p}$ and
  Hamming-to-$\ell_p$ separation on $W_k^m$.
- `Papers.arxiv_2608_00148.sum_mul_coord_sparseTernarySet_eq_zero`,
  `sum_sq_coord_sparseTernarySet`, `avg_norm_sq_linear_sparseTernarySet`: pairwise coordinate
  uncorrelatedness, uniform coordinate second moment $k / m$, and average squared Euclidean norm of
  linear images over $W_k^m$.
- `Papers.arxiv_2608_00148.card_sparseTernarySet_bounds`: two-sided binomial-exponential bounds
  $(2m / k)^k \le \# W_k^m \le (2 e m / k)^k$.
- `Papers.arxiv_2608_00148.minHammingDist`, `minHammingDist_def`, `le_minHammingDist_iff`,
  `exists_codebook_card_ge_rpow_half`, `gilbertVarshamov_codebook`: minimal Hamming distance of a
  codebook in $[q]^k$ and Gilbert–Varshamov lower bounds $q^{k/2} 2^{-k}$ and $q^{k/10}$.
- `Papers.arxiv_2608_00148.exists_separated_subset_sparseTernarySet_strong`,
  `exists_separated_subset_sparseTernarySet`: existence of $k^{1/p}$-separated subsets
  $S \subseteq W_k^m$ of size at least $(\lfloor m/k \rfloor / 2)^{k/2} \ge
  (2 \lfloor m/k \rfloor)^{k/10} > (m/k)^{k/10}$ via signed basis block concatenation.
- `Papers.arxiv_2608_00148.sparseBall`, `sparseBall_def`, `mem_sparseBall`,
  `self_mem_sparseBall`, `one_le_card_sparseBall`, `card_sparseBall_eq_of_mem`,
  `card_sparseTernarySet_div_card_sparseBall_ge_strong`,
  `card_sparseTernarySet_div_card_sparseBall_gt`, `card_sparseBall_top_eq_one`: uniform
  cardinality of $\ell_p$-balls $U(v) \subseteq W_k^m$ of radius $\frac{1}{2} k^{1/p}$, the ratio
  bound $\# W_k^m / \# U(v) > (m/k)^{k/10}$, and the $\ell_\infty$ singleton property $\# U(v) = 1$.

## Source correspondence

Corresponds to `paper4.tex`:
- Section 2.1 (`\label{eq:W_k}`, lines 460–470): `sparseTernarySet`, `card_sparseTernarySet`,
  `norm_toLp_of_mem_sparseTernarySet`, `norm_sub_ge_of_mem_sparseTernarySet_of_hammingDist`.
- Section 2.3 (lines 847–858): `sum_mul_coord_sparseTernarySet_eq_zero`,
  `sum_sq_coord_sparseTernarySet`, `avg_norm_sq_linear_sparseTernarySet`.
- Appendix B, Lemma B.1 (`\label{lem:Gilbert-Varshamov}`, lines 1302–1356): `minHammingDist`,
  `exists_codebook_card_ge_rpow_half`, `gilbertVarshamov_codebook`.
- Appendix B, Lemma B.2 (`\label{lem:SsubsetW}`, lines 1360–1407):
  `exists_separated_subset_sparseTernarySet_strong`, `exists_separated_subset_sparseTernarySet`.
- Appendix B, Corollary B.3 (`\label{cor:U(v)}`, lines 1409–1432): `sparseBall`,
  `card_sparseBall_eq_of_mem`, `card_sparseTernarySet_div_card_sparseBall_ge_strong`,
  `card_sparseTernarySet_div_card_sparseBall_gt`.
- Appendix B, Remark B.4 (lines 1434–1443): `card_sparseBall_top_eq_one`,
  `card_sparseTernarySet_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace Papers.arxiv_2608_00148

/-! ### 1. Sparse ternary sign vectors and norm properties -/

/-- The finite set of $k$-sparse ternary sign vectors in $\{-1, 0, 1\}^m$, consisting of all
functions `w : Fin m → ℝ` taking values in `{-1, 0, 1}` with exactly `k` nonzero coordinates. -/
def sparseTernarySet (m k : ℕ) : Finset (Fin m → ℝ) :=
  (Fintype.piFinset fun _ : Fin m ↦ ({-1, 0, 1} : Finset ℝ)).filter
    (fun w ↦ (Finset.univ.filter fun j : Fin m ↦ w j ≠ 0).card = k)

/-- Definitional expansion of `sparseTernarySet`. -/
theorem sparseTernarySet_def (m k : ℕ) :
    sparseTernarySet m k =
      (Fintype.piFinset fun _ : Fin m ↦ ({-1, 0, 1} : Finset ℝ)).filter
        (fun w ↦ (Finset.univ.filter fun j : Fin m ↦ w j ≠ 0).card = k) := by
  rfl

/-- Membership in `sparseTernarySet m k` holds if and only if every coordinate belongs to
`{-1, 0, 1}` and exactly `k` coordinates are nonzero. -/
@[simp, grind =]
theorem mem_sparseTernarySet {m k : ℕ} {w : Fin m → ℝ} :
    w ∈ sparseTernarySet m k ↔
      (∀ j, w j = -1 ∨ w j = 0 ∨ w j = 1) ∧
        (Finset.univ.filter fun j ↦ w j ≠ 0).card = k := by
  simp [sparseTernarySet_def]

/-- Exact cardinality of `sparseTernarySet m k`: $\binom{m}{k} 2^k$. -/
@[simp]
theorem card_sparseTernarySet (m k : ℕ) :
    (sparseTernarySet m k).card = m.choose k * 2 ^ k := by
  let supp : (Fin m → ℝ) → Finset (Fin m) := fun w ↦ Finset.univ.filter fun j ↦ w j ≠ 0
  have hmaps : ∀ w ∈ sparseTernarySet m k, supp w ∈ Finset.powersetCard k Finset.univ :=
    fun w hw ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (mem_sparseTernarySet.mp hw).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
      ((sparseTernarySet m k).filter fun w ↦ supp w = S).card = 2 ^ k := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hbij : ((sparseTernarySet m k).filter fun w ↦ supp w = S).card =
        (Finset.univ : Finset (S → Bool)).card := by
      symm
      refine Finset.card_bij
        (fun (g : S → Bool) _ j ↦ if hj : j ∈ S then (if g ⟨j, hj⟩ then (1 : ℝ) else -1) else 0)
        ?_ ?_ ?_
      · intro g _
        have hsupp : supp (fun j ↦
            if hj : j ∈ S then (if g ⟨j, hj⟩ then (1 : ℝ) else -1) else 0) = S := by
          ext j
          by_cases hj : j ∈ S
          · cases hgj : g ⟨j, hj⟩ <;> simp [supp, hj, hgj]
          · simp [supp, hj]
        rw [Finset.mem_filter, mem_sparseTernarySet]
        refine ⟨⟨fun j ↦ ?_, ?_⟩, hsupp⟩
        · by_cases hj : j ∈ S
          · cases hgj : g ⟨j, hj⟩ <;> simp [hj, hgj]
          · simp [hj]
        · change (supp _).card = k
          rw [hsupp, hS.2]
      · intro g₁ _ g₂ _ heq
        funext ⟨j, hj⟩
        have hval := congrFun heq j
        simp only [hj, ↓reduceDIte] at hval
        cases hg₁ : g₁ ⟨j, hj⟩ <;> cases hg₂ : g₂ ⟨j, hj⟩
        · rfl
        · simp [hg₁, hg₂] at hval; norm_num at hval
        · simp [hg₁, hg₂] at hval; norm_num at hval
        · rfl
      · intro w hw
        obtain ⟨hw_mem, hw_supp⟩ := Finset.mem_filter.mp hw
        obtain ⟨hw_tern, -⟩ := mem_sparseTernarySet.mp hw_mem
        have hw_iff : ∀ j, w j ≠ 0 ↔ j ∈ S := fun j ↦ by
          simpa [supp] using Finset.ext_iff.mp hw_supp j
        refine ⟨fun ⟨j, _⟩ ↦ decide (w j = 1), Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j ∈ S
        · have hne : w j ≠ 0 := (hw_iff j).mpr hj
          rcases hw_tern j with h1 | h0 | h1
          · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
            simp [hj, h1, hne1]
          · exact absurd h0 hne
          · simp [hj, h1]
        · have hz : w j = 0 := not_ne_iff.mp fun hne ↦ hj ((hw_iff j).mp hne)
          simp [hj, hz]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hS.2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `sparseTernarySet m k` is nonempty if and only if `k ≤ m`. -/
theorem sparseTernarySet_nonempty_iff {m k : ℕ} :
    (sparseTernarySet m k).Nonempty ↔ k ≤ m := by
  rw [← Finset.card_pos, card_sparseTernarySet]
  constructor
  · intro hpos
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul] at hpos
    omega
  · intro hkm
    exact Nat.mul_pos (Nat.choose_pos hkm) (Nat.pow_pos (by omega))

private lemma one_le_abs_sub_of_ternary {a b : ℝ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) (hne : a ≠ b) :
    1 ≤ |a - b| := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hne
  · norm_num
  · norm_num
  · norm_num
  · exact absurd rfl hne
  · norm_num
  · norm_num
  · norm_num
  · exact absurd rfl hne

/-- Every vector in `sparseTernarySet m k` has exact $\ell_p$ norm $k^{1/p}$ for
$1 \le p < \infty$. -/
theorem norm_toLp_of_mem_sparseTernarySet {p : ℝ≥0∞} {m k : ℕ} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {w : Fin m → ℝ} (hw : w ∈ sparseTernarySet m k) :
    ‖WithLp.toLp p w‖ = (k : ℝ) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  obtain ⟨hw_tern, hw_card⟩ := mem_sparseTernarySet.mp hw
  rw [PiLp.norm_eq_sum hp_pos]
  congr 1
  have hterm : ∀ j : Fin m,
      ‖(WithLp.toLp p w) j‖ ^ p.toReal = if w j ≠ 0 then 1 else 0 := by
    intro j
    rw [PiLp.toLp_apply]
    rcases hw_tern j with h | h | h <;> simp [h, Real.zero_rpow hp_pos.ne']
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    hw_card]

/-- Any two vectors in `sparseTernarySet m k` (`1 ≤ k`) at Hamming distance at least `k` have
$\ell_p$ distance at least $k^{1/p}$ for every $p \in [1, \infty]$. -/
theorem norm_sub_ge_of_mem_sparseTernarySet_of_hammingDist {p : ℝ≥0∞} {m k : ℕ}
    (hp : 1 ≤ p) (hk : 1 ≤ k) {w₁ w₂ : Fin m → ℝ}
    (hw₁ : w₁ ∈ sparseTernarySet m k) (hw₂ : w₂ ∈ sparseTernarySet m k)
    (hdiff : k ≤ hammingDist w₁ w₂) :
    (k : ℝ) ^ (p⁻¹).toReal ≤ ‖WithLp.toLp p w₁ - WithLp.toLp p w₂‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨hw₁_tern, -⟩ := mem_sparseTernarySet.mp hw₁
  obtain ⟨hw₂_tern, -⟩ := mem_sparseTernarySet.mp hw₂
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    have hpos : 0 < hammingDist w₁ w₂ := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hne : w₁ j ≠ w₂ j := (Finset.mem_filter.mp hj).2
    have hcoord : 1 ≤ ‖(WithLp.toLp ⊤ w₁ - WithLp.toLp ⊤ w₂) j‖ := by
      simpa [Real.norm_eq_abs] using one_le_abs_sub_of_ternary (hw₁_tern j) (hw₂_tern j) hne
    exact hcoord.trans (PiLp.norm_apply_le (WithLp.toLp ⊤ w₁ - WithLp.toLp ⊤ w₂) j)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_inv, ← one_div]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    let D : Finset (Fin m) := Finset.univ.filter fun j ↦ w₁ j ≠ w₂ j
    have hsub : ∑ j ∈ D, (1 : ℝ) ≤
        ∑ j : Fin m, ‖(WithLp.toLp p w₁ - WithLp.toLp p w₂) j‖ ^ p.toReal := by
      calc
        ∑ j ∈ D, (1 : ℝ)
            ≤ ∑ j ∈ D, ‖(WithLp.toLp p w₁ - WithLp.toLp p w₂) j‖ ^ p.toReal := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hne : w₁ j ≠ w₂ j := (Finset.mem_filter.mp hj).2
              have h1 : 1 ≤ ‖(WithLp.toLp p w₁ - WithLp.toLp p w₂) j‖ := by
                simpa [Real.norm_eq_abs] using
                  one_le_abs_sub_of_ternary (hw₁_tern j) (hw₂_tern j) hne
              simpa using Real.rpow_le_rpow (by norm_num) h1 hp_pos.le
        _ ≤ ∑ j : Fin m, ‖(WithLp.toLp p w₁ - WithLp.toLp p w₂) j‖ ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ ↦ by positivity
    have hD_card : (k : ℝ) ≤ ∑ _j ∈ D, (1 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hdiff
    exact hD_card.trans hsub

/-! ### 2. Coordinate moments and Remark B.4 cardinality bounds -/

/-- Distinct coordinates are orthogonal when summed uniformly over `sparseTernarySet m k`. -/
theorem sum_mul_coord_sparseTernarySet_eq_zero {m k : ℕ} {j ℓ : Fin m} (hne : j ≠ ℓ) :
    ∑ w ∈ sparseTernarySet m k, w j * w ℓ = 0 := by
  let flip : (Fin m → ℝ) → (Fin m → ℝ) := fun w ↦ Function.update w j (-w j)
  have hflip_inv : ∀ w : Fin m → ℝ, flip (flip w) = w := by
    intro w
    ext i
    by_cases hij : i = j
    · subst hij; simp [flip]
    · simp [flip, hij]
  have hflip_mem : ∀ w ∈ sparseTernarySet m k, flip w ∈ sparseTernarySet m k := by
    intro w hw
    obtain ⟨hw_tern, hw_card⟩ := mem_sparseTernarySet.mp hw
    rw [mem_sparseTernarySet]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [flip, Function.update_self]
        rcases hw_tern i with h | h | h <;> simp [h]
      · simp [flip, hij, hw_tern i]
    · have hfilt : (Finset.univ.filter fun i : Fin m ↦ flip w i ≠ 0) =
          Finset.univ.filter fun i : Fin m ↦ w i ≠ 0 := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [flip]
        · simp [flip, hij]
      rw [hfilt, hw_card]
  have hsum : ∑ w ∈ sparseTernarySet m k, w j * w ℓ =
      ∑ w ∈ sparseTernarySet m k, -(w j * w ℓ) := by
    refine Finset.sum_bij (fun w _ ↦ flip w) hflip_mem ?_ ?_ ?_
    · intro w₁ _ w₂ _ heq
      have := congrArg flip heq
      rwa [hflip_inv, hflip_inv] at this
    · intro w hw
      exact ⟨flip w, hflip_mem w hw, hflip_inv w⟩
    · intro w _
      simp [flip, Function.update_self, Function.update_of_ne hne.symm]
  rw [Finset.sum_neg_distrib] at hsum
  linarith

private theorem avg_sq_coord_sparseTernarySet {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) (j : Fin m) :
    (∑ w ∈ sparseTernarySet m k, (w j) ^ 2) / ((sparseTernarySet m k).card : ℝ) =
      (k : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard_pos : (0 : ℝ) < ((sparseTernarySet m k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (sparseTernarySet_nonempty_iff.mpr hkm)
  have hperm : ∀ j' : Fin m,
      ∑ w ∈ sparseTernarySet m k, (w j') ^ 2 = ∑ w ∈ sparseTernarySet m k, (w j) ^ 2 := by
    intro j'
    let σ : Fin m ≃ Fin m := Equiv.swap j j'
    refine Finset.sum_bij (fun w _ i ↦ w (σ i)) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw_tern, hw_card⟩ := mem_sparseTernarySet.mp hw
      rw [mem_sparseTernarySet]
      refine ⟨fun i ↦ hw_tern (σ i), ?_⟩
      have hcard_eq : (Finset.univ.filter fun i : Fin m ↦ w (σ i) ≠ 0).card =
          (Finset.univ.filter fun i : Fin m ↦ w i ≠ 0).card := by
        refine Finset.card_bij (fun i _ ↦ σ i)
          (fun i hi ↦ by simpa using hi)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun i hi ↦ ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩)
      rw [hcard_eq, hw_card]
    · intro w₁ _ w₂ _ heq
      ext i
      have := congrFun heq (σ.symm i)
      simpa using this
    · intro w hw
      have hmem : (fun i ↦ w (σ i)) ∈ sparseTernarySet m k := by
        obtain ⟨hw_tern, hw_card⟩ := mem_sparseTernarySet.mp hw
        rw [mem_sparseTernarySet]
        refine ⟨fun i ↦ hw_tern (σ i), ?_⟩
        have hcard_eq : (Finset.univ.filter fun i : Fin m ↦ w (σ i) ≠ 0).card =
            (Finset.univ.filter fun i : Fin m ↦ w i ≠ 0).card := by
          refine Finset.card_bij (fun i _ ↦ σ i)
            (fun i hi ↦ by simpa using hi)
            (fun _ _ _ _ h ↦ σ.injective h)
            (fun i hi ↦ ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩)
        rw [hcard_eq, hw_card]
      refine ⟨fun i ↦ w (σ i), hmem, ?_⟩
      ext i
      simp [σ, Equiv.swap_apply_self]
    · intro w _
      simp [σ]
  have hrow : ∀ w ∈ sparseTernarySet m k, ∑ j' : Fin m, (w j') ^ 2 = (k : ℝ) := by
    intro w hw
    obtain ⟨hw_tern, hw_card⟩ := mem_sparseTernarySet.mp hw
    have hsq : ∀ j' : Fin m, (w j') ^ 2 = if w j' ≠ 0 then 1 else 0 := by
      intro j'
      rcases hw_tern j' with h | h | h <;> simp [h]
    simp_rw [hsq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      hw_card]
  have htotal : (m : ℝ) * ∑ w ∈ sparseTernarySet m k, (w j) ^ 2 =
      (k : ℝ) * ((sparseTernarySet m k).card : ℝ) := by
    calc
      (m : ℝ) * ∑ w ∈ sparseTernarySet m k, (w j) ^ 2
          = ∑ _j' : Fin m, ∑ w ∈ sparseTernarySet m k, (w j) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j' : Fin m, ∑ w ∈ sparseTernarySet m k, (w j') ^ 2 :=
            Finset.sum_congr rfl fun j' _ ↦ (hperm j').symm
      _ = ∑ w ∈ sparseTernarySet m k, ∑ j' : Fin m, (w j') ^ 2 := Finset.sum_comm
      _ = ∑ _w ∈ sparseTernarySet m k, (k : ℝ) := Finset.sum_congr rfl hrow
      _ = (k : ℝ) * ((sparseTernarySet m k).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [div_eq_div_iff hcard_pos.ne' hm_pos.ne']
  linarith

/-- Sum of squared `j`-th coordinates over `sparseTernarySet m k`:
$\sum_{w \in W_k^m} w_j^2 = \frac{k}{m} \# W_k^m$. -/
theorem sum_sq_coord_sparseTernarySet {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) (j : Fin m) :
    ∑ w ∈ sparseTernarySet m k, (w j) ^ 2 =
      ((k : ℝ) / (m : ℝ)) * ((sparseTernarySet m k).card : ℝ) := by
  have hcard_pos : (0 : ℝ) < ((sparseTernarySet m k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (sparseTernarySet_nonempty_iff.mpr hkm)
  exact (div_eq_iff hcard_pos.ne').mp (avg_sq_coord_sparseTernarySet hm hkm j)

private lemma pow_le_choose_mul_pow {m k : ℕ} (hkm : k ≤ m) :
    m ^ k ≤ m.choose k * k ^ k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have hkm' : k ≤ m' := by omega
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · have hbase : (m' + 1) * k ≤ m' * (k + 1) := by nlinarith
        have hpow : (m' + 1) ^ k * k ^ k ≤ m' ^ k * (k + 1) ^ k := by
          calc
            (m' + 1) ^ k * k ^ k = ((m' + 1) * k) ^ k := (Nat.mul_pow (m' + 1) k k).symm
            _ ≤ (m' * (k + 1)) ^ k := Nat.pow_le_pow_left hbase k
            _ = m' ^ k * (k + 1) ^ k := Nat.mul_pow m' (k + 1) k
        have hmul : (m' + 1) ^ k * k ^ k ≤ (m'.choose k * (k + 1) ^ k) * k ^ k := by
          calc
            (m' + 1) ^ k * k ^ k ≤ m' ^ k * (k + 1) ^ k := hpow
            _ ≤ (m'.choose k * k ^ k) * (k + 1) ^ k :=
              Nat.mul_le_mul_right ((k + 1) ^ k) (ih hkm')
            _ = (m'.choose k * (k + 1) ^ k) * k ^ k := by ac_rfl
        have hstep : (m' + 1) ^ k ≤ m'.choose k * (k + 1) ^ k :=
          Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hk_pos)
        have hchoose : (m' + 1) * m'.choose k = (m' + 1).choose (k + 1) * (k + 1) :=
          Nat.add_one_mul_choose_eq m' k
        calc
          (m' + 1) ^ (k + 1) = (m' + 1) * (m' + 1) ^ k := by rw [pow_succ']
          _ ≤ (m' + 1) * (m'.choose k * (k + 1) ^ k) := Nat.mul_le_mul_left (m' + 1) hstep
          _ = ((m' + 1) * m'.choose k) * (k + 1) ^ k := by ac_rfl
          _ = (m' + 1).choose (k + 1) * (k + 1) * (k + 1) ^ k := by rw [hchoose]
          _ = (m' + 1).choose (k + 1) * (k + 1) ^ (k + 1) := by rw [pow_succ']; ac_rfl

/-- Two-sided cardinality bounds for `sparseTernarySet m k`:
$\left(\frac{2m}{k}\right)^k \le \# W_k^m \le \left(\frac{2 e m}{k}\right)^k$. -/
theorem card_sparseTernarySet_bounds {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (2 * (m : ℝ) / (k : ℝ)) ^ k ≤ ((sparseTernarySet m k).card : ℝ) ∧
      ((sparseTernarySet m k).card : ℝ) ≤ (2 * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [card_sparseTernarySet, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨?_, ?_⟩
  · have hnat : (m : ℝ) ^ k ≤ (m.choose k : ℝ) * (k : ℝ) ^ k := by
      exact_mod_cast pow_le_choose_mul_pow hkm
    have hdiv : ((m : ℝ) / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      exact hnat
    calc
      (2 * (m : ℝ) / (k : ℝ)) ^ k
          = (((m : ℝ) / (k : ℝ)) * 2) ^ k := by congr 1; ring
      _ = ((m : ℝ) / (k : ℝ)) ^ k * (2 : ℝ) ^ k := mul_pow _ _ k
      _ ≤ (m.choose k : ℝ) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
  · have hup := ProbabilityTheory.choose_le_exp_mul_div_pow (d := m) hk
    calc
      (m.choose k : ℝ) * (2 : ℝ) ^ k
          ≤ ((Real.exp 1 * (m : ℝ)) / (k : ℝ)) ^ k * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hup (by positivity)
      _ = (((Real.exp 1 * (m : ℝ)) / (k : ℝ)) * 2) ^ k := (mul_pow _ _ k).symm
      _ = (2 * Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by congr 1; ring

/-- Uniform average of the squared Euclidean norm $\sum_i (\sum_j N_{ij} w_j)^2$ over
`sparseTernarySet m k`, equal to $\frac{k}{m} \sum_{i, j} N_{ij}^2$. -/
theorem avg_norm_sq_linear_sparseTernarySet {m k n : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
    (N : Matrix (Fin n) (Fin m) ℝ) :
    (∑ w ∈ sparseTernarySet m k, ∑ i : Fin n, (∑ j : Fin m, N i j * w j) ^ 2) /
      ((sparseTernarySet m k).card : ℝ) =
      ((k : ℝ) / (m : ℝ)) * ∑ i : Fin n, ∑ j : Fin m, (N i j) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard_pos : (0 : ℝ) < ((sparseTernarySet m k).card : ℝ) :=
    lt_of_lt_of_le (by positivity) (card_sparseTernarySet_bounds hk hkm).1
  have hrow : ∀ i : Fin n,
      ∑ w ∈ sparseTernarySet m k, (∑ j : Fin m, N i j * w j) ^ 2 =
        ((k : ℝ) / (m : ℝ)) * ((sparseTernarySet m k).card : ℝ) * ∑ j : Fin m, (N i j) ^ 2 := by
    intro i
    have hexp : ∀ w : Fin m → ℝ,
        (∑ j : Fin m, N i j * w j) ^ 2 =
          ∑ j : Fin m, ∑ ℓ : Fin m, N i j * N i ℓ * (w j * w ℓ) := by
      intro w
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m,
        ∑ w ∈ sparseTernarySet m k, ∑ ℓ : Fin m, N i j * N i ℓ * (w j * w ℓ) =
          (N i j) ^ 2 * (((k : ℝ) / (m : ℝ)) * ((sparseTernarySet m k).card : ℝ)) := by
      intro j
      rw [Finset.sum_comm]
      have hterm : ∀ ℓ : Fin m,
          ∑ w ∈ sparseTernarySet m k, N i j * N i ℓ * (w j * w ℓ) =
            if ℓ = j then
              (N i j) ^ 2 * (((k : ℝ) / (m : ℝ)) * ((sparseTernarySet m k).card : ℝ))
            else 0 := by
        intro ℓ
        rw [← Finset.mul_sum]
        by_cases hℓj : ℓ = j
        · subst hℓj
          simp only [↓reduceIte]
          have hsq : ∑ w ∈ sparseTernarySet m k, w ℓ * w ℓ =
              ∑ w ∈ sparseTernarySet m k, (w ℓ) ^ 2 :=
            Finset.sum_congr rfl fun w _ ↦ (sq (w ℓ)).symm
          rw [hsq, sum_sq_coord_sparseTernarySet hm hkm ℓ]
          ring
        · simp only [hℓj, ↓reduceIte]
          rw [sum_mul_coord_sparseTernarySet_eq_zero (Ne.symm hℓj), mul_zero]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    ring
  rw [Finset.sum_comm]
  simp_rw [hrow]
  rw [← Finset.mul_sum, mul_div_right_comm, mul_div_assoc, div_self hcard_pos.ne', mul_one]

/-! ### 3. Codebook minimal Hamming distance and Gilbert–Varshamov bounds -/

/-- The minimal pairwise Hamming distance $\Delta(T) \in \mathbb{N}_\infty$ of a codebook
`T : Finset (Fin k → Fin q)`, taking value `⊤` when `T` has fewer than two elements. -/
def minHammingDist {k q : ℕ} (T : Finset (Fin k → Fin q)) : ℕ∞ :=
  ⨅ (u ∈ T) (v ∈ T) (_ : u ≠ v), (hammingDist u v : ℕ∞)

/-- Definitional expansion of `minHammingDist`. -/
theorem minHammingDist_def {k q : ℕ} (T : Finset (Fin k → Fin q)) :
    minHammingDist T = ⨅ (u ∈ T) (v ∈ T) (_ : u ≠ v), (hammingDist u v : ℕ∞) := by
  rfl

/-- `d ≤ minHammingDist T` holds if and only if every pair of distinct codewords in `T` has
Hamming distance at least `d`. -/
@[simp, grind =]
theorem le_minHammingDist_iff {k q d : ℕ} {T : Finset (Fin k → Fin q)} :
    (d : ℕ∞) ≤ minHammingDist T ↔ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → d ≤ hammingDist u v := by
  simp [minHammingDist_def]

private lemma card_hammingBall_univ_le {k q r : ℕ} (hr : r ≤ k) (u : Fin k → Fin q) :
    (Finset.univ.filter fun v : Fin k → Fin q ↦ hammingDist u v ≤ r).card ≤ 2 ^ k * q ^ r := by
  let fiber : Finset (Fin k) → Finset (Fin k → Fin q) :=
    fun E ↦ Finset.univ.filter fun v ↦ ∀ j ∉ E, v j = u j
  have hsub : (Finset.univ.filter fun v : Fin k → Fin q ↦ hammingDist u v ≤ r) ⊆
      (Finset.powersetCard r (Finset.univ : Finset (Fin k))).biUnion fiber := by
    intro v hv
    let D : Finset (Fin k) := Finset.univ.filter fun j ↦ u j ≠ v j
    have hD_card : D.card ≤ r := by simpa [D, hammingDist] using (Finset.mem_filter.mp hv).2
    obtain ⟨E, hDE, hE_card⟩ :=
      Finset.exists_superset_card_eq hD_card (by simpa using hr)
    refine Finset.mem_biUnion.mpr
      ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE_card⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩⟩
    have hne : ¬ u j ≠ v j := fun h ↦ hj (hDE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact (not_ne_iff.mp hne).symm
  have hcard_fiber : ∀ E ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
      (fiber E).card = q ^ r := by
    intro E hE
    rw [Finset.mem_powersetCard] at hE
    have hbij : (fiber E).card = (Finset.univ : Finset (E → Fin q)).card := by
      symm
      refine Finset.card_bij
        (fun (g : E → Fin q) _ j ↦ if hj : j ∈ E then g ⟨j, hj⟩ else u j)
        (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by simp [hj]⟩)
        (fun g₁ _ g₂ _ heq ↦ by funext ⟨j, hj⟩; simpa [hj] using congrFun heq j)
        (fun v hv ↦ ⟨fun ⟨j, _⟩ ↦ v j, Finset.mem_univ _, by
          funext j
          by_cases hj : j ∈ E
          · simp [hj]
          · simp [hj, (Finset.mem_filter.mp hv).2 j hj]⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hE.2]
  have hchoose : k.choose r ≤ 2 ^ k := by
    rw [← Nat.sum_range_choose k]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  calc
    (Finset.univ.filter fun v : Fin k → Fin q ↦ hammingDist u v ≤ r).card
        ≤ ((Finset.powersetCard r (Finset.univ : Finset (Fin k))).biUnion fiber).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ E ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)), (fiber E).card :=
          Finset.card_biUnion_le
    _ = ∑ _E ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)), q ^ r :=
          Finset.sum_congr rfl hcard_fiber
    _ = k.choose r * q ^ r := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
    _ ≤ 2 ^ k * q ^ r := Nat.mul_le_mul_right (q ^ r) hchoose

/-- Sharp Gilbert–Varshamov codebook lower bound: for `2 ≤ q` and `1 ≤ k`, there exists a codebook
`T ⊆ [q]^k` with pairwise Hamming distance at least `k / 2` and cardinality at least
$q^{k/2} 2^{-k}$. -/
theorem exists_codebook_card_ge_rpow_half {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ∃ T : Finset (Fin k → Fin q),
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → (k : ℝ) / 2 ≤ (hammingDist u v : ℝ)) ∧
        (q : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ)) ≤ (T.card : ℝ) := by
  let r : ℕ := (k - 1) / 2
  have hr_le : r ≤ k := by omega
  obtain ⟨T, -, hsep, hcard⟩ :=
    ProbabilityTheory.exists_maximal_separated_subset_card_ge
      (Finset.univ : Finset (Fin k → Fin q)) hammingDist
      (fun u _ ↦ hammingDist_self u) (fun u _ v _ ↦ hammingDist_comm u v)
      r (2 ^ k * q ^ r) (fun u _ ↦ card_hammingBall_univ_le hr_le u)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard
  refine ⟨T, ?_, ?_⟩
  · intro u hu v hv huv
    have hgt : r + 1 ≤ hammingDist u v := hsep u hu v hv huv
    have hk_le : k ≤ 2 * hammingDist u v := by omega
    have hk_real : (k : ℝ) ≤ 2 * (hammingDist u v : ℝ) := by exact_mod_cast hk_le
    linarith
  · have hq_pos : (0 : ℝ) < q := by positivity
    have hq_one : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    have hr_half : (r : ℝ) ≤ (k : ℝ) / 2 := by
      have : 2 * r ≤ k := by omega
      have hcast : 2 * (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hqr_le : (q : ℝ) ^ r ≤ (q : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq_one hr_half
    have hqk_eq : (q : ℝ) ^ k = (q : ℝ) ^ ((k : ℝ) / 2) * (q : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos, add_halves]
    have hcard_real : (q : ℝ) ^ k ≤ (T.card : ℝ) * ((2 : ℝ) ^ k * (q : ℝ) ^ r) := by
      exact_mod_cast hcard
    have hmul_le : (q : ℝ) ^ ((k : ℝ) / 2) * (q : ℝ) ^ ((k : ℝ) / 2) ≤
        ((T.card : ℝ) * (2 : ℝ) ^ k) * (q : ℝ) ^ ((k : ℝ) / 2) := by
      calc
        (q : ℝ) ^ ((k : ℝ) / 2) * (q : ℝ) ^ ((k : ℝ) / 2) = (q : ℝ) ^ k := hqk_eq.symm
        _ ≤ (T.card : ℝ) * ((2 : ℝ) ^ k * (q : ℝ) ^ r) := hcard_real
        _ = ((T.card : ℝ) * (2 : ℝ) ^ k) * (q : ℝ) ^ r := by ring
        _ ≤ ((T.card : ℝ) * (2 : ℝ) ^ k) * (q : ℝ) ^ ((k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hqr_le (by positivity)
    have hhalf_le : (q : ℝ) ^ ((k : ℝ) / 2) ≤ (T.card : ℝ) * (2 : ℝ) ^ k :=
      le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hq_pos _)
    calc
      (q : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ))
          ≤ ((T.card : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right hhalf_le (by positivity)
      _ = (T.card : ℝ) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(k : ℝ))) := by
            rw [Real.rpow_natCast]; ring
      _ = (T.card : ℝ) := by
            rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]

/-- Gilbert–Varshamov codebook existence bound for alphabet size `q ≥ 6`: there exists a codebook
`T ⊆ [q]^k` (`1 ≤ k`) with pairwise Hamming distance at least `k / 2` and strict size bound
$q^{k/10} < \# T$. -/
theorem gilbertVarshamov_codebook {q k : ℕ} (hq : 6 ≤ q) (hk : 1 ≤ k) :
    ∃ T : Finset (Fin k → Fin q),
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → (k : ℝ) / 2 ≤ (hammingDist u v : ℝ)) ∧
        (q : ℝ) ^ ((k : ℝ) / 10) < (T.card : ℝ) := by
  obtain ⟨T, hsep, hcard⟩ := exists_codebook_card_ge_rpow_half (q := q) (k := k) (by omega) hk
  refine ⟨T, hsep, lt_of_lt_of_le ?_ hcard⟩
  have hq_pos : (0 : ℝ) < q := by positivity
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h32_lt : ((2 : ℝ) ^ (5 : ℕ)) < (q : ℝ) ^ (2 : ℕ) := by
    have hq6 : (6 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have h2_lt : (2 : ℝ) < (q : ℝ) ^ ((2 : ℝ) / 5) := by
    have hpow := Real.rpow_lt_rpow (by positivity) h32_lt (by norm_num : (0 : ℝ) < 1 / 5)
    have hlhs : ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hrhs : ((q : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) = (q : ℝ) ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      norm_num
    rwa [hlhs, hrhs] at hpow
  have h2k_lt : (2 : ℝ) ^ (k : ℝ) < (q : ℝ) ^ (2 * (k : ℝ) / 5) := by
    have hpow := Real.rpow_lt_rpow (by norm_num) h2_lt hk_pos
    rwa [← Real.rpow_mul hq_pos.le,
      show (2 : ℝ) / 5 * (k : ℝ) = 2 * (k : ℝ) / 5 by ring] at hpow
  have hexp_split : (q : ℝ) ^ ((k : ℝ) / 2) =
      (q : ℝ) ^ ((k : ℝ) / 10) * (q : ℝ) ^ (2 * (k : ℝ) / 5) := by
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have hmul :
      (q : ℝ) ^ ((k : ℝ) / 10) * (2 : ℝ) ^ (k : ℝ) < (q : ℝ) ^ ((k : ℝ) / 2) := by
    rw [hexp_split]
    exact mul_lt_mul_of_pos_left h2k_lt (Real.rpow_pos_of_pos hq_pos _)
  calc
    (q : ℝ) ^ ((k : ℝ) / 10)
        = ((q : ℝ) ^ ((k : ℝ) / 10) * (2 : ℝ) ^ (k : ℝ)) * (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
    _ < (q : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ)) :=
          mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos (by norm_num) _)

/-! ### 4. Separated subsets of `sparseTernarySet` via signed basis block concatenation -/

private def signedBasisLetter {s : ℕ} (a : Fin (2 * s)) (r : Fin s) : ℝ :=
  if a.val < s then
    if r.val = a.val then 1 else 0
  else
    if r.val = a.val - s then -1 else 0

private def signedBasisIdx {s : ℕ} (a : Fin (2 * s)) : Fin s :=
  if ha : a.val < s then ⟨a.val, ha⟩ else ⟨a.val - s, by omega⟩

private lemma signedBasisLetter_ternary {s : ℕ} (a : Fin (2 * s)) (r : Fin s) :
    signedBasisLetter a r = -1 ∨ signedBasisLetter a r = 0 ∨ signedBasisLetter a r = 1 := by
  unfold signedBasisLetter
  split_ifs <;> simp

private lemma signedBasisLetter_at_idx_abs {s : ℕ} (a : Fin (2 * s)) :
    |signedBasisLetter a (signedBasisIdx a)| = 1 := by
  unfold signedBasisLetter signedBasisIdx
  by_cases ha : a.val < s <;> simp [ha]

private lemma signedBasisLetter_eq_zero_iff {s : ℕ} (a : Fin (2 * s)) (r : Fin s) :
    signedBasisLetter a r = 0 ↔ r ≠ signedBasisIdx a := by
  unfold signedBasisLetter signedBasisIdx
  by_cases ha : a.val < s
  · simp only [ha, ↓reduceIte, ↓reduceDIte, ne_eq, Fin.ext_iff]
    split_ifs with hr <;> simp [hr]
  · simp only [ha, ↓reduceIte, ↓reduceDIte, ne_eq, Fin.ext_iff]
    split_ifs with hr <;> simp [hr]

private lemma signedBasisLetter_injective {s : ℕ} :
    Function.Injective (signedBasisLetter (s := s)) := by
  intro a b hab
  by_cases ha : a.val < s <;> by_cases hb : b.val < s
  · have hval := congrFun hab ⟨a.val, ha⟩
    simp only [signedBasisLetter, ha, hb, ↓reduceIte] at hval
    split_ifs at hval with heq
    · exact Fin.ext heq
    · norm_num at hval
  · have hval := congrFun hab ⟨a.val, ha⟩
    simp only [signedBasisLetter, ha, hb, ↓reduceIte] at hval
    split_ifs at hval <;> norm_num at hval
  · have hval := congrFun hab ⟨b.val, hb⟩
    simp only [signedBasisLetter, ha, hb, ↓reduceIte] at hval
    split_ifs at hval <;> norm_num at hval
  · have hval := congrFun hab ⟨a.val - s, by omega⟩
    simp only [signedBasisLetter, ha, hb, ↓reduceIte] at hval
    split_ifs at hval with heq
    · exact Fin.ext (by omega)
    · norm_num at hval

private lemma two_le_sum_rpow_signedBasisLetter_sub {s : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {a b : Fin (2 * s)} (hne : a ≠ b) :
    2 ≤ ∑ r : Fin s, |signedBasisLetter a r - signedBasisLetter b r| ^ q := by
  by_cases hr : signedBasisIdx a = signedBasisIdx b
  · have hval_ne : signedBasisLetter a (signedBasisIdx a) ≠
        signedBasisLetter b (signedBasisIdx a) := by
      intro heq
      apply hne (signedBasisLetter_injective ?_)
      funext r
      by_cases hra : r = signedBasisIdx a
      · rwa [hra]
      · have hza : signedBasisLetter a r = 0 := (signedBasisLetter_eq_zero_iff a r).mpr hra
        have hzb : signedBasisLetter b r = 0 :=
          (signedBasisLetter_eq_zero_iff b r).mpr (by rwa [← hr])
        rw [hza, hzb]
    have habs_a :
        signedBasisLetter a (signedBasisIdx a) = 1 ∨
          signedBasisLetter a (signedBasisIdx a) = -1 :=
      abs_eq (by norm_num) |>.mp (signedBasisLetter_at_idx_abs a)
    have habs_b :
        signedBasisLetter b (signedBasisIdx a) = 1 ∨
          signedBasisLetter b (signedBasisIdx a) = -1 := by
      have := abs_eq (by norm_num) |>.mp (signedBasisLetter_at_idx_abs b)
      rwa [← hr] at this
    have hdiff2 :
        |signedBasisLetter a (signedBasisIdx a) -
          signedBasisLetter b (signedBasisIdx a)| = 2 := by
      rcases habs_a with ha1 | ha1 <;> rcases habs_b with hb1 | hb1
      · exact absurd (ha1.trans hb1.symm) hval_ne
      · rw [ha1, hb1]; norm_num
      · rw [ha1, hb1]; norm_num
      · exact absurd (ha1.trans hb1.symm) hval_ne
    have hsingle :
        |signedBasisLetter a (signedBasisIdx a) -
            signedBasisLetter b (signedBasisIdx a)| ^ q ≤
          ∑ r : Fin s, |signedBasisLetter a r - signedBasisLetter b r| ^ q :=
      Finset.single_le_sum
        (f := fun r : Fin s ↦ |signedBasisLetter a r - signedBasisLetter b r| ^ q)
        (fun _ _ ↦ by positivity) (Finset.mem_univ (signedBasisIdx a))
    have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
    rw [hdiff2] at hsingle
    exact h2q.trans hsingle
  · have hzb_ra : signedBasisLetter b (signedBasisIdx a) = 0 :=
      (signedBasisLetter_eq_zero_iff b (signedBasisIdx a)).mpr hr
    have hza_rb : signedBasisLetter a (signedBasisIdx b) = 0 :=
      (signedBasisLetter_eq_zero_iff a (signedBasisIdx b)).mpr (Ne.symm hr)
    have h1 :
        |signedBasisLetter a (signedBasisIdx a) -
          signedBasisLetter b (signedBasisIdx a)| ^ q = 1 := by
      rw [hzb_ra, sub_zero, signedBasisLetter_at_idx_abs a, Real.one_rpow]
    have h2 :
        |signedBasisLetter a (signedBasisIdx b) -
          signedBasisLetter b (signedBasisIdx b)| ^ q = 1 := by
      rw [hza_rb, zero_sub, abs_neg, signedBasisLetter_at_idx_abs b, Real.one_rpow]
    have hpair : ∑ r ∈ ({signedBasisIdx a, signedBasisIdx b} : Finset (Fin s)),
        |signedBasisLetter a r - signedBasisLetter b r| ^ q ≤
          ∑ r : Fin s, |signedBasisLetter a r - signedBasisLetter b r| ^ q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
    rw [Finset.sum_pair hr, h1, h2] at hpair
    linarith

private def blockIdx {k s m : ℕ} (hks : k * s ≤ m) (j : Fin k) (r : Fin s) : Fin m :=
  ⟨j.val * s + r.val, by
    have hj : j.val + 1 ≤ k := j.isLt
    have hr : r.val < s := r.isLt
    nlinarith⟩

private lemma blockIdx_div {k s m : ℕ} (hs : 1 ≤ s) (hks : k * s ≤ m) (j : Fin k) (r : Fin s) :
    (blockIdx hks j r).val / s = j.val := by
  change (j.val * s + r.val) / s = j.val
  rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt r.isLt, add_zero]

private lemma blockIdx_mod {k s m : ℕ} (hks : k * s ≤ m) (j : Fin k) (r : Fin s) :
    (blockIdx hks j r).val % s = r.val := by
  change (j.val * s + r.val) % s = r.val
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

private lemma blockIdx_injective {k s m : ℕ} (hs : 1 ≤ s) (hks : k * s ≤ m) :
    Function.Injective (fun p : Fin k × Fin s ↦ blockIdx hks p.1 p.2) := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
  have hj : j₁.val = j₂.val := by
    have := congrArg (fun x : Fin m ↦ x.val / s) heq
    simpa [blockIdx_div hs hks] using this
  have hr : r₁.val = r₂.val := by
    have := congrArg (fun x : Fin m ↦ x.val % s) heq
    simpa [blockIdx_mod hks] using this
  exact Prod.ext (Fin.ext hj) (Fin.ext hr)

private def blockConcat {k s m : ℕ} (hs : 1 ≤ s) (_hks : k * s ≤ m)
    (u : Fin k → Fin (2 * s)) (i : Fin m) : ℝ :=
  if hi : i.val < k * s then
    signedBasisLetter (u ⟨i.val / s, (Nat.div_lt_iff_lt_mul hs).mpr hi⟩)
      ⟨i.val % s, Nat.mod_lt i.val hs⟩
  else 0

private lemma blockConcat_blockIdx {k s m : ℕ} (hs : 1 ≤ s) (hks : k * s ≤ m)
    (u : Fin k → Fin (2 * s)) (j : Fin k) (r : Fin s) :
    blockConcat hs hks u (blockIdx hks j r) = signedBasisLetter (u j) r := by
  have hlt : (blockIdx hks j r).val < k * s := by
    change j.val * s + r.val < k * s
    have hj : j.val + 1 ≤ k := j.isLt
    have hr : r.val < s := r.isLt
    nlinarith
  simp only [blockConcat, hlt, ↓reduceDIte]
  have hj_eq : (⟨(blockIdx hks j r).val / s, (Nat.div_lt_iff_lt_mul hs).mpr hlt⟩ : Fin k) = j :=
    Fin.ext (blockIdx_div hs hks j r)
  have hr_eq : (⟨(blockIdx hks j r).val % s, Nat.mod_lt _ hs⟩ : Fin s) = r :=
    Fin.ext (blockIdx_mod hks j r)
  rw [hj_eq, hr_eq]

private lemma blockConcat_injective {k s m : ℕ} (hs : 1 ≤ s) (hks : k * s ≤ m) :
    Function.Injective (blockConcat hs hks) := by
  intro u u' heq
  funext j
  apply signedBasisLetter_injective
  funext r
  have := congrFun heq (blockIdx hks j r)
  simpa [blockConcat_blockIdx hs hks] using this

private lemma blockConcat_mem_sparseTernarySet {k s m : ℕ} (hs : 1 ≤ s) (hks : k * s ≤ m)
    (u : Fin k → Fin (2 * s)) :
    blockConcat hs hks u ∈ sparseTernarySet m k := by
  rw [mem_sparseTernarySet]
  refine ⟨fun i ↦ ?_, ?_⟩
  · unfold blockConcat
    split_ifs with hi
    · exact signedBasisLetter_ternary _ _
    · simp
  · have hsupp : (Finset.univ.filter fun i : Fin m ↦ blockConcat hs hks u i ≠ 0) =
        Finset.univ.image (fun j : Fin k ↦ blockIdx hks j (signedBasisIdx (u j))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hne
        by_cases hi : i.val < k * s
        · let j : Fin k := ⟨i.val / s, (Nat.div_lt_iff_lt_mul hs).mpr hi⟩
          let r : Fin s := ⟨i.val % s, Nat.mod_lt i.val hs⟩
          have hi_eq : blockIdx hks j r = i := Fin.ext (by
            change (i.val / s) * s + i.val % s = i.val
            rw [mul_comm, Nat.div_add_mod])
          rw [← hi_eq, blockConcat_blockIdx hs hks] at hne
          have hr_eq : r = signedBasisIdx (u j) :=
            not_ne_iff.mp fun hr_ne ↦
              hne ((signedBasisLetter_eq_zero_iff (u j) r).mpr hr_ne)
          exact ⟨j, hr_eq ▸ hi_eq⟩
        · simp [blockConcat, hi] at hne
      · rintro ⟨j, rfl⟩
        rw [blockConcat_blockIdx hs hks]
        intro hz
        have := signedBasisLetter_at_idx_abs (u j)
        rw [hz, abs_zero] at this
        norm_num at this
    rw [hsupp, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ heq
      have hprod : (j₁, signedBasisIdx (u j₁)) = (j₂, signedBasisIdx (u j₂)) :=
        blockIdx_injective hs hks heq
      exact congrArg Prod.fst hprod

/-- Stronger separation packing theorem in `sparseTernarySet m k`: for `1 ≤ k`, `3 * k ≤ m`, and
`1 ≤ p`, there exists `S ⊆ sparseTernarySet m k` with pairwise $\ell_p$ separation at least
$k^{1/p}$ and cardinality satisfying $(\lfloor m / k \rfloor / 2)^{k / 2} \le \# S$,
$(2 \lfloor m / k \rfloor)^{k / 10} \le \# S$, and $(m / k)^{k / 10} < \# S$. -/
theorem exists_separated_subset_sparseTernarySet_strong {m k : ℕ} (hk : 1 ≤ k) (hmk : 3 * k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ S ⊆ sparseTernarySet m k,
      (((m / k : ℕ) : ℝ) / 2) ^ ((k : ℝ) / 2) ≤ (S.card : ℝ) ∧
        (2 * (m / k : ℕ) : ℝ) ^ ((k : ℝ) / 10) ≤ (S.card : ℝ) ∧
        ((m : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 10) < (S.card : ℝ) ∧
        ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' →
          (k : ℝ) ^ (p⁻¹).toReal ≤ ‖WithLp.toLp p v - WithLp.toLp p v'‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let s : ℕ := m / k
  have hs3 : 3 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr hmk
  have hs1 : 1 ≤ s := by omega
  have hks : k * s ≤ m := Nat.mul_div_le m k
  obtain ⟨T, hT_sep, hT_card⟩ :=
    exists_codebook_card_ge_rpow_half (q := 2 * s) (k := k) (by omega) hk
  let S : Finset (Fin m → ℝ) := T.image (blockConcat hs1 hks)
  have hS_sub : S ⊆ sparseTernarySet m k := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact blockConcat_mem_sparseTernarySet hs1 hks u
  have hS_card_eq : S.card = T.card :=
    Finset.card_image_of_injective T (blockConcat_injective hs1 hks)
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs3
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase_id : ((2 * s : ℕ) : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (-(k : ℝ)) =
      ((s : ℝ) / 2) ^ ((k : ℝ) / 2) := by
    have h2s : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
    have h2neg : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ (-2 : ℝ)) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [h2s, h2neg, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    norm_num
    ring
  have hS_ge_half : ((s : ℝ) / 2) ^ ((k : ℝ) / 2) ≤ (S.card : ℝ) := by
    rw [hS_card_eq, ← hbase_id]
    exact hT_card
  have h2s_lt_s5 : 2 * (s : ℝ) < ((s : ℝ) / 2) ^ (5 : ℕ) := by
    have hs4 : (81 : ℝ) ≤ (s : ℝ) ^ (4 : ℕ) := by
      calc (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (s : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hs_real 4
    have : 64 * (s : ℝ) < (s : ℝ) ^ (5 : ℕ) := by
      calc 64 * (s : ℝ) < 81 * (s : ℝ) := by linarith
        _ ≤ (s : ℝ) ^ (4 : ℕ) * (s : ℝ) := mul_le_mul_of_nonneg_right hs4 (by positivity)
        _ = (s : ℝ) ^ (5 : ℕ) := by ring
    calc 2 * (s : ℝ) = (64 * (s : ℝ)) / 32 := by ring
      _ < ((s : ℝ) ^ (5 : ℕ)) / 32 := by linarith
      _ = ((s : ℝ) / 2) ^ (5 : ℕ) := by ring
  have h2s_lt_rpow : (2 * (s : ℝ)) ^ ((k : ℝ) / 10) < ((s : ℝ) / 2) ^ ((k : ℝ) / 2) := by
    have hpow := Real.rpow_lt_rpow (by positivity) h2s_lt_s5
      (show (0 : ℝ) < (k : ℝ) / 10 by positivity)
    rwa [← Real.rpow_natCast ((s : ℝ) / 2) 5, ← Real.rpow_mul (by positivity),
      show ((5 : ℕ) : ℝ) * ((k : ℝ) / 10) = (k : ℝ) / 2 by push_cast; ring] at hpow
  have hmk_lt_2s : (m : ℝ) / (k : ℝ) < 2 * (s : ℝ) := by
    have hdiv_lt : m < (s + 1) * k := by
      have hlt := Nat.lt_div_mul_add (a := m) (b := k) (by omega)
      change m < (m / k + 1) * k
      linarith [add_one_mul (m / k) k]
    have hdiv_real : (m : ℝ) < ((s : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hdiv_lt
    have hlt_s1 : (m : ℝ) / (k : ℝ) < (s : ℝ) + 1 := (div_lt_iff₀ hk_pos).mpr hdiv_real
    linarith
  have hmk_rpow_lt : ((m : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 10) < (2 * (s : ℝ)) ^ ((k : ℝ) / 10) :=
    Real.rpow_lt_rpow (by positivity) hmk_lt_2s (by positivity)
  refine ⟨S, hS_sub, hS_ge_half, ?_,
    lt_of_lt_of_le (hmk_rpow_lt.trans h2s_lt_rpow) hS_ge_half, ?_⟩
  · exact le_of_lt (lt_of_lt_of_le h2s_lt_rpow hS_ge_half)
  · intro v hv v' hv' hvv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hv'
    have huu' : u ≠ u' := fun h ↦ hvv' (congrArg _ h)
    have hham : (k : ℝ) / 2 ≤ (hammingDist u u' : ℝ) := hT_sep u hu u' hu' huu'
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
      have hne_fn : ∃ i : Fin m, blockConcat hs1 hks u i ≠ blockConcat hs1 hks u' i := by
        by_contra h_all
        push Not at h_all
        exact hvv' (funext h_all)
      obtain ⟨i, hi_ne⟩ := hne_fn
      have ht₁ := (mem_sparseTernarySet.mp (blockConcat_mem_sparseTernarySet hs1 hks u)).1 i
      have ht₂ := (mem_sparseTernarySet.mp (blockConcat_mem_sparseTernarySet hs1 hks u')).1 i
      have hcoord : 1 ≤ ‖(WithLp.toLp ⊤ (blockConcat hs1 hks u) -
          WithLp.toLp ⊤ (blockConcat hs1 hks u')) i‖ := by
        simpa [Real.norm_eq_abs] using one_le_abs_sub_of_ternary ht₁ ht₂ hi_ne
      exact hcoord.trans (PiLp.norm_apply_le _ i)
    · have hp_one : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hp_top hp
      have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_one
      rw [PiLp.norm_eq_sum hp_pos, ENNReal.toReal_inv, ← one_div]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      let f_idx : Fin k × Fin s → Fin m := fun x ↦ blockIdx hks x.1 x.2
      have hsum_blocks :
          ∑ j : Fin k, ∑ r : Fin s,
              |signedBasisLetter (u j) r - signedBasisLetter (u' j) r| ^ p.toReal ≤
            ∑ i : Fin m,
              ‖(WithLp.toLp p (blockConcat hs1 hks u) -
                WithLp.toLp p (blockConcat hs1 hks u')) i‖ ^ p.toReal := by
        have himg := Finset.sum_image (f := fun i : Fin m ↦
            ‖(WithLp.toLp p (blockConcat hs1 hks u) -
              WithLp.toLp p (blockConcat hs1 hks u')) i‖ ^ p.toReal)
          (s := (Finset.univ : Finset (Fin k × Fin s))) (g := f_idx)
          (fun _ _ _ _ h ↦ blockIdx_injective hs1 hks h)
        have hsub_img :
            ∑ i ∈ (Finset.univ : Finset (Fin k × Fin s)).image f_idx,
                ‖(WithLp.toLp p (blockConcat hs1 hks u) -
                  WithLp.toLp p (blockConcat hs1 hks u')) i‖ ^ p.toReal ≤
              ∑ i : Fin m,
                ‖(WithLp.toLp p (blockConcat hs1 hks u) -
                  WithLp.toLp p (blockConcat hs1 hks u')) i‖ ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
        rw [himg] at hsub_img
        refine le_trans ?_ hsub_img
        rw [← Finset.univ_product_univ, Finset.sum_product]
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
        simp [f_idx, Real.norm_eq_abs, blockConcat_blockIdx hs1 hks]
      let D : Finset (Fin k) := Finset.univ.filter fun j ↦ u j ≠ u' j
      have hsum_D : (k : ℝ) ≤
          ∑ j : Fin k, ∑ r : Fin s,
            |signedBasisLetter (u j) r - signedBasisLetter (u' j) r| ^ p.toReal := by
        calc
          (k : ℝ) = 2 * ((k : ℝ) / 2) := by ring
          _ ≤ 2 * (hammingDist u u' : ℝ) := mul_le_mul_of_nonneg_left hham (by norm_num)
          _ = ∑ _j ∈ D, (2 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
          _ ≤ ∑ j ∈ D, ∑ r : Fin s,
                |signedBasisLetter (u j) r - signedBasisLetter (u' j) r| ^ p.toReal :=
                Finset.sum_le_sum fun j hj ↦
                  two_le_sum_rpow_signedBasisLetter_sub hp_one (Finset.mem_filter.mp hj).2
          _ ≤ ∑ j : Fin k, ∑ r : Fin s,
                |signedBasisLetter (u j) r - signedBasisLetter (u' j) r| ^ p.toReal :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ by positivity
      exact hsum_D.trans hsum_blocks

/-- Existence of a $k^{1/p}$-separated subset `S ⊆ sparseTernarySet m k` (`1 ≤ k`, `3 * k ≤ m`,
`1 ≤ p`) with cardinality $(2 \lfloor m / k \rfloor)^{k / 10} \le \# S$ and
$(m / k)^{k / 10} < \# S$. -/
theorem exists_separated_subset_sparseTernarySet {m k : ℕ} (hk : 1 ≤ k) (hmk : 3 * k ≤ m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ S ⊆ sparseTernarySet m k,
      (2 * (m / k : ℕ) : ℝ) ^ ((k : ℝ) / 10) ≤ (S.card : ℝ) ∧
        ((m : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 10) < (S.card : ℝ) ∧
        ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' →
          (k : ℝ) ^ (p⁻¹).toReal ≤ ‖WithLp.toLp p v - WithLp.toLp p v'‖ := by
  obtain ⟨S, hsub, -, hge, hgt, hsep⟩ :=
    exists_separated_subset_sparseTernarySet_strong hk hmk hp
  exact ⟨S, hsub, hge, hgt, hsep⟩

/-! ### 5. Open $\ell_p$-balls in `sparseTernarySet` and packing-to-covering bounds -/

/-- The open $\ell_p$-ball $U(v)$ of radius $\frac{1}{2} k^{1/p}$ around `v` inside
`sparseTernarySet m k`. -/
def sparseBall (p : ℝ≥0∞) (m k : ℕ) (v : Fin m → ℝ) : Finset (Fin m → ℝ) :=
  (sparseTernarySet m k).filter fun w ↦
    ‖WithLp.toLp p w - WithLp.toLp p v‖ < (1 / 2) * (k : ℝ) ^ (p⁻¹).toReal

/-- Definitional expansion of `sparseBall`. -/
theorem sparseBall_def (p : ℝ≥0∞) (m k : ℕ) (v : Fin m → ℝ) :
    sparseBall p m k v =
      (sparseTernarySet m k).filter fun w ↦
        ‖WithLp.toLp p w - WithLp.toLp p v‖ < (1 / 2) * (k : ℝ) ^ (p⁻¹).toReal := by
  rfl

/-- Membership characterization of `sparseBall`. -/
@[simp, grind =]
theorem mem_sparseBall {p : ℝ≥0∞} {m k : ℕ} {v w : Fin m → ℝ} :
    w ∈ sparseBall p m k v ↔
      w ∈ sparseTernarySet m k ∧
        ‖WithLp.toLp p w - WithLp.toLp p v‖ < (1 / 2) * (k : ℝ) ^ (p⁻¹).toReal := by
  simp [sparseBall_def]

private lemma norm_zero_piLp (p : ℝ≥0∞) (m : ℕ) :
    ‖(0 : PiLp p (fun _ : Fin m ↦ ℝ))‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp_pos
  · simp [PiLp.norm_eq_card]
  · rw [← PiLp.norm_ofLp, WithLp.ofLp_zero, norm_zero]
  · simp [PiLp.norm_eq_sum hp_pos, Real.zero_rpow hp_pos.ne',
      Real.zero_rpow (inv_pos.mpr hp_pos).ne']

/-- Every `v ∈ sparseTernarySet m k` (`1 ≤ k`) belongs to its own ball `sparseBall p m k v`. -/
theorem self_mem_sparseBall {p : ℝ≥0∞} {m k : ℕ} (hk : 1 ≤ k) {v : Fin m → ℝ}
    (hv : v ∈ sparseTernarySet m k) :
    v ∈ sparseBall p m k v := by
  rw [mem_sparseBall]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨hv, ?_⟩
  rw [sub_self, norm_zero_piLp]
  positivity

/-- For `1 ≤ k` and `v ∈ sparseTernarySet m k`, `sparseBall p m k v` has cardinality at least
`1`. -/
theorem one_le_card_sparseBall {p : ℝ≥0∞} {m k : ℕ} (hk : 1 ≤ k) {v : Fin m → ℝ}
    (hv : v ∈ sparseTernarySet m k) :
    1 ≤ (sparseBall p m k v).card :=
  Finset.card_pos.mpr ⟨v, self_mem_sparseBall hk hv⟩

private lemma norm_toLp_signed_perm (p : ℝ≥0∞) {m : ℕ} (π : Fin m ≃ Fin m)
    (ε : Fin m → ℝ) (hε : ∀ j, |ε j| = 1) (u : Fin m → ℝ) :
    ‖WithLp.toLp p (fun j ↦ ε j * u (π.symm j))‖ = ‖WithLp.toLp p u‖ := by
  have hnorm_coord : ∀ j : Fin m, ‖ε j * u (π.symm j)‖ = ‖u (π.symm j)‖ := by
    intro j
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hε j, one_mul]
  rcases p.trichotomy with rfl | rfl | hp_pos
  · simp only [PiLp.norm_eq_card, hnorm_coord]
    congr 1
    refine Finset.card_bij (fun j _ ↦ π.symm j) ?_ (fun _ _ _ _ h ↦ π.symm.injective h) ?_
    · intro j hj
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj ⊢
      exact hj
    · intro j hj
      refine ⟨π j, ?_, π.symm_apply_apply j⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj ⊢
      simpa using hj
  · rw [PiLp.norm_toLp, PiLp.norm_toLp, Pi.norm_def, Pi.norm_def]
    congr 1
    have hnn : ∀ j : Fin m, ‖ε j * u (π.symm j)‖₊ = ‖u (π.symm j)‖₊ :=
      fun j ↦ NNReal.eq (hnorm_coord j)
    simp_rw [hnn]
    refine le_antisymm
      (Finset.sup_le fun j _ ↦ Finset.le_sup (f := fun i ↦ ‖u i‖₊) (Finset.mem_univ (π.symm j)))
      (Finset.sup_le fun j _ ↦ ?_)
    have hle := Finset.le_sup (f := fun i ↦ ‖u (π.symm i)‖₊) (Finset.mem_univ (π j))
    simpa using hle
  · simp only [PiLp.norm_eq_sum hp_pos, hnorm_coord]
    congr 1
    exact Equiv.sum_comp π.symm fun j ↦ ‖u j‖ ^ p.toReal

/-- All balls `sparseBall p m k v` centered at points `v ∈ sparseTernarySet m k` have the same
cardinality. -/
theorem card_sparseBall_eq_of_mem {p : ℝ≥0∞} {m k : ℕ} {v₁ v₂ : Fin m → ℝ}
    (hv₁ : v₁ ∈ sparseTernarySet m k) (hv₂ : v₂ ∈ sparseTernarySet m k) :
    (sparseBall p m k v₁).card = (sparseBall p m k v₂).card := by
  classical
  obtain ⟨hv₁_tern, hv₁_card⟩ := mem_sparseTernarySet.mp hv₁
  obtain ⟨hv₂_tern, hv₂_card⟩ := mem_sparseTernarySet.mp hv₂
  let S₁ : Finset (Fin m) := Finset.univ.filter fun j ↦ v₁ j ≠ 0
  let S₂ : Finset (Fin m) := Finset.univ.filter fun j ↦ v₂ j ≠ 0
  have hcard_supp : Fintype.card {j : Fin m // j ∈ S₁} = Fintype.card {j : Fin m // j ∈ S₂} := by
    rw [Fintype.card_coe, Fintype.card_coe, hv₁_card, hv₂_card]
  have hcard_compl : Fintype.card {j : Fin m // j ∉ S₁} = Fintype.card {j : Fin m // j ∉ S₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard_supp]
  let e₁ : {j : Fin m // j ∈ S₁} ≃ {j : Fin m // j ∈ S₂} := Fintype.equivOfCardEq hcard_supp
  let e₂ : {j : Fin m // j ∉ S₁} ≃ {j : Fin m // j ∉ S₂} := Fintype.equivOfCardEq hcard_compl
  let π : Fin m ≃ Fin m :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  have hπ_mem : ∀ j : Fin m, π j ∈ S₂ ↔ j ∈ S₁ := by
    intro j
    have hx := (Equiv.sumCompl (· ∈ S₁)).apply_symm_apply j
    dsimp only [π, Equiv.trans_apply]
    rcases hx_eq : (Equiv.sumCompl (· ∈ S₁)).symm j with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hx_eq, Equiv.sumCompl_apply_inl] at hx
      subst hx
      simp [(e₁ ⟨i, hi⟩).2, hi]
    · rw [hx_eq, Equiv.sumCompl_apply_inr] at hx
      subst hx
      simp [(e₂ ⟨i, hi⟩).2, hi]
  have hπ_symm_mem : ∀ j : Fin m, π.symm j ∈ S₁ ↔ j ∈ S₂ := by
    intro j
    rw [← hπ_mem (π.symm j), π.apply_symm_apply]
  let ε : Fin m → ℝ := fun j ↦ if v₂ j ≠ 0 then v₁ (π.symm j) * v₂ j else 1
  have hε_pm : ∀ j : Fin m, ε j = 1 ∨ ε j = -1 := by
    intro j
    by_cases hj2 : v₂ j ≠ 0
    · have hj1 : v₁ (π.symm j) ≠ 0 := by
        have : π.symm j ∈ S₁ :=
          (hπ_symm_mem j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩)
        exact (Finset.mem_filter.mp this).2
      have hε_eq : ε j = v₁ (π.symm j) * v₂ j := by simp [ε, hj2]
      rw [hε_eq]
      rcases hv₁_tern (π.symm j) with h1 | h1 | h1 <;> rcases hv₂_tern j with h2 | h2 | h2
      · rw [h1, h2]; left; norm_num
      · exact absurd h2 hj2
      · rw [h1, h2]; right; norm_num
      · exact absurd h1 hj1
      · exact absurd h1 hj1
      · exact absurd h1 hj1
      · rw [h1, h2]; right; norm_num
      · exact absurd h2 hj2
      · rw [h1, h2]; left; norm_num
    · simp [ε, hj2]
  have hε_abs : ∀ j : Fin m, |ε j| = 1 := by
    intro j
    rcases hε_pm j with h | h <;> simp [h]
  have hε_sq : ∀ j : Fin m, ε j * ε j = 1 := by
    intro j
    rcases hε_pm j with h | h <;> simp [h]
  have hgv₁ : (fun j : Fin m ↦ ε j * v₁ (π.symm j)) = v₂ := by
    funext j
    by_cases hj2 : v₂ j ≠ 0
    · have hj1 : v₁ (π.symm j) ≠ 0 := by
        have : π.symm j ∈ S₁ :=
          (hπ_symm_mem j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩)
        exact (Finset.mem_filter.mp this).2
      have hv₁_sq : v₁ (π.symm j) * v₁ (π.symm j) = 1 := by
        rcases hv₁_tern (π.symm j) with h | h | h
        · rw [h]; norm_num
        · exact absurd h hj1
        · rw [h]; norm_num
      have hε_eq : ε j = v₁ (π.symm j) * v₂ j := by simp [ε, hj2]
      rw [hε_eq]
      calc (v₁ (π.symm j) * v₂ j) * v₁ (π.symm j)
          = (v₁ (π.symm j) * v₁ (π.symm j)) * v₂ j := by ring
        _ = v₂ j := by rw [hv₁_sq, one_mul]
    · push Not at hj2
      have hj1 : v₁ (π.symm j) = 0 := by
        by_contra hj1_ne
        have : j ∈ S₂ :=
          (hπ_symm_mem j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1_ne⟩)
        exact (Finset.mem_filter.mp this).2 hj2
      simp [hj2, hj1]
  let g : (Fin m → ℝ) → (Fin m → ℝ) := fun w j ↦ ε j * w (π.symm j)
  let g_inv : (Fin m → ℝ) → (Fin m → ℝ) := fun w j ↦ ε (π j) * w (π j)
  have hg_left : ∀ w : Fin m → ℝ, g_inv (g w) = w := by
    intro w; funext j
    simp only [g, g_inv, π.symm_apply_apply]
    rw [← mul_assoc, hε_sq (π j), one_mul]
  have hg_right : ∀ w : Fin m → ℝ, g (g_inv w) = w := by
    intro w; funext j
    simp only [g, g_inv, π.apply_symm_apply]
    rw [← mul_assoc, hε_sq j, one_mul]
  have hg_mem : ∀ w ∈ sparseTernarySet m k, g w ∈ sparseTernarySet m k := by
    intro w hw
    obtain ⟨hw_tern, hw_card⟩ := mem_sparseTernarySet.mp hw
    rw [mem_sparseTernarySet]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rcases hε_pm j with hε1 | hε1 <;> rcases hw_tern (π.symm j) with hw1 | hw1 | hw1 <;>
        simp [g, hε1, hw1]
    · have hcard_eq : (Finset.univ.filter fun j : Fin m ↦ g w j ≠ 0).card =
          (Finset.univ.filter fun j : Fin m ↦ w j ≠ 0).card := by
        refine Finset.card_bij (fun j _ ↦ π.symm j) ?_ (fun _ _ _ _ h ↦ π.symm.injective h) ?_
        · intro j hj
          have hne : ε j * w (π.symm j) ≠ 0 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hne⟩
        · intro j hj
          have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
          have hε_ne : ε (π j) ≠ 0 := by
            rcases hε_pm (π j) with h | h <;> simp [h]
          refine ⟨π j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.symm_apply_apply j⟩
          simpa [g] using mul_ne_zero hε_ne hne
      rw [hcard_eq, hw_card]
  have hg_norm : ∀ w : Fin m → ℝ,
      ‖WithLp.toLp p (g w) - WithLp.toLp p v₂‖ = ‖WithLp.toLp p w - WithLp.toLp p v₁‖ := by
    intro w
    have hdiff : WithLp.toLp p (g w) - WithLp.toLp p v₂ =
        WithLp.toLp p (fun j ↦ ε j * (w - v₁) (π.symm j)) := by
      rw [← hgv₁, ← WithLp.toLp_sub]
      congr 1
      funext j
      simp [g, mul_sub]
    rw [hdiff, norm_toLp_signed_perm p π ε hε_abs (w - v₁), WithLp.toLp_sub]
  refine Finset.card_bij (fun w _ ↦ g w) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw_set, hw_lt⟩ := mem_sparseBall.mp hw
    exact mem_sparseBall.mpr ⟨hg_mem w hw_set, by rwa [hg_norm]⟩
  · intro w₁ _ w₂ _ heq
    have := congrArg g_inv heq
    rwa [hg_left, hg_left] at this
  · intro w hw
    obtain ⟨hw_set, hw_lt⟩ := mem_sparseBall.mp hw
    have hinv_set : g_inv w ∈ sparseTernarySet m k := by
      obtain ⟨hw_tern, hw_card⟩ := mem_sparseTernarySet.mp hw_set
      rw [mem_sparseTernarySet]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rcases hε_pm (π j) with hε1 | hε1 <;> rcases hw_tern (π j) with hw1 | hw1 | hw1 <;>
          simp [g_inv, hε1, hw1]
      · have hcard_eq : (Finset.univ.filter fun j : Fin m ↦ g_inv w j ≠ 0).card =
            (Finset.univ.filter fun j : Fin m ↦ w j ≠ 0).card := by
          refine Finset.card_bij (fun j _ ↦ π j) ?_ (fun _ _ _ _ h ↦ π.injective h) ?_
          · intro j hj
            have hne : ε (π j) * w (π j) ≠ 0 := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hne⟩
          · intro j hj
            have hne : w j ≠ 0 := (Finset.mem_filter.mp hj).2
            have hε_ne : ε j ≠ 0 := by rcases hε_pm j with h | h <;> simp [h]
            refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply j⟩
            simpa [g_inv] using mul_ne_zero hε_ne hne
        rw [hcard_eq, hw_card]
    refine ⟨g_inv w, mem_sparseBall.mpr ⟨hinv_set, ?_⟩, hg_right w⟩
    rw [← hg_norm (g_inv w), hg_right w]
    exact hw_lt

private lemma card_mul_card_sparseBall_le {p : ℝ≥0∞} {m k : ℕ} (hp : 1 ≤ p)
    {S : Finset (Fin m → ℝ)} (hS_sub : S ⊆ sparseTernarySet m k)
    (hS_sep : ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' →
      (k : ℝ) ^ (p⁻¹).toReal ≤ ‖WithLp.toLp p u - WithLp.toLp p u'‖)
    {v : Fin m → ℝ} (hv : v ∈ sparseTernarySet m k) :
    S.card * (sparseBall p m k v).card ≤ (sparseTernarySet m k).card := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hdisj : (S : Set (Fin m → ℝ)).PairwiseDisjoint (sparseBall p m k) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (sparseBall p m k u₁) (sparseBall p m k u₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hlt₁ := (mem_sparseBall.mp hw₁).2
    have hlt₂ := (mem_sparseBall.mp hw₂).2
    have htri : ‖WithLp.toLp p u₁ - WithLp.toLp p u₂‖ ≤
        ‖WithLp.toLp p w - WithLp.toLp p u₁‖ + ‖WithLp.toLp p w - WithLp.toLp p u₂‖ := by
      calc ‖WithLp.toLp p u₁ - WithLp.toLp p u₂‖
          = ‖(WithLp.toLp p u₁ - WithLp.toLp p w) + (WithLp.toLp p w - WithLp.toLp p u₂)‖ := by
            congr 1; abel
        _ ≤ ‖WithLp.toLp p u₁ - WithLp.toLp p w‖ + ‖WithLp.toLp p w - WithLp.toLp p u₂‖ :=
            norm_add_le _ _
        _ = ‖WithLp.toLp p w - WithLp.toLp p u₁‖ + ‖WithLp.toLp p w - WithLp.toLp p u₂‖ := by
            rw [norm_sub_rev]
    have hge := hS_sep u₁ hu₁ u₂ hu₂ hne
    linarith
  have hsub_union : S.biUnion (sparseBall p m k) ⊆ sparseTernarySet m k := by
    intro w hw
    obtain ⟨u, -, hwu⟩ := Finset.mem_biUnion.mp hw
    exact (mem_sparseBall.mp hwu).1
  calc
    S.card * (sparseBall p m k v).card
        = ∑ u ∈ S, (sparseBall p m k v).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ u ∈ S, (sparseBall p m k u).card :=
          Finset.sum_congr rfl fun u hu ↦ (card_sparseBall_eq_of_mem (hS_sub hu) hv).symm
    _ = (S.biUnion (sparseBall p m k)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (sparseTernarySet m k).card := Finset.card_le_card hsub_union

/-- Stronger packing-ratio lower bound for $\ell_p$-balls in `sparseTernarySet m k`: for `1 ≤ k`,
`3 * k ≤ m`, `1 ≤ p`, and `v ∈ sparseTernarySet m k`,
$(\lfloor m / k \rfloor / 2)^{k / 2} \le \# W_k^m / \# U(v)$. -/
theorem card_sparseTernarySet_div_card_sparseBall_ge_strong {p : ℝ≥0∞} {m k : ℕ}
    (hk : 1 ≤ k) (hmk : 3 * k ≤ m) (hp : 1 ≤ p) {v : Fin m → ℝ}
    (hv : v ∈ sparseTernarySet m k) :
    (((m / k : ℕ) : ℝ) / 2) ^ ((k : ℝ) / 2) ≤
      ((sparseTernarySet m k).card : ℝ) / ((sparseBall p m k v).card : ℝ) := by
  obtain ⟨S, hS_sub, hS_half, -, -, hS_sep⟩ :=
    exists_separated_subset_sparseTernarySet_strong hk hmk hp
  have hball_pos : (0 : ℝ) < ((sparseBall p m k v).card : ℝ) := by
    exact_mod_cast one_le_card_sparseBall hk hv
  have hmul : (S.card : ℝ) * ((sparseBall p m k v).card : ℝ) ≤
      ((sparseTernarySet m k).card : ℝ) := by
    exact_mod_cast card_mul_card_sparseBall_le hp hS_sub hS_sep hv
  exact hS_half.trans ((le_div_iff₀ hball_pos).mpr hmul)

/-- Ratio lower bound for $\ell_p$-balls in `sparseTernarySet m k`: for `1 ≤ k`, `3 * k ≤ m`,
`1 ≤ p`, and `v ∈ sparseTernarySet m k`, $(m / k)^{k / 10} < \# W_k^m / \# U(v)$. -/
theorem card_sparseTernarySet_div_card_sparseBall_gt {p : ℝ≥0∞} {m k : ℕ}
    (hk : 1 ≤ k) (hmk : 3 * k ≤ m) (hp : 1 ≤ p) {v : Fin m → ℝ}
    (hv : v ∈ sparseTernarySet m k) :
    ((m : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 10) <
      ((sparseTernarySet m k).card : ℝ) / ((sparseBall p m k v).card : ℝ) := by
  obtain ⟨S, hS_sub, -, hS_gt, hS_sep⟩ :=
    exists_separated_subset_sparseTernarySet hk hmk hp
  have hball_pos : (0 : ℝ) < ((sparseBall p m k v).card : ℝ) := by
    exact_mod_cast one_le_card_sparseBall hk hv
  have hmul : (S.card : ℝ) * ((sparseBall p m k v).card : ℝ) ≤
      ((sparseTernarySet m k).card : ℝ) := by
    exact_mod_cast card_mul_card_sparseBall_le hp hS_sub hS_sep hv
  exact lt_of_lt_of_le hS_gt ((le_div_iff₀ hball_pos).mpr hmul)

/-- For `p = ⊤`, the open $\ell_\infty$-ball `sparseBall ⊤ m k v` around any
`v ∈ sparseTernarySet m k` is the singleton `{v}` and hence has cardinality `1`. -/
theorem card_sparseBall_top_eq_one {m k : ℕ} {v : Fin m → ℝ}
    (hv : v ∈ sparseTernarySet m k) :
    (sparseBall ⊤ m k v).card = 1 := by
  have heq : sparseBall ⊤ m k v = {v} := by
    ext w
    rw [mem_sparseBall, Finset.mem_singleton]
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
    constructor
    · rintro ⟨hw, hlt⟩
      by_contra hne
      have hcoord_ne : ∃ j : Fin m, w j ≠ v j := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨j, hj⟩ := hcoord_ne
      have ht_w := (mem_sparseTernarySet.mp hw).1 j
      have ht_v := (mem_sparseTernarySet.mp hv).1 j
      have h1 : 1 ≤ ‖(WithLp.toLp ⊤ w - WithLp.toLp ⊤ v) j‖ := by
        simpa [Real.norm_eq_abs] using one_le_abs_sub_of_ternary ht_w ht_v hj
      have hle : ‖(WithLp.toLp ⊤ w - WithLp.toLp ⊤ v) j‖ ≤
          ‖WithLp.toLp ⊤ w - WithLp.toLp ⊤ v‖ :=
        PiLp.norm_apply_le _ j
      linarith
    · rintro rfl
      refine ⟨hv, ?_⟩
      rw [sub_self, norm_zero_piLp]
      norm_num
  rw [heq, Finset.card_singleton]

end Papers.arxiv_2608_00148
