module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmytro Karvatskyi, "Topological, metric and fractal properties of one family of self-similar sets",
arXiv:2603.07575 (v2), https://arxiv.org/abs/2603.07575. Original paper copyright (c) 2026
Dmytro Karvatskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07575.Defs

import Mathlib.Analysis.Convex.Segment

/-!
# Multigeometric Subsums and Basic Properties of the Homogeneous Cantorval Family

This module establishes the multigeometric series achievement-set characterization and Lemma 1
for the homogeneous self-similar sets $K_l \subseteq \mathbb{R}$ ($l \in \mathbb{N}$) from
Section 3 of Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of
self-similar sets* (`arXiv:2603.07575v2`).

## Main declarations

- `Papers.arxiv_2603_07575.cantorvalSeries_pos`,
  `Papers.arxiv_2603_07575.cantorvalSeries_block_shift`,
  `Papers.arxiv_2603_07575.antitone_cantorvalSeries`,
  `Papers.arxiv_2603_07575.sum_block_cantorvalSeries`,
  `Papers.arxiv_2603_07575.hasSum_cantorvalSeries`,
  `Papers.arxiv_2603_07575.summable_cantorvalSeries`,
  `Papers.arxiv_2603_07575.tsum_cantorvalSeries`,
  `Papers.arxiv_2603_07575.cantorvalSet_eq_range_subsum`: positivity, block-shift scaling,
  monotonicity, total sum $(4l + 1) / (2l + 1)$, and coincidence of $K_l$ with the set of subsums
  of $\sum_{n = 0}^{\infty} z_n$.
- `Papers.arxiv_2603_07575.zero_mem_cantorvalSet`,
  `Papers.arxiv_2603_07575.rightEndpoint_mem_cantorvalSet`,
  `Papers.arxiv_2603_07575.cantorvalSet_subset_cantorvalHull`,
  `Papers.arxiv_2603_07575.convexHull_cantorvalSet`: convex hull identity
  $\mathrm{conv}(K_l) = H_l = [0, (4l + 1) / (2l + 1)]$.
- `Papers.arxiv_2603_07575.sub_mem_cantorvalSet_iff`,
  `Papers.arxiv_2603_07575.two_mul_midpoint_sub_mem_cantorvalSet_iff`: reflection symmetry of
  $K_l$ with respect to its midpoint $(4l + 1) / (4l + 2)$.
- `Papers.arxiv_2603_07575.image_cantorvalIFS_cantorvalHull`,
  `Papers.arxiv_2603_07575.mapsTo_cantorvalIFS_cantorvalHull`,
  `Papers.arxiv_2603_07575.isLeast_image_cantorvalIFS_cantorvalHull_of_le`,
  `Papers.arxiv_2603_07575.isLeast_image_cantorvalIFS_cantorvalHull_of_ge`,
  `Papers.arxiv_2603_07575.sInf_image_cantorvalIFS_cantorvalHull_of_le`,
  `Papers.arxiv_2603_07575.sInf_image_cantorvalIFS_cantorvalHull_of_ge`,
  `Papers.arxiv_2603_07575.isGreatest_image_cantorvalIFS_cantorvalHull_of_le`,
  `Papers.arxiv_2603_07575.isGreatest_image_cantorvalIFS_cantorvalHull_of_ge`,
  `Papers.arxiv_2603_07575.sSup_image_cantorvalIFS_cantorvalHull_of_le`,
  `Papers.arxiv_2603_07575.sSup_image_cantorvalIFS_cantorvalHull_of_ge`: branch image intervals
  $\psi_i(H_l)$, minima, and maxima.
- `Papers.arxiv_2603_07575.lemma1_basic_properties`: unified statement of Lemma 1.

## Source correspondence

- `arXiv:2603.07575v2`, Section 3 multigeometric series subsum representation:
  `Papers.arxiv_2603_07575.cantorvalSeries_pos` through
  `Papers.arxiv_2603_07575.cantorvalSet_eq_range_subsum`.
- `arXiv:2603.07575v2`, Section 3, Lemma 1 (parts 1--4):
  `Papers.arxiv_2603_07575.lemma1_basic_properties` and its component theorems
  `Papers.arxiv_2603_07575.convexHull_cantorvalSet` through
  `Papers.arxiv_2603_07575.sSup_image_cantorvalIFS_cantorvalHull_of_ge`.
-/

public section

namespace Papers.arxiv_2603_07575

open Dynamics Filter Metric Set
open scoped NNReal Topology

/-! ### Multigeometric Series Properties and Subsum Equivalence -/

section MultigeometricSeries

/-- Every term of `Papers.arxiv_2603_07575.cantorvalSeries l` is strictly positive. -/
theorem cantorvalSeries_pos (l n : ℕ) : 0 < cantorvalSeries l n := by
  rw [cantorvalSeries_apply]
  refine div_pos ?_ (by positivity)
  split_ifs <;> positivity

/-- Block shift scaling $z_{(q + 1)(l + 1) + m} = z_m / (2l + 2)^{q + 1}$. -/
theorem cantorvalSeries_block_shift (l q m : ℕ) :
    cantorvalSeries l ((q + 1) * (l + 1) + m) =
      cantorvalSeries l m / ((2 * l + 2 : ℝ) ^ (q + 1)) := by
  have hpos : 0 < l + 1 := Nat.succ_pos l
  have hdiv : ((q + 1) * (l + 1) + m) / (l + 1) = q + 1 + m / (l + 1) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  have hmod : ((q + 1) * (l + 1) + m) % (l + 1) = m % (l + 1) := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  rw [cantorvalSeries_apply, cantorvalSeries_apply, hdiv, hmod, div_div, ← pow_add]
  congr 2
  omega

/-- The multigeometric sequence `Papers.arxiv_2603_07575.cantorvalSeries l` is non-increasing
(`Antitone`). -/
theorem antitone_cantorvalSeries (l : ℕ) : Antitone (cantorvalSeries l) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let q := n / (l + 1)
  let r := n % (l + 1)
  have hr : r < l + 1 := Nat.mod_lt n (Nat.succ_pos l)
  have hn : n = q * (l + 1) + r := by
    have := Nat.div_add_mod n (l + 1)
    dsimp [q, r]
    linarith
  by_cases hrl : r + 1 < l + 1
  · have hl1 : 1 ≤ l := by omega
    have h2 : (2 : ℝ) ≤ (2 * l + 1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * l + 1)
    rw [hn, show q * (l + 1) + r + 1 = q * (l + 1) + (r + 1) by omega,
      cantorvalSeries_mul_add_of_lt l q hrl, cantorvalSeries_mul_add_of_lt l q hr]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    split_ifs <;> linarith
  · have hreq : r = l := by omega
    rw [hn, hreq, show q * (l + 1) + l + 1 = (q + 1) * (l + 1) + 0 by ring,
      cantorvalSeries_mul_add_of_lt l (q + 1) (Nat.succ_pos l),
      cantorvalSeries_mul_add_of_lt l q (Nat.lt_succ_self l)]
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [pow_succ]
      exact div_le_div_of_nonneg_left (zero_le_one' ℝ) (by positivity)
        (by linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (q + 1)])
    · simp only [hlpos.ne', ↓reduceIte]
      rw [pow_succ', ← div_div]
      refine div_le_div_of_nonneg_right ?_
        (show (0 : ℝ) ≤ (2 * l + 2 : ℝ) ^ (q + 1) by positivity)
      rw [div_le_iff₀ (show (0 : ℝ) < 2 * l + 2 by positivity)]
      linarith

private def blockEquiv (l : ℕ) : ℕ × Fin (l + 1) ≃ ℕ where
  toFun p := p.1 * (l + 1) + p.2.1
  invFun n := (n / (l + 1), ⟨n % (l + 1), Nat.mod_lt n (Nat.succ_pos l)⟩)
  left_inv := fun ⟨q, r⟩ ↦ by
    have hpos : 0 < l + 1 := Nat.succ_pos l
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.2, zero_add]
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
  right_inv n := by
    dsimp
    have := Nat.div_add_mod n (l + 1)
    linarith

private lemma hasSum_of_block_hasSum (l : ℕ) {g : ℕ → ℝ} {S : ℝ}
    (hcol : ∀ r : Fin (l + 1), Summable fun q : ℕ ↦ g (q * (l + 1) + r.1))
    (hblk : HasSum (fun q : ℕ ↦ ∑ r : Fin (l + 1), g (q * (l + 1) + r.1)) S) :
    HasSum g S := by
  have hpiece : ∀ r : Fin (l + 1),
      HasSum (fun p : ℕ × Fin (l + 1) ↦ if p.2 = r then g (p.1 * (l + 1) + r.1) else 0)
        (∑' q : ℕ, g (q * (l + 1) + r.1)) := fun r ↦ by
    have hinj : Function.Injective (fun q : ℕ ↦ (q, r)) := fun _ _ h ↦ (Prod.mk.inj h).1
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro p hp
      have hne : p.2 ≠ r := fun h ↦ hp ⟨p.1, Prod.ext rfl h.symm⟩
      simp [hne]
    · simpa [Function.comp_def] using (hcol r).hasSum
  have hsum_prod :
      HasSum (fun p : ℕ × Fin (l + 1) ↦ g ((blockEquiv l) p))
        (∑ r : Fin (l + 1), ∑' q : ℕ, g (q * (l + 1) + r.1)) := by
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin (l + 1)))) fun r _ ↦ hpiece r
    simpa [blockEquiv] using h
  have hS_eq : ∑ r : Fin (l + 1), (∑' q : ℕ, g (q * (l + 1) + r.1)) = S := by
    rw [← Summable.tsum_finsetSum (fun r _ ↦ hcol r)]
    exact hblk.tsum_eq
  rw [hS_eq] at hsum_prod
  exact ((blockEquiv l).hasSum_iff).mp hsum_prod

/-- Sum of `Papers.arxiv_2603_07575.cantorvalSeries l` across the $q$-th block of length
$l + 1$. -/
theorem sum_block_cantorvalSeries (l q : ℕ) :
    (∑ r : Fin (l + 1), cantorvalSeries l (q * (l + 1) + r.1)) =
      (4 * l + 1 : ℝ) / ((2 * l + 2 : ℝ) ^ (q + 1)) := by
  simp_rw [fun r : Fin (l + 1) ↦ cantorvalSeries_mul_add_of_lt l q r.2]
  rw [← Finset.sum_div, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  congr 1
  ring

/-- `Papers.arxiv_2603_07575.cantorvalSeries l` has total sum $(4l + 1) / (2l + 1)$. -/
theorem hasSum_cantorvalSeries (l : ℕ) :
    HasSum (cantorvalSeries l) ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ)) := by
  have hB : (2 : ℝ) ≤ (2 * l + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * l + 2)
  have hr0 : (0 : ℝ) ≤ 1 / (2 * l + 2 : ℝ) := by positivity
  have hr1 : 1 / (2 * l + 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine hasSum_of_block_hasSum l (fun r ↦ ?_) ?_
  · simp_rw [cantorvalSeries_mul_add_of_lt l _ r.2]
    let c : ℝ := if r.1 = 0 then (2 * l + 1 : ℝ) else 2
    have heq : (fun q : ℕ ↦ c / ((2 * l + 2 : ℝ) ^ (q + 1))) =
        fun q : ℕ ↦ (c / (2 * l + 2 : ℝ)) * (1 / (2 * l + 2 : ℝ)) ^ q := by
      ext q
      rw [pow_succ', ← div_div, one_div_pow, div_eq_mul_one_div]
    rw [heq]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
  · simp_rw [sum_block_cantorvalSeries]
    have heq : (fun q : ℕ ↦ (4 * l + 1 : ℝ) / ((2 * l + 2 : ℝ) ^ (q + 1))) =
        fun q : ℕ ↦ ((4 * l + 1 : ℝ) / (2 * l + 2 : ℝ)) * (1 / (2 * l + 2 : ℝ)) ^ q := by
      ext q
      rw [pow_succ', ← div_div, one_div_pow, div_eq_mul_one_div]
    rw [heq]
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
      ((4 * l + 1 : ℝ) / (2 * l + 2 : ℝ))
    have hval : ((4 * l + 1 : ℝ) / (2 * l + 2 : ℝ)) * (1 - 1 / (2 * l + 2 : ℝ))⁻¹ =
        (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) := by
      have hne1 : (2 * l + 2 : ℝ) ≠ 0 := by positivity
      have hne2 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
      have hsub : (1 : ℝ) - 1 / (2 * l + 2 : ℝ) = (2 * l + 1 : ℝ) / (2 * l + 2 : ℝ) := by
        field_simp
        ring
      rw [hsub, inv_div]
      field_simp
    rwa [hval] at hgeom

/-- The multigeometric series `Papers.arxiv_2603_07575.cantorvalSeries l` is summable. -/
theorem summable_cantorvalSeries (l : ℕ) : Summable (cantorvalSeries l) :=
  (hasSum_cantorvalSeries l).summable

/-- Total sum $\sum_{n = 0}^{\infty} z_n = (4l + 1) / (2l + 1)$. -/
@[simp]
theorem tsum_cantorvalSeries (l : ℕ) :
    (∑' n : ℕ, cantorvalSeries l n) = (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) :=
  (hasSum_cantorvalSeries l).tsum_eq

private def blockSubsumDigit (l : ℕ) (w : Fin (l + 1) → Bool) : ℕ :=
  ∑ r : Fin (l + 1), if w r then (if r.1 = 0 then 2 * l + 1 else 2) else 0

private lemma blockSubsumDigit_mem (l : ℕ) (w : Fin (l + 1) → Bool) :
    blockSubsumDigit l w ∈ cantorvalDigitFinset l := by
  classical
  rw [blockSubsumDigit, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  set s := Finset.univ.filter fun j : Fin l ↦ w j.succ
  have hsum : (∑ j : Fin l, if w j.succ then 2 else 0) = 2 * s.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : s.card ≤ l := (Finset.card_le_univ s).trans_eq (Fintype.card_fin l)
  rw [hsum, mem_cantorvalDigitFinset_iff]
  cases w 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  · left
    exact ⟨by omega, even_two_mul s.card⟩
  · right
    exact ⟨by omega, by omega, ⟨l + s.card, by omega⟩⟩

private lemma exists_blockSubsumDigit_eq {l d : ℕ} (hd : d ∈ cantorvalDigitFinset l) :
    ∃ w : Fin (l + 1) → Bool, blockSubsumDigit l w = d := by
  classical
  have hcard_lt : ∀ c : ℕ, c ≤ l →
      (Finset.univ.filter fun j : Fin l ↦ decide (j.1 < c) = true).card = c := fun c hc ↦ by
    have hb : Finset.univ.filter (fun j : Fin l ↦ decide (j.1 < c) = true) =
        (Finset.range c).attach.map
          ⟨fun m ↦ ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) hc⟩,
            fun m₁ m₂ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map, Finset.mem_attach, Subtype.exists]
      exact ⟨fun hj ↦ ⟨j.1, Finset.mem_range.mpr hj, rfl⟩,
        fun ⟨m, hm, hmj⟩ ↦ hmj ▸ Finset.mem_range.mp hm⟩
    rw [hb, Finset.card_map, Finset.card_attach, Finset.card_range]
  rcases mem_cantorvalDigitFinset_iff.mp hd with ⟨hle, c, rfl⟩ | ⟨hge, hle, hodd⟩
  · have hc : c ≤ l := by omega
    refine ⟨Fin.cases false (fun j : Fin l ↦ decide (j.1 < c)), ?_⟩
    rw [blockSubsumDigit, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
      Fin.cases_succ, zero_add, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      hcard_lt c hc]
    omega
  · rcases hodd with ⟨m, rfl⟩
    have hm1 : l ≤ m := by omega
    let c := m - l
    have hc : c ≤ l := by omega
    refine ⟨Fin.cases true (fun j : Fin l ↦ decide (j.1 < c)), ?_⟩
    rw [blockSubsumDigit, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
      Fin.cases_succ, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcard_lt c hc]
    omega

/-- Every selector subsum of `Papers.arxiv_2603_07575.cantorvalSeries l` is summable. -/
theorem summable_ite_cantorvalSeries (l : ℕ) (b : ℕ → Bool) :
    Summable fun n : ℕ ↦ if b n then cantorvalSeries l n else 0 :=
  Summable.of_nonneg_of_le
    (fun n ↦ by split_ifs <;> [exact (cantorvalSeries_pos l n).le; exact le_rfl])
    (fun n ↦ by split_ifs <;> [exact le_rfl; exact (cantorvalSeries_pos l n).le])
    (summable_cantorvalSeries l)

/-- Exact achievement-set (subsum) characterization: `Papers.arxiv_2603_07575.cantorvalSet l`
coincides with the set of all subsums $\sum_{n = 0}^{\infty} \mathbf{1}_{b(n)} z_n$ of
`Papers.arxiv_2603_07575.cantorvalSeries l`. -/
theorem cantorvalSet_eq_range_subsum (l : ℕ) :
    cantorvalSet l =
      Set.range (fun b : ℕ → Bool ↦ ∑' n : ℕ, if b n then cantorvalSeries l n else 0) := by
  have hsubsum_eq : ∀ b : ℕ → Bool,
      (∑' n : ℕ, if b n then cantorvalSeries l n else 0) =
        ∑' q : ℕ,
          (blockSubsumDigit l (fun r ↦ b (q * (l + 1) + r.1)) : ℝ) /
            ((2 * l + 2 : ℝ) ^ (q + 1)) := fun b ↦ by
    let g : ℕ → ℝ := fun n ↦ if b n then cantorvalSeries l n else 0
    have hblk_sum : ∀ q : ℕ, (∑ r : Fin (l + 1), g (q * (l + 1) + r.1)) =
        (blockSubsumDigit l (fun r ↦ b (q * (l + 1) + r.1)) : ℝ) /
          ((2 * l + 2 : ℝ) ^ (q + 1)) := fun q ↦ by
      simp only [g, blockSubsumDigit, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [cantorvalSeries_mul_add_of_lt l q r.2]
      split_ifs <;> simp
    have hcol : ∀ r : Fin (l + 1), Summable fun q : ℕ ↦ g (q * (l + 1) + r.1) := fun r ↦
      (summable_ite_cantorvalSeries l b).comp_injective
        fun _ _ h ↦ Nat.mul_right_cancel (Nat.succ_pos l) (Nat.add_right_cancel h)
    have hS : Summable fun q : ℕ ↦
        (blockSubsumDigit l (fun r ↦ b (q * (l + 1) + r.1)) : ℝ) /
          ((2 * l + 2 : ℝ) ^ (q + 1)) :=
      summable_of_mem_cantorvalDigitFinset fun q ↦ blockSubsumDigit_mem l _
    exact (hasSum_of_block_hasSum l hcol (by simpa [hblk_sum] using hS.hasSum)).tsum_eq
  ext x
  simp only [mem_cantorvalSet_iff, mem_range]
  constructor
  · rintro ⟨ε, hε, rfl⟩
    choose W hW using fun q ↦ exists_blockSubsumDigit_eq (hε q)
    let b : ℕ → Bool := fun n ↦ W (n / (l + 1)) ⟨n % (l + 1), Nat.mod_lt n (Nat.succ_pos l)⟩
    refine ⟨b, ?_⟩
    rw [hsubsum_eq b]
    congr 1
    ext q
    have hfun : (fun r : Fin (l + 1) ↦ b (q * (l + 1) + r.1)) = W q := by
      ext r
      have hpos : 0 < l + 1 := Nat.succ_pos l
      have hdiv : (q * (l + 1) + r.1) / (l + 1) = q := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt r.2, zero_add]
      have hmod : (q * (l + 1) + r.1) % (l + 1) = r.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      simp [b, hdiv, hmod]
    rw [hfun, hW q]
  · rintro ⟨b, rfl⟩
    exact ⟨fun q ↦ blockSubsumDigit l (fun r ↦ b (q * (l + 1) + r.1)),
      fun q ↦ blockSubsumDigit_mem l _, hsubsum_eq b⟩

end MultigeometricSeries

/-! ### Lemma 1: Convex Hull, Midpoint Symmetry, and Branch Extrema -/

section BasicProperties

/-- Left endpoint $0$ belongs to `Papers.arxiv_2603_07575.cantorvalSet l`. -/
theorem zero_mem_cantorvalSet (l : ℕ) : (0 : ℝ) ∈ cantorvalSet l := by
  rw [cantorvalSet_eq_range_subsum]
  exact ⟨fun _ ↦ false, by simp⟩

/-- Right endpoint $(4l + 1) / (2l + 1)$ belongs to `Papers.arxiv_2603_07575.cantorvalSet l`.
-/
theorem rightEndpoint_mem_cantorvalSet (l : ℕ) :
    (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) ∈ cantorvalSet l := by
  rw [cantorvalSet_eq_range_subsum]
  exact ⟨fun _ ↦ true, by simp⟩

/-- `Papers.arxiv_2603_07575.cantorvalSet l` is contained in
`Papers.arxiv_2603_07575.cantorvalHull l`. -/
theorem cantorvalSet_subset_cantorvalHull (l : ℕ) :
    cantorvalSet l ⊆ cantorvalHull l := by
  rw [cantorvalSet_eq_range_subsum]
  rintro _ ⟨b, rfl⟩
  rw [mem_cantorvalHull_iff, ← tsum_cantorvalSeries l]
  exact ⟨tsum_nonneg fun n ↦ by split_ifs <;> [exact (cantorvalSeries_pos l n).le; exact le_rfl],
    (summable_ite_cantorvalSeries l b).tsum_le_tsum
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact (cantorvalSeries_pos l n).le])
      (summable_cantorvalSeries l)⟩

/-- Convex hull identity $\mathrm{conv}(K_l) = [0, (4l + 1) / (2l + 1)]$. -/
theorem convexHull_cantorvalSet (l : ℕ) :
    convexHull ℝ (cantorvalSet l) = cantorvalHull l := by
  rw [cantorvalHull_def]
  refine Subset.antisymm
    ((convex_Icc _ _).convexHull_subset_iff.mpr
      (cantorvalHull_def l ▸ cantorvalSet_subset_cantorvalHull l)) ?_
  rw [← segment_eq_Icc (by positivity)]
  exact segment_subset_convexHull (zero_mem_cantorvalSet l) (rightEndpoint_mem_cantorvalSet l)

/-- Reflection symmetry of $K_l$: $(4l + 1) / (2l + 1) - x \in K_l \iff x \in K_l$. -/
theorem sub_mem_cantorvalSet_iff (l : ℕ) (x : ℝ) :
    (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) - x ∈ cantorvalSet l ↔ x ∈ cantorvalSet l := by
  have himp : ∀ y : ℝ, y ∈ cantorvalSet l →
      (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) - y ∈ cantorvalSet l := by
    rw [cantorvalSet_eq_range_subsum]
    rintro _ ⟨b, rfl⟩
    refine ⟨fun n ↦ !b n, ?_⟩
    have hadd : (∑' n : ℕ, if b n then cantorvalSeries l n else 0) +
        (∑' n : ℕ, if !b n then cantorvalSeries l n else 0) =
          (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) := by
      rw [← (summable_ite_cantorvalSeries l b).tsum_add
        (summable_ite_cantorvalSeries l (fun n ↦ !b n))]
      have hterm : (fun n : ℕ ↦ (if b n then cantorvalSeries l n else 0) +
          (if !b n then cantorvalSeries l n else 0)) = cantorvalSeries l := by
        ext n
        cases b n <;> simp
      rw [hterm, tsum_cantorvalSeries]
    linarith
  exact ⟨fun h ↦ by simpa using himp _ h, himp x⟩

/-- Midpoint form of reflection symmetry: $K_l$ is invariant under reflection $x \mapsto 2m - x$
across its midpoint $m = (4l + 1) / (4l + 2)$. -/
theorem two_mul_midpoint_sub_mem_cantorvalSet_iff (l : ℕ) (x : ℝ) :
    2 * ((4 * l + 1 : ℝ) / (4 * l + 2 : ℝ)) - x ∈ cantorvalSet l ↔ x ∈ cantorvalSet l := by
  have hmid : 2 * ((4 * l + 1 : ℝ) / (4 * l + 2 : ℝ)) =
      (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) := by
    have h1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (4 * l + 2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hmid, sub_mem_cantorvalSet_iff]

/-- Exact closed-interval image $\psi_i(H_l)$ of the convex hull $H_l$ under the $i$-th branch of
`Papers.arxiv_2603_07575.cantorvalIFS l`. -/
theorem image_cantorvalIFS_cantorvalHull (l : ℕ) (i : Fin (2 * l + 2)) :
    cantorvalIFS l i '' cantorvalHull l =
      Set.Icc ((cantorvalDigit l i : ℝ) / (2 * l + 2 : ℝ))
        (((4 * l + 1 : ℝ) + (cantorvalDigit l i : ℝ) * (2 * l + 1 : ℝ)) /
          ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  ext y
  simp only [mem_image, mem_cantorvalHull_iff, mem_Icc, cantorvalIFS_apply]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨div_le_div_of_nonneg_right (by linarith) h2l2.le, ?_⟩
    have htop : (x + (cantorvalDigit l i : ℝ)) / (2 * l + 2 : ℝ) ≤
        ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) + (cantorvalDigit l i : ℝ)) / (2 * l + 2 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) h2l2.le
    refine htop.trans_eq ?_
    field_simp
  · rintro ⟨hy0, hy1⟩
    refine ⟨y * (2 * l + 2 : ℝ) - (cantorvalDigit l i : ℝ), ⟨?_, ?_⟩, ?_⟩
    · have := (div_le_iff₀ h2l2).mp hy0
      linarith
    · rw [le_div_iff₀ h2l1]
      have := (le_div_iff₀ (mul_pos h2l1 h2l2)).mp hy1
      linarith
    · field_simp
      ring

/-- Each branch of `Papers.arxiv_2603_07575.cantorvalIFS l` maps
`Papers.arxiv_2603_07575.cantorvalHull l` into itself. -/
theorem mapsTo_cantorvalIFS_cantorvalHull (l : ℕ) (i : Fin (2 * l + 2)) :
    MapsTo (cantorvalIFS l i) (cantorvalHull l) (cantorvalHull l) := by
  intro x hx
  have hmem : cantorvalIFS l i x ∈ cantorvalIFS l i '' cantorvalHull l := mem_image_of_mem _ hx
  rw [image_cantorvalIFS_cantorvalHull, mem_Icc] at hmem
  rw [mem_cantorvalHull_iff]
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have hd : (cantorvalDigit l i : ℝ) ≤ 4 * l + 1 := by
    exact_mod_cast cantorvalDigit_le l i
  refine ⟨le_trans (by positivity) hmem.1, hmem.2.trans ?_⟩
  have hnum : (4 * l + 1 : ℝ) + (cantorvalDigit l i : ℝ) * (2 * l + 1 : ℝ) ≤
      (4 * l + 1 : ℝ) * (2 * l + 2 : ℝ) := by nlinarith
  calc ((4 * l + 1 : ℝ) + (cantorvalDigit l i : ℝ) * (2 * l + 1 : ℝ)) /
        ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))
      ≤ ((4 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) / ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) :=
        div_le_div_of_nonneg_right hnum (mul_pos h2l1 h2l2).le
    _ = (4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) := mul_div_mul_right _ _ h2l2.ne'

/-- Minimum of $\psi_i(H_l)$ for $i \le l$ ($1 \le i + 1 \le l + 1$):
$\min \psi_i(H_l) = (2(i + 1) - 2) / (2l + 2)$. -/
theorem isLeast_image_cantorvalIFS_cantorvalHull_of_le {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : i.1 ≤ l) :
    IsLeast (cantorvalIFS l i '' cantorvalHull l)
      ((2 * (i.1 + 1 : ℝ) - 2) / (2 * l + 2 : ℝ)) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  rw [image_cantorvalIFS_cantorvalHull, cantorvalDigit_of_le hi]
  have heq : ((2 * i.1 : ℕ) : ℝ) / (2 * l + 2 : ℝ) =
      (2 * (i.1 + 1 : ℝ) - 2) / (2 * l + 2 : ℝ) := by push_cast; ring
  rw [heq]
  refine isLeast_Icc ?_
  rw [div_le_div_iff₀ h2l2 (mul_pos h2l1 h2l2)]
  push_cast
  nlinarith

/-- Minimum of $\psi_i(H_l)$ for $l + 1 \le i$ ($l + 2 \le i + 1 \le 2l + 2$):
$\min \psi_i(H_l) = (2(i + 1) - 3) / (2l + 2)$. -/
theorem isLeast_image_cantorvalIFS_cantorvalHull_of_ge {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : l + 1 ≤ i.1) :
    IsLeast (cantorvalIFS l i '' cantorvalHull l)
      ((2 * (i.1 + 1 : ℝ) - 3) / (2 * l + 2 : ℝ)) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have h1 : 1 ≤ 2 * i.1 := by omega
  rw [image_cantorvalIFS_cantorvalHull, cantorvalDigit_of_gt (by omega)]
  have heq : ((2 * i.1 - 1 : ℕ) : ℝ) / (2 * l + 2 : ℝ) =
      (2 * (i.1 + 1 : ℝ) - 3) / (2 * l + 2 : ℝ) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [heq]
  refine isLeast_Icc ?_
  rw [div_le_div_iff₀ h2l2 (mul_pos h2l1 h2l2), Nat.cast_sub h1]
  push_cast
  nlinarith

/-- Infimum formulation $\inf \psi_i(H_l) = (2(i + 1) - 2) / (2l + 2)$ for $i \le l$. -/
theorem sInf_image_cantorvalIFS_cantorvalHull_of_le {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : i.1 ≤ l) :
    sInf (cantorvalIFS l i '' cantorvalHull l) =
      (2 * (i.1 + 1 : ℝ) - 2) / (2 * l + 2 : ℝ) :=
  (isLeast_image_cantorvalIFS_cantorvalHull_of_le hi).csInf_eq

/-- Infimum formulation $\inf \psi_i(H_l) = (2(i + 1) - 3) / (2l + 2)$ for $l + 1 \le i$. -/
theorem sInf_image_cantorvalIFS_cantorvalHull_of_ge {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : l + 1 ≤ i.1) :
    sInf (cantorvalIFS l i '' cantorvalHull l) =
      (2 * (i.1 + 1 : ℝ) - 3) / (2 * l + 2 : ℝ) :=
  (isLeast_image_cantorvalIFS_cantorvalHull_of_ge hi).csInf_eq

/-- Maximum of $\psi_i(H_l)$ for $i \le l$ ($1 \le i + 1 \le l + 1$):
$\max \psi_i(H_l) = (4(i + 1)l + 2(i + 1) - 1) / ((2l + 1)(2l + 2))$. -/
theorem isGreatest_image_cantorvalIFS_cantorvalHull_of_le {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : i.1 ≤ l) :
    IsGreatest (cantorvalIFS l i '' cantorvalHull l)
      ((4 * (i.1 + 1 : ℝ) * l + 2 * (i.1 + 1 : ℝ) - 1) /
        ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  rw [image_cantorvalIFS_cantorvalHull, cantorvalDigit_of_le hi]
  have heq : ((4 * l + 1 : ℝ) + ((2 * i.1 : ℕ) : ℝ) * (2 * l + 1 : ℝ)) /
      ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) =
        (4 * (i.1 + 1 : ℝ) * l + 2 * (i.1 + 1 : ℝ) - 1) /
          ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) := by push_cast; ring
  rw [heq]
  refine isGreatest_Icc ?_
  rw [div_le_div_iff₀ h2l2 (mul_pos h2l1 h2l2)]
  push_cast
  nlinarith

/-- Maximum of $\psi_i(H_l)$ for $l + 1 \le i$ ($l + 2 \le i + 1 \le 2l + 2$):
$\max \psi_i(H_l) = (4(i + 1)l - 2l + 2(i + 1) - 2) / ((2l + 1)(2l + 2))$. -/
theorem isGreatest_image_cantorvalIFS_cantorvalHull_of_ge {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : l + 1 ≤ i.1) :
    IsGreatest (cantorvalIFS l i '' cantorvalHull l)
      ((4 * (i.1 + 1 : ℝ) * l - 2 * l + 2 * (i.1 + 1 : ℝ) - 2) /
        ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))) := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h2l2 : (0 : ℝ) < 2 * l + 2 := by positivity
  have h1 : 1 ≤ 2 * i.1 := by omega
  rw [image_cantorvalIFS_cantorvalHull, cantorvalDigit_of_gt (by omega)]
  have heq : ((4 * l + 1 : ℝ) + ((2 * i.1 - 1 : ℕ) : ℝ) * (2 * l + 1 : ℝ)) /
      ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) =
        (4 * (i.1 + 1 : ℝ) * l - 2 * l + 2 * (i.1 + 1 : ℝ) - 2) /
          ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [heq]
  refine isGreatest_Icc ?_
  rw [div_le_div_iff₀ h2l2 (mul_pos h2l1 h2l2), Nat.cast_sub h1]
  push_cast
  nlinarith

/-- Supremum formulation $\sup \psi_i(H_l) = (4(i + 1)l + 2(i + 1) - 1) / ((2l + 1)(2l + 2))$ for
$i \le l$. -/
theorem sSup_image_cantorvalIFS_cantorvalHull_of_le {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : i.1 ≤ l) :
    sSup (cantorvalIFS l i '' cantorvalHull l) =
      (4 * (i.1 + 1 : ℝ) * l + 2 * (i.1 + 1 : ℝ) - 1) /
        ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) :=
  (isGreatest_image_cantorvalIFS_cantorvalHull_of_le hi).csSup_eq

/-- Supremum formulation $\sup \psi_i(H_l) = (4(i + 1)l - 2l + 2(i + 1) - 2) / ((2l + 1)(2l + 2))$
for $l + 1 \le i$. -/
theorem sSup_image_cantorvalIFS_cantorvalHull_of_ge {l : ℕ} {i : Fin (2 * l + 2)}
    (hi : l + 1 ≤ i.1) :
    sSup (cantorvalIFS l i '' cantorvalHull l) =
      (4 * (i.1 + 1 : ℝ) * l - 2 * l + 2 * (i.1 + 1 : ℝ) - 2) /
        ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)) :=
  (isGreatest_image_cantorvalIFS_cantorvalHull_of_ge hi).csSup_eq

/-- Lemma 1 of Karvatskyi (`arXiv:2603.07575v2`): for every $l \in \mathbb{N}$,
1. $H_l = [0, (4l + 1) / (2l + 1)]$ is the convex hull of $K_l$;
2. $K_l$ is symmetric with respect to its midpoint $(4l + 1) / (4l + 2)$;
3. $\min \psi_i(H_l) = (2(i + 1) - 2) / (2l + 2)$ for $i \le l$ and
   $(2(i + 1) - 3) / (2l + 2)$ for $l + 1 \le i$;
4. $\max \psi_i(H_l) = (4(i + 1)l + 2(i + 1) - 1) / ((2l + 1)(2l + 2))$ for $i \le l$ and
   $(4(i + 1)l - 2l + 2(i + 1) - 2) / ((2l + 1)(2l + 2))$ for $l + 1 \le i$. -/
theorem lemma1_basic_properties (l : ℕ) :
    convexHull ℝ (cantorvalSet l) = cantorvalHull l ∧
      (∀ x : ℝ, 2 * ((4 * l + 1 : ℝ) / (4 * l + 2 : ℝ)) - x ∈ cantorvalSet l ↔
        x ∈ cantorvalSet l) ∧
      ((∀ i : Fin (2 * l + 2), i.1 ≤ l →
          IsLeast (cantorvalIFS l i '' cantorvalHull l)
            ((2 * (i.1 + 1 : ℝ) - 2) / (2 * l + 2 : ℝ))) ∧
        (∀ i : Fin (2 * l + 2), l + 1 ≤ i.1 →
          IsLeast (cantorvalIFS l i '' cantorvalHull l)
            ((2 * (i.1 + 1 : ℝ) - 3) / (2 * l + 2 : ℝ)))) ∧
      ((∀ i : Fin (2 * l + 2), i.1 ≤ l →
          IsGreatest (cantorvalIFS l i '' cantorvalHull l)
            ((4 * (i.1 + 1 : ℝ) * l + 2 * (i.1 + 1 : ℝ) - 1) /
              ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ)))) ∧
        (∀ i : Fin (2 * l + 2), l + 1 ≤ i.1 →
          IsGreatest (cantorvalIFS l i '' cantorvalHull l)
            ((4 * (i.1 + 1 : ℝ) * l - 2 * l + 2 * (i.1 + 1 : ℝ) - 2) /
              ((2 * l + 1 : ℝ) * (2 * l + 2 : ℝ))))) :=
  ⟨convexHull_cantorvalSet l,
    two_mul_midpoint_sub_mem_cantorvalSet_iff l,
    ⟨fun _ hi ↦ isLeast_image_cantorvalIFS_cantorvalHull_of_le hi,
      fun _ hi ↦ isLeast_image_cantorvalIFS_cantorvalHull_of_ge hi⟩,
    ⟨fun _ hi ↦ isGreatest_image_cantorvalIFS_cantorvalHull_of_le hi,
      fun _ hi ↦ isGreatest_image_cantorvalIFS_cantorvalHull_of_ge hi⟩⟩

end BasicProperties

end Papers.arxiv_2603_07575
