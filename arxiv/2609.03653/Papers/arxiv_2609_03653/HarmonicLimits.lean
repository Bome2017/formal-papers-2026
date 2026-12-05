module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Papers.arxiv_2609_03653.Defs

/-!
# Nested Harmonic Sums and Infinite-Depth Coefficient Limits

This module formalizes the finite nested harmonic sum bounds, monotonicity, and infinite-depth
coefficient limits from Section 2 of Jiangtao Li's paper *The derived set of multiple star
polylogarithms* (`arXiv:2609.03653`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* Positivity, monotonicity, strict bounds `1 < nestedHarmonicS r m < m` for `m ≥ 2`, recurrence,
  and the limit `Tendsto (fun r ↦ nestedHarmonicS (r + 1) m) atTop (𝓝 (m : ℝ))`.
* Existence of limits for general bounded antitone inverse-power sums.
* Positivity, unit-interval bounds, prefix monotonicity, and infinite-depth convergence of the
  shifted multiple star polylogarithm Taylor coefficients `coeffA k n` to `infCoeffA k n`.

## Source correspondence

Corresponds to Lemma `lim` and equations `\eqref{Adef}`, `\eqref{Ainfty}`, `\eqref{Abound}` in
Section 2 of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2609_03653

/-! ### Auxiliary `ℕ+` and Bounded-Antitone Sum Lemmas -/

section AuxLemmas

/-- Every positive integer `a : ℕ+` is either `1` or the successor `p + 1` of some `p : ℕ+`. -/
theorem pnat_eq_one_or_exists_succ (a : ℕ+) : a = 1 ∨ ∃ p : ℕ+, a = p + 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt a.2) with h | h
  · exact Or.inl (Subtype.ext h.symm)
  · exact Or.inr ⟨⟨(a : ℕ) - 1, Nat.sub_pos_of_lt h⟩,
      Subtype.ext (Nat.sub_add_cancel a.2).symm⟩

/-- Induction principle on `ℕ+` starting from `1` and stepping by `+ 1`. -/
theorem pnat_induction {P : ℕ+ → Prop} (h1 : P 1)
    (hsucc : ∀ p : ℕ+, P p → P (p + 1)) (a : ℕ+) : P a := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero a.2.ne'
  induction m generalizing a with
  | zero => exact (Subtype.ext hm : a = 1) ▸ h1
  | succ m ih =>
    have ha : a = ⟨m + 1, Nat.succ_pos m⟩ + 1 := Subtype.ext hm
    rw [ha]; exact hsucc _ (ih _ rfl)

/-- Every entry of `l.map PNat.val` for a list of positive integers is at least `1`. -/
theorem pnat_map_ge_one (l : List ℕ+) : ∀ c ∈ l.map PNat.val, 1 ≤ c := fun _ hc ↦ by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc; exact a.2

/-- If a nonempty list `l : List ℕ+` has head at least `2`, so does `l.map PNat.val`. -/
theorem pnat_map_head_ge_two {l : List ℕ+} (hl : l ≠ []) (h : 2 ≤ (l.head hl : ℕ)) :
    ∀ hne : l.map PNat.val ≠ [], 2 ≤ (l.map PNat.val).head hne := fun _ ↦ by
  cases l with | nil => exact (hl rfl).elim | cons a _ => simpa using h

/-- Congruence of sums over `BoundedAntitone r n` across equal depths `r₁ = r₂`. -/
theorem sum_boundedAntitone_congr {r₁ r₂ n : ℕ} (h : r₁ = r₂)
    (f : Fin r₁ → ℕ → ℝ) (g : Fin r₂ → ℕ → ℝ)
    (hfg : ∀ i : Fin r₁, ∀ x : ℕ, f i x = g (i.cast h) x) :
    (∑ u : MultipleZeta.BoundedAntitone r₁ n, ∏ i : Fin r₁, f i (u.1 i : ℕ)) =
      ∑ u : MultipleZeta.BoundedAntitone r₂ n, ∏ i : Fin r₂, g i (u.1 i : ℕ) := by
  subst h; exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun i _ ↦ hfg i _

private lemma one_div_pow_le_one_div (n : ℕ) (k : ℕ+) :
    1 / ((n + 1 : ℝ) ^ (k : ℕ)) ≤ 1 / (n + 1 : ℝ) :=
  one_div_le_one_div_of_le (by positivity)
    (le_self_pow₀ (by exact_mod_cast Nat.succ_pos n) k.2.ne')

private lemma sum_boundedAntitone_zero (r : ℕ) (f : MultipleZeta.BoundedAntitone r 0 → ℝ) :
    (∑ u, f u) = f ⟨fun _ ↦ 0, antitone_const⟩ :=
  Finset.sum_eq_single ⟨fun _ ↦ 0, antitone_const⟩
    (fun u _ h ↦ (h (Subtype.ext (funext fun i ↦ Fin.eq_zero (u.1 i)))).elim)
    fun h ↦ (h (Finset.mem_univ _)).elim

end AuxLemmas

/-! ### Nested Harmonic Sums and Bounds -/

section LemmaLim

/-- For any positive integer `m ≥ 1`, the depth-`0` nested harmonic sum is `1`. -/
theorem nestedHarmonicS_zero_left {m : ℕ} (hm : 1 ≤ m) : nestedHarmonicS 0 m = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rw [nestedHarmonicS_succ]
  let _ := Equiv.unique (MultipleZeta.boundedAntitoneZeroEquiv n)
  rw [Fintype.sum_unique]; simp

/-- At upper limit `m = 1`, the nested harmonic sum equals `1` for every depth `r`. -/
theorem nestedHarmonicS_one (r : ℕ) : nestedHarmonicS r 1 = 1 := by
  rw [nestedHarmonicS_succ, sum_boundedAntitone_zero]; simp

/-- Every nested harmonic sum `nestedHarmonicS r m` is nonnegative. -/
theorem nestedHarmonicS_nonneg (r m : ℕ) : 0 ≤ nestedHarmonicS r m := by
  rw [nestedHarmonicS_def]; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

private def snocBoundedAntitone {r n : ℕ} (u : MultipleZeta.BoundedAntitone r n) :
    MultipleZeta.BoundedAntitone (r + 1) n :=
  ⟨Fin.snoc u.1 ⟨0, Nat.zero_lt_succ n⟩, fun i j ↦ by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      intro hij
    · exact le_rfl
    · exact absurd (Fin.castSucc_lt_last j') (not_lt.mpr hij)
    · simp [Fin.snoc]
    · simp only [Fin.snoc_castSucc]; exact u.2 (Fin.castSucc_le_castSucc_iff.mp hij)⟩

private lemma snocBoundedAntitone_injective (r n : ℕ) :
    Function.Injective (@snocBoundedAntitone r n) := fun _ _ huv ↦ Subtype.ext <| funext fun i ↦
  Fin.ext (by simpa [snocBoundedAntitone] using congrArg (fun w ↦ (w.1 i.castSucc : ℕ)) huv)

private lemma sum_boundedAntitone_mono_step (k : ℕ → ℕ+) (r n : ℕ) :
    (∑ u : MultipleZeta.BoundedAntitone r n,
        ∏ i : Fin r, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (k i : ℕ))) ≤
      ∑ u : MultipleZeta.BoundedAntitone (r + 1) n,
        ∏ i : Fin (r + 1), 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (k i : ℕ)) := by
  have hprod (u : MultipleZeta.BoundedAntitone r n) :
      (∏ i : Fin (r + 1), 1 / (((snocBoundedAntitone u).1 i : ℕ) + 1 : ℝ) ^ (k i : ℕ)) =
        ∏ i : Fin r, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (k i : ℕ)) := by
    rw [Fin.prod_univ_castSucc]; simp [snocBoundedAntitone]
  calc (∑ u : MultipleZeta.BoundedAntitone r n,
          ∏ i : Fin r, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (k i : ℕ)))
      = ∑ v ∈ Finset.univ.image (@snocBoundedAntitone r n),
          ∏ i : Fin (r + 1), 1 / (((v.1 i : ℕ) + 1 : ℝ) ^ (k i : ℕ)) := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ snocBoundedAntitone_injective r n h)]
          exact Finset.sum_congr rfl fun u _ ↦ (hprod u).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Increasing the depth `r` never decreases `nestedHarmonicS r m`. -/
theorem nestedHarmonicS_le_succ (r m : ℕ) :
    nestedHarmonicS r m ≤ nestedHarmonicS (r + 1) m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [nestedHarmonicS_succ, nestedHarmonicS_succ]
    simpa only [PNat.val_ofNat, pow_one] using sum_boundedAntitone_mono_step (fun _ ↦ 1) r n

/-- For `m ≥ 2`, `nestedHarmonicS r m` increases strictly with each unit increase in depth `r`. -/
theorem nestedHarmonicS_lt_succ_of_two_le {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    nestedHarmonicS r m < nestedHarmonicS (r + 1) m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [nestedHarmonicS_succ, nestedHarmonicS_succ]
  let u₁ : MultipleZeta.BoundedAntitone (r + 1) (n + 1) :=
    ⟨fun _ ↦ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩, antitone_const⟩
  have hnotmem : u₁ ∉ Finset.univ.image (@snocBoundedAntitone r (n + 1)) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩
    have := congrArg (fun w ↦ (w.1 (Fin.last r) : ℕ)) hu
    simp [snocBoundedAntitone, u₁] at this
  let f : MultipleZeta.BoundedAntitone (r + 1) (n + 1) → ℝ :=
    fun u ↦ ∏ i : Fin (r + 1), 1 / ((u.1 i : ℕ) + 1 : ℝ)
  have hsum_img : (∑ u : MultipleZeta.BoundedAntitone r (n + 1),
      ∏ i : Fin r, 1 / ((u.1 i : ℕ) + 1 : ℝ)) =
      ∑ v ∈ Finset.univ.image (@snocBoundedAntitone r (n + 1)), f v := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ snocBoundedAntitone_injective r (n + 1) h)]
    exact Finset.sum_congr rfl fun u _ ↦ by
      dsimp only [f]; rw [Fin.prod_univ_castSucc]; simp [snocBoundedAntitone]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.subset_univ (insert u₁ (Finset.univ.image (@snocBoundedAntitone r (n + 1)))))
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  rw [Finset.sum_insert hnotmem, ← hsum_img] at hle
  have hpos : 0 < f u₁ := Finset.prod_pos fun _ _ ↦ by positivity
  linarith

/-- For every `m`, `r ↦ nestedHarmonicS r m` is monotone. -/
theorem nestedHarmonicS_monotone_all (m : ℕ) : Monotone (fun r ↦ nestedHarmonicS r m) :=
  monotone_nat_of_le_succ fun r ↦ nestedHarmonicS_le_succ r m

/-- For every `m`, `r ↦ nestedHarmonicS (r + 1) m` is monotone. -/
theorem nestedHarmonicS_monotone (m : ℕ) : Monotone (fun r ↦ nestedHarmonicS (r + 1) m) :=
  fun _ _ h ↦ nestedHarmonicS_monotone_all m (Nat.succ_le_succ h)

/-- For `m ≥ 2`, `r ↦ nestedHarmonicS (r + 1) m` is strictly increasing. -/
theorem nestedHarmonicS_strictMono {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (fun r ↦ nestedHarmonicS (r + 1) m) :=
  strictMono_nat_of_lt_succ fun r ↦ nestedHarmonicS_lt_succ_of_two_le hm (r + 1)

/-- For `m ≥ 2` and `r ≥ 1`, `1 < nestedHarmonicS r m`. -/
theorem nestedHarmonicS_gt_one_of_two_le {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    1 < nestedHarmonicS r m :=
  calc (1 : ℝ) = nestedHarmonicS 0 m := (nestedHarmonicS_zero_left (by omega)).symm
    _ < nestedHarmonicS 1 m := nestedHarmonicS_lt_succ_of_two_le hm 0
    _ ≤ nestedHarmonicS r m := nestedHarmonicS_monotone_all m hr

private lemma nestedHarmonicS_succ_eq_sum (r n : ℕ) :
    nestedHarmonicS (r + 1) (n + 1) =
      ∑ j ∈ Finset.range (n + 1), nestedHarmonicS r (j + 1) / (j + 1 : ℝ) := by
  rw [nestedHarmonicS_eq_mul_boundedAntitoneSum, MultipleZeta.boundedAntitoneSum_succ,
    ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nestedHarmonicS_eq_mul_boundedAntitoneSum]; field_simp

/-- For `m ≥ 2` and `r ≥ 1`, `nestedHarmonicS r m < m`. -/
theorem nestedHarmonicS_lt_self_of_two_le {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    nestedHarmonicS r m < m := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  clear hr
  induction r' generalizing m with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [nestedHarmonicS_succ_eq_sum]
    simp only [nestedHarmonicS_zero_left (Nat.succ_pos _), one_div]
    simpa using Finset.sum_lt_sum (s := Finset.range (n + 2)) (g := fun _ ↦ (1 : ℝ))
      (fun j _ ↦ inv_le_one_of_one_le₀ (by norm_cast; omega))
      ⟨1, Finset.mem_range.mpr (by omega), by norm_num⟩
  | succ r' ih =>
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [nestedHarmonicS_succ_eq_sum]
    refine (Finset.sum_lt_sum (s := Finset.range (n + 2)) (g := fun _ ↦ (1 : ℝ))
      (fun j _ ↦ ?_) ⟨1, Finset.mem_range.mpr (by omega), ?_⟩).trans_eq (by simp)
    · rcases j with _ | j
      · simp [nestedHarmonicS_one]
      · exact ((div_lt_one (by positivity)).2 (by
          simpa using ih (m := j + 1 + 1) (by omega))).le
    · have h := ih (m := 2) (by omega); norm_num at h ⊢; linarith

/-- Every nested harmonic sum satisfies `nestedHarmonicS r m ≤ m`. -/
theorem nestedHarmonicS_le_self (r m : ℕ) : nestedHarmonicS r m ≤ m := by
  rcases m with _ | _ | n
  · simp
  · simp [nestedHarmonicS_one]
  · cases r with
    | zero => rw [nestedHarmonicS_zero_left (by omega)]; norm_cast; omega
    | succ r => exact (nestedHarmonicS_lt_self_of_two_le (by omega) (Nat.succ_pos r)).le

/-- Recurrence relating `nestedHarmonicS (r + 1) (m + 1)` to `nestedHarmonicS (r + 1) m` and
`nestedHarmonicS r (m + 1)` for `m ≥ 1`. -/
theorem nestedHarmonicS_succ_succ (r m : ℕ) (hm : 1 ≤ m) :
    nestedHarmonicS (r + 1) (m + 1) =
      nestedHarmonicS (r + 1) m + (1 / (m + 1 : ℝ)) * nestedHarmonicS r (m + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rw [nestedHarmonicS_eq_mul_boundedAntitoneSum, MultipleZeta.boundedAntitoneSum_succ,
    ← mul_assoc, mul_one_div_cancel (by positivity), one_mul, Finset.sum_range_succ,
    nestedHarmonicS_eq_mul_boundedAntitoneSum, MultipleZeta.boundedAntitoneSum_succ,
    ← mul_assoc, mul_one_div_cancel (by positivity), one_mul,
    nestedHarmonicS_eq_mul_boundedAntitoneSum r]
  field_simp

/-- For every `m ≥ 1`, `nestedHarmonicS (r + 1) m` converges to `(m : ℝ)` as `r → ∞`. -/
theorem tendsto_nestedHarmonicS {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r ↦ nestedHarmonicS (r + 1) m) atTop (𝓝 (m : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base => simp [nestedHarmonicS_one]
  | succ m hm ih =>
    have hbdd : BddAbove (Set.range fun r ↦ nestedHarmonicS r (m + 1)) :=
      ⟨(m + 1 : ℝ), by rintro _ ⟨r, rfl⟩; exact_mod_cast nestedHarmonicS_le_self r (m + 1)⟩
    have hconv := tendsto_atTop_ciSup (nestedHarmonicS_monotone_all (m + 1)) hbdd
    set L := ⨆ r, nestedHarmonicS r (m + 1)
    have hconv1 := hconv.comp (tendsto_add_atTop_nat 1)
    have heq := tendsto_nhds_unique hconv1
      ((ih.add (tendsto_const_nhds.mul hconv)).congr fun r ↦
        (nestedHarmonicS_succ_succ r m hm).symm)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hm
    have heq' : L * ((m : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) + L := by field_simp at heq; exact heq
    have hL : L = (m + 1 : ℕ) := by
      push_cast
      exact mul_left_cancel₀ hm0 (show (m : ℝ) * L = (m : ℝ) * ((m : ℝ) + 1) by linarith)
    rwa [hL] at hconv1

/-- Any inverse-power sum over `BoundedAntitone r n` is bounded above by
`nestedHarmonicS r (n + 1)`. -/
theorem sum_boundedAntitone_le_nestedHarmonicS {r : ℕ} (k : Fin r → ℕ+) (n : ℕ) :
    (∑ u : MultipleZeta.BoundedAntitone r n,
        ∏ i : Fin r, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (k i : ℕ))) ≤
      nestedHarmonicS r (n + 1) := by
  rw [nestedHarmonicS_succ]
  exact Finset.sum_le_sum fun u _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    fun i _ ↦ one_div_pow_le_one_div (u.1 i : ℕ) (k i)

/-- For any positive sequence `k : ℕ → ℕ+` and `m ≥ 1`, the depth-`r + 1` bounded antitone
inverse-power sums converge as `r → ∞`. -/
theorem exists_tendsto_sum_boundedAntitone (k : ℕ → ℕ+) {m : ℕ} (hm : 1 ≤ m) :
    ∃ L : ℝ, Tendsto (fun r ↦ ∑ u : MultipleZeta.BoundedAntitone (r + 1) (m - 1),
      ∏ i : Fin (r + 1), 1 / ((u.1 i + 1 : ℝ) ^ (k i : ℕ))) atTop (𝓝 L) := by
  refine ⟨⨆ r, ∑ u : MultipleZeta.BoundedAntitone (r + 1) (m - 1),
      ∏ i : Fin (r + 1), 1 / ((u.1 i + 1 : ℝ) ^ (k i : ℕ)),
    tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun r ↦ sum_boundedAntitone_mono_step k (r + 1) (m - 1))
      ⟨(m : ℝ), by
        rintro _ ⟨r, rfl⟩
        refine (sum_boundedAntitone_le_nestedHarmonicS (fun i ↦ k i) (m - 1)).trans ?_
        rw [Nat.sub_add_cancel hm]; exact nestedHarmonicS_le_self (r + 1) m⟩⟩

end LemmaLim

/-! ### Finite and Infinite Taylor Coefficients `coeffA` and `infCoeffA` -/

section Coefficients

/-- All shifted polylogarithm Taylor coefficients `coeffA k n` are nonnegative. -/
theorem coeffA_nonneg (k : List ℕ+) (n : ℕ) : 0 ≤ coeffA k n := by
  cases k with
  | nil => simp
  | cons k₁ ks =>
    rw [coeffA_cons]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- For any nonempty index `k`, the zeroth coefficient `coeffA k 0` equals `1`. -/
theorem coeffA_zero {k : List ℕ+} (hk : k ≠ []) : coeffA k 0 = 1 := by
  rcases k with _ | ⟨k₁, ks⟩
  · exact (hk rfl).elim
  · rw [coeffA_cons, sum_boundedAntitone_zero]; simp

/-- For any nonempty index `k`, every coefficient `coeffA k n` is strictly positive. -/
theorem coeffA_pos {k : List ℕ+} (hk : k ≠ []) (n : ℕ) : 0 < coeffA k n := by
  rcases k with _ | ⟨k₁, ks⟩
  · exact (hk rfl).elim
  · rw [coeffA_cons]
    let u₀ : MultipleZeta.BoundedAntitone ks.length n :=
      ⟨fun _ ↦ ⟨0, Nat.zero_lt_succ n⟩, antitone_const⟩
    exact mul_pos (by positivity) (Finset.sum_pos'
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      ⟨u₀, Finset.mem_univ _, Finset.prod_pos fun _ _ ↦ by positivity⟩)

/-- Replacing all exponents by `1` maximizes `coeffA k n` at fixed depth. -/
theorem coeffA_le_replicate_one (k : List ℕ+) (n : ℕ) :
    coeffA k n ≤ coeffA (List.replicate k.length 1) n := by
  rcases k with _ | ⟨k₁, ks⟩
  · simp
  · rw [List.length_cons, List.replicate_succ, coeffA_cons, coeffA_cons]
    refine mul_le_mul (by simpa using one_div_pow_le_one_div n k₁) ?_
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [sum_boundedAntitone_congr List.length_replicate
      (fun i x ↦ 1 / ((x + 1 : ℝ) ^ ((List.replicate ks.length (1 : ℕ+))[i] : ℕ)))
      (fun _ x ↦ 1 / (x + 1 : ℝ)) (fun i _ ↦ by simp [List.getElem_replicate])]
    exact Finset.sum_le_sum fun u _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun i _ ↦ one_div_pow_le_one_div (u.1 i : ℕ) ks[i]

/-- Every coefficient `coeffA k n` satisfies `coeffA k n ≤ 1`. -/
theorem coeffA_le_one (k : List ℕ+) (n : ℕ) : coeffA k n ≤ 1 := by
  rcases k with _ | ⟨k₁, ks⟩
  · simp
  · refine (coeffA_le_replicate_one (k₁ :: ks) n).trans ?_
    rw [List.length_cons, coeffA_replicate_one]
    calc MultipleZeta.boundedAntitoneSum n ks.length
        = nestedHarmonicS ks.length (n + 1) / (n + 1 : ℝ) := by
          rw [nestedHarmonicS_eq_mul_boundedAntitoneSum]; field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr
          (by exact_mod_cast nestedHarmonicS_le_self ks.length (n + 1))

/-- For nonempty `k` and `n ≥ 1`, `coeffA k n < 1`. -/
theorem coeffA_lt_one_of_pos {k : List ℕ+} (hk : k ≠ []) {n : ℕ} (hn : 1 ≤ n) :
    coeffA k n < 1 := by
  rcases k with _ | ⟨k₁, ks⟩
  · exact (hk rfl).elim
  · rcases ks with _ | ⟨k₂, ks'⟩
    · rw [coeffA_cons]
      let _ := Equiv.unique (MultipleZeta.boundedAntitoneZeroEquiv n)
      rw [Fintype.sum_unique]
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_div]
      exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le (by exact_mod_cast Nat.succ_lt_succ hn)
        (le_self_pow₀ (by exact_mod_cast Nat.succ_pos n) k₁.2.ne'))
    · refine (coeffA_le_replicate_one (k₁ :: k₂ :: ks') n).trans_lt ?_
      rw [List.length_cons, coeffA_replicate_one]
      have hlt := nestedHarmonicS_lt_self_of_two_le (m := n + 1) (r := (k₂ :: ks').length)
        (by omega) (by simp)
      calc MultipleZeta.boundedAntitoneSum n (k₂ :: ks').length
          = nestedHarmonicS (k₂ :: ks').length (n + 1) / (n + 1 : ℝ) := by
            rw [nestedHarmonicS_eq_mul_boundedAntitoneSum]; field_simp
        _ < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)

/-- Appending an index entry `q : ℕ+` to a nonempty index `p` cannot decrease `coeffA`. -/
theorem coeffA_le_append_singleton {p : List ℕ+} (hp : p ≠ []) (q : ℕ+) (n : ℕ) :
    coeffA p n ≤ coeffA (p ++ [q]) n := by
  rcases p with _ | ⟨p₁, ps⟩
  · exact (hp rfl).elim
  · rw [List.cons_append, coeffA_cons, coeffA_cons]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let kFn : ℕ → ℕ+ := fun i ↦ (ps ++ [q])[i]?.getD q
    calc (∑ u : MultipleZeta.BoundedAntitone ps.length n,
            ∏ i : Fin ps.length, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (ps[i] : ℕ)))
        = ∑ u : MultipleZeta.BoundedAntitone ps.length n,
            ∏ i : Fin ps.length, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (kFn i : ℕ)) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.prod_congr rfl fun i _ ↦ by simp [kFn]
      _ ≤ ∑ u : MultipleZeta.BoundedAntitone (ps.length + 1) n,
            ∏ i : Fin (ps.length + 1), 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ (kFn i : ℕ)) :=
          sum_boundedAntitone_mono_step kFn ps.length n
      _ = ∑ u : MultipleZeta.BoundedAntitone (ps ++ [q]).length n,
            ∏ i : Fin (ps ++ [q]).length, 1 / (((u.1 i : ℕ) + 1 : ℝ) ^ ((ps ++ [q])[i] : ℕ)) :=
          sum_boundedAntitone_congr
            (by rw [List.length_append, List.length_singleton] : ps.length + 1 = (ps ++ [q]).length)
            (fun i x ↦ 1 / ((x + 1 : ℝ) ^ (kFn i : ℕ)))
            (fun i x ↦ 1 / ((x + 1 : ℝ) ^ ((ps ++ [q])[i] : ℕ))) fun i x ↦ by
            have hi : (i : ℕ) < (ps ++ [q]).length := by
              rw [List.length_append, List.length_singleton]; exact i.isLt
            dsimp only [kFn]
            rw [List.getElem?_eq_getElem hi, Option.getD_some]; rfl

/-- Prefix coefficient sequence `r ↦ coeffA (infPrefix k (r + 1)) n` is monotone in `r`. -/
theorem coeffA_prefix_monotone (k : ℕ → ℕ+) (n : ℕ) :
    Monotone (fun r ↦ coeffA (infPrefix k (r + 1)) n) :=
  monotone_nat_of_le_succ fun r ↦ by
    conv_rhs => rw [infPrefix_succ]
    exact coeffA_le_append_singleton (infPrefix_succ_ne_nil k r) (k (r + 1)) n

/-- For every infinite index `k` and `n`, `coeffA (infPrefix k (r + 1)) n` converges to
`infCoeffA k n`. -/
theorem tendsto_coeffA_infPrefix (k : ℕ → ℕ+) (n : ℕ) :
    Tendsto (fun r ↦ coeffA (infPrefix k (r + 1)) n) atTop (𝓝 (infCoeffA k n)) := by
  have hconv := tendsto_atTop_ciSup (coeffA_prefix_monotone k n)
    ⟨1, by rintro _ ⟨r, rfl⟩; exact coeffA_le_one _ _⟩
  rwa [infCoeffA_def, hconv.limUnder_eq]

/-- For every infinite index `k`, the zeroth limiting coefficient `infCoeffA k 0` equals `1`. -/
theorem infCoeffA_zero (k : ℕ → ℕ+) : infCoeffA k 0 = 1 := by
  have hconst : (fun r ↦ coeffA (infPrefix k (r + 1)) 0) = fun _ ↦ 1 :=
    funext fun r ↦ coeffA_zero (infPrefix_succ_ne_nil k r)
  have ht := tendsto_coeffA_infPrefix k 0; rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- For every infinite index `k` and `n`, `0 < infCoeffA k n`. -/
theorem infCoeffA_pos (k : ℕ → ℕ+) (n : ℕ) : 0 < infCoeffA k n :=
  lt_of_lt_of_le (coeffA_pos (infPrefix_succ_ne_nil k 0) n)
    (ge_of_tendsto (tendsto_coeffA_infPrefix k n)
      (Eventually.of_forall fun r ↦ coeffA_prefix_monotone k n (Nat.zero_le r)))

/-- For every infinite index `k` and `n`, `infCoeffA k n ≤ 1`. -/
theorem infCoeffA_le_one (k : ℕ → ℕ+) (n : ℕ) : infCoeffA k n ≤ 1 :=
  le_of_tendsto (tendsto_coeffA_infPrefix k n) (Eventually.of_forall fun _ ↦ coeffA_le_one _ _)

end Coefficients

end Papers.arxiv_2609_03653

end
