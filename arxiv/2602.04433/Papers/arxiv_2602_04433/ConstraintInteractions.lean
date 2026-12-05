module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.Symmetries

import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Constraint Interactions (Parts (i)–(iii))

Characterization and exact enumeration of overlap classes between prefix- and suffix-constrained
$n$-tuples over `ZMod k` for Lemma 3.9(i)–(iii) of Mitchell and Wild (*New upper bounds for the
period of a negative orientable sequence*, `arXiv:2602.04433v3`).

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  `\label{subsection:NOS-constraint-interactions}`,
  `\label{lemma:NOS-constraint-interactions}` (parts (i), (ii), (iii)).

## Formalization notes

None for the constraint interaction lemmas in this module.
-/

public section

namespace Papers.arxiv_2602_04433

section PrefixSuffixChar

/-- Coordinatewise characterization of `IsNegasymmetric (prefixVertex u)`. -/
theorem isNegasymmetric_prefixVertex_iff_forall {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric (prefixVertex u) ↔ ∀ (i : ℕ) (hi : i < n - 1),
      u.val[i]'(by rw [u.length_val]; omega) =
        -(u.val[n - 2 - i]'(by rw [u.length_val]; omega)) := by
  rw [isNegasymmetric_iff_forall_getElem]; refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h' := h i hi; rw [prefixVertex_getElem u hi, prefixVertex_getElem u (by omega)] at h'
    simpa [show n - 1 - 1 - i = n - 2 - i by omega] using h'
  · rw [prefixVertex_getElem u hi, prefixVertex_getElem u (by omega)]
    simpa [show n - 1 - 1 - i = n - 2 - i by omega] using h i hi

/-- Coordinatewise characterization of `IsNegasymmetric (suffixVertex u)`. -/
theorem isNegasymmetric_suffixVertex_iff_forall {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric (suffixVertex u) ↔ ∀ (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j < n),
      u.val[j]'(by rw [u.length_val]; exact hj₂) =
        -(u.val[n - j]'(by rw [u.length_val]; omega)) := by
  rw [isNegasymmetric_iff_forall_getElem]; refine ⟨fun h j hj₁ hj₂ ↦ ?_, fun h i hi ↦ ?_⟩
  · have h' := h (j - 1) (by omega)
    rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega)] at h'
    simpa [show j - 1 + 1 = j by omega,
      show n - 1 - 1 - (j - 1) + 1 = n - j by omega] using h'
  · rw [suffixVertex_getElem u hi, suffixVertex_getElem u (by omega)]
    simpa [show n - 1 - 1 - i + 1 = n - (i + 1) by omega] using h (i + 1) (by omega) (by omega)

/-- Coordinatewise characterization of `IsLeftSns (prefixVertex u)`. -/
theorem isLeftSns_prefixVertex_iff_forall {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns (prefixVertex u) ↔ 3 ≤ n ∧ ∀ (i : ℕ) (hi : i + 2 < n),
      u.val[i]'(by rw [u.length_val]; omega) =
        -(u.val[n - 3 - i]'(by rw [u.length_val]; omega)) := by
  rw [isLeftSns_iff]; refine ⟨fun ⟨hn, h⟩ ↦ ⟨by omega, fun i hi ↦ ?_⟩,
      fun ⟨hn, h⟩ ↦ ⟨by omega, fun i hi ↦ ?_⟩⟩
  · have h' := h i (by omega)
    rw [prefixVertex_getElem u (by omega), prefixVertex_getElem u (by omega)] at h'
    simpa [show n - 1 - 2 - i = n - 3 - i by omega] using h'
  · rw [prefixVertex_getElem u (by omega), prefixVertex_getElem u (by omega)]
    simpa [show n - 1 - 2 - i = n - 3 - i by omega] using h i (by omega)

/-- Coordinatewise characterization of `IsRightSns (suffixVertex u)`. -/
theorem isRightSns_suffixVertex_iff_forall {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsRightSns (suffixVertex u) ↔ 3 ≤ n ∧ ∀ (j : ℕ) (hj₁ : 2 ≤ j) (hj₂ : j < n),
      u.val[j]'(by rw [u.length_val]; exact hj₂) =
        -(u.val[n + 1 - j]'(by rw [u.length_val]; omega)) := by
  rw [isRightSns_iff]; refine ⟨fun ⟨hn, h⟩ ↦ ⟨by omega, fun j hj₁ hj₂ ↦ ?_⟩,
      fun ⟨hn, h⟩ ↦ ⟨by omega, fun i hi₁ hi₂ ↦ ?_⟩⟩
  · have h' := h (j - 1) (by omega) (by omega)
    rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega)] at h'
    simpa [show j - 1 + 1 = j by omega,
      show n - 1 - (j - 1) + 1 = n + 1 - j by omega] using h'
  · rw [suffixVertex_getElem u hi₂, suffixVertex_getElem u (by omega)]
    simpa [show n - 1 - i + 1 = n + 1 - (i + 1) by omega] using h (i + 1) (by omega) (by omega)

end PrefixSuffixChar

section PeriodicHelpers

/-- Any tuple periodic with step `d` (`0 < d ≤ n`) has `u[i] = u[i % d]`. -/
theorem getElem_eq_mod_of_step {α : Type*} {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    {u : DeBruijnVertex α n} (hstep : ∀ (i : ℕ) (hi : i + d < n),
      u.val[i]'(by rw [u.length_val]; omega) = u.val[i + d]'(by rw [u.length_val]; exact hi)) :
    ∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) =
      u.val[i % d]'(by rw [u.length_val]; exact lt_of_lt_of_le (Nat.mod_lt i hd) hdn) := by
  intro i; induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi; by_cases hid : i < d
    · congr 1; exact (Nat.mod_eq_of_lt hid).symm
    · have h1 := hstep (i - d) (by omega); have h2 := ih (i - d) (by omega) (by omega)
      have heq : u.val[i - d + d]'(by rw [u.length_val]; omega) =
          u.val[i]'(by rw [u.length_val]; exact hi) := by congr 1; omega
      have hmod : (i - d) % d = i % d := by
        simpa [Nat.sub_add_cancel (le_of_not_gt hid)] using (Nat.add_mod_right (i - d) d).symm
      exact heq.symm.trans (h1.symm.trans (h2.trans (by congr 1)))

/-- In `ZMod k`, `2 * x = 0` if and only if `-x = x`. -/
private theorem two_mul_eq_zero_iff_neg_eq {k : ℕ} (x : ZMod k) :
    (2 : ZMod k) * x = 0 ↔ -x = x := by rw [two_mul, add_eq_zero_iff_neg_eq]

/-- For a tuple periodic with step `d` (`0 < d`, `d + 1 ≤ n`), uniformity of the prefix or
suffix is equivalent to uniformity of the tuple. -/
theorem isUniform_prefix_suffix_of_step {k n d : ℕ} (hd : 0 < d) (hdn : d + 1 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hstep : ∀ (i : ℕ) (hi : i + d < n),
      u.val[i]'(by rw [u.length_val]; omega) = u.val[i + d]'(by rw [u.length_val]; exact hi)) :
    (IsUniform (prefixVertex u) ↔ IsUniform u) ∧ (IsUniform (suffixVertex u) ↔ IsUniform u) := by
  have hmod := getElem_eq_mod_of_step hd (by omega) hstep
  have hlt : ∀ m, m % d < n - 1 := fun m ↦ lt_of_lt_of_le (Nat.mod_lt m hd) (by omega)
  refine ⟨⟨fun hp i j hi hj ↦ ?_, fun hu i j hi hj ↦ ?_⟩,
      ⟨fun hs i j hi hj ↦ ?_, fun hu i j hi hj ↦ ?_⟩⟩
  · rw [hmod i hi, hmod j hj, ← prefixVertex_getElem u (hlt i), ← prefixVertex_getElem u (hlt j)]
    exact hp _ _ (hlt i) (hlt j)
  · rw [prefixVertex_getElem u hi, prefixVertex_getElem u hj]
    exact hu i j (by omega) (by omega)
  · have hidx : ∀ r (hr : r < d), u.val[r]'(by rw [u.length_val]; omega) =
        (suffixVertex u).val[if r = 0 then d - 1 else r - 1]'(by
          rw [DeBruijnVertex.length_val]; split_ifs <;> omega) := fun r hr ↦ by
      split_ifs with hr0
      · subst hr0; rw [suffixVertex_getElem u (by omega), hstep 0 (by omega)]; congr 1; omega
      · rw [suffixVertex_getElem u (by omega)]; congr 1; omega
    have hmi := Nat.mod_lt i hd; have hmj := Nat.mod_lt j hd
    rw [hmod i hi, hmod j hj, hidx _ hmi, hidx _ hmj]
    exact hs _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
  · rw [suffixVertex_getElem u hi, suffixVertex_getElem u hj]
    exact hu (i + 1) (j + 1) (by omega) (by omega)

/-- The `Finset` of `2`-torsion elements in `ZMod k`. -/
def twoTorsionFinset (k : ℕ) [NeZero k] : Finset (ZMod k) :=
  Finset.univ.filter fun x : ZMod k ↦ (2 : ZMod k) * x = 0

/-- Definitional unfolding of `twoTorsionFinset`. -/
theorem twoTorsionFinset_def (k : ℕ) [NeZero k] :
    twoTorsionFinset k = Finset.univ.filter fun x : ZMod k ↦ (2 : ZMod k) * x = 0 := by rfl

/-- Membership characterization for `twoTorsionFinset`. -/
@[simp]
theorem mem_twoTorsionFinset {k : ℕ} [NeZero k] {x : ZMod k} :
    x ∈ twoTorsionFinset k ↔ (2 : ZMod k) * x = 0 := by
  simp only [twoTorsionFinset_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Cardinality of `twoTorsionFinset k`: `2` if `k` is even and `1` if `k` is odd. -/
theorem card_twoTorsionFinset (k : ℕ) [NeZero k] :
    (twoTorsionFinset k).card = if Even k then 2 else 1 := by
  have hk := NeZero.pos k; split_ifs with he
  · have hk2 : 2 ≤ k := by obtain ⟨r, rfl⟩ := he; omega
    have hset : twoTorsionFinset k = {0, ((k / 2 : ℕ) : ZMod k)} := by
      ext x; rw [mem_twoTorsionFinset, two_mul_eq_zero_iff_zmod hk]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp id And.right, fun h ↦ h.imp id fun h2 ↦ ⟨he, h2⟩⟩
    have hne : (0 : ZMod k) ≠ ((k / 2 : ℕ) : ZMod k) := fun heq ↦ by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    rw [hset, Finset.card_pair hne]
  · have hset : twoTorsionFinset k = {0} := by
      ext x; rw [mem_twoTorsionFinset, two_mul_eq_zero_iff_zmod hk, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim id fun ⟨he', _⟩ ↦ absurd he' he, Or.inl⟩
    rw [hset, Finset.card_singleton]

/-- Cardinality of a `Finset.univ` filter for `P ∧ ¬ Q` via subtraction. -/
theorem card_filter_not_eq {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] : (Finset.univ.filter fun x ↦ P x ∧ ¬ Q x).card =
      (Finset.univ.filter P).card - (Finset.univ.filter fun x ↦ P x ∧ Q x).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P) Q
  simp only [Finset.filter_filter] at h; omega

/-- Cardinality of a `Finset.univ` filter via an explicit bijection with a `Finset β`. -/
theorem card_filter_of_left_inv {α β : Type*} [Fintype α] (S : Finset β) (P : α → Prop)
    [DecidablePred P] (f : β → α) (g : α → β) (hf : ∀ b ∈ S, P (f b) ∧ g (f b) = b)
    (hg : ∀ a, P a → g a ∈ S ∧ f (g a) = a) : (Finset.univ.filter P).card = S.card := by
  symm; refine Finset.card_bij (fun b _ ↦ f b) (fun b hb ↦ by simp [(hf b hb).1])
    (fun b₁ h₁ b₂ h₂ heq ↦ by have h := congrArg g heq; rwa [(hf b₁ h₁).2, (hf b₂ h₂).2] at h)
    fun a ha ↦ let h := hg a (Finset.mem_filter.mp ha).2; ⟨g a, h.1, h.2⟩

/-- Symmetry of filter cardinalities under the involution `negRevTuple`. -/
theorem card_filter_negRevTuple_swap {k n : ℕ} [NeZero k]
    (P Q : DeBruijnVertex (ZMod k) n → Prop) [DecidablePred P] [DecidablePred Q]
    (hiff : ∀ u, P u ↔ Q (negRevTuple u)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card :=
  card_filter_of_left_inv (Finset.univ.filter Q) P negRevTuple negRevTuple (fun v hv ↦
      ⟨(hiff (negRevTuple v)).mpr ((negRevTuple_negRevTuple v).symm ▸
        (Finset.mem_filter.mp hv).2), negRevTuple_negRevTuple v⟩)
    fun u hu ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff u).mp hu⟩,
      negRevTuple_negRevTuple u⟩

/-- Construct a length-`n` `DeBruijnVertex` from a coordinate function `ℕ → ZMod k`. -/
def mkPer {k : ℕ} (n : ℕ) (f : ℕ → ZMod k) : DeBruijnVertex (ZMod k) n :=
  (DeBruijnVertex.equivTuple (ZMod k) n).symm fun i ↦ f i.1

/-- Definitional unfolding of `mkPer`. -/
theorem mkPer_def {k : ℕ} (n : ℕ) (f : ℕ → ZMod k) :
    mkPer n f = (DeBruijnVertex.equivTuple (ZMod k) n).symm fun i ↦ f i.1 := by rfl

/-- Coordinate `i < n` of `mkPer n f` equals `f i`. -/
@[simp]
theorem mkPer_getElem {k n : ℕ} (f : ℕ → ZMod k) {i : ℕ} (hi : i < n) :
    (mkPer n f).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) = f i := by
  simp [mkPer_def, DeBruijnVertex.equivTuple_symm_apply]

/-- Equality characterization between `mkPer n f` and an arbitrary `n`-tuple `u`. -/
theorem mkPer_eq_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} {f : ℕ → ZMod k} :
    mkPer n f = u ↔ ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = f i := by
  refine ⟨fun h i hi ↦ by rw [← h, mkPer_getElem f hi], fun h ↦ ?_⟩
  ext1; refine List.ext_getElem (by simp [u.length_val]) fun i hi _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hi; rw [mkPer_getElem f hi, h i hi]

end PeriodicHelpers

section NegasymmetricOverlap

private theorem isNegasymmetric_prefix_and_suffix_mod2 {k n : ℕ} (hn : 3 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hp : IsNegasymmetric (prefixVertex u))
    (hs : IsNegasymmetric (suffixVertex u)) : ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = if i % 2 = 0 then
        u.val[0]'(by rw [u.length_val]; omega) else u.val[1]'(by rw [u.length_val]; omega) := by
  have hp' := isNegasymmetric_prefixVertex_iff_forall.mp hp
  have hs' := isNegasymmetric_suffixVertex_iff_forall.mp hs
  have hstep : ∀ (i : ℕ) (hi : i + 2 < n), u.val[i]'(by rw [u.length_val]; omega) =
      u.val[i + 2]'(by rw [u.length_val]; exact hi) := fun i hi ↦ by
    have h1 := hp' i (by omega); have h2 := hs' (n - 2 - i) (by omega) (by omega)
    have heq : -(u.val[n - (n - 2 - i)]'(by rw [u.length_val]; omega)) =
        -(u.val[i + 2]'(by rw [u.length_val]; exact hi)) := by congr 2; omega
    rw [h1, h2, heq, neg_neg]
  intro i hi; rw [getElem_eq_mod_of_step (by omega) (by omega) hstep i hi]
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hm | hm <;> simp [hm]

/-- **Lemma 3.9(i)** (even `n`): If `3 ≤ n` and `Even n`, both `prefixVertex u` and
`suffixVertex u` are negasymmetric iff `u` is uniform or alternating with `2 * u_i = 0`. -/
theorem isNegasymmetric_prefix_and_suffix_even_iff {k n : ℕ} (hn : 3 ≤ n) (hneven : Even n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric (prefixVertex u) ∧ IsNegasymmetric (suffixVertex u) ↔
      (IsUniform u ∨ IsAlternating u) ∧ ∀ (i : ℕ) (hi : i < n),
        (2 : ZMod k) * u.val[i]'(by rw [u.length_val]; exact hi) = 0 := by
  constructor
  · rintro ⟨hp, hs⟩; have hper := isNegasymmetric_prefix_and_suffix_mod2 hn hp hs
    obtain ⟨r, rfl⟩ := hneven
    have h2rm1 := (two_mul_eq_zero_iff_neg_eq _).mpr (by
      simpa [show r + r - 2 - (r - 1) = r - 1 by omega] using
        (isNegasymmetric_prefixVertex_iff_forall.mp hp (r - 1) (by omega)).symm)
    have h2r0 := (two_mul_eq_zero_iff_neg_eq _).mpr (by
      simpa [show r + r - r = r by omega] using
        (isNegasymmetric_suffixVertex_iff_forall.mp hs r (by omega) (by omega)).symm)
    rw [hper (r - 1) (by omega)] at h2rm1; rw [hper r (by omega)] at h2r0
    refine ⟨?_, fun i hi ↦ ?_⟩
    · by_cases h01 : u.val[0]'(by rw [u.length_val]; omega) =
          u.val[1]'(by rw [u.length_val]; omega)
      · left; rw [isUniform_iff_eq_zero (by omega)]; intro i hi; rw [hper i hi]
        split_ifs <;> [rfl; exact h01.symm]
      · right; exact ⟨by omega, _, _, h01, hper⟩
    · rw [hper i hi]
      rcases (by omega : i % 2 = r % 2 ∨ i % 2 = (r - 1) % 2) with h | h <;> [rwa [h]; rwa [h]]
  · rintro ⟨hAlt, h2⟩
    have hper : ∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) =
        if i % 2 = 0 then u.val[0]'(by rw [u.length_val]; omega)
        else u.val[1]'(by rw [u.length_val]; omega) := by
      rcases hAlt with hu | ha
      · intro i hi; rw [hu i 0 hi (by omega)]
        split_ifs
        · rfl
        · exact hu 0 1 (by omega) (by omega)
      · exact (isAlternating_iff_getElem.mp ha).2.2
    obtain ⟨r, rfl⟩ := hneven
    refine ⟨isNegasymmetric_prefixVertex_iff_forall.mpr fun i hi ↦ ?_,
      isNegasymmetric_suffixVertex_iff_forall.mpr fun j hj₁ hj₂ ↦ ?_⟩
    · rw [(two_mul_eq_zero_iff_neg_eq _).mp (h2 (r + r - 2 - i) (by omega)), hper i (by omega),
        hper (r + r - 2 - i) (by omega)]; split_ifs <;> first | rfl | exfalso; omega
    · rw [(two_mul_eq_zero_iff_neg_eq _).mp (h2 (r + r - j) (by omega)), hper j hj₂,
        hper (r + r - j) (by omega)]; split_ifs <;> first | rfl | exfalso; omega

/-- When `3 ≤ n` and `Even n`, negasymmetry of both `prefixVertex u` and `suffixVertex u` implies
`prefixVertex u` is uniform or alternating. -/
theorem isUniform_or_isAlternating_prefixVertex_of_isNegasymmetric_even {k n : ℕ} (hn : 3 ≤ n)
    (hneven : Even n) {u : DeBruijnVertex (ZMod k) n} (hp : IsNegasymmetric (prefixVertex u))
    (hs : IsNegasymmetric (suffixVertex u)) :
    IsUniform (prefixVertex u) ∨ IsAlternating (prefixVertex u) :=
  ((isNegasymmetric_prefix_and_suffix_even_iff hn hneven).mp ⟨hp, hs⟩).1.elim
    (fun hu ↦ Or.inl fun i j hi hj ↦ by
      rw [prefixVertex_getElem u hi, prefixVertex_getElem u hj]; exact hu i j (by omega) (by omega))
    fun ⟨_, c₀, c₁, hne, hall⟩ ↦ Or.inr ⟨by omega, c₀, c₁, hne,
      fun i hi ↦ by rw [prefixVertex_getElem u hi]; exact hall i (by omega)⟩

/-- When `3 ≤ n` and `Even n`, negasymmetry of both `prefixVertex u` and `suffixVertex u` implies
`suffixVertex u` is uniform or alternating. -/
theorem isUniform_or_isAlternating_suffixVertex_of_isNegasymmetric_even {k n : ℕ} (hn : 3 ≤ n)
    (hneven : Even n) {u : DeBruijnVertex (ZMod k) n} (hp : IsNegasymmetric (prefixVertex u))
    (hs : IsNegasymmetric (suffixVertex u)) :
    IsUniform (suffixVertex u) ∨ IsAlternating (suffixVertex u) := by
  simpa only [prefixVertex_negRevTuple, isUniform_negRevTuple_iff,
    isAlternating_negRevTuple_iff] using
    isUniform_or_isAlternating_prefixVertex_of_isNegasymmetric_even hn hneven (u := negRevTuple u)
      (by simpa only [prefixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff] using hs)
      (by simpa only [suffixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff] using hp)

/-- For `0 < k`, `3 ≤ n`, and `Even n`, if both `prefixVertex u` and `suffixVertex u` are
negasymmetric, every entry of `u` is `0` or (for `Even k`) `k / 2`. -/
theorem eq_zero_or_half_of_isNegasymmetric_even {k n : ℕ} (hk : 0 < k) (hn : 3 ≤ n)
    (hneven : Even n) {u : DeBruijnVertex (ZMod k) n} (hp : IsNegasymmetric (prefixVertex u))
    (hs : IsNegasymmetric (suffixVertex u)) : ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = 0 ∨
        (Even k ∧ u.val[i]'(by rw [u.length_val]; exact hi) = ((k / 2 : ℕ) : ZMod k)) :=
  fun i hi ↦ (two_mul_eq_zero_iff_zmod hk _).mp
    (((isNegasymmetric_prefix_and_suffix_even_iff hn hneven).mp ⟨hp, hs⟩).2 i hi)

/-- **Lemma 3.9(i)** (odd `n`): If `3 ≤ n` and `Odd n`, both `prefixVertex u` and
`suffixVertex u` are negasymmetric iff `u` is negatively-alternating. -/
theorem isNegasymmetric_prefix_and_suffix_odd_iff {k n : ℕ} (hn : 3 ≤ n) (hnodd : Odd n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric (prefixVertex u) ∧ IsNegasymmetric (suffixVertex u) ↔
      IsNegativelyAlternating u := by
  constructor
  · rintro ⟨hp, hs⟩; have hper := isNegasymmetric_prefix_and_suffix_mod2 hn hp hs
    obtain ⟨r, rfl⟩ := hnodd
    have hmid := isNegasymmetric_prefixVertex_iff_forall.mp hp (r - 1) (by omega)
    have heq : -(u.val[2 * r + 1 - 2 - (r - 1)]'(by rw [u.length_val]; omega)) =
        -(u.val[r]'(by rw [u.length_val]; omega)) := by congr 2; omega
    rw [heq, hper (r - 1) (by omega), hper r (by omega)] at hmid
    have h01 : u.val[1]'(by rw [u.length_val]; omega) =
        -(u.val[0]'(by rw [u.length_val]; omega)) := by
      rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with hm | hm
      · simpa [hm, show (r - 1) % 2 = 1 by omega] using hmid
      · have h' : u.val[0]'(by rw [u.length_val]; omega) =
            -(u.val[1]'(by rw [u.length_val]; omega)) := by
          simpa [hm, show (r - 1) % 2 = 0 by omega] using hmid
        rw [h', neg_neg]
    rw [isNegativelyAlternating_iff_even_odd (by omega)]; intro i hi; rw [hper i hi]
    split_ifs <;> [rfl; exact h01]
  · intro hua; have hper := (isNegativelyAlternating_iff_even_odd (by omega)).mp hua
    obtain ⟨r, rfl⟩ := hnodd
    refine ⟨isNegasymmetric_prefixVertex_iff_forall.mpr fun i hi ↦ ?_,
      isNegasymmetric_suffixVertex_iff_forall.mpr fun j hj₁ hj₂ ↦ ?_⟩
    · rw [hper i (by omega), hper (2 * r + 1 - 2 - i) (by omega)]
      split_ifs <;> first | rfl | exact (neg_neg _).symm | (exfalso; omega)
    · rw [hper j hj₂, hper (2 * r + 1 - j) (by omega)]
      split_ifs <;> first | rfl | exact (neg_neg _).symm | (exfalso; omega)

/-- When `3 ≤ n` and `Odd n`, negasymmetry of both `prefixVertex u` and `suffixVertex u` implies
`prefixVertex u` is negatively-alternating. -/
theorem isNegativelyAlternating_prefixVertex_of_isNegasymmetric_odd {k n : ℕ} (hn : 3 ≤ n)
    (hnodd : Odd n) {u : DeBruijnVertex (ZMod k) n} (hp : IsNegasymmetric (prefixVertex u))
    (hs : IsNegasymmetric (suffixVertex u)) : IsNegativelyAlternating (prefixVertex u) := by
  intro i hi
  rw [prefixVertex_getElem u hi, prefixVertex_getElem u (by omega)]
  exact ((isNegasymmetric_prefix_and_suffix_odd_iff hn hnodd).mp ⟨hp, hs⟩) i (by omega)

/-- When `3 ≤ n` and `Odd n`, negasymmetry of both `prefixVertex u` and `suffixVertex u` implies
`suffixVertex u` is negatively-alternating. -/
theorem isNegativelyAlternating_suffixVertex_of_isNegasymmetric_odd {k n : ℕ} (hn : 3 ≤ n)
    (hnodd : Odd n) {u : DeBruijnVertex (ZMod k) n} (hp : IsNegasymmetric (prefixVertex u))
    (hs : IsNegasymmetric (suffixVertex u)) : IsNegativelyAlternating (suffixVertex u) := by
  simpa only [prefixVertex_negRevTuple, isNegativelyAlternating_negRevTuple_iff] using
    isNegativelyAlternating_prefixVertex_of_isNegasymmetric_odd hn hnodd (u := negRevTuple u)
      (by simpa only [prefixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff] using hs)
      (by simpa only [suffixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff] using hp)

end NegasymmetricOverlap

section Periodic3Interactions

private abbrev per3 {k : ℕ} (c₀ c₁ c₂ : ZMod k) (i : ℕ) : ZMod k :=
  if i % 3 = 0 then c₀ else if i % 3 = 1 then c₁ else c₂

private abbrev cond3R {k : ℕ} (n : ℕ) (c₀ c₁ c₂ : ZMod k) : Prop :=
  if n % 3 = 0 then (2 : ZMod k) * c₂ = 0 ∧ c₀ = -c₁
  else if n % 3 = 1 then (2 : ZMod k) * c₁ = 0 ∧ c₀ = -c₂
  else (2 : ZMod k) * c₀ = 0 ∧ c₁ = -c₂

private abbrev cond3L {k : ℕ} (n : ℕ) (c₀ c₁ c₂ : ZMod k) : Prop :=
  if n % 3 = 0 then (2 : ZMod k) * c₀ = 0 ∧ c₁ = -c₂
  else if n % 3 = 1 then (2 : ZMod k) * c₂ = 0 ∧ c₀ = -c₁
  else (2 : ZMod k) * c₁ = 0 ∧ c₀ = -c₂

private theorem mod3_of_step {k n : ℕ} (hn : 5 ≤ n) {u : DeBruijnVertex (ZMod k) n}
    (hstep : ∀ (i : ℕ) (hi : i + 3 < n),
      u.val[i]'(by rw [u.length_val]; omega) = u.val[i + 3]'(by rw [u.length_val]; exact hi)) :
    ∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) =
      per3 (u.val[0]'(by rw [u.length_val]; omega)) (u.val[1]'(by rw [u.length_val]; omega))
        (u.val[2]'(by rw [u.length_val]; omega)) i := fun i hi ↦ by
  rw [getElem_eq_mod_of_step (by omega : 0 < 3) (by omega : 3 ≤ n) hstep i hi]
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with hm | hm | hm <;> simp [per3, hm]

private theorem mod3_pair_neg {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} {c₀ c₁ c₂ : ZMod k}
    (hper : ∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) = per3 c₀ c₁ c₂ i)
    {r : ℕ} (hr : if r % 3 = 0 then (2 : ZMod k) * c₀ = 0 ∧ c₁ = -c₂
      else if r % 3 = 1 then (2 : ZMod k) * c₂ = 0 ∧ c₀ = -c₁
      else (2 : ZMod k) * c₁ = 0 ∧ c₀ = -c₂) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hsum : (a + b) % 3 = r % 3) :
    u.val[a]'(by rw [u.length_val]; exact ha) = -(u.val[b]'(by rw [u.length_val]; exact hb)) := by
  rw [hper a ha, hper b hb]; dsimp only [per3]
  split_ifs at hr ⊢ <;> first | (exfalso; omega) | exact hr.2 | (rw [hr.2, neg_neg]) |
    exact ((two_mul_eq_zero_iff_neg_eq _).mp hr.1).symm

private theorem isNegasymmetric_prefix_and_isRightSns_suffix_per3_iff {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u) ↔
      ∃ c₀ c₁ c₂ : ZMod k, (∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) = per3 c₀ c₁ c₂ i) ∧
        cond3R n c₀ c₁ c₂ := by
  constructor
  · rintro ⟨hp, hs⟩; have hp' := isNegasymmetric_prefixVertex_iff_forall.mp hp
    have hs' := (isRightSns_suffixVertex_iff_forall.mp hs).2
    have hper := mod3_of_step hn fun i hi ↦ by
      have h1 := hp' i (by omega); have h2 := hs' (n - 2 - i) (by omega) (by omega)
      have heq : -(u.val[n + 1 - (n - 2 - i)]'(by rw [u.length_val]; omega)) =
          -(u.val[i + 3]'(by rw [u.length_val]; exact hi)) := by congr 2; omega
      rw [h1, h2, heq, neg_neg]
    refine ⟨u.val[0]'(by rw [u.length_val]; omega), u.val[1]'(by rw [u.length_val]; omega),
      u.val[2]'(by rw [u.length_val]; omega), hper, ?_⟩
    have ha0 := hp' 0 (by omega); have ha1 := hp' 1 (by omega)
    have ha2 := hs' 2 (by omega) (by omega)
    rw [hper 0 (by omega), hper (n - 2 - 0) (by omega)] at ha0
    rw [hper 1 (by omega), hper (n - 2 - 1) (by omega)] at ha1
    rw [hper 2 (by omega), hper (n + 1 - 2) (by omega)] at ha2
    dsimp only [per3] at ha0 ha1 ha2
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm
    · have h0 : (n - 2 - 0) % 3 = 1 := by omega
      have h2 : (n + 1 - 2) % 3 = 2 := by omega
      have h2m : 2 % 3 = 2 := by decide
      simp only [h0, h2, h2m, Nat.zero_mod, Nat.reduceEqDiff, ↓reduceIte] at ha0 ha2
      simp only [cond3R, hm, ↓reduceIte]
      exact ⟨(two_mul_eq_zero_iff_neg_eq _).mpr ha2.symm, ha0⟩
    · have h0 : (n - 2 - 0) % 3 = 2 := by omega
      have h1 : (n - 2 - 1) % 3 = 1 := by omega
      simp only [h0, h1, Nat.zero_mod, Nat.one_mod, Nat.reduceEqDiff, ↓reduceIte] at ha0 ha1
      simp only [cond3R, hm, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨(two_mul_eq_zero_iff_neg_eq _).mpr ha1.symm, ha0⟩
    · have h0 : (n - 2 - 0) % 3 = 0 := by omega
      have h1 : (n - 2 - 1) % 3 = 2 := by omega
      simp only [h0, h1, Nat.zero_mod, Nat.one_mod, Nat.reduceEqDiff, ↓reduceIte] at ha0 ha1
      simp only [cond3R, hm, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨(two_mul_eq_zero_iff_neg_eq _).mpr ha0.symm, ha1⟩
  · rintro ⟨c₀, c₁, c₂, hper, hcond⟩
    have hr : if (n - 2) % 3 = 0 then (2 : ZMod k) * c₀ = 0 ∧ c₁ = -c₂
        else if (n - 2) % 3 = 1 then (2 : ZMod k) * c₂ = 0 ∧ c₀ = -c₁
        else (2 : ZMod k) * c₁ = 0 ∧ c₀ = -c₂ := by
      dsimp only [cond3R] at hcond; split_ifs at hcond ⊢ <;> first | (exfalso; omega) | exact hcond
    exact ⟨isNegasymmetric_prefixVertex_iff_forall.mpr fun i hi ↦
        mod3_pair_neg hper hr (by omega) (by omega) (by omega),
      isRightSns_suffixVertex_iff_forall.mpr ⟨by omega, fun j hj₁ hj₂ ↦
        mod3_pair_neg hper hr hj₂ (by omega) (by omega)⟩⟩

/-- **Lemma 3.9(ii)**: Periodic-3 characterization of
`IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u)` for `5 ≤ n`. -/
theorem isNegasymmetric_prefix_and_isRightSns_suffix_iff {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u) ↔
      ∃ c₀ c₁ c₂ : ZMod k, (∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) =
          if i % 3 = 0 then c₀ else if i % 3 = 1 then c₁ else c₂) ∧
        (if n % 3 = 0 then (2 : ZMod k) * c₂ = 0 ∧ c₀ = -c₁
        else if n % 3 = 1 then (2 : ZMod k) * c₁ = 0 ∧ c₀ = -c₂
        else (2 : ZMod k) * c₀ = 0 ∧ c₁ = -c₂) :=
  isNegasymmetric_prefix_and_isRightSns_suffix_per3_iff hn

private theorem isUniform_mod3_iff {k n : ℕ} (hn : 5 ≤ n) {u : DeBruijnVertex (ZMod k) n}
    {c₀ c₁ c₂ : ZMod k} (hper : ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = per3 c₀ c₁ c₂ i) :
    (IsUniform u ↔ c₀ = c₁ ∧ c₁ = c₂) ∧ (IsUniform (prefixVertex u) ↔ IsUniform u) ∧
      (IsUniform (suffixVertex u) ↔ IsUniform u) := by
  have hu : IsUniform u ↔ c₀ = c₁ ∧ c₁ = c₂ := by
    refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun ⟨h01, h12⟩ i j hi hj ↦ ?_⟩
    · have := hu 0 1 (by omega) (by omega); rwa [hper 0 (by omega), hper 1 (by omega)] at this
    · have := hu 1 2 (by omega) (by omega); rwa [hper 1 (by omega), hper 2 (by omega)] at this
    · rw [hper i hi, hper j hj]; dsimp only [per3]; rw [h01, h12]; split_ifs <;> rfl
  exact ⟨hu, isUniform_prefix_suffix_of_step (d := 3) (by omega) (by omega) fun i hi ↦ by
    rw [hper i (by omega), hper (i + 3) hi]; simp [per3]⟩

private theorem isNegativelyAlternating_suffix_mod3_odd_iff {k n : ℕ} (hk : Odd k) (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} {c₀ c₁ c₂ : ZMod k}
    (hper : ∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) = per3 c₀ c₁ c₂ i)
    (hc : cond3R n c₀ c₁ c₂) : IsNegativelyAlternating (suffixVertex u) ↔ IsUniform u := by
  rw [(isUniform_mod3_iff hn hper).1]; refine ⟨fun hua ↦ ?_, fun ⟨h01, h12⟩ i hi ↦ ?_⟩
  · have h0 := hua 0 (by omega); have h1 := hua 1 (by omega); have h2' := hua 2 (by omega)
    rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega), hper 2 (by omega),
      hper 1 (by omega)] at h0
    rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega), hper 3 (by omega),
      hper 2 (by omega)] at h1
    rw [suffixVertex_getElem u (by omega), suffixVertex_getElem u (by omega), hper 4 (by omega),
      hper 3 (by omega)] at h2'
    simp only [per3, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte] at h0 h1 h2'
    have hc1 := eq_zero_of_two_mul_eq_zero_of_odd hk ((two_mul_eq_zero_iff_neg_eq c₁).mpr (calc
      -c₁ = c₂ := h0.symm
      _ = -c₀ := by rw [h1, neg_neg]
      _ = c₁ := h2'.symm))
    rw [hc1, neg_zero] at h0
    rw [hc1] at h2'
    exact ⟨by rw [neg_eq_zero.mp h2'.symm, hc1], by rw [hc1, h0]⟩
  · have hz : c₀ = 0 := by
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm <;>
        simp only [cond3R, hm, Nat.reduceEqDiff, ↓reduceIte] at hc
      · exact (h01.trans h12) ▸ eq_zero_of_two_mul_eq_zero_of_odd hk hc.1
      · exact h01 ▸ eq_zero_of_two_mul_eq_zero_of_odd hk hc.1
      · exact eq_zero_of_two_mul_eq_zero_of_odd hk hc.1
    rw [suffixVertex_getElem u hi, suffixVertex_getElem u (by omega), hper (i + 2) (by omega),
      hper (i + 1) (by omega)]; dsimp only [per3]; rw [← h12, ← h01, hz]; simp

private theorem card_filter_per3 {k n : ℕ} [NeZero k] (hn : 3 ≤ n)
    (P : ZMod k → ZMod k → ZMod k → Prop)
    [DecidablePred fun c : ZMod k × ZMod k × ZMod k ↦ P c.1 c.2.1 c.2.2]
    {Q : DeBruijnVertex (ZMod k) n → Prop} [DecidablePred Q] (hQ : ∀ u, Q u ↔ ∃ c₀ c₁ c₂,
      (∀ (i : ℕ) (hi : i < n), u.val[i]'(by rw [u.length_val]; exact hi) = per3 c₀ c₁ c₂ i) ∧
        P c₀ c₁ c₂) : (Finset.univ.filter Q).card =
      (Finset.univ.filter fun c : ZMod k × ZMod k × ZMod k ↦ P c.1 c.2.1 c.2.2).card := by
  refine card_filter_of_left_inv _ _ (fun c ↦ mkPer n (per3 c.1 c.2.1 c.2.2))
    (fun u ↦ (u.val[0]'(by rw [u.length_val]; omega), u.val[1]'(by rw [u.length_val]; omega),
      u.val[2]'(by rw [u.length_val]; omega))) (fun c hc ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨(hQ _).mpr ⟨c.1, c.2.1, c.2.2, fun i hi ↦ mkPer_getElem _ hi, hc⟩, Prod.ext
      (mkPer_getElem _ (by omega)) (Prod.ext (mkPer_getElem _ (by omega))
        (mkPer_getElem _ (by omega)))⟩
  · obtain ⟨c₀, c₁, c₂, hper, hp⟩ := (hQ u).mp hu
    have h0 : u.val[0]'(by rw [u.length_val]; omega) = c₀ := by
      simpa [per3] using hper 0 (by omega)
    have h1 : u.val[1]'(by rw [u.length_val]; omega) = c₁ := by
      simpa [per3] using hper 1 (by omega)
    have h2 : u.val[2]'(by rw [u.length_val]; omega) = c₂ := by
      simpa [per3] using hper 2 (by omega)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rwa [h0, h1, h2]⟩,
      mkPer_eq_iff.mpr fun i hi ↦ by rw [hper i hi, h0, h1, h2]⟩

/-- Exact cardinality of $n$-tuples (`5 ≤ n`) whose prefix is negasymmetric and whose suffix is
right-semi-negasymmetric. -/
theorem card_filter_isNegasymmetric_prefix_and_isRightSns_suffix {k n : ℕ} [NeZero k]
    (hn : 5 ≤ n) : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u)).card =
      if Even k then 2 * k else k := by
  rw [card_filter_per3 (by omega) (cond3R n) fun u ↦
    isNegasymmetric_prefix_and_isRightSns_suffix_per3_iff hn]
  have hcard : (Finset.univ.filter fun c : ZMod k × ZMod k × ZMod k ↦
        cond3R n c.1 c.2.1 c.2.2).card =
      (twoTorsionFinset k ×ˢ (Finset.univ : Finset (ZMod k))).card := by
    have hm : ∀ (t x : ZMod k), (t, x) ∈ twoTorsionFinset k ×ˢ (Finset.univ : Finset (ZMod k)) ↔
        (2 : ZMod k) * t = 0 := fun t x ↦ by
      simp only [Finset.mem_product, mem_twoTorsionFinset, Finset.mem_univ, and_true]
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · refine card_filter_of_left_inv (twoTorsionFinset k ×ˢ (Finset.univ : Finset (ZMod k)))
        (fun c : ZMod k × ZMod k × ZMod k ↦ cond3R n c.1 c.2.1 c.2.2)
        (fun p ↦ (-p.2, p.2, p.1)) (fun c ↦ (c.2.2, c.2.1))
        (fun p ht ↦ ⟨by simp [cond3R, h, (hm _ _).mp ht], rfl⟩)
        fun c hc ↦ by
          simp only [cond3R, h, ↓reduceIte] at hc
          exact ⟨(hm _ _).mpr hc.1, Prod.ext hc.2.symm rfl⟩
    · refine card_filter_of_left_inv (twoTorsionFinset k ×ˢ (Finset.univ : Finset (ZMod k)))
        (fun c : ZMod k × ZMod k × ZMod k ↦ cond3R n c.1 c.2.1 c.2.2)
        (fun p ↦ (-p.2, p.1, p.2)) (fun c ↦ (c.2.1, c.2.2))
        (fun p ht ↦ ⟨by simp [cond3R, h, (hm _ _).mp ht], rfl⟩)
        fun c hc ↦ by
          simp only [cond3R, h, Nat.reduceEqDiff, ↓reduceIte] at hc
          exact ⟨(hm _ _).mpr hc.1, Prod.ext hc.2.symm rfl⟩
    · refine card_filter_of_left_inv (twoTorsionFinset k ×ˢ (Finset.univ : Finset (ZMod k)))
        (fun c : ZMod k × ZMod k × ZMod k ↦ cond3R n c.1 c.2.1 c.2.2)
        (fun p ↦ (p.1, -p.2, p.2)) (fun c ↦ (c.1, c.2.2))
        (fun p ht ↦ ⟨by simp [cond3R, h, (hm _ _).mp ht], rfl⟩)
        fun c hc ↦ by
          simp only [cond3R, h, Nat.reduceEqDiff, ↓reduceIte] at hc
          exact ⟨(hm _ _).mpr hc.1, Prod.ext rfl (Prod.ext hc.2.symm rfl)⟩
  rw [hcard, Finset.card_product, Finset.card_univ, ZMod.card, card_twoTorsionFinset]
  split_ifs <;> simp

/-- Exact cardinality of non-uniform $n$-tuples (`5 ≤ n`) whose prefix is negasymmetric and whose
suffix is right-semi-negasymmetric. -/
theorem card_filter_isNegasymmetric_prefix_and_isRightSns_suffix_nonUniform {k n : ℕ} [NeZero k]
    (hn : 5 ≤ n) : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u) ∧ ¬ IsUniform u).card =
      if Even k then 2 * k - 2 else k - 1 := by
  have hunif : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        (IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u)) ∧ IsUniform u).card =
      if Even k then 2 else 1 := by
    rw [card_filter_per3 (by omega) (fun c₀ c₁ c₂ ↦ cond3R n c₀ c₁ c₂ ∧ c₀ = c₁ ∧ c₁ = c₂)
        fun u ↦ ⟨fun ⟨hp, hu⟩ ↦ let ⟨c₀, c₁, c₂, hper, hc⟩ :=
            (isNegasymmetric_prefix_and_isRightSns_suffix_per3_iff hn).mp hp
          ⟨c₀, c₁, c₂, hper, hc, (isUniform_mod3_iff hn hper).1.mp hu⟩,
          fun ⟨c₀, c₁, c₂, hper, hc, heq⟩ ↦
            ⟨(isNegasymmetric_prefix_and_isRightSns_suffix_per3_iff hn).mpr
              ⟨c₀, c₁, c₂, hper, hc⟩, (isUniform_mod3_iff hn hper).1.mpr heq⟩⟩,
      ← card_twoTorsionFinset k]
    have hdiag : ∀ x : ZMod k, cond3R n x x x ↔ (2 : ZMod k) * x = 0 := fun x ↦ by
      rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;>
        simp only [cond3R, h, Nat.reduceEqDiff, ↓reduceIte] <;>
        exact ⟨And.left, fun hx ↦ ⟨hx, ((two_mul_eq_zero_iff_neg_eq x).mp hx).symm⟩⟩
    refine card_filter_of_left_inv (twoTorsionFinset k) _ (fun t ↦ (t, t, t)) (fun c ↦ c.1)
      (fun t ht ↦ ⟨⟨(hdiag t).mpr (mem_twoTorsionFinset.mp ht), rfl, rfl⟩, rfl⟩)
      fun c ⟨hc, h01, h12⟩ ↦ ⟨mem_twoTorsionFinset.mpr
        ((hdiag c.1).mp (by rw [← h12, ← h01] at hc; exact hc)),
        Prod.ext rfl (Prod.ext h01 (h01.trans h12))⟩
  have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u) ∧ ¬ IsUniform u) =
      Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        (IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u)) ∧ ¬ IsUniform u := by
    ext u; simp [and_assoc]
  rw [heq, card_filter_not_eq, card_filter_isNegasymmetric_prefix_and_isRightSns_suffix hn, hunif]
  split_ifs <;> rfl

/-- Exact cardinality of `P_out ∩ U_in` (using prefix/suffix non-uniformity) for `5 ≤ n` and
`Odd k`. -/
theorem card_filter_negasymmetric_prefix_nonUniform_and_rightSns_suffix_nonUniform {k n : ℕ}
    [NeZero k] (hk : Odd k) (hn : 5 ≤ n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsUniform (prefixVertex u) ∧ IsNegasymmetric (prefixVertex u) ∧
        ¬ IsUniform (suffixVertex u) ∧ IsRightSns (suffixVertex u)).card = k - 1 := by
  have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsUniform (prefixVertex u) ∧ IsNegasymmetric (prefixVertex u) ∧
          ¬ IsUniform (suffixVertex u) ∧ IsRightSns (suffixVertex u)) =
      Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u) ∧ ¬ IsUniform u := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hnp, hp, _, hs⟩ ↦ ?_, fun ⟨hp, hs, hnu⟩ ↦ ?_⟩ <;>
      obtain ⟨_, _, _, hper, _⟩ :=
        (isNegasymmetric_prefix_and_isRightSns_suffix_per3_iff hn).mp ⟨hp, hs⟩
    · exact ⟨hp, hs, fun hu ↦ hnp ((isUniform_mod3_iff hn hper).2.1.mpr hu)⟩
    · exact ⟨fun h ↦ hnu ((isUniform_mod3_iff hn hper).2.1.mp h), hp,
        fun h ↦ hnu ((isUniform_mod3_iff hn hper).2.2.mp h), hs⟩
  rw [heq, card_filter_isNegasymmetric_prefix_and_isRightSns_suffix_nonUniform hn,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hk)]

/-- Exact cardinality of `P_out ∩ U_in` (with non-negatively-alternating suffix) for `5 ≤ n` and
`Odd k`. -/
theorem card_filter_negasymmetric_prefix_nonUniform_and_rightSns_suffix_nonNA {k n : ℕ} [NeZero k]
    (hk : Odd k) (hn : 5 ≤ n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsUniform (prefixVertex u) ∧ IsNegasymmetric (prefixVertex u) ∧
        ¬ IsNegativelyAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u)).card = k - 1 := by
  have heq : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        ¬ IsUniform (prefixVertex u) ∧ IsNegasymmetric (prefixVertex u) ∧
          ¬ IsNegativelyAlternating (suffixVertex u) ∧ IsRightSns (suffixVertex u)) =
      Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
        IsNegasymmetric (prefixVertex u) ∧ IsRightSns (suffixVertex u) ∧ ¬ IsUniform u := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hnp, hp, _, hs⟩ ↦ ?_, fun ⟨hp, hs, hnu⟩ ↦ ?_⟩ <;>
      obtain ⟨_, _, _, hper, hc⟩ :=
        (isNegasymmetric_prefix_and_isRightSns_suffix_per3_iff hn).mp ⟨hp, hs⟩
    · exact ⟨hp, hs, fun hu ↦ hnp ((isUniform_mod3_iff hn hper).2.1.mpr hu)⟩
    · exact ⟨fun h ↦ hnu ((isUniform_mod3_iff hn hper).2.1.mp h), hp,
        fun h ↦ hnu ((isNegativelyAlternating_suffix_mod3_odd_iff hk hn hper hc).mp h), hs⟩
  rw [heq, card_filter_isNegasymmetric_prefix_and_isRightSns_suffix_nonUniform hn,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hk)]

private theorem isLeftSns_prefix_and_isNegasymmetric_suffix_per3_iff {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns (prefixVertex u) ∧ IsNegasymmetric (suffixVertex u) ↔
      ∃ c₀ c₁ c₂ : ZMod k, (∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) = per3 c₀ c₁ c₂ i) ∧
        cond3L n c₀ c₁ c₂ := by
  constructor
  · rintro ⟨hp, hs⟩; have hp' := (isLeftSns_prefixVertex_iff_forall.mp hp).2
    have hs' := isNegasymmetric_suffixVertex_iff_forall.mp hs
    have hper := mod3_of_step hn fun i hi ↦ by
      have h1 := hp' i (by omega); have h2 := hs' (n - 3 - i) (by omega) (by omega)
      have heq : -(u.val[n - (n - 3 - i)]'(by rw [u.length_val]; omega)) =
          -(u.val[i + 3]'(by rw [u.length_val]; exact hi)) := by congr 2; omega
      rw [h1, h2, heq, neg_neg]
    refine ⟨u.val[0]'(by rw [u.length_val]; omega), u.val[1]'(by rw [u.length_val]; omega),
      u.val[2]'(by rw [u.length_val]; omega), hper, ?_⟩
    have ha0 := hp' 0 (by omega); have ha1 := hs' 1 (by omega) (by omega)
    have ha2 := hs' 2 (by omega) (by omega)
    rw [hper 0 (by omega), hper (n - 3 - 0) (by omega)] at ha0
    rw [hper 1 (by omega), hper (n - 1) (by omega)] at ha1
    rw [hper 2 (by omega), hper (n - 2) (by omega)] at ha2
    dsimp only [per3] at ha0 ha1 ha2
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm | hm | hm
    · have h0 : (n - 3 - 0) % 3 = 0 := by omega
      have h1 : (n - 1) % 3 = 2 := by omega
      simp only [h0, h1, Nat.zero_mod, Nat.one_mod, Nat.reduceEqDiff, ↓reduceIte] at ha0 ha1
      simp only [cond3L, hm, ↓reduceIte]
      exact ⟨(two_mul_eq_zero_iff_neg_eq _).mpr ha0.symm, ha1⟩
    · have h1 : (n - 1) % 3 = 0 := by omega
      have h2 : (n - 2) % 3 = 2 := by omega
      have h2m : 2 % 3 = 2 := by decide
      simp only [h1, h2, h2m, Nat.one_mod, Nat.reduceEqDiff, ↓reduceIte] at ha1 ha2
      simp only [cond3L, hm, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨(two_mul_eq_zero_iff_neg_eq _).mpr ha2.symm, by rw [ha1, neg_neg]⟩
    · have h0 : (n - 3 - 0) % 3 = 2 := by omega
      have h1 : (n - 1) % 3 = 1 := by omega
      simp only [h0, h1, Nat.zero_mod, Nat.one_mod, Nat.reduceEqDiff, ↓reduceIte] at ha0 ha1
      simp only [cond3L, hm, Nat.reduceEqDiff, ↓reduceIte]
      exact ⟨(two_mul_eq_zero_iff_neg_eq _).mpr ha1.symm, ha0⟩
  · rintro ⟨c₀, c₁, c₂, hper, hcond⟩
    have hr : if (n - 3) % 3 = 0 then (2 : ZMod k) * c₀ = 0 ∧ c₁ = -c₂
        else if (n - 3) % 3 = 1 then (2 : ZMod k) * c₂ = 0 ∧ c₀ = -c₁
        else (2 : ZMod k) * c₁ = 0 ∧ c₀ = -c₂ := by
      simpa [cond3L, show (n - 3) % 3 = n % 3 by omega] using hcond
    exact ⟨isLeftSns_prefixVertex_iff_forall.mpr ⟨by omega, fun i hi ↦
        mod3_pair_neg hper hr (by omega) (by omega) (by omega)⟩,
      isNegasymmetric_suffixVertex_iff_forall.mpr fun j hj₁ hj₂ ↦
        mod3_pair_neg hper hr hj₂ (by omega) (by omega)⟩

/-- **Lemma 3.9(iii)**: Periodic-3 characterization of
`IsLeftSns (prefixVertex u) ∧ IsNegasymmetric (suffixVertex u)` for `5 ≤ n`. -/
theorem isLeftSns_prefix_and_isNegasymmetric_suffix_iff {k n : ℕ} (hn : 5 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns (prefixVertex u) ∧ IsNegasymmetric (suffixVertex u) ↔
      ∃ c₀ c₁ c₂ : ZMod k, (∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) =
          if i % 3 = 0 then c₀ else if i % 3 = 1 then c₁ else c₂) ∧
        (if n % 3 = 0 then (2 : ZMod k) * c₀ = 0 ∧ c₁ = -c₂
        else if n % 3 = 1 then (2 : ZMod k) * c₂ = 0 ∧ c₀ = -c₁
        else (2 : ZMod k) * c₁ = 0 ∧ c₀ = -c₂) :=
  isLeftSns_prefix_and_isNegasymmetric_suffix_per3_iff hn

/-- Exact cardinality of $n$-tuples (`5 ≤ n`) whose prefix is left-semi-negasymmetric and whose
suffix is negasymmetric. -/
theorem card_filter_isLeftSns_prefix_and_isNegasymmetric_suffix {k n : ℕ} [NeZero k]
    (hn : 5 ≤ n) : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      IsLeftSns (prefixVertex u) ∧ IsNegasymmetric (suffixVertex u)).card =
      if Even k then 2 * k else k := by
  rw [← card_filter_isNegasymmetric_prefix_and_isRightSns_suffix (k := k) hn]
  refine card_filter_negRevTuple_swap _ _ fun u ↦ ?_
  simp only [prefixVertex_negRevTuple, suffixVertex_negRevTuple,
    isNegasymmetric_negRevTuple_iff, isRightSns_negRevTuple_iff, and_comm]

/-- Exact cardinality of non-uniform $n$-tuples (`5 ≤ n`) whose prefix is left-semi-negasymmetric
and whose suffix is negasymmetric. -/
theorem card_filter_isLeftSns_prefix_and_isNegasymmetric_suffix_nonUniform {k n : ℕ} [NeZero k]
    (hn : 5 ≤ n) : (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      IsLeftSns (prefixVertex u) ∧ IsNegasymmetric (suffixVertex u) ∧ ¬ IsUniform u).card =
      if Even k then 2 * k - 2 else k - 1 := by
  rw [← card_filter_isNegasymmetric_prefix_and_isRightSns_suffix_nonUniform (k := k) hn]
  refine card_filter_negRevTuple_swap _ _ fun u ↦ ?_
  simp only [prefixVertex_negRevTuple, suffixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff,
    isRightSns_negRevTuple_iff, isUniform_negRevTuple_iff]; tauto

/-- Exact cardinality of `U_out ∩ P_in` (using prefix/suffix non-uniformity) for `5 ≤ n` and
`Odd k`. -/
theorem card_filter_leftSns_prefix_nonUniform_and_negasymmetric_suffix_nonUniform {k n : ℕ}
    [NeZero k] (hk : Odd k) (hn : 5 ≤ n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsUniform (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
        ¬ IsUniform (suffixVertex u) ∧ IsNegasymmetric (suffixVertex u)).card = k - 1 := by
  rw [← card_filter_negasymmetric_prefix_nonUniform_and_rightSns_suffix_nonUniform hk hn]
  refine card_filter_negRevTuple_swap _ _ fun u ↦ ?_
  simp only [prefixVertex_negRevTuple, suffixVertex_negRevTuple, isUniform_negRevTuple_iff,
    isNegasymmetric_negRevTuple_iff, isRightSns_negRevTuple_iff]; tauto

/-- Exact cardinality of `U_out ∩ P_in` (with non-negatively-alternating prefix) for `5 ≤ n` and
`Odd k`. -/
theorem card_filter_leftSns_prefix_nonNA_and_negasymmetric_suffix_nonUniform {k n : ℕ} [NeZero k]
    (hk : Odd k) (hn : 5 ≤ n) :
    (Finset.univ.filter fun u : DeBruijnVertex (ZMod k) n ↦
      ¬ IsNegativelyAlternating (prefixVertex u) ∧ IsLeftSns (prefixVertex u) ∧
        ¬ IsUniform (suffixVertex u) ∧ IsNegasymmetric (suffixVertex u)).card = k - 1 := by
  rw [← card_filter_negasymmetric_prefix_nonUniform_and_rightSns_suffix_nonNA hk hn]
  refine card_filter_negRevTuple_swap _ _ fun u ↦ ?_
  simp only [prefixVertex_negRevTuple, suffixVertex_negRevTuple, isUniform_negRevTuple_iff,
    isNegativelyAlternating_negRevTuple_iff, isNegasymmetric_negRevTuple_iff,
    isRightSns_negRevTuple_iff]; tauto

end Periodic3Interactions

end Papers.arxiv_2602_04433
