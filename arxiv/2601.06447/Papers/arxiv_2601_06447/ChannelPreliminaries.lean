module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Ryabko, "Error correction methods
   based on two-faced processes", arXiv:2601.06447 (v1), https://arxiv.org/abs/2601.06447.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06447.ErasureChannel

/-!
# Channel Marginal Laws and Shift-Register Bijection Preliminaries

This module proves the cylinder-set marginal identities for product Bernoulli distributions
$B(q)^n$ and the shift-register state-bijection properties of the two-faced encoder $\phi_{l,w}$
required for the bit-error-rate analyses of both $Code_{EC}$ (Theorem 2, Section 3.A) and
$Code_{BSC}$ (Theorem 3, Section 3.B) in Boris Ryabko, *"Error correction methods based on
two-faced processes"* (`arXiv:2601.06447v1`):

1. **Product Bernoulli cylinder-set and subword marginal laws** (`sum_bernoulliWordProb_cylinder`,
   `sum_bernoulliWordProb_subwordWindow_eq`, `sum_bernoulliWordProb_subwordWindow`):
   For any disjoint subsets $S_0, S_1 \subseteq \text{Fin } n$, the probability under
   `bernoulliWordProb q` that $e_m = \text{false}$ on $S_0$ and $e_m = \text{true}$ on $S_1$ is
   $q^{|S_0|}(1-q)^{|S_1|}$. In particular, every $(l+1)$-letter window
   `subwordWindow x i hi` of $x \sim B(p)^n$ has marginal law $B(p)^{l+1}$.
2. **Shift-register state bijection and prefix averaging** (`phiStateStep`,
   `historyWindow_phi_bijective`, `avg_phi_bit_over_prefix`):
   For any fixed source word $x \in \{0, 1\}^n$ and position $i \in \text{Fin } n$, the map
   $w \in \{0, 1\}^l \mapsto \text{historyWindow } w \, (\phi_{l,w}(x)) \, i \in \{0, 1\}^l$ is a
   bijection, and for $l > 0$ the encoded symbol $\phi_{l,w}(x)_i$ is uniformly distributed over
   $\{0, 1\}$ as $w$ varies uniformly over $\{0, 1\}^l$.
3. **Neighborhood window finset and intact-window statistic $\nu'_i$** (`ecNeighborFinset`,
   `card_ecNeighborFinset_le`, `ecWindowIntact_ecTransmit_eq_true_iff`,
   `ecNuPrime_ecTransmit_phi`):
   Characterizes intact decoding windows in terms of the $2l$-element punctured neighborhood
   `ecNeighborFinset l i` and evaluates `ecNuPrime` on intact windows.
4. **Option-ii ML decoding error weights and sharp minority-tail bound** (`ecOption2Weight`,
   `ecOption2ErrorProb`, `ecOption2ErrorProb_le_half`, `ecOption2ErrorProb_le_sharp`):
   Defines the prefix-averaged option-ii bit-error probability and proves both its $1/2$ upper bound
   and its sharp minority-tail binomial bound.
-/

@[expose] public section

namespace Papers.arxiv_2601_06447

open Filter Finset Real
open scoped BigOperators Topology

/-! ### Cylinder-Set Marginal Laws and Shift-Register Bijection -/

/-- Exact cylinder-set probability under the product Bernoulli law `bernoulliWordProb q`: for any
disjoint subsets $S_0, S_1 \subseteq \text{Fin } n$, the probability that $e_m = \text{false}$ on
$S_0$ and $e_m = \text{true}$ on $S_1$ is $q^{|S_0|} (1 - q)^{|S_1|}$. -/
theorem sum_bernoulliWordProb_cylinder {n : ℕ} (q : ℝ) (S₀ S₁ : Finset (Fin n))
    (hdisj : Disjoint S₀ S₁) :
    (∑ e : Fin n → Bool,
      if (∀ m ∈ S₀, e m = false) ∧ (∀ m ∈ S₁, e m = true) then
        bernoulliWordProb q e
      else 0) =
      q ^ S₀.card * (1 - q) ^ S₁.card := by
  let factor (m : Fin n) (b : Bool) : ℝ :=
    if m ∈ S₀ then (if b = false then bernoulliBitProb q b else 0)
    else if m ∈ S₁ then (if b = true then bernoulliBitProb q b else 0)
    else bernoulliBitProb q b
  have hprod : ∀ e : Fin n → Bool,
      (if (∀ m ∈ S₀, e m = false) ∧ (∀ m ∈ S₁, e m = true) then
        bernoulliWordProb q e
      else 0) = ∏ m : Fin n, factor m (e m) := by
    intro e
    by_cases h : (∀ m ∈ S₀, e m = false) ∧ (∀ m ∈ S₁, e m = true)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim, bernoulliWordProb_def]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      dsimp [factor]
      by_cases hm0 : m ∈ S₀
      · simp [hm0, h.1 m hm0]
      · by_cases hm1 : m ∈ S₁
        · simp [hm0, hm1, h.2 m hm1]
        · simp [hm0, hm1]
    · rw [ite_eq_right_iff.mpr fun hyes ↦ (h hyes).elim]
      symm
      rw [Finset.prod_eq_zero_iff]
      by_cases h0 : ∀ m ∈ S₀, e m = false
      · have h1 : ¬∀ m ∈ S₁, e m = true := fun h1 ↦ h ⟨h0, h1⟩
        push Not at h1
        rcases h1 with ⟨m, hm1, hem⟩
        have hm0 : m ∉ S₀ := Finset.disjoint_right.mp hdisj hm1
        refine ⟨m, Finset.mem_univ m, ?_⟩
        dsimp [factor]
        simp [hm0, hm1, hem]
      · push Not at h0
        rcases h0 with ⟨m, hm0, hem⟩
        refine ⟨m, Finset.mem_univ m, ?_⟩
        dsimp [factor]
        simp [hm0, hem]
  simp_rw [hprod, ← Fintype.prod_sum]
  have hsum_m : ∀ m : Fin n, (∑ b : Bool, factor m b) =
      if m ∈ S₀ then q else if m ∈ S₁ then 1 - q else 1 := by
    intro m
    dsimp [factor]
    by_cases hm0 : m ∈ S₀
    · simp [hm0, bernoulliBitProb_def]
    · by_cases hm1 : m ∈ S₁
      · simp [hm0, hm1, bernoulliBitProb_def]
      · simp [hm0, hm1, bernoulliBitProb_def]
  simp_rw [hsum_m]
  have hsplit1 : (Finset.univ : Finset (Fin n)) = S₀ ∪ (Finset.univ \ S₀) := by
    ext m; simp
  have hdisj1 : Disjoint S₀ (Finset.univ \ S₀) := disjoint_sdiff_self_right
  conv_lhs => rw [hsplit1]
  rw [Finset.prod_union hdisj1]
  have hprod0 :
      (∏ m ∈ S₀, if m ∈ S₀ then q else if m ∈ S₁ then 1 - q else 1) = q ^ S₀.card := by
    calc
      (∏ m ∈ S₀, if m ∈ S₀ then q else if m ∈ S₁ then 1 - q else 1) = ∏ _m ∈ S₀, q := by
        refine Finset.prod_congr rfl fun m hm ↦ by simp [hm]
      _ = q ^ S₀.card := Finset.prod_const q
  have hsub1 : S₁ ⊆ Finset.univ \ S₀ := by
    intro m hm1
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ m, Finset.disjoint_right.mp hdisj hm1⟩
  have hsplit2 : Finset.univ \ S₀ = S₁ ∪ ((Finset.univ \ S₀) \ S₁) := by
    ext m
    rw [Finset.mem_union, Finset.mem_sdiff]
    by_cases hm1 : m ∈ S₁
    · have hm0 : m ∉ S₀ := Finset.disjoint_right.mp hdisj hm1
      simp [hm1, hm0]
    · simp [hm1]
  have hdisj2 : Disjoint S₁ ((Finset.univ \ S₀) \ S₁) := disjoint_sdiff_self_right
  rw [hprod0, hsplit2, Finset.prod_union hdisj2]
  have hprod1 :
      (∏ m ∈ S₁, if m ∈ S₀ then q else if m ∈ S₁ then 1 - q else 1) = (1 - q) ^ S₁.card := by
    calc
      (∏ m ∈ S₁, if m ∈ S₀ then q else if m ∈ S₁ then 1 - q else 1) = ∏ _m ∈ S₁, (1 - q) := by
        refine Finset.prod_congr rfl fun m hm1 ↦ ?_
        have hm0 : m ∉ S₀ := Finset.disjoint_right.mp hdisj hm1
        simp [hm0, hm1]
      _ = (1 - q) ^ S₁.card := Finset.prod_const (1 - q)
  have hprod_rest :
      (∏ m ∈ (Finset.univ \ S₀) \ S₁,
        if m ∈ S₀ then q else if m ∈ S₁ then 1 - q else 1) = 1 := by
    refine Finset.prod_eq_one fun m hm ↦ ?_
    simp only [Finset.mem_sdiff] at hm
    simp [hm.1.2, hm.2]
  rw [hprod1, hprod_rest, mul_one]

/-- The marginal distribution of any $(l+1)$-letter subword `subwordWindow x i hi` under
$x \sim B(p)^n$ is $B(p)^{l+1}$. -/
theorem sum_bernoulliWordProb_subwordWindow_eq {l n : ℕ} (p : ℝ) (i : ℕ) (hi : i + l < n)
    (u₀ : Fin (l + 1) → Bool) :
    (∑ x : Fin n → Bool,
      if subwordWindow x i hi = u₀ then bernoulliWordProb p x else 0) =
      bernoulliWordProb p u₀ := by
  let emb : Fin (l + 1) ↪ Fin n :=
    ⟨fun k ↦ ⟨i + k.1, by omega⟩, fun k₁ k₂ h ↦ by
      ext
      have : i + k₁.1 = i + k₂.1 := congrArg Fin.val h
      omega⟩
  let S₀ : Finset (Fin n) := (Finset.univ.filter fun k : Fin (l + 1) ↦ u₀ k = false).map emb
  let S₁ : Finset (Fin n) := (Finset.univ.filter fun k : Fin (l + 1) ↦ u₀ k = true).map emb
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_map]
    rw [Finset.disjoint_filter]
    intro k _ h0 h1
    rw [h0] at h1
    exact Bool.false_ne_true h1
  have hiff : ∀ x : Fin n → Bool,
      subwordWindow x i hi = u₀ ↔ (∀ m ∈ S₀, x m = false) ∧ (∀ m ∈ S₁, x m = true) := by
    intro x
    constructor
    · intro h
      subst h
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨k, hk0, rfl⟩
        exact hk0
      · simp only [S₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨k, hk1, rfl⟩
        exact hk1
    · rintro ⟨h0, h1⟩
      ext k
      cases hval : u₀ k
      · have hm : emb k ∈ S₀ := by
          simp [S₀, hval]
        exact h0 (emb k) hm
      · have hm : emb k ∈ S₁ := by
          simp [S₁, hval]
        exact h1 (emb k) hm
  simp_rw [hiff]
  rw [sum_bernoulliWordProb_cylinder p S₀ S₁ hdisj, bernoulliWordProb_eq_pow_countBit]
  simp [S₀, S₁, countBit_def]

/-- Expectation of any function $f(x_i, \dots, x_{i+l})$ of an $(l+1)$-subword under
$x \sim B(p)^n$ reduces to its expectation under $u \sim B(p)^{l+1}$. -/
theorem sum_bernoulliWordProb_subwordWindow {l n : ℕ} (p : ℝ) (i : ℕ) (hi : i + l < n)
    (f : (Fin (l + 1) → Bool) → ℝ) :
    (∑ x : Fin n → Bool, bernoulliWordProb p x * f (subwordWindow x i hi)) =
      ∑ u : Fin (l + 1) → Bool, bernoulliWordProb p u * f u := by
  have hfib :
      (∑ x : Fin n → Bool, bernoulliWordProb p x * f (subwordWindow x i hi)) =
        ∑ u : Fin (l + 1) → Bool,
          ∑ x : Fin n → Bool,
            if subwordWindow x i hi = u then bernoulliWordProb p x * f u else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (subwordWindow x i hi)
      (fun u ↦ bernoulliWordProb p x * f u)]
    simp
  rw [hfib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmul :
      (∑ x : Fin n → Bool,
        if subwordWindow x i hi = u then bernoulliWordProb p x * f u else 0) =
      (∑ x : Fin n → Bool,
        if subwordWindow x i hi = u then bernoulliWordProb p x else 0) * f u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  rw [hmul, sum_bernoulliWordProb_subwordWindow_eq p i hi u]

/-- Single-step shift-register state transition on $l$-bit histories $(u_0, \dots, u_{l-1})$
induced by an input bit $b \in \{0, 1\}$. -/
def phiStateStep {l : ℕ} (b : Bool) (u : Fin l → Bool) (j : Fin l) : Bool :=
  if h : j.1 + 1 < l then u ⟨j.1 + 1, h⟩
  else if Even (onesSum u) then b else !b

private lemma phiStateStep_bijective {l : ℕ} (b : Bool) :
    Function.Bijective (phiStateStep (l := l) b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro u₁ u₂ heq
  ext j
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hl : 0 < l := by have := j.2; omega
    have hrest : ∀ m : Fin l, m.1 ≠ 0 → u₁ m = u₂ m := by
      intro m hm
      have hlt : (m.1 - 1) + 1 < l := by omega
      have hstep := congrFun heq ⟨m.1 - 1, by omega⟩
      unfold phiStateStep at hstep
      simp only [hlt, ↓reduceDIte] at hstep
      have hidx : (⟨m.1 - 1 + 1, hlt⟩ : Fin l) = m := by
        ext
        change m.1 - 1 + 1 = m.1
        omega
      rwa [hidx] at hstep
    have hlast := congrFun heq ⟨l - 1, by omega⟩
    unfold phiStateStep at hlast
    have hnot : ¬(l - 1 + 1 < l) := by omega
    simp only [hnot, ↓reduceDIte] at hlast
    have heven_iff : Even (onesSum u₁) ↔ Even (onesSum u₂) := by
      by_cases he1 : Even (onesSum u₁) <;> by_cases he2 : Even (onesSum u₂)
      · simp [he1, he2]
      · simp [he1, he2] at hlast
      · simp [he1, he2] at hlast
      · simp [he1, he2]
    let j₀ : Fin l := ⟨0, hl⟩
    have hj_eq : j = j₀ := by ext; exact hj0
    rw [hj_eq]
    by_contra hne
    rw [onesSum_def, onesSum_def] at heven_iff
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at heven_iff
    have hsum_eq :
        (∑ m ∈ Finset.univ.erase j₀, if u₁ m then 1 else 0) =
        (∑ m ∈ Finset.univ.erase j₀, if u₂ m then 1 else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_ne : m.1 ≠ 0 := by
        have : m ≠ j₀ := Finset.ne_of_mem_erase hm
        intro h0
        apply this
        ext
        exact h0
      rw [hrest m hm_ne]
    rw [hsum_eq] at heven_iff
    set S := ∑ m ∈ Finset.univ.erase j₀, if u₂ m then 1 else 0
    have hne' : u₁ j₀ = !(u₂ j₀) := by
      revert hne
      cases u₁ j₀ <;> cases u₂ j₀ <;> simp
    rw [hne'] at heven_iff
    cases hval : u₂ j₀
    · rw [hval] at heven_iff
      dsimp at heven_iff
      rw [zero_add, add_comm (1 : ℕ) S, Nat.even_add_one] at heven_iff
      exact not_iff_self heven_iff
    · rw [hval] at heven_iff
      dsimp at heven_iff
      rw [zero_add, add_comm (1 : ℕ) S, Nat.even_add_one] at heven_iff
      exact not_iff_self heven_iff.symm
  · have hlt : (j.1 - 1) + 1 < l := by omega
    have hstep := congrFun heq ⟨j.1 - 1, by omega⟩
    unfold phiStateStep at hstep
    simp only [hlt, ↓reduceDIte] at hstep
    have hidx : (⟨j.1 - 1 + 1, hlt⟩ : Fin l) = j := by
      ext
      change j.1 - 1 + 1 = j.1
      omega
    rwa [hidx] at hstep

/-- For any fixed input sequence $x \in \{0, 1\}^n$ and position $i \in \text{Fin } n$, the map
$w \in \{0, 1\}^l \mapsto \text{historyWindow } w \, (\phi_{l,w}(x)) \, i \in \{0, 1\}^l$ is a
bijection. -/
theorem historyWindow_phi_bijective {l n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    Function.Bijective (fun w : Fin l → Bool ↦ historyWindow w (phi w x) i) := by
  have hgen : ∀ (t : ℕ) (ht : t < n),
      Function.Bijective (fun w : Fin l → Bool ↦ historyWindow w (phi w x) ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have heq : (fun w : Fin l → Bool ↦ historyWindow w (phi w x) ⟨0, ht⟩) = id := by
        ext w j
        simp [historyWindow_def, j.2]
      rw [heq]
      exact Function.bijective_id
    | succ t ih =>
      intro ht
      have ht' : t < n := by omega
      have hstep :
          (fun w : Fin l → Bool ↦ historyWindow w (phi w x) ⟨t + 1, ht⟩) =
            phiStateStep (x ⟨t, ht'⟩) ∘
              (fun w : Fin l → Bool ↦ historyWindow w (phi w x) ⟨t, ht'⟩) := by
        ext w j
        simp only [Function.comp_apply, phiStateStep]
        by_cases hj : j.1 + 1 < l
        · simp only [hj, ↓reduceDIte, historyWindow_def]
          congr 1
          omega
        · simp only [hj, ↓reduceDIte]
          change extendWithPrefix w (phi w x) (t + 1 + j.1) = _
          have hjeq : t + 1 + j.1 = l + (⟨t, ht'⟩ : Fin n).1 := by
            change t + 1 + j.1 = l + t
            omega
          rw [hjeq, extendWithPrefix_add w (phi w x) ⟨t, ht'⟩, phi_apply,
            onesSum_historyWindow]
      rw [hstep]
      exact (phiStateStep_bijective (x ⟨t, ht'⟩)).comp (ih ht')
  exact hgen i.1 i.2

/-- Flipping the first bit of an $l$-bit word ($l > 0$) is a bijection on $\{0, 1\}^l$ that flips
the parity of `onesSum`. -/
private lemma sum_ite_even_onesSum {l : ℕ} (hl : 0 < l) (a b : ℝ) :
    (∑ u : Fin l → Bool, if Even (onesSum u) then a else b) =
      (2 : ℝ) ^ (l - 1) * (a + b) := by
  let j₀ : Fin l := ⟨0, hl⟩
  let flip0 : (Fin l → Bool) ≃ (Fin l → Bool) :=
    { toFun := fun u j ↦ if j = j₀ then !(u j) else u j
      invFun := fun u j ↦ if j = j₀ then !(u j) else u j
      left_inv := fun u ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj]
      right_inv := fun u ↦ by ext j; by_cases hj : j = j₀ <;> simp [hj] }
  have hparity : ∀ u : Fin l → Bool, Even (onesSum (flip0 u)) ↔ ¬Even (onesSum u) := by
    intro u
    rw [onesSum_def, onesSum_def]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest :
        (∑ j ∈ Finset.univ.erase j₀, if flip0 u j then 1 else 0) =
        (∑ j ∈ Finset.univ.erase j₀, if u j then 1 else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [flip0, hne]
    rw [hrest]
    set S := ∑ j ∈ Finset.univ.erase j₀, if u j then 1 else 0
    have hj₀ : flip0 u j₀ = !(u j₀) := by simp [flip0]
    rw [hj₀]
    cases u j₀ <;> simp [add_comm (1 : ℕ) S, Nat.even_add_one]
  have hflip_sum :
       (∑ u : Fin l → Bool, if Even (onesSum u) then a else b) =
       (∑ u : Fin l → Bool, if Even (onesSum u) then b else a) := by
    rw [← Equiv.sum_comp flip0]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases he : Even (onesSum u)
    · have hnot : ¬Even (onesSum (flip0 u)) := by rw [hparity]; exact not_not.mpr he
      simp [he, hnot]
    · have he' : Even (onesSum (flip0 u)) := (hparity u).mpr he
      simp [he, he']
  have hadd :
      (∑ u : Fin l → Bool, if Even (onesSum u) then a else b) +
      (∑ u : Fin l → Bool, if Even (onesSum u) then b else a) =
      (2 : ℝ) ^ l * (a + b) := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ u : Fin l → Bool,
        (if Even (onesSum u) then a else b) + (if Even (onesSum u) then b else a) = a + b := by
      intro u
      split_ifs <;> ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  rw [hpow] at hadd
  linarith

/-- For any fixed input sequence $x \in \{0, 1\}^n$, position $i \in \text{Fin } n$, and $l > 0$,
averaging a function of $\phi_{l,w}(x)_i \in \{0, 1\}$ over all $2^l$ prefixes $w \in \{0, 1\}^l$
gives $\frac{1}{2}(f(\text{true}) + f(\text{false}))$. -/
theorem avg_phi_bit_over_prefix {l n : ℕ} (hl : 0 < l) (x : Fin n → Bool) (i : Fin n)
    (f : Bool → ℝ) :
    (2 : ℝ) ^ (-(l : ℤ)) * (∑ w : Fin l → Bool, f (phi w x i)) =
      (f true + f false) / 2 := by
  have hphi : ∀ w : Fin l → Bool,
      f (phi w x i) =
        if Even (onesSum (historyWindow w (phi w x) i)) then f (x i) else f (!(x i)) := by
    intro w
    rw [phi_apply, ← onesSum_historyWindow]
    split_ifs <;> rfl
  simp_rw [hphi]
  have hbij :
      (∑ w : Fin l → Bool,
        if Even (onesSum (historyWindow w (phi w x) i)) then f (x i) else f (!(x i))) =
      ∑ u : Fin l → Bool, if Even (onesSum u) then f (x i) else f (!(x i)) :=
    Fintype.sum_bijective _ (historyWindow_phi_bijective x i) _ _ (fun _ ↦ rfl)
  rw [hbij, sum_ite_even_onesSum hl]
  have hpow : (2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (l - 1) = 1 / 2 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -(l : ℤ) + ((l - 1 : ℕ) : ℤ) = -1 := by omega
    rw [hexp, zpow_neg_one]
    ring
  calc
    (2 : ℝ) ^ (-(l : ℤ)) * ((2 : ℝ) ^ (l - 1) * (f (x i) + f (!(x i)))) =
        ((2 : ℝ) ^ (-(l : ℤ)) * (2 : ℝ) ^ (l - 1)) * (f (x i) + f (!(x i))) := by ring
    _ = (1 / 2) * (f (x i) + f (!(x i))) := by rw [hpow]
    _ = (f true + f false) / 2 := by cases x i <;> simp <;> ring

/-! ### Mask-Only Window Intactness and Exact Evaluation of $\nu'$ -/

/-- Set of neighbor indices in $\text{Fin } n \setminus \{i\}$ whose non-erasure is checked by
`ecWindowIntact` at position $i \in \text{Fin } n$: left neighbors $i - l \le m < i$ (from the
transmitted word) and right neighbors $i < m \le i + l$. -/
def ecNeighborFinset (l : ℕ) {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun m : Fin n ↦
    i.1 ≤ l + m.1 ∧ m.1 ≤ i.1 + l ∧ m ≠ i

lemma ecNeighborFinset_def (l : ℕ) {n : ℕ} (i : Fin n) :
    ecNeighborFinset l i =
      Finset.univ.filter fun m : Fin n ↦ i.1 ≤ l + m.1 ∧ m.1 ≤ i.1 + l ∧ m ≠ i := rfl

lemma notMem_ecNeighborFinset_self (l : ℕ) {n : ℕ} (i : Fin n) :
    i ∉ ecNeighborFinset l i := by
  simp [ecNeighborFinset]

lemma disjoint_ecNeighborFinset_singleton (l : ℕ) {n : ℕ} (i : Fin n) :
    Disjoint (ecNeighborFinset l i) {i} :=
  Finset.disjoint_singleton_right.mpr (notMem_ecNeighborFinset_self l i)

lemma mem_ecNeighborFinset_of_bounds {l n : ℕ} (i : Fin n) (idx : ℕ) (h : idx < n)
    (h1 : i.1 ≤ l + idx) (h2 : idx ≤ i.1 + l) (hne : idx ≠ i.1) :
    (⟨idx, h⟩ : Fin n) ∈ ecNeighborFinset l i := by
  simp only [ecNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h1, h2, fun heq ↦ hne (congrArg Fin.val heq)⟩

/-- The punctured window `ecNeighborFinset l i` around $i$ contains at most $2l$ coordinates in
$\text{Fin } n$. -/
lemma card_ecNeighborFinset_le (l : ℕ) {n : ℕ} (i : Fin n) (hi : i.1 + l < n) :
    (ecNeighborFinset l i).card ≤ 2 * l := by
  let leftMap : Fin l → Fin n := fun j ↦
    if h : l ≤ i.1 + j.1 then ⟨i.1 + j.1 - l, by omega⟩ else i
  let rightMap : Fin l → Fin n := fun j ↦ ⟨i.1 + 1 + j.1, by omega⟩
  have hsub : ecNeighborFinset l i ⊆
      Finset.univ.image leftMap ∪ Finset.univ.image rightMap := by
    intro m hm
    simp only [ecNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨hleft, hright, hne⟩
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · left
      refine ⟨⟨l + m.1 - i.1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hcond : l ≤ i.1 + (l + m.1 - i.1) := by omega
      dsimp [leftMap]; simp only [hcond, ↓reduceDIte]; ext; dsimp; omega
    · right
      refine ⟨⟨m.1 - i.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp [rightMap]; ext; dsimp; omega
  calc
    (ecNeighborFinset l i).card ≤
        (Finset.univ.image leftMap ∪ Finset.univ.image rightMap).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ.image leftMap).card + (Finset.univ.image rightMap).card :=
      Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin l)).card + (Finset.univ : Finset (Fin l)).card :=
      add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * l := by simp [two_mul]

/-- `ecWindowIntact w (ecTransmit v e) i` depends only on the erasure mask $e$ and position $i$:
it holds iff $i + l < n$ and `e m = false` for all $m \in \text{ecNeighborFinset } l \, i$. -/
theorem ecWindowIntact_ecTransmit_eq_true_iff {l n : ℕ} (w : Fin l → Bool) (v e : Fin n → Bool)
    (i : Fin n) :
    ecWindowIntact w (ecTransmit v e) i = true ↔
      i.1 + l < n ∧ ∀ m ∈ ecNeighborFinset l i, e m = false := by
  rw [ecWindowIntact_def]
  simp only [Bool.and_eq_true, decide_eq_true_iff, and_assoc]
  constructor
  · rintro ⟨hi, hleft, hright⟩
    refine ⟨hi, fun m hm ↦ ?_⟩
    simp only [ecNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨h1, h2, hne⟩
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · let j : Fin l := ⟨l + m.1 - i.1, by omega⟩
      have hj := hleft j
      have hge : ¬(i.1 + j.1 < l) := by dsimp [j]; omega
      have hsub : i.1 + j.1 - l < n := by dsimp [j]; omega
      rw [extendReceivedEC_def] at hj
      simp only [hge, ↓reduceDIte, hsub] at hj
      have hidx : (⟨i.1 + j.1 - l, hsub⟩ : Fin n) = m := by ext; dsimp [j]; omega
      rw [hidx, ecTransmit_def] at hj
      cases hval : e m <;> simp_all
    · let j : Fin l := ⟨m.1 - i.1 - 1, by omega⟩
      have hj := hright j
      have hlt' : i.1 + 1 + j.1 < n := by dsimp [j]; omega
      simp only [hlt', ↓reduceDIte] at hj
      have hidx : (⟨i.1 + 1 + j.1, hlt'⟩ : Fin n) = m := by ext; dsimp [j]; omega
      rw [hidx, ecTransmit_def] at hj
      cases hval : e m <;> simp_all
  · rintro ⟨hi, hmask⟩
    refine ⟨hi, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [extendReceivedEC_def]
      by_cases hlt : i.1 + j.1 < l
      · simp [hlt]
      · have hsub : i.1 + j.1 - l < n := by omega
        simp only [hlt, ↓reduceDIte, hsub]
        have hem := hmask ⟨i.1 + j.1 - l, hsub⟩
          (mem_ecNeighborFinset_of_bounds i _ hsub (by omega) (by omega) (by omega))
        rw [ecTransmit_def]; simp [hem]
    · have hlt : i.1 + 1 + j.1 < n := by omega
      simp only [hlt, ↓reduceDIte]
      have hem := hmask ⟨i.1 + 1 + j.1, hlt⟩
        (mem_ecNeighborFinset_of_bounds i _ hlt (by omega) (by omega) (by omega))
      rw [ecTransmit_def]; simp [hem]

/-- When `ecWindowIntact w (ecTransmit (phi w x) e) i = true` (with $hi : i + l < n$), the decoded
zero-count statistic `ecNuPrime` equals the number of zeros in $(x_i, \dots, x_{i+l})$ if
$\phi_{l,w}(x)_i = 1$, and $(l + 1)$ minus that number if $\phi_{l,w}(x)_i = 0$. -/
theorem ecNuPrime_ecTransmit_phi {l n : ℕ} (w : Fin l → Bool) (x e : Fin n → Bool) (i : Fin n)
    (hintact : ecWindowIntact w (ecTransmit (phi w x) e) i = true) :
    have hi : i.1 + l < n := ((ecWindowIntact_ecTransmit_eq_true_iff w (phi w x) e i).mp hintact).1
    ecNuPrime w (ecTransmit (phi w x) e) i =
      if phi w x i then
        countBit false (subwordWindow x i.1 hi)
      else
        (l + 1) - countBit false (subwordWindow x i.1 hi) := by
  rcases (ecWindowIntact_ecTransmit_eq_true_iff w (phi w x) e i).mp hintact with ⟨hi, hmask⟩
  have hhist : ecHistoryWindow w (ecTransmit (phi w x) e) i = historyWindow w (phi w x) i := by
    ext j
    rw [ecHistoryWindow_def, historyWindow_def, extendReceivedEC_def, extendWithPrefix_def]
    by_cases hlt : i.1 + j.1 < l
    · simp [hlt]
    · have hsub : i.1 + j.1 - l < n := by omega
      simp only [hlt, ↓reduceDIte, hsub]
      have hem := hmask ⟨i.1 + j.1 - l, hsub⟩
        (mem_ecNeighborFinset_of_bounds i _ hsub (by omega) (by omega) (by omega))
      rw [ecTransmit_def]; simp [hem]
  have hpsi_sub :
      psi (historyWindow w (phi w x) i) (subwordWindow (phi w x) i.1 hi) =
        subwordWindow x i.1 hi := by
    ext k
    have hstep := psi_subwordWindow w (phi w x) i.1 hi k
    have hfin : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
    rw [hfin] at hstep
    rw [hstep, psi_phi]; rfl
  have hnu_sub :
      nuCount false (historyWindow w (phi w x) i) (subwordWindow (phi w x) i.1 hi) =
        countBit false (subwordWindow x i.1 hi) := by
    rw [nuCount_def, hpsi_sub]
  rw [ecNuPrime_def, hhist]
  cases hbit : phi w x i
  · have hcand :
        ecCandidateSubword l (ecTransmit (phi w x) e) i =
          flipFirstBit (subwordWindow (phi w x) i.1 hi) := by
      ext k
      rw [ecCandidateSubword_def, flipFirstBit_def, subwordWindow_def]
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp only [hk0, ↓reduceIte]
        have hfin : (⟨i.1 + 0, by omega⟩ : Fin n) = i := by ext; simp
        rw [hfin, hbit]; rfl
      · have hk_ne : k.1 ≠ 0 := by omega
        have hlt : i.1 + k.1 < n := by omega
        simp only [hk_ne, ↓reduceIte, hlt, ↓reduceDIte]
        have hem := hmask ⟨i.1 + k.1, hlt⟩
          (mem_ecNeighborFinset_of_bounds i _ hlt (by omega) (by omega) (by omega))
        rw [ecTransmit_def]; simp [hem]
    rw [hcand, nuCount_false_flipFirstBit, hnu_sub]; simp
  · have hcand :
        ecCandidateSubword l (ecTransmit (phi w x) e) i =
          subwordWindow (phi w x) i.1 hi := by
      ext k
      rw [ecCandidateSubword_def, subwordWindow_def]
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp only [hk0, ↓reduceIte]
        have hfin : (⟨i.1 + 0, by omega⟩ : Fin n) = i := by ext; simp
        rw [hfin, hbit]
      · have hk_ne : k.1 ≠ 0 := by omega
        have hlt : i.1 + k.1 < n := by omega
        simp only [hk_ne, ↓reduceIte, hlt, ↓reduceDIte]
        have hem := hmask ⟨i.1 + k.1, hlt⟩
          (mem_ecNeighborFinset_of_bounds i _ hlt (by omega) (by omega) (by omega))
        rw [ecTransmit_def]; simp [hem]
    rw [hcand, hnu_sub]; simp

/-! ### Option-ii ML Decoding Error Probability Bounds -/

/-- Prefix-averaged option-ii error weight for a window with $k$ zeros (`false`). -/
noncomputable def ecOption2Weight (p : ℝ) (l k : ℕ) : ℝ :=
  ((if ecMLBit p l k ≠ true then (1 : ℝ) else 0) +
   (if ecMLBit p l (l + 1 - k) ≠ false then (1 : ℝ) else 0)) / 2

lemma ecOption2Weight_def (p : ℝ) (l k : ℕ) :
    ecOption2Weight p l k =
      ((if ecMLBit p l k ≠ true then (1 : ℝ) else 0) +
       (if ecMLBit p l (l + 1 - k) ≠ false then (1 : ℝ) else 0)) / 2 := rfl

/-- Exact prefix-averaged conditional bit-error probability in option ii of $Code_{EC}$. -/
noncomputable def ecOption2ErrorProb (l : ℕ) (p : ℝ) : ℝ :=
  ∑ u : Fin (l + 1) → Bool, bernoulliWordProb p u * ecOption2Weight p l (countBit false u)

lemma ecOption2ErrorProb_def (l : ℕ) (p : ℝ) :
    ecOption2ErrorProb l p =
      ∑ u : Fin (l + 1) → Bool,
        bernoulliWordProb p u * ecOption2Weight p l (countBit false u) := rfl

lemma ecOption2Weight_eq_of_le {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) {l k : ℕ}
    (hk : k ≤ l + 1) :
    ecOption2Weight p l k =
      ((if 2 * k < l + 1 then (1 : ℝ) else 0) + (if 2 * k ≤ l + 1 then (1 : ℝ) else 0)) / 2 := by
  unfold ecOption2Weight
  have h1 : (ecMLBit p l k ≠ true) ↔ 2 * k < l + 1 := by
    rw [Ne, ecMLBit_eq_true_iff hp_half hp1 hk, not_le]
  have h2 : (ecMLBit p l (l + 1 - k) ≠ false) ↔ 2 * k ≤ l + 1 := by
    rw [Ne, Bool.eq_false_iff, not_not, ecMLBit_eq_true_iff hp_half hp1 (by omega)]
    omega
  simp [h1, h2]

lemma ecOption2Weight_nonneg (p : ℝ) (l k : ℕ) : 0 ≤ ecOption2Weight p l k := by
  unfold ecOption2Weight
  positivity

lemma bernoulliWordProb_le_not_of_two_mul_le {l : ℕ} {p : ℝ}
    (hp_half : 1 / 2 < p) (hp1 : p < 1) (u : Fin (l + 1) → Bool)
    (hk : 2 * countBit false u ≤ l + 1) :
    bernoulliWordProb p u ≤ bernoulliWordProb p (fun j ↦ !(u j)) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  have hsum := countBit_false_add_countBit_true u
  rw [bernoulliWordProb_eq_pow_countBit, bernoulliWordProb_eq_pow_countBit,
    countBit_not, countBit_not, Bool.not_false, Bool.not_true]
  set k := countBit false u
  have htrue : countBit true u = l + 1 - k := by omega
  rw [htrue]
  have hsplit : l + 1 - k = k + (l + 1 - 2 * k) := by omega
  have hpow : (1 - p) ^ (l + 1 - 2 * k) ≤ p ^ (l + 1 - 2 * k) :=
    pow_le_pow_left₀ hq hqp _
  have hbase : 0 ≤ p ^ k * (1 - p) ^ k :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hq _)
  calc
    p ^ k * (1 - p) ^ (l + 1 - k) = (p ^ k * (1 - p) ^ k) * (1 - p) ^ (l + 1 - 2 * k) := by
      rw [hsplit, pow_add]; ring
    _ ≤ (p ^ k * (1 - p) ^ k) * p ^ (l + 1 - 2 * k) :=
      mul_le_mul_of_nonneg_left hpow hbase
    _ = p ^ (l + 1 - k) * (1 - p) ^ k := by
      rw [hsplit, pow_add]; ring

/-- The option-ii ML decoding rule has average error probability at most $1/2$. -/
theorem ecOption2ErrorProb_le_half {l : ℕ} {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    ecOption2ErrorProb l p ≤ 1 / 2 := by
  let complEquiv : (Fin (l + 1) → Bool) ≃ (Fin (l + 1) → Bool) :=
    { toFun := fun u j ↦ !(u j)
      invFun := fun u j ↦ !(u j)
      left_inv := fun u ↦ by ext j; simp
      right_inv := fun u ↦ by ext j; simp }
  have hpair : ∀ u : Fin (l + 1) → Bool,
      bernoulliWordProb p u * ecOption2Weight p l (countBit false u) +
      bernoulliWordProb p (complEquiv u) * ecOption2Weight p l (countBit false (complEquiv u)) ≤
      (bernoulliWordProb p u + bernoulliWordProb p (complEquiv u)) / 2 := by
    intro u
    have hsum := countBit_false_add_countBit_true u
    have hk_le : countBit false u ≤ l + 1 := by omega
    have hcompl_k : countBit false (complEquiv u) = l + 1 - countBit false u := by
      change countBit false (fun j ↦ !(u j)) = l + 1 - countBit false u
      rw [countBit_not, Bool.not_false]; omega
    rw [hcompl_k, ecOption2Weight_eq_of_le hp_half hp1 hk_le,
      ecOption2Weight_eq_of_le hp_half hp1 (by omega)]
    set k := countBit false u
    rcases lt_trichotomy (2 * k) (l + 1) with hlt | heq | hgt
    · have h1 : ¬(2 * (l + 1 - k) < l + 1) := by omega
      have h2 : ¬(2 * (l + 1 - k) ≤ l + 1) := by omega
      have hle : 2 * k ≤ l + 1 := by omega
      have hprob := bernoulliWordProb_le_not_of_two_mul_le hp_half hp1 u hle
      change bernoulliWordProb p u ≤ bernoulliWordProb p (complEquiv u) at hprob
      simp only [hlt, hle, h1, h2, ↓reduceIte]
      linarith
    · have h1 : ¬(2 * k < l + 1) := by omega
      have h2 : 2 * k ≤ l + 1 := by omega
      have h3 : ¬(2 * (l + 1 - k) < l + 1) := by omega
      have h4 : 2 * (l + 1 - k) ≤ l + 1 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      linarith
    · have h1 : ¬(2 * k < l + 1) := by omega
      have h2 : ¬(2 * k ≤ l + 1) := by omega
      have h3 : 2 * (l + 1 - k) < l + 1 := by omega
      have h4 : 2 * (l + 1 - k) ≤ l + 1 := by omega
      have hprob := bernoulliWordProb_le_not_of_two_mul_le hp_half hp1 (complEquiv u)
        (by rw [hcompl_k]; exact h4)
      have hinv : (fun j ↦ !(complEquiv u j)) = u := by ext j; simp [complEquiv]
      rw [hinv] at hprob
      simp only [h1, h2, h3, h4, ↓reduceIte]
      linarith
  have hsum_pair := Finset.sum_le_sum (s := Finset.univ) (fun u _ ↦ hpair u)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at hsum_pair
  have hcomp1 :
      (∑ u : Fin (l + 1) → Bool,
        bernoulliWordProb p (complEquiv u) *
          ecOption2Weight p l (countBit false (complEquiv u))) =
      ecOption2ErrorProb l p :=
    Equiv.sum_comp complEquiv
      (fun u ↦ bernoulliWordProb p u * ecOption2Weight p l (countBit false u))
  have hcomp2 :
      (∑ u : Fin (l + 1) → Bool, bernoulliWordProb p (complEquiv u)) = 1 := by
    rw [Equiv.sum_comp complEquiv, sum_bernoulliWordProb]
  rw [hcomp1, hcomp2, sum_bernoulliWordProb] at hsum_pair
  unfold ecOption2ErrorProb at hsum_pair ⊢
  linarith

/-- Sharp minority-tail bound on `ecOption2ErrorProb l p`. -/
theorem ecOption2ErrorProb_le_sharp {l : ℕ} {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    ecOption2ErrorProb l p ≤
      ∑ i ∈ Finset.Iic ((l + 1) / 2),
        (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i) := by
  have hpt : ∀ u : Fin (l + 1) → Bool,
      bernoulliWordProb p u * ecOption2Weight p l (countBit false u) ≤
        if countBit false u ∈ Finset.Iic ((l + 1) / 2) then bernoulliWordProb p u else 0 := by
    intro u
    have hsum := countBit_false_add_countBit_true u
    have hprob : 0 ≤ bernoulliWordProb p u := by
      rw [bernoulliWordProb_eq_pow_countBit]; positivity
    rw [ecOption2Weight_eq_of_le hp_half hp1 (by omega)]
    by_cases hle : countBit false u ≤ (l + 1) / 2
    · have hm : countBit false u ∈ Finset.Iic ((l + 1) / 2) := Finset.mem_Iic.mpr hle
      have h2 : 2 * countBit false u ≤ l + 1 := by omega
      by_cases h1 : 2 * countBit false u < l + 1
      · simp [hm, h1, h2]
      · simp [hm, h1, h2]; linarith
    · have hm : countBit false u ∉ Finset.Iic ((l + 1) / 2) := by
        rw [Finset.mem_Iic]; exact hle
      have h1 : ¬(2 * countBit false u < l + 1) := by omega
      have h2 : ¬(2 * countBit false u ≤ l + 1) := by omega
      simp [hm, h1, h2]
  calc
    ecOption2ErrorProb l p ≤
        ∑ u : Fin (l + 1) → Bool,
          if countBit false u ∈ Finset.Iic ((l + 1) / 2) then bernoulliWordProb p u else 0 :=
      Finset.sum_le_sum fun u _ ↦ hpt u
    _ = ∑ i ∈ (Finset.range (l + 2)).filter (· ∈ Finset.Iic ((l + 1) / 2)),
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i) :=
      sum_bernoulliWordProb_filter_countBit_false (l + 1) p (· ∈ Finset.Iic ((l + 1) / 2))
    _ = ∑ i ∈ Finset.Iic ((l + 1) / 2),
          (Nat.choose (l + 1) i : ℝ) * p ^ i * (1 - p) ^ (l + 1 - i) := by
      congr 1; ext i; simp; omega

end Papers.arxiv_2601_06447
