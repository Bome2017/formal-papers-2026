module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18232.Defs

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Cycle-Index Recurrence and Finite-Sum Convolutions for arXiv:2601.18232

This module formalizes the cycle-index recurrence, generalized rising-factorial binomial
coefficients, and explicit finite-sum convolution identities used in Appendices G, I, and J of
Zhou and Vontobel (`arXiv:2601.18232v1`), using only standard Lean axioms. The companion modules
`Papers.arxiv_2601_18232.AllOneAsymptotics` and `Papers.arxiv_2601_18232.AsymptoticsComplex`
build on these identities to establish Corollaries 2 and 4 and Appendix J.

## Main declarations

* `Papers.arxiv_2601_18232.cycleIndex_recurrence`: fundamental recurrence
  $n Z_n(z) = \sum_{k=1}^n z_k Z_{n-k}(z)$ for the symmetric-group cycle index.
* `Papers.arxiv_2601_18232.genChoose`: generalized rising-factorial binomial coefficient
  $\binom{m + r - 1}{r}$, together with recurrence and low-$m$ evaluation lemmas.
* `Papers.arxiv_2601_18232.psiFun_div_sq_factorial`,
  `Papers.arxiv_2601_18232.PsiFun_div_sq_factorial`: explicit finite-sum convolution formulas
  for $\psi_n(a, b, m, c) / (n!)^2$ and $\Psi_n(a, b, m) / (n!)^2$.
* `Papers.arxiv_2601_18232.sum_pow_mul_pow_sub`,
  `Papers.arxiv_2601_18232.sum_add_one_mul_pow_mul_pow_sub`: closed-form geometric and
  weighted geometric sums for $b \ne c$.
* `Papers.arxiv_2601_18232.psiFun_one_div_sq_factorial`,
  `Papers.arxiv_2601_18232.psiFun_two_div_sq_factorial`: specialized finite-sum identities
  for $\psi_n(a, b, 1, c) / (n!)^2$ and $\psi_n(a, b, 2, c) / (n!)^2$ when $b \ne c$.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators

/-! ### Section 1: Cycle-Index Recurrence and Finite-Sum Convolutions -/

private def cycleList {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) : List (Fin (m + 1)) :=
  0 :: List.ofFn (fun i => (f i).1)

private lemma cycleList_length {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    (cycleList k f).length = k.val + 1 := by
  simp [cycleList]

private lemma cycleList_nodup {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    (cycleList k f).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact (f i).2 hi
  · exact List.nodup_ofFn.mpr (Subtype.coe_injective.comp f.injective)

private def cyclePerm {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) : Equiv.Perm (Fin (m + 1)) :=
  (cycleList k f).formPerm

private def cycleSupport {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) : Finset (Fin (m + 1)) :=
  (cycleList k f).toFinset

private lemma card_cycleSupport {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    (cycleSupport k f).card = k.val + 1 := by
  rw [cycleSupport, List.toFinset_card_of_nodup (cycleList_nodup k f), cycleList_length]

private lemma zero_mem_cycleSupport {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    (0 : Fin (m + 1)) ∈ cycleSupport k f := by
  simp [cycleSupport, cycleList]

private lemma card_compl_cycleSupport {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    (cycleSupport k f)ᶜ.card = m - k.val := by
  rw [Finset.card_compl, Fintype.card_fin, card_cycleSupport]
  omega

private def complEquiv {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    Fin (m - k.val) ≃ {x : Fin (m + 1) // x ∈ (cycleSupport k f)ᶜ} :=
  ((cycleSupport k f)ᶜ.orderIsoOfFin (card_compl_cycleSupport k f)).toEquiv

private def complEmb {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    Fin (m - k.val) ↪ Fin (m + 1) where
  toFun i := (complEquiv k f i).1
  inj' _ _ h := (complEquiv k f).injective (Subtype.ext h)

private lemma complEquiv_val_eq {m : ℕ}
    (s₁ s₂ : Finset (Fin (m + 1))) (hs : s₁ = s₂)
    {n₁ n₂ : ℕ} (h₁ : s₁.card = n₁) (h₂ : s₂.card = n₂)
    (i : ℕ) (hi₁ : i < n₁) (hi₂ : i < n₂) :
    ((s₁.orderIsoOfFin h₁ ⟨i, hi₁⟩ : s₁) : Fin (m + 1)) =
      ((s₂.orderIsoOfFin h₂ ⟨i, hi₂⟩ : s₂) : Fin (m + 1)) := by
  subst hs
  have hn : n₁ = n₂ := h₁.symm.trans h₂
  subst hn
  rfl

private def restPerm {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) : Equiv.Perm (Fin (m + 1)) :=
  τ.extendDomain (complEquiv k f)

private lemma restPerm_apply_mem {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) {x : Fin (m + 1)} (hx : x ∈ cycleSupport k f) :
    restPerm k f τ x = x :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp [hx])

private lemma restPerm_apply_complEmb {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) (i : Fin (m - k.val)) :
    restPerm k f τ (complEmb k f i) = complEmb k f (τ i) :=
  Equiv.Perm.extendDomain_apply_image τ (complEquiv k f) i

private lemma restPerm_mem_compl {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) {x : Fin (m + 1)} (hx : x ∉ cycleSupport k f) :
    restPerm k f τ x ∉ cycleSupport k f := by
  have hx' : x ∈ (cycleSupport k f)ᶜ := Finset.mem_compl.mpr hx
  rw [restPerm, Equiv.Perm.extendDomain_apply_subtype _ _ hx']
  exact Finset.mem_compl.mp ((complEquiv k f _).2)

private lemma cyclePerm_apply_notMem {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) {x : Fin (m + 1)}
    (hx : x ∉ cycleSupport k f) :
    cyclePerm k f x = x :=
  List.formPerm_apply_of_notMem (by simpa [cycleSupport] using hx)

private lemma disjoint_cyclePerm_restPerm {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) :
    Equiv.Perm.Disjoint (cyclePerm k f) (restPerm k f τ) := by
  rw [Equiv.Perm.disjoint_iff_eq_or_eq]
  intro x
  by_cases hx : x ∈ cycleSupport k f
  · exact Or.inr (restPerm_apply_mem k f τ hx)
  · exact Or.inl (cyclePerm_apply_notMem k f hx)

private lemma cyclePerm_isCycle_of_pos {m : ℕ} (k : Fin (m + 1)) (hk : 0 < k.val)
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    (cyclePerm k f).IsCycle :=
  List.isCycle_formPerm (cycleList_nodup k f) (by rw [cycleList_length]; omega)

private lemma cyclePerm_support_of_pos {m : ℕ} (k : Fin (m + 1)) (hk : 0 < k.val)
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    (cyclePerm k f).support = cycleSupport k f := by
  have hlen : (cycleList k f).length = k.val + 1 := cycleList_length k f
  exact List.support_formPerm_of_nodup (cycleList k f) (cycleList_nodup k f) (by
    rintro _ hnil
    have h1 : (cycleList k f).length = 1 := by rw [hnil, List.length_singleton]
    omega)

private lemma cyclePerm_eq_one_of_zero {m : ℕ} (k : Fin (m + 1)) (hk : k.val = 0)
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) :
    cyclePerm k f = 1 := by
  have hlen : (cycleList k f).length = 1 := by rw [cycleList_length, hk]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
  rw [cyclePerm, ha, List.formPerm_singleton]

private lemma cyclePerm_pow_zero_mem {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) (n : ℕ) :
    ((cyclePerm k f) ^ n) 0 ∈ cycleSupport k f := by
  by_cases hk : k.val = 0
  · rw [cyclePerm_eq_one_of_zero k hk f, one_pow, Equiv.Perm.coe_one, id_eq]
    exact zero_mem_cycleSupport k f
  · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk
    rw [← cyclePerm_support_of_pos k hpos f]
    exact Equiv.Perm.pow_apply_mem_support.mpr
      ((cyclePerm_support_of_pos k hpos f).symm ▸ zero_mem_cycleSupport k f)

private lemma cyclePerm_pow_zero_eq_getElem {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) {i : ℕ} (hi : i < k.val + 1) :
    ((cyclePerm k f) ^ i) 0 = (cycleList k f)[i]'(by rw [cycleList_length]; exact hi) := by
  have hlen : i < (cycleList k f).length := by rw [cycleList_length]; exact hi
  have hp := List.formPerm_pow_apply_head 0 (List.ofFn fun j => (f j).1) (cycleList_nodup k f) i
  have hmod : i % (0 :: List.ofFn fun j => (f j).1).length = i := Nat.mod_eq_of_lt hlen
  simp_rw [hmod] at hp
  exact hp

private def permFromTriple {m : ℕ}
    (x : Σ k : Fin (m + 1),
      (Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) × Equiv.Perm (Fin (m - k.val))) :
    Equiv.Perm (Fin (m + 1)) :=
  cyclePerm x.1 x.2.1 * restPerm x.1 x.2.1 x.2.2

private lemma permFromTriple_pow_zero {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) (n : ℕ) :
    ((permFromTriple ⟨k, f, τ⟩) ^ n) 0 = ((cyclePerm k f) ^ n) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    dsimp only [permFromTriple]
    rw [Equiv.Perm.mul_apply, restPerm_apply_mem k f τ (cyclePerm_pow_zero_mem k f n),
      ← Equiv.Perm.mul_apply, ← pow_succ']

private lemma permFromTriple_cycleOf_zero {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) :
    (permFromTriple ⟨k, f, τ⟩).cycleOf 0 = cyclePerm k f := by
  set σ := permFromTriple ⟨k, f, τ⟩
  by_cases hk : k.val = 0
  · have hc1 : cyclePerm k f = 1 := cyclePerm_eq_one_of_zero k hk f
    have h0 : σ 0 = 0 := by
      simpa [σ, hc1] using permFromTriple_pow_zero k f τ 1
    rw [hc1, Equiv.Perm.cycleOf_eq_one_iff, h0]
  · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk
    have hcyc : (cyclePerm k f).IsCycle := cyclePerm_isCycle_of_pos k hpos f
    have hsupp : (cyclePerm k f).support = cycleSupport k f := cyclePerm_support_of_pos k hpos f
    have hsame : ∀ y : Fin (m + 1), σ.SameCycle 0 y ↔ y ∈ cycleSupport k f := by
      intro y
      constructor
      · intro hy
        have h0s : (0 : Fin (m + 1)) ∈ σ.support := by
          rw [Equiv.Perm.mem_support]
          have h1 : σ 0 = cyclePerm k f 0 := by
            simpa [σ] using permFromTriple_pow_zero k f τ 1
          rw [h1, ← Equiv.Perm.mem_support, hsupp]
          exact zero_mem_cycleSupport k f
        obtain ⟨n, _, rfl⟩ := hy.exists_pow_eq_of_mem_support h0s
        rw [permFromTriple_pow_zero]
        exact cyclePerm_pow_zero_mem k f n
      · intro hy
        rw [← hsupp] at hy
        have h0s : (0 : Fin (m + 1)) ∈ (cyclePerm k f).support :=
          hsupp ▸ zero_mem_cycleSupport k f
        obtain ⟨n, rfl⟩ := hcyc.exists_pow_eq
          (Equiv.Perm.mem_support.mp h0s) (Equiv.Perm.mem_support.mp hy)
        exact ⟨(n : ℤ), by rw [zpow_natCast, permFromTriple_pow_zero]⟩
    refine Equiv.ext fun y => ?_
    rw [Equiv.Perm.cycleOf_apply]
    split_ifs with hy
    · have hmem : y ∈ cycleSupport k f := (hsame y).mp hy
      simp [σ, permFromTriple, Equiv.Perm.mul_apply, restPerm_apply_mem k f τ hmem]
    · have hnot : y ∉ cycleSupport k f := fun h => hy ((hsame y).mpr h)
      exact (cyclePerm_apply_notMem k f hnot).symm

private def permToK {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Fin (m + 1) :=
  ⟨if σ 0 = 0 then 0 else (σ.toList 0).length - 1, by
    split_ifs with h0
    · exact Nat.zero_lt_succ m
    · have h0s : (0 : Fin (m + 1)) ∈ σ.support := Equiv.Perm.mem_support.mpr h0
      have h2 : 2 ≤ (σ.toList 0).length :=
        Equiv.Perm.two_le_length_toList_iff_mem_support.mpr h0s
      have hle : (σ.toList 0).length ≤ m + 1 := by
        rw [Equiv.Perm.length_toList]
        simpa using (σ.cycleOf 0).support.card_le_univ
      omega⟩

private lemma permToK_val_add_one {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (permToK σ).val + 1 = if σ 0 = 0 then 1 else (σ.toList 0).length := by
  dsimp [permToK]
  split_ifs with h0
  · rfl
  · have h2 : 2 ≤ (σ.toList 0).length :=
      Equiv.Perm.two_le_length_toList_iff_mem_support.mpr (Equiv.Perm.mem_support.mpr h0)
    omega

private def permToEmb {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Fin (permToK σ).val ↪ {x : Fin (m + 1) // x ≠ 0} where
  toFun i := ⟨(σ ^ (i.val + 1)) 0, by
    have h0 : σ 0 ≠ 0 := by
      intro h
      have hi := i.isLt
      simp [permToK, h] at hi
    have h0s : (0 : Fin (m + 1)) ∈ σ.support := Equiv.Perm.mem_support.mpr h0
    have hlen : (permToK σ).val + 1 = (σ.toList 0).length := by
      rw [permToK_val_add_one, ite_eq_right (fun h => absurd h h0)]
    have hi1 : i.val + 1 < (σ.toList 0).length := by omega
    have h0lt : 0 < (σ.toList 0).length := by omega
    rw [← Equiv.Perm.getElem_toList σ 0 (i.val + 1) hi1]
    intro heq
    have hget0 : (σ.toList 0)[0]'h0lt = 0 := Equiv.Perm.toList_getElem_zero σ 0 h0s
    have hinj := (List.Nodup.getElem_inj_iff (Equiv.Perm.nodup_toList σ 0)).mp
      (heq.trans hget0.symm)
    omega⟩
  inj' i₁ i₂ heq := by
    have h0 : σ 0 ≠ 0 := by
      intro h
      have hi := i₁.isLt
      simp [permToK, h] at hi
    have hlen : (permToK σ).val + 1 = (σ.toList 0).length := by
      rw [permToK_val_add_one, ite_eq_right (fun h => absurd h h0)]
    have hi1 : i₁.val + 1 < (σ.toList 0).length := by omega
    have hi2 : i₂.val + 1 < (σ.toList 0).length := by omega
    have hval : (σ ^ (i₁.val + 1)) 0 = (σ ^ (i₂.val + 1)) 0 := congrArg Subtype.val heq
    rw [← Equiv.Perm.getElem_toList σ 0 (i₁.val + 1) hi1,
      ← Equiv.Perm.getElem_toList σ 0 (i₂.val + 1) hi2] at hval
    have hinj := (List.Nodup.getElem_inj_iff (Equiv.Perm.nodup_toList σ 0)).mp hval
    ext; omega

private lemma cycleList_permToK_permToEmb {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    cycleList (permToK σ) (permToEmb σ) =
      if σ 0 = 0 then [0] else σ.toList 0 := by
  split_ifs with h0
  · have hk : (permToK σ).val = 0 := by simp [permToK, h0]
    have hlen : (cycleList (permToK σ) (permToEmb σ)).length = 1 := by
      rw [cycleList_length, hk]
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have ha0 : a = 0 := by
      have : (cycleList (permToK σ) (permToEmb σ))[0]'(by simp [cycleList]) = 0 := by
        simp [cycleList]
      simpa [ha] using this
    rw [ha, ha0]
  · have h0s : (0 : Fin (m + 1)) ∈ σ.support := Equiv.Perm.mem_support.mpr h0
    have hlen : (cycleList (permToK σ) (permToEmb σ)).length = (σ.toList 0).length := by
      rw [cycleList_length, permToK_val_add_one, ite_eq_right (fun h => absurd h h0)]
    refine List.ext_getElem hlen fun i hi1 hi2 => ?_
    rcases i with _ | i
    · simp [cycleList, Equiv.Perm.toList_getElem_zero σ 0 h0s]
    · simp only [cycleList, List.getElem_cons_succ, List.getElem_ofFn, permToEmb]
      exact (Equiv.Perm.getElem_toList σ 0 (i + 1) hi2).symm

private lemma cyclePerm_permToK_permToEmb {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    cyclePerm (permToK σ) (permToEmb σ) = σ.cycleOf 0 := by
  rw [cyclePerm, cycleList_permToK_permToEmb]
  split_ifs with h0
  · rw [List.formPerm_singleton, (Equiv.Perm.cycleOf_eq_one_iff σ).mpr h0]
  · exact Equiv.Perm.formPerm_toList σ 0

private lemma cycleOf_inv_mul_apply_mem {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    {x : Fin (m + 1)} (hx : x ∈ cycleSupport (permToK σ) (permToEmb σ)) :
    ((σ.cycleOf 0)⁻¹ * σ) x = x := by
  rw [cycleSupport, cycleList_permToK_permToEmb] at hx
  split_ifs at hx with h0
  · simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx
    subst hx
    simp [(Equiv.Perm.cycleOf_eq_one_iff σ).mpr h0, h0]
  · rw [List.mem_toFinset, Equiv.Perm.mem_toList_iff] at hx
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hx.1.cycleOf_apply]

private def permToRest {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m - (permToK σ).val)) :=
  let k := permToK σ
  let f := permToEmb σ
  let σ' := (σ.cycleOf 0)⁻¹ * σ
  have hsub : ∀ x : Fin (m + 1), σ' x ∈ (cycleSupport k f)ᶜ ↔ x ∈ (cycleSupport k f)ᶜ := by
    intro x
    simp only [Finset.mem_compl, not_iff_not]
    constructor
    · intro hx
      have heq : σ' (σ' x) = σ' x := cycleOf_inv_mul_apply_mem σ hx
      exact (σ'.injective heq).symm ▸ hx
    · intro hx
      have heq : σ' x = x := cycleOf_inv_mul_apply_mem σ hx
      rwa [heq]
  (complEquiv k f).symm.permCongr (Equiv.Perm.subtypePerm σ' hsub)

private def permToTriple {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Σ k : Fin (m + 1),
      (Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) × Equiv.Perm (Fin (m - k.val)) :=
  ⟨permToK σ, permToEmb σ, permToRest σ⟩

private lemma restPerm_permToTriple {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    restPerm (permToK σ) (permToEmb σ) (permToRest σ) = (σ.cycleOf 0)⁻¹ * σ := by
  ext x
  by_cases hx : x ∈ cycleSupport (permToK σ) (permToEmb σ)
  · rw [restPerm_apply_mem _ _ _ hx, cycleOf_inv_mul_apply_mem σ hx]
  · have hx' : x ∈ (cycleSupport (permToK σ) (permToEmb σ))ᶜ := Finset.mem_compl.mpr hx
    rw [restPerm, Equiv.Perm.extendDomain_apply_subtype _ _ hx']
    simp [permToRest]

private lemma permFromTriple_left_inv {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    permFromTriple (permToTriple σ) = σ := by
  rw [permFromTriple, permToTriple, cyclePerm_permToK_permToEmb, restPerm_permToTriple,
    mul_inv_cancel_left]

private lemma sigma_triple_ext {m : ℕ}
    {k₁ k₂ : Fin (m + 1)} (hk : k₁ = k₂)
    {f₁ : Fin k₁.val ↪ {x : Fin (m + 1) // x ≠ 0}}
    {f₂ : Fin k₂.val ↪ {x : Fin (m + 1) // x ≠ 0}}
    (hf : ∀ (i : ℕ) (h₁ : i < k₁.val) (h₂ : i < k₂.val),
      (f₁ ⟨i, h₁⟩).1 = (f₂ ⟨i, h₂⟩).1)
    {τ₁ : Equiv.Perm (Fin (m - k₁.val))}
    {τ₂ : Equiv.Perm (Fin (m - k₂.val))}
    (hτ : ∀ (i : ℕ) (h₁ : i < m - k₁.val) (h₂ : i < m - k₂.val),
      (τ₁ ⟨i, h₁⟩).val = (τ₂ ⟨i, h₂⟩).val) :
    (⟨k₁, f₁, τ₁⟩ : Σ k : Fin (m + 1),
      (Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) × Equiv.Perm (Fin (m - k.val))) =
    ⟨k₂, f₂, τ₂⟩ := by
  subst hk
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · exact DFunLike.ext _ _ fun i => Subtype.ext (hf i.val i.isLt i.isLt)
  · exact DFunLike.ext _ _ fun i => Fin.ext (hτ i.val i.isLt i.isLt)

private lemma permFromTriple_right_inv {m : ℕ}
    (x : Σ k : Fin (m + 1),
      (Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) × Equiv.Perm (Fin (m - k.val))) :
    permToTriple (permFromTriple x) = x := by
  rcases x with ⟨k, f, τ⟩
  set σ := permFromTriple ⟨k, f, τ⟩
  have hcof : σ.cycleOf 0 = cyclePerm k f := permFromTriple_cycleOf_zero k f τ
  have hk : permToK σ = k := by
    ext
    by_cases hk0 : k.val = 0
    · have hc1 : cyclePerm k f = 1 := cyclePerm_eq_one_of_zero k hk0 f
      have h0 : σ 0 = 0 := by simpa [σ, hc1] using permFromTriple_pow_zero k f τ 1
      simp [permToK, h0, hk0]
    · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have h0 : σ 0 ≠ 0 := by
        have h1 : σ 0 = cyclePerm k f 0 := by simpa [σ] using permFromTriple_pow_zero k f τ 1
        rw [h1, ← Equiv.Perm.mem_support, cyclePerm_support_of_pos k hpos f]
        exact zero_mem_cycleSupport k f
      have hlen : (σ.toList 0).length = k.val + 1 := by
        rw [Equiv.Perm.length_toList, hcof, cyclePerm_support_of_pos k hpos f, card_cycleSupport]
      simp [permToK, h0, hlen]
  refine sigma_triple_ext hk ?_ ?_
  · intro i hi1 hi2
    change ((σ ^ (i + 1)) 0) = (f ⟨i, hi2⟩).1
    rw [permFromTriple_pow_zero, cyclePerm_pow_zero_eq_getElem k f (by omega)]
    simp [cycleList]
  · intro i hi1 hi2
    have hrest : restPerm (permToK σ) (permToEmb σ) (permToRest σ) = restPerm k f τ := by
      rw [restPerm_permToTriple, hcof]
      simp [σ, permFromTriple]
    have hsupp : cycleSupport (permToK σ) (permToEmb σ) = cycleSupport k f := by
      have hcl : cycleList (permToK σ) (permToEmb σ) = cycleList k f := by
        refine List.ext_getElem (by simp [cycleList_length, hk]) fun j hj1 hj2 => ?_
        rcases j with _ | j
        · simp [cycleList]
        · have hj' : j < k.val := by
            have hlen := cycleList_length k f
            omega
          simp only [cycleList, List.getElem_cons_succ, List.getElem_ofFn]
          change ((σ ^ (j + 1)) 0) = (f ⟨j, hj'⟩).1
          rw [permFromTriple_pow_zero, cyclePerm_pow_zero_eq_getElem k f (by omega)]
          simp [cycleList]
      simp [cycleSupport, hcl]
    have hcs : (cycleSupport (permToK σ) (permToEmb σ))ᶜ = (cycleSupport k f)ᶜ :=
      congrArg compl hsupp
    have happ : complEmb (permToK σ) (permToEmb σ) ((permToRest σ) ⟨i, hi1⟩) =
        complEmb k f (τ ⟨i, hi2⟩) := by
      have h1 : restPerm (permToK σ) (permToEmb σ) (permToRest σ)
          (complEmb (permToK σ) (permToEmb σ) ⟨i, hi1⟩) =
          restPerm k f τ (complEmb k f ⟨i, hi2⟩) := by
        rw [hrest]
        congr 1
        exact complEquiv_val_eq _ _ hcs
          (card_compl_cycleSupport (permToK σ) (permToEmb σ))
          (card_compl_cycleSupport k f) i hi1 hi2
      rwa [restPerm_apply_complEmb, restPerm_apply_complEmb] at h1
    have h2 : complEmb k f (τ ⟨i, hi2⟩) =
        complEmb (permToK σ) (permToEmb σ) ⟨(τ ⟨i, hi2⟩).val, by omega⟩ :=
      (complEquiv_val_eq _ _ hcs
        (card_compl_cycleSupport (permToK σ) (permToEmb σ))
        (card_compl_cycleSupport k f)
        (τ ⟨i, hi2⟩).val (by omega) (τ ⟨i, hi2⟩).isLt).symm
    exact congrArg Fin.val ((complEmb (permToK σ) (permToEmb σ)).injective (happ.trans h2))

private def permDecompEquiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃
      Σ k : Fin (m + 1),
        (Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0}) × Equiv.Perm (Fin (m - k.val)) where
  toFun := permToTriple
  invFun := permFromTriple
  left_inv := permFromTriple_left_inv
  right_inv := permFromTriple_right_inv

private lemma cycleCount_permFromTriple {m : ℕ} (k : Fin (m + 1))
    (f : Fin k.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm (Fin (m - k.val))) {j : ℕ} (hj : 1 ≤ j) :
    cycleCount j (permFromTriple ⟨k, f, τ⟩) =
      (if j = k.val + 1 then 1 else 0) + cycleCount j τ := by
  set σ := permFromTriple ⟨k, f, τ⟩
  by_cases hj1 : j = 1
  · subst hj1
    rw [cycleCount_one, cycleCount_one]
    by_cases hk0 : k.val = 0
    · have hc1 : cyclePerm k f = 1 := cyclePerm_eq_one_of_zero k hk0 f
      have hsupp : cycleSupport k f = {0} := by
        have hlen : (cycleList k f).length = 1 := by rw [cycleList_length, hk0]
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
        have ha0 : a = 0 := by
          have : (cycleList k f)[0]'(by simp [cycleList]) = 0 := by simp [cycleList]
          simpa [ha] using this
        simp [cycleSupport, ha, ha0]
      have hσ : σ = restPerm k f τ := by simp [σ, permFromTriple, hc1]
      have hsplit : (Finset.univ.filter fun x : Fin (m + 1) => σ x = x) =
          insert 0 ((Finset.univ.filter fun i : Fin (m - k.val) => τ i = i).map
            (complEmb k f)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map]
        by_cases hx0 : x = 0
        · subst hx0
          have h0m : (0 : Fin (m + 1)) ∈ cycleSupport k f := zero_mem_cycleSupport k f
          simp [hσ, restPerm_apply_mem k f τ h0m]
        · have hxc : x ∈ (cycleSupport k f)ᶜ := by simp [hsupp, hx0]
          have hfx : σ x = x ↔ τ ((complEquiv k f).symm ⟨x, hxc⟩) =
              (complEquiv k f).symm ⟨x, hxc⟩ := by
            rw [hσ, restPerm, Equiv.Perm.extendDomain_apply_subtype _ _ hxc]
            constructor
            · intro h
              have h1 : (complEquiv k f (τ ((complEquiv k f).symm ⟨x, hxc⟩))).1 =
                  (complEquiv k f ((complEquiv k f).symm ⟨x, hxc⟩)).1 :=
                h.trans (congrArg Subtype.val ((complEquiv k f).apply_symm_apply ⟨x, hxc⟩)).symm
              exact (complEquiv k f).injective (Subtype.ext h1)
            · intro h
              have h1 := congrArg (fun i => (complEquiv k f i).1) h
              have h2 : (complEquiv k f ((complEquiv k f).symm ⟨x, hxc⟩)).1 = x :=
                congrArg Subtype.val ((complEquiv k f).apply_symm_apply ⟨x, hxc⟩)
              exact h1.trans h2
          constructor
          · intro h
            right
            refine ⟨(complEquiv k f).symm ⟨x, hxc⟩, hfx.mp h, ?_⟩
            exact congrArg Subtype.val ((complEquiv k f).apply_symm_apply ⟨x, hxc⟩)
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact absurd rfl hx0
            · rw [hσ, restPerm_apply_complEmb k f τ i, hi]
      rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map]
      · have hif : (if 1 = k.val + 1 then 1 else 0) = 1 := by simp [hk0]
        rw [hif, add_comm]
      · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          not_exists, not_and]
        intro i _ hi0
        have h0c : (0 : Fin (m + 1)) ∈ (cycleSupport k f)ᶜ := hi0 ▸ (complEquiv k f i).2
        simp [hsupp] at h0c
    · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hsupp : (cyclePerm k f).support = cycleSupport k f := cyclePerm_support_of_pos k hpos f
      have hmap : (Finset.univ.filter fun x : Fin (m + 1) => σ x = x) =
          (Finset.univ.filter fun i : Fin (m - k.val) => τ i = i).map (complEmb k f) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        by_cases hx : x ∈ cycleSupport k f
        · have hne : σ x ≠ x := by
            dsimp only [σ]
            rw [permFromTriple, Equiv.Perm.mul_apply, restPerm_apply_mem k f τ hx,
              ← Equiv.Perm.mem_support, hsupp]
            exact hx
          constructor
          · intro h; exact absurd h hne
          · rintro ⟨i, _, rfl⟩
            exact absurd (complEquiv k f i).2 (Finset.notMem_compl.mpr hx)
        · have hxc : x ∈ (cycleSupport k f)ᶜ := Finset.mem_compl.mpr hx
          have hσx : σ x = restPerm k f τ x := by
            dsimp only [σ]
            rw [permFromTriple, Equiv.Perm.mul_apply]
            exact cyclePerm_apply_notMem k f (restPerm_mem_compl k f τ hx)
          constructor
          · intro h
            rw [hσx, restPerm, Equiv.Perm.extendDomain_apply_subtype _ _ hxc] at h
            refine ⟨(complEquiv k f).symm ⟨x, hxc⟩, ?_, ?_⟩
            · have h1 : (complEquiv k f (τ ((complEquiv k f).symm ⟨x, hxc⟩))).1 =
                  (complEquiv k f ((complEquiv k f).symm ⟨x, hxc⟩)).1 :=
                h.trans (congrArg Subtype.val ((complEquiv k f).apply_symm_apply ⟨x, hxc⟩)).symm
              exact (complEquiv k f).injective (Subtype.ext h1)
            · exact congrArg Subtype.val ((complEquiv k f).apply_symm_apply ⟨x, hxc⟩)
          · rintro ⟨i, hi, rfl⟩
            rw [hσx, restPerm_apply_complEmb k f τ i, hi]
      rw [hmap, Finset.card_map, ite_eq_right (fun h => by omega), zero_add]
  · rw [cycleCount_of_ne_one hj1, cycleCount_of_ne_one hj1]
    have hdisj : Equiv.Perm.Disjoint (cyclePerm k f) (restPerm k f τ) :=
      disjoint_cyclePerm_restPerm k f τ
    dsimp only [σ]
    rw [permFromTriple, hdisj.cycleType_mul, Multiset.count_add]
    congr 1
    · by_cases hk0 : k.val = 0
      · rw [cyclePerm_eq_one_of_zero k hk0 f, Equiv.Perm.cycleType_one, hk0,
          ite_eq_right (fun h => by omega), Multiset.count_zero]
      · have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hcyc : (cyclePerm k f).IsCycle := cyclePerm_isCycle_of_pos k hpos f
        rw [hcyc.cycleType, cyclePerm_support_of_pos k hpos f, card_cycleSupport,
          Multiset.count_singleton, eq_comm]
    · rw [restPerm, Equiv.Perm.cycleType_extendDomain]

private lemma prod_Icc_cycleCount_eq {n m : ℕ} (hnm : n ≤ m)
    (σ : Equiv.Perm (Fin n)) (z : ℕ → ℝ) :
    (∏ j ∈ Finset.Icc 1 n, z j ^ cycleCount j σ) =
      ∏ j ∈ Finset.Icc 1 m, z j ^ cycleCount j σ := by
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hnm) fun j hj hjn => ?_
  rw [Finset.mem_Icc] at hj hjn
  have hj1 : 1 ≤ j := hj.1
  have hjn' : n < j := by omega
  have hc0 : cycleCount j σ = 0 := by
    by_cases hj_one : j = 1
    · subst hj_one
      have hn0 : n = 0 := by omega
      subst hn0
      simp [cycleCount_one]
    · rw [cycleCount_of_ne_one hj_one, Multiset.count_eq_zero]
      intro hmem
      have hle : j ≤ σ.cycleType.sum := Multiset.le_sum_of_mem hmem
      rw [Equiv.Perm.sum_cycleType] at hle
      have hcard : σ.support.card ≤ n := by simpa using σ.support.card_le_univ
      omega
  rw [hc0, pow_zero]

private def succEmb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

@[simp]
private lemma succEmb_apply (i : ℕ) : succEmb i = i + 1 := rfl

private lemma Icc_one_succ_eq_map (m : ℕ) :
    Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map succEmb := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, succEmb_apply]
  constructor
  · rintro ⟨hx1, hxm⟩; exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨i, him, rfl⟩; omega

/-- Cycle-index recurrence: for $n \ge 1$,
$n Z_n(z) = \sum_{k=1}^n z_k Z_{n-k}(z)$. -/
theorem cycleIndex_recurrence (n : ℕ) (hn : 1 ≤ n) (z : ℕ → ℝ) :
    (n : ℝ) * cycleIndex n z = ∑ k ∈ Finset.Icc 1 n, z k * cycleIndex (n - k) z := by
  cases n with
  | zero => omega
  | succ m =>
    rw [cycleIndex_def]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsucc_fac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    have hfac_cancel : ((m + 1 : ℕ) : ℝ) * (((m + 1).factorial : ℝ)⁻¹) = (m.factorial : ℝ)⁻¹ := by
      rw [hsucc_fac]
      field_simp
    rw [← mul_assoc, hfac_cancel]
    have hsum_eq : (∑ σ : Equiv.Perm (Fin (m + 1)),
        ∏ j ∈ Finset.Icc 1 (m + 1), z j ^ cycleCount j σ) =
        ∑ k : Fin (m + 1), (m.factorial : ℝ) *
          (z (k.val + 1) * cycleIndex (m - k.val) z) := by
      symm
      refine Eq.trans ?_ (Fintype.sum_equiv (permDecompEquiv m).symm
        (fun x => z (x.1.val + 1) *
          ∏ j ∈ Finset.Icc 1 (m - x.1.val), z j ^ cycleCount j x.2.2) _ ?_)
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
        have hcard_compl : Fintype.card {x : Fin (m + 1) // x ≠ 0} = m := by
          simp [Fintype.card_subtype_compl]
        rw [hcard_compl, nsmul_eq_mul, ← Finset.mul_sum]
        have hdesc : (m.descFactorial k.val : ℝ) * ((m - k.val).factorial : ℝ) =
            (m.factorial : ℝ) := by
          have hnat : m.descFactorial k.val * (m - k.val).factorial = m.factorial := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.val.factorial]
            exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp k.isLt)
          exact_mod_cast hnat
        have hfac_ne : ((m - k.val).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        symm
        calc (m.descFactorial k.val : ℝ) *
              (z (k.val + 1) * ∑ τ : Equiv.Perm (Fin (m - k.val)),
                ∏ j ∈ Finset.Icc 1 (m - k.val), z j ^ cycleCount j τ)
            = (m.descFactorial k.val : ℝ) * ((m - k.val).factorial : ℝ) *
                (z (k.val + 1) * (((m - k.val).factorial : ℝ)⁻¹ *
                  ∑ τ : Equiv.Perm (Fin (m - k.val)),
                    ∏ j ∈ Finset.Icc 1 (m - k.val), z j ^ cycleCount j τ)) := by
              field_simp
          _ = (m.factorial : ℝ) * (z (k.val + 1) * cycleIndex (m - k.val) z) := by
              rw [hdesc, ← cycleIndex_def]
      · rintro ⟨k, f, τ⟩
        change z (k.val + 1) * (∏ j ∈ Finset.Icc 1 (m - k.val), z j ^ cycleCount j τ) =
          ∏ j ∈ Finset.Icc 1 (m + 1), z j ^ cycleCount j (permFromTriple ⟨k, f, τ⟩)
        symm
        have hprod1 : (∏ j ∈ Finset.Icc 1 (m + 1),
            z j ^ cycleCount j (permFromTriple ⟨k, f, τ⟩)) =
            (∏ j ∈ Finset.Icc 1 (m + 1), z j ^ (if j = k.val + 1 then 1 else 0)) *
            (∏ j ∈ Finset.Icc 1 (m + 1), z j ^ cycleCount j τ) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [cycleCount_permFromTriple k f τ (Finset.mem_Icc.mp hj).1, pow_add]
        have hprod2 : (∏ j ∈ Finset.Icc 1 (m + 1), z j ^ (if j = k.val + 1 then 1 else 0)) =
            z (k.val + 1) := by
          rw [Finset.prod_eq_single (k.val + 1)]
          · simp
          · intro j _ hj; simp [hj]
          · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
        have hprod3 : (∏ j ∈ Finset.Icc 1 (m + 1), z j ^ cycleCount j τ) =
            ∏ j ∈ Finset.Icc 1 (m - k.val), z j ^ cycleCount j τ :=
          (prod_Icc_cycleCount_eq (by omega) τ z).symm
        rw [hprod1, hprod2, hprod3]
    rw [hsum_eq, ← Finset.mul_sum, inv_mul_cancel_left₀ hm_ne,
      Fin.sum_univ_eq_sum_range (fun i => z (i + 1) * cycleIndex (m - i) z),
      Icc_one_succ_eq_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.succ_sub_succ]

/-- Generalized rising-factorial binomial coefficient
$\binom{m + r - 1}{r} = \frac{1}{r!} \prod_{i=0}^{r-1} (m + i)$. -/
noncomputable def genChoose (m : ℝ) (r : ℕ) : ℝ :=
  (∏ i ∈ Finset.range r, (m + i)) / (r.factorial : ℝ)

lemma genChoose_def (m : ℝ) (r : ℕ) :
    genChoose m r = (∏ i ∈ Finset.range r, (m + i)) / (r.factorial : ℝ) := by rfl

@[simp]
lemma genChoose_zero (m : ℝ) : genChoose m 0 = 1 := by simp [genChoose]

@[simp]
lemma genChoose_one (m : ℝ) : genChoose m 1 = m := by simp [genChoose]

lemma genChoose_succ (m : ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * genChoose m (r + 1) = (m + r) * genChoose m r := by
  rw [genChoose_def, genChoose_def, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul]
  have hr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

@[simp]
lemma genChoose_one_left (r : ℕ) : genChoose 1 r = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := genChoose_succ 1 r
    rw [ih, mul_one] at h1
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr1
    rw [h1, mul_one, add_comm]

@[simp]
lemma genChoose_two_left (r : ℕ) : genChoose 2 r = (r : ℝ) + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := genChoose_succ 2 r
    rw [ih] at h1
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr1
    rw [h1]
    push_cast
    ring

lemma genChoose_three_left (r : ℕ) :
    genChoose 3 r = ((r : ℝ) + 2) * ((r : ℝ) + 1) / 2 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h1 := genChoose_succ 3 r
    rw [ih] at h1
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr1
    rw [h1]
    push_cast
    ring

private def cauchyProd (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), u i * v (n - i)

private lemma cauchyProd_add_right (u v₁ v₂ : ℕ → ℝ) (n : ℕ) :
    cauchyProd u (fun k => v₁ k + v₂ k) n = cauchyProd u v₁ n + cauchyProd u v₂ n := by
  simp only [cauchyProd, mul_add, Finset.sum_add_distrib]

private lemma cauchyProd_comm (u v : ℕ → ℝ) (n : ℕ) :
    cauchyProd u v n = cauchyProd v u n := by
  rw [cauchyProd, cauchyProd, ← Finset.sum_range_reflect (fun i => v i * u (n - i)) (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : n + 1 - 1 - i = n - i := by omega
  rw [hsub, Nat.sub_sub_self hin, mul_comm]

private lemma cauchyProd_comm_fun (u v : ℕ → ℝ) :
    cauchyProd u v = cauchyProd v u :=
  funext (cauchyProd_comm u v)

private lemma cauchyProd_assoc (u v w : ℕ → ℝ) (n : ℕ) :
    cauchyProd (cauchyProd u v) w n = cauchyProd u (cauchyProd v w) n := by
  simp only [cauchyProd, Finset.sum_mul, Finset.mul_sum]
  have h1 : (∑ i ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (i + 1),
      u x * v (i - x) * w (n - i)) =
      ∑ i ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1),
        if x ≤ i then u x * v (i - x) * w (n - i) else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i < n + 1 := Finset.mem_range.mp hi
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have h2 : (∑ x ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - x + 1),
      u x * (v j * w (n - x - j))) =
      ∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if x ≤ i then u x * v (i - x) * w (n - i) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxn : x < n + 1 := Finset.mem_range.mp hx
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => x + j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i - x, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      have hsub1 : x + j - x = j := by omega
      have hsub2 : n - (x + j) = n - x - j := by omega
      rw [hsub1, hsub2, mul_assoc]
  rw [h1, Finset.sum_comm, ← h2]

private lemma cauchyProd_leibniz (u v : ℕ → ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * cauchyProd u v (n + 1) =
      cauchyProd (fun k => ((k + 1 : ℕ) : ℝ) * u (k + 1)) v n +
        cauchyProd u (fun k => ((k + 1 : ℕ) : ℝ) * v (k + 1)) n := by
  rw [cauchyProd, Finset.mul_sum]
  have hsplit : (∑ i ∈ Finset.range (n + 2), ((n + 1 : ℕ) : ℝ) * (u i * v (n + 1 - i))) =
      (∑ i ∈ Finset.range (n + 2), (i : ℝ) * u i * v (n + 1 - i)) +
      (∑ i ∈ Finset.range (n + 2), u i * (((n + 1 - i : ℕ) : ℝ) * v (n + 1 - i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((n + 1 : ℕ) : ℝ) = (i : ℝ) + ((n + 1 - i : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_cancel' hin).symm
    rw [hcast]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    rfl
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i < n + 1 := Finset.mem_range.mp hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub]

private lemma cauchyProd_shift_assoc (w u v : ℕ → ℝ) (n : ℕ) :
    cauchyProd (fun m => ∑ k ∈ Finset.Icc 1 (m + 1), w k * u (m + 1 - k)) v n =
      ∑ k ∈ Finset.Icc 1 (n + 1), w k * cauchyProd u v (n + 1 - k) := by
  let w₀ : ℕ → ℝ := fun k => if k = 0 then 0 else w k
  have hIcc : ∀ m : ℕ, (∑ k ∈ Finset.Icc 1 (m + 1), w k * u (m + 1 - k)) =
      cauchyProd w₀ u (m + 1) := by
    intro m
    rw [cauchyProd, Finset.sum_range_succ']
    simp only [w₀, ↓reduceIte, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    rw [Icc_one_succ_eq_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.succ_sub_succ_eq_sub]
  simp_rw [hIcc]
  have h0 : cauchyProd w₀ u 0 = 0 := by simp [cauchyProd, w₀]
  have hL : cauchyProd (fun m => cauchyProd w₀ u (m + 1)) v n =
      cauchyProd (cauchyProd w₀ u) v (n + 1) := by
    rw [cauchyProd, cauchyProd, Finset.sum_range_succ' (fun j => cauchyProd w₀ u j * v (n + 1 - j))]
    simp [h0]
  rw [hL, cauchyProd_assoc, cauchyProd, Finset.sum_range_succ']
  simp only [w₀, ↓reduceIte, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
  rw [Icc_one_succ_eq_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Nat.succ_sub_succ_eq_sub]

private lemma deriv_pow_genChoose (b m : ℝ) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * (b ^ (r + 1) * genChoose m (r + 1)) =
      ∑ k ∈ Finset.Icc 1 (r + 1), (m * b ^ k) * (b ^ (r + 1 - k) * genChoose m (r + 1 - k)) := by
  induction r with
  | zero => simp; ring
  | succ r ih =>
    have hrec : ((r + 2 : ℕ) : ℝ) * (b ^ (r + 2) * genChoose m (r + 2)) =
        m * b * (b ^ (r + 1) * genChoose m (r + 1)) +
          b * (((r + 1 : ℕ) : ℝ) * (b ^ (r + 1) * genChoose m (r + 1))) := by
      have hg := genChoose_succ m (r + 1)
      push_cast at hg ⊢
      calc ((r : ℝ) + 2) * (b ^ (r + 2) * genChoose m (r + 2))
          = b ^ (r + 2) * (((r : ℝ) + 2) * genChoose m (r + 2)) := by ring
        _ = b ^ (r + 2) * ((m + ((r : ℝ) + 1)) * genChoose m (r + 1)) := by
            have hg' : ((r : ℝ) + 2) * genChoose m (r + 2) =
                (m + ((r : ℝ) + 1)) * genChoose m (r + 1) := by
              convert hg using 2; ring
            rw [hg']
        _ = m * b * (b ^ (r + 1) * genChoose m (r + 1)) +
              b * (((r : ℝ) + 1) * (b ^ (r + 1) * genChoose m (r + 1))) := by ring
    rw [hrec, ih, Finset.mul_sum]
    have hmap : Finset.Icc 2 (r + 2) = (Finset.Icc 1 (r + 1)).map succEmb := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, succEmb_apply]
      constructor
      · rintro ⟨hx2, hxr⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨hk1, hkr⟩, rfl⟩; omega
    have hIcc : Finset.Icc 1 (r + 2) = insert 1 (Finset.Icc 2 (r + 2)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), hmap, Finset.sum_map]
    simp only [pow_one, succEmb_apply, Nat.succ_sub_succ_eq_sub]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

private lemma deriv_pow_self (c : ℝ) (s : ℕ) :
    ((s + 1 : ℕ) : ℝ) * c ^ (s + 1) =
      ∑ k ∈ Finset.Icc 1 (s + 1), c ^ k * c ^ (s + 1 - k) := by
  have hterm : ∀ k ∈ Finset.Icc 1 (s + 1), c ^ k * c ^ (s + 1 - k) = c ^ (s + 1) := by
    intro k hk
    have hks : k ≤ s + 1 := (Finset.mem_Icc.mp hk).2
    rw [← pow_add, Nat.add_sub_cancel' hks]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

/-- Exact finite-sum convolution identity for $\psi_n(a, b, m, c) / (n!)^2$. -/
theorem psiFun_div_sq_factorial (n : ℕ) (a b m c : ℝ) :
    psiFun n a b m c / (n.factorial : ℝ) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        ((a - m * b - c) ^ j / (j.factorial : ℝ)) *
          (∑ r ∈ Finset.range (n - j + 1), (b ^ r * genChoose m r) * c ^ (n - j - r)) := by
  let z : ℕ → ℝ := fun k => if k = 1 then a else m * b ^ k + c ^ k
  let E : ℕ → ℝ := fun j => (a - m * b - c) ^ j / (j.factorial : ℝ)
  let B : ℕ → ℝ := fun r => b ^ r * genChoose m r
  let C : ℕ → ℝ := fun s => c ^ s
  let F : ℕ → ℝ := cauchyProd E (cauchyProd B C)
  have hpsi : ∀ k : ℕ, psiFun k a b m c / (k.factorial : ℝ) ^ 2 = cycleIndex k z := by
    intro k
    rw [psiFun_def]
    have hk : (k.factorial : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    field_simp
    rfl
  rw [hpsi n]
  change cycleIndex n z = F n
  refine Nat.strong_induction_on n fun n ih => ?_
  cases n with
  | zero =>
    simp [F, cauchyProd, E, B, C]
  | succ N =>
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hN1
    rw [cycleIndex_recurrence (N + 1) (by omega) z]
    have hih : (∑ k ∈ Finset.Icc 1 (N + 1), z k * cycleIndex (N + 1 - k) z) =
        ∑ k ∈ Finset.Icc 1 (N + 1), z k * F (N + 1 - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ih (N + 1 - k) (by omega)]
    rw [hih]
    have hE : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * E (j + 1) =
        ∑ k ∈ Finset.Icc 1 (j + 1), (if k = 1 then a - m * b - c else 0) * E (j + 1 - k) := by
      intro j
      rw [Finset.sum_eq_single 1]
      · simp only [↓reduceIte, Nat.add_sub_cancel, E, Nat.factorial_succ, Nat.cast_mul, pow_succ']
        have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      · intro k _ hk1; simp [hk1]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hmem
    have hL1 : ((N + 1 : ℕ) : ℝ) * F (N + 1) =
        cauchyProd (fun j => ((j + 1 : ℕ) : ℝ) * E (j + 1)) (cauchyProd B C) N +
        cauchyProd E (fun r => ((r + 1 : ℕ) : ℝ) * cauchyProd B C (r + 1)) N :=
      cauchyProd_leibniz E (cauchyProd B C) N
    have hT1 : cauchyProd (fun j => ((j + 1 : ℕ) : ℝ) * E (j + 1)) (cauchyProd B C) N =
        ∑ k ∈ Finset.Icc 1 (N + 1), (if k = 1 then a - m * b - c else 0) * F (N + 1 - k) := by
      simp_rw [hE]
      exact cauchyProd_shift_assoc (fun k => if k = 1 then a - m * b - c else 0) E
        (cauchyProd B C) N
    have hB_deriv : (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * B (r + 1)) =
        fun r : ℕ => ∑ k ∈ Finset.Icc 1 (r + 1), (m * b ^ k) * B (r + 1 - k) :=
      funext (deriv_pow_genChoose b m)
    have hC_deriv : (fun s : ℕ => ((s + 1 : ℕ) : ℝ) * C (s + 1)) =
        fun s : ℕ => ∑ k ∈ Finset.Icc 1 (s + 1), c ^ k * C (s + 1 - k) :=
      funext (deriv_pow_self c)
    have hBC_fn : (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * cauchyProd B C (r + 1)) =
        fun r : ℕ =>
          cauchyProd (fun m' => ∑ k ∈ Finset.Icc 1 (m' + 1), (m * b ^ k) * B (m' + 1 - k)) C r +
          cauchyProd B (fun s' => ∑ k ∈ Finset.Icc 1 (s' + 1), c ^ k * C (s' + 1 - k)) r := by
      ext r
      rw [cauchyProd_leibniz B C r, hB_deriv, hC_deriv]
    have hT2 : cauchyProd E (fun r => ((r + 1 : ℕ) : ℝ) * cauchyProd B C (r + 1)) N =
        (∑ k ∈ Finset.Icc 1 (N + 1), (m * b ^ k) * F (N + 1 - k)) +
        (∑ k ∈ Finset.Icc 1 (N + 1), c ^ k * F (N + 1 - k)) := by
      rw [hBC_fn, cauchyProd_add_right]
      congr 1
      · let B' : ℕ → ℝ := fun m' =>
          ∑ k ∈ Finset.Icc 1 (m' + 1), (m * b ^ k) * B (m' + 1 - k)
        have h1 : cauchyProd E (cauchyProd B' C) N = cauchyProd (cauchyProd B' E) C N := by
          rw [← cauchyProd_assoc, cauchyProd_comm_fun E]
        rw [show (fun m' => ∑ k ∈ Finset.Icc 1 (m' + 1), (m * b ^ k) * B (m' + 1 - k)) = B'
          from rfl, h1, cauchyProd_assoc,
          cauchyProd_shift_assoc (fun k => m * b ^ k) B (cauchyProd E C) N]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        dsimp only [F]
        rw [cauchyProd_comm E (cauchyProd B C), cauchyProd_assoc, cauchyProd_comm_fun C E]
      · let C' : ℕ → ℝ := fun s' => ∑ k ∈ Finset.Icc 1 (s' + 1), c ^ k * C (s' + 1 - k)
        have h2 : cauchyProd B C' = cauchyProd C' B := cauchyProd_comm_fun B C'
        have h3 : cauchyProd E (cauchyProd C' B) N = cauchyProd (cauchyProd C' E) B N := by
          rw [← cauchyProd_assoc, cauchyProd_comm_fun E]
        rw [show (fun s' => ∑ k ∈ Finset.Icc 1 (s' + 1), c ^ k * C (s' + 1 - k)) = C' from rfl,
          h2, h3, cauchyProd_assoc, cauchyProd_shift_assoc (fun k => c ^ k) C (cauchyProd E B) N]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        dsimp only [F]
        rw [cauchyProd_comm E (cauchyProd B C), cauchyProd_comm_fun B C, cauchyProd_assoc,
          cauchyProd_comm_fun B E]
    rw [hL1, hT1, hT2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    symm
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hkeq : k = 1
    · subst hkeq
      simp only [z, ↓reduceIte, pow_one]
      ring
    · simp only [z, hkeq, ↓reduceIte]
      ring

/-- Exact finite-sum convolution identity for $\Psi_n(a, b, m) / (n!)^2$. -/
theorem PsiFun_div_sq_factorial (n : ℕ) (a b m : ℝ) :
    PsiFun n a b m / (n.factorial : ℝ) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        ((a - m * b) ^ j / (j.factorial : ℝ)) * (b ^ (n - j) * genChoose m (n - j)) := by
  rw [PsiFun_eq_psiFun_zero, psiFun_div_sq_factorial]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [sub_zero]
  congr 1
  rw [Finset.sum_eq_single (n - j)]
  · simp
  · intro r hr hrne
    have hrle : r ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hne0 : n - j - r ≠ 0 := by omega
    simp [zero_pow hne0]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- Geometric-sum specialization for $m = 1$:
$\sum_{r=0}^N b^r c^{N - r} = \frac{b^{N+1} - c^{N+1}}{b - c}$. -/
theorem sum_pow_mul_pow_sub {b c : ℝ} (hbc : b ≠ c) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), b ^ r * c ^ (N - r) =
      (b ^ (N + 1) - c ^ (N + 1)) / (b - c) := by
  have hne : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hgeom := geom_sum₂_mul b c (N + 1)
  simp only [Nat.add_sub_cancel] at hgeom
  exact eq_div_of_mul_eq hne hgeom

/-- Weighted geometric-sum specialization for $m = 2$:
$\sum_{r=0}^N (r + 1) b^r c^{N - r} = \frac{b}{b - c} (N + 1) b^N -
\frac{b c}{(b - c)^2} b^N + \frac{c^2}{(b - c)^2} c^N$. -/
theorem sum_add_one_mul_pow_mul_pow_sub {b c : ℝ} (hbc : b ≠ c) (N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), ((r : ℝ) + 1) * b ^ r * c ^ (N - r) =
      (b / (b - c)) * ((N : ℝ) + 1) * b ^ N -
        (b * c / (b - c) ^ 2) * b ^ N + (c ^ 2 / (b - c) ^ 2) * c ^ N := by
  have hne : b - c ≠ 0 := sub_ne_zero.mpr hbc
  induction N with
  | zero =>
    simp
    field_simp
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hsplit : (∑ r ∈ Finset.range (N + 1), ((r : ℝ) + 1) * b ^ r * c ^ (N + 1 - r)) =
        c * ∑ r ∈ Finset.range (N + 1), ((r : ℝ) + 1) * b ^ r * c ^ (N - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hsub : N + 1 - r = (N - r) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsplit, ih]
    push_cast
    field_simp
    ring

/-- Explicit finite-sum identity for $\psi_n(a, b, 1, c) / (n!)^2$ when $b \ne c$. -/
theorem psiFun_one_div_sq_factorial (n : ℕ) {a b c : ℝ} (hbc : b ≠ c) :
    psiFun n a b 1 c / (n.factorial : ℝ) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        ((a - b - c) ^ j / (j.factorial : ℝ)) *
          ((b ^ (n - j + 1) - c ^ (n - j + 1)) / (b - c)) := by
  rw [psiFun_div_sq_factorial]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [one_mul, genChoose_one_left, mul_one, sum_pow_mul_pow_sub hbc (n - j)]

/-- Explicit finite-sum identity for $\psi_n(a, b, 2, c) / (n!)^2$ when $b \ne c$. -/
theorem psiFun_two_div_sq_factorial (n : ℕ) {a b c : ℝ} (hbc : b ≠ c) :
    psiFun n a b 2 c / (n.factorial : ℝ) ^ 2 =
      ∑ j ∈ Finset.range (n + 1),
        ((a - 2 * b - c) ^ j / (j.factorial : ℝ)) *
          ((b / (b - c)) * (((n - j : ℕ) : ℝ) + 1) * b ^ (n - j) -
            (b * c / (b - c) ^ 2) * b ^ (n - j) +
            (c ^ 2 / (b - c) ^ 2) * c ^ (n - j)) := by
  rw [psiFun_div_sq_factorial]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hsum : (∑ r ∈ Finset.range (n - j + 1), (b ^ r * genChoose 2 r) * c ^ (n - j - r)) =
      ∑ r ∈ Finset.range (n - j + 1), ((r : ℝ) + 1) * b ^ r * c ^ (n - j - r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [genChoose_two_left]
    ring
  rw [hsum, sum_add_one_mul_pow_mul_pow_sub hbc (n - j)]

end

end Papers.arxiv_2601_18232
