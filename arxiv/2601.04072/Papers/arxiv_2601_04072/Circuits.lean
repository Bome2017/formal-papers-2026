module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Daniel Kleber, Ramamohan
   Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard, "The Exact Complexity of Majority
   in Depth-Three Circuits with Bottom Fan-in Three", arXiv:2601.04072,
   https://arxiv.org/abs/2601.04072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04072.Defs
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Depth-Three Circuit Bounds and Local Enumeration Reductions

This module formalizes the circuit-complexity and algorithmic reductions from `Introduction/`:
- **Fact 1 (`Introduction/circuits.tex:15-19`)**: Every monotone `Σ_3^k` circuit computing the
  threshold function `Cslib.threshold n t` has top fan-in at least `n.choose t / Θ(n, t, k)`.
- **Fact 2 (`Introduction/circuits.tex:20-24`)**: By greedy covering over coordinate permutations
  `Equiv.Perm (Fin n)`, there exists a monotone `Σ_3^k` circuit computing `Cslib.threshold n t`
  with top fan-in at most `n * n.choose t / Θ(n, t, k) + 1`.
- **CCC'24 Theorem (`Introduction/intro.tex:24-31`)**: Any local-enumeration algorithm `Enum(k, t)`
  running in time `b(n, t)` yields both (1) a general (possibly non-monotone) `Σ_3^k` circuit lower
  bound `n.choose t / b(n, t)` for `Cslib.threshold n t`, and (2) a deterministic `k`-SAT algorithm
  running in time `O(∑_{t ≤ n / 2} b(n, t))`.

## Main definitions

- `LocalEnumerator`: specification of a `TimeM`-instrumented local enumeration algorithm for
  weight-`t` satisfying assignments of `k`-CNFs.
- `flipCNF`, `solveKSAT`: literal-flip reduction and deterministic `k`-SAT solver built from a
  `LocalEnumerator`.

## Main results

- `monotoneSigma3_threshold_lower_bound`: Fact 1 (`Introduction/circuits.tex:15-19`).
- `monotoneSigma3_threshold_upper_bound`: Fact 2 (`Introduction/circuits.tex:20-24`).
- `sigma3_threshold_lower_bound_of_localEnumerator`: CCC'24 Theorem part 1.
- `solveKSAT_sound`, `solveKSAT_complete`, `solveKSAT_time_le`: CCC'24 Theorem part 2.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF Cslib Cslib.Logic.PL Cslib.Algorithms.Lean

/-! ### Fact 1: Monotone `Σ_3^k` Lower Bound (`Introduction/circuits.tex:15-19`) -/

/-- Any monotone `k`-CNF `φ` that rejects all inputs of weight `< t` accepts at most
`maxTransversals n t k` inputs of weight `t`. -/
theorem card_weight_accept_le_maxTransversals {n t k : ℕ} {φ : CNF (Fin n)}
    (hmono : IsMonotoneCNF φ) (hk : IsKCNFList k φ)
    (hrej : ∀ x : BitString n, BitString.weight x < t → φ.eval x = false) :
    ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
      fun T ↦ φ.eval (finsetToBitString T) = true).card ≤ maxTransversals n t k := by
  let F := cnfToMonotoneCNF φ
  have hFk : F.IsKCNF k := cnfToMonotoneCNF_isKCNF hk
  have hFthr : F.IsThreshold t := by
    rw [isThreshold_iff]
    intro T hTr
    by_contra hlt
    push Not at hlt
    have hev : φ.eval (finsetToBitString T) = true := by
      rw [eval_eq_true_iff_isTransversal hmono, bitStringSupport_finsetToBitString]
      exact hTr
    have hw : BitString.weight (finsetToBitString T) < t := by
      simpa using hlt
    have hf := hrej (finsetToBitString T) hw
    simp [hev] at hf
  have hsub : ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
      fun T ↦ φ.eval (finsetToBitString T) = true) ⊆ F.transversals t := by
    intro T hT
    obtain ⟨hTp, hev⟩ := mem_filter.mp hT
    obtain ⟨_, hTc⟩ := mem_powersetCard.mp hTp
    rw [eval_eq_true_iff_isTransversal hmono, bitStringSupport_finsetToBitString] at hev
    exact mem_transversals.mpr ⟨hev, hTc⟩
  have hcard_le := card_le_card hsub
  by_cases hsat : φ.eval (fun _ ↦ true) = true
  · have htr_all := (eval_eq_true_iff_isTransversal hmono (fun _ ↦ true)).mp hsat
    have hcard_supp : (bitStringSupport (fun _ : Fin n ↦ true)).card = n := by
      rw [card_bitStringSupport]; simp [BitString.weight]
    have hvc_ge : n ≤ F.vars.card := by
      have hle := card_le_card (isTransversal_iff.mp htr_all).1
      dsimp only [F]
      omega
    have hvc_le : F.vars.card ≤ n := by
      simpa using card_le_card (subset_univ F.vars)
    have hmax := numTransversals_le_maxTransversals hFk hFthr
    have hvc : F.vars.card = n := by omega
    rw [hvc, numTransversals_eq_card_transversals] at hmax
    exact hcard_le.trans hmax
  · have hemp : ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro T hT
      have hev := (mem_filter.mp hT).2
      have hall : φ.eval (fun _ ↦ true) = true := by
        rw [CNF.eval_eq_true_iff] at hev ⊢
        intro c hc
        obtain ⟨l, hl, hxl⟩ := (Clause.eval_eq_true_iff _ c).mp (hev c hc)
        rw [Clause.eval_eq_true_iff]
        exact ⟨l, hl, ((isMonotoneCNF_iff.mp hmono) c hc l hl).symm⟩
      exact hsat hall
    simp [hemp]

/-- **Fact 1 (`Introduction/circuits.tex:15-19`)**: Every monotone `Σ_3^k` circuit `Fs` computing
`Cslib.threshold n t` satisfies `n.choose t ≤ Fs.length * maxTransversals n t k`. -/
theorem monotoneSigma3_threshold_lower_bound {n t k : ℕ} {Fs : List (CNF (Fin n))}
    (hmono : IsMonotoneSigma3 k Fs) (hcomp : Sigma3Computes Fs (Cslib.threshold n t)) :
    n.choose t ≤ Fs.length * maxTransversals n t k := by
  have hcov : (Finset.univ.powersetCard t : Finset (Finset (Fin n))).card ≤
      (Fs.map fun φ ↦ ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true).card).sum := by
    have hsub : ∀ l : List (CNF (Fin n)),
        ∀ S : Finset (Finset (Fin n)),
        (∀ T ∈ S, ∃ φ ∈ l, φ.eval (finsetToBitString T) = true) →
        S.card ≤ (l.map fun φ ↦
          (S.filter fun T ↦ φ.eval (finsetToBitString T) = true).card).sum := by
      intro l
      induction l with
      | nil =>
        intro S hS
        have hSe : S = ∅ := by
          ext T; simp only [notMem_empty, iff_false]
          intro hT; obtain ⟨_, hm, _⟩ := hS T hT; exact List.not_mem_nil hm
        simp [hSe]
      | cons φ rest ih =>
        intro S hS
        let S₁ := S.filter fun T ↦ φ.eval (finsetToBitString T) = true
        let S₂ := S.filter fun T ↦ ¬ (φ.eval (finsetToBitString T) = true)
        have hsplit : S₁.card + S₂.card = S.card :=
          card_filter_add_card_filter_not (s := S)
            (p := fun T ↦ φ.eval (finsetToBitString T) = true)
        have hih := ih S₂ (fun T hT ↦ by
          obtain ⟨hTS, hnot⟩ := mem_filter.mp hT
          obtain ⟨ψ, hψ, hev⟩ := hS T hTS
          rcases List.mem_cons.mp hψ with rfl | hrest
          · exact (hnot hev).elim
          · exact ⟨ψ, hrest, hev⟩)
        have hmono_sum : (rest.map fun ψ ↦
              (S₂.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card).sum ≤
            (rest.map fun ψ ↦
              (S.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card).sum := by
          clear hS hsplit hih ih
          induction rest with
          | nil => simp
          | cons ψ tl ihtl =>
            simp only [List.map_cons, List.sum_cons]
            have hle : (S₂.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card ≤
                (S.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card :=
              card_le_card (filter_subset_filter _ (filter_subset _ S))
            exact Nat.add_le_add hle ihtl
        simp only [List.map_cons, List.sum_cons]
        dsimp only [S₁] at hsplit
        omega
    refine hsub Fs _ fun T hT ↦ ?_
    have hTc : T.card = t := (mem_powersetCard.mp hT).2
    have hthr : Cslib.threshold n t (finsetToBitString T) = true := by
      rw [threshold_eq_true_iff, weight_finsetToBitString, hTc]
    have hany : (Fs.any fun φ ↦ φ.eval (finsetToBitString T)) = true := by
      rw [sigma3Computes_iff.mp hcomp, hthr]
    simpa [List.any_eq_true] using hany
  have hle_sum : (Fs.map fun φ ↦
      ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true).card).sum ≤
      Fs.length * maxTransversals n t k := by
    have haux : ∀ l : List (CNF (Fin n)), (∀ φ ∈ l, IsMonotoneCNF φ ∧ IsKCNFList k φ) →
        (∀ φ ∈ l, ∀ x : BitString n, BitString.weight x < t → φ.eval x = false) →
        (l.map fun φ ↦ ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
          fun T ↦ φ.eval (finsetToBitString T) = true).card).sum ≤
        l.length * maxTransversals n t k := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons φ rest ih =>
        intro hm hrej
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := card_weight_accept_le_maxTransversals (hm φ List.mem_cons_self).1
          (hm φ List.mem_cons_self).2 (hrej φ List.mem_cons_self)
        have h2 := ih (fun ψ hψ ↦ hm ψ (List.mem_cons_of_mem _ hψ))
          (fun ψ hψ ↦ hrej ψ (List.mem_cons_of_mem _ hψ))
        omega
    refine haux Fs (isMonotoneSigma3_iff.mp hmono) fun φ hφ x hwx ↦ ?_
    have hthr : Cslib.threshold n t x = false := by
      rw [threshold_apply]; exact decide_eq_false (by omega)
    have hany : (Fs.any fun ψ ↦ ψ.eval x) = false := by
      rw [sigma3Computes_iff.mp hcomp, hthr]
    cases hev : φ.eval x
    · rfl
    · exfalso
      have ht' : (Fs.any fun ψ ↦ ψ.eval x) = true := List.any_eq_true.mpr ⟨φ, hφ, hev⟩
      simp [ht'] at hany
  have hcard : (Finset.univ.powersetCard t : Finset (Finset (Fin n))).card = n.choose t := by
    simp [card_powersetCard]
  omega

/-- Real-valued version of Fact 1 (`Introduction/circuits.tex:15-19`): for `1 ≤ k` and `t ≤ n`,
`(n.choose t : ℝ) / (maxTransversals n t k : ℝ) ≤ (Fs.length : ℝ)`. -/
theorem monotoneSigma3_threshold_lower_bound_real {n t k : ℕ} (hk : 1 ≤ k) (ht : t ≤ n)
    {Fs : List (CNF (Fin n))} (hmono : IsMonotoneSigma3 k Fs)
    (hcomp : Sigma3Computes Fs (Cslib.threshold n t)) :
    (n.choose t : ℝ) / (maxTransversals n t k : ℝ) ≤ (Fs.length : ℝ) := by
  have hMpos : (0 : ℝ) < (maxTransversals n t k : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxTransversals hk ht)
  rw [div_le_iff₀ hMpos]
  exact_mod_cast monotoneSigma3_threshold_lower_bound hmono hcomp

/-! ### Fact 2: Greedy Permutation Cover (`Introduction/circuits.tex:20-24`) -/

/-- Any two `t`-element subsets of `Fin n` are related by a permutation of `Fin n`. -/
private theorem exists_perm_image_eq {n : ℕ} {T₁ T₂ : Finset (Fin n)} (hcard : T₁.card = T₂.card) :
    ∃ τ : Equiv.Perm (Fin n), T₁.image τ = T₂ := by
  classical
  have hc1 : Fintype.card {x : Fin n // x ∈ T₁} = Fintype.card {x : Fin n // x ∈ T₂} := by
    simpa only [Fintype.card_coe] using hcard
  have hc2 : Fintype.card {x : Fin n // x ∉ T₁} = Fintype.card {x : Fin n // x ∉ T₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc1]
  obtain ⟨e1⟩ := Fintype.truncEquivOfCardEq hc1
  obtain ⟨e2⟩ := Fintype.truncEquivOfCardEq hc2
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T₁)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ T₂)))
  refine ⟨τ, ?_⟩
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp [τ, hy]
  · intro hx
    refine ⟨(e1.symm ⟨x, hx⟩).1, (e1.symm ⟨x, hx⟩).2, ?_⟩
    simp [τ, (e1.symm ⟨x, hx⟩).2]

/-- Mapping a monotone CNF along a permutation `σ` preserves `vars = univ`, `IsKCNF`, `IsThreshold`,
and pushes `transversals t` forward by `Finset.image σ`. -/
private theorem perm_map_props {n t k : ℕ} {F : MonotoneCNF (Fin n)}
    (hvars : F.vars = Finset.univ) (hk : F.IsKCNF k) (ht : F.IsThreshold t)
    (σ : Equiv.Perm (Fin n)) :
    (F.map σ).vars = Finset.univ ∧
    (F.map σ).IsKCNF k ∧
    (F.map σ).IsThreshold t ∧
    (F.map σ).transversals t = (F.transversals t).image (Finset.image σ) := by
  have hvs : (F.map σ).vars = Finset.univ := by
    rw [map_vars, hvars]
    ext x
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨σ.symm x, by simp⟩
  have hks : (F.map σ).IsKCNF k := map_isKCNF hk σ
  have hts : (F.map σ).IsThreshold t := map_isThreshold ht σ.injective.injOn
  have htr : (F.map σ).transversals t = (F.transversals t).image (Finset.image σ) := by
    ext T
    simp only [mem_transversals, mem_image]
    constructor
    · rintro ⟨hT, hTc⟩
      let S := T.image σ.symm
      have hST : S.image σ = T := by
        ext x; simp only [S, mem_image]
        exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hx ↦ ⟨σ.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
      refine ⟨S, ⟨?_, by rw [card_image_of_injective _ σ.symm.injective, hTc]⟩, hST⟩
      rw [← hST] at hT
      exact (map_isTransversal_image_iff σ.injective.injOn (hvars.symm ▸ subset_univ S)).mp hT
    · rintro ⟨S, ⟨hS, hSc⟩, rfl⟩
      exact ⟨(map_isTransversal_image_iff σ.injective.injOn (hvars.symm ▸ subset_univ S)).mpr hS,
        by rw [card_image_of_injective _ σ.injective, hSc]⟩
  exact ⟨hvs, hks, hts, htr⟩

/-- Attainment of `maxTransversals n t k` by an extremal `t`-threshold monotone `k`-CNF on
`Fin n`. -/
theorem exists_extremal_monotoneCNF (n t k : ℕ) :
    ∃ F : MonotoneCNF (Fin n),
      F.vars = Finset.univ ∧ F.IsKCNF k ∧ F.IsThreshold t ∧
      F.numTransversals t = maxTransversals n t k :=
  exists_extremal_fin n t k

/-- Averaging step for greedy permutation covering: for any subset `U` of `t`-element subsets of
`Fin n`, some coordinate permutation `σ` covers at least `U.card * M / n.choose t` elements of `U`
with `(F₀.map σ).transversals t`. -/
private theorem exists_perm_covers_avg {n t k : ℕ} {F₀ : MonotoneCNF (Fin n)}
    (hvars : F₀.vars = Finset.univ) (hk : F₀.IsKCNF k) (ht : F₀.IsThreshold t)
    (U : Finset (Finset (Fin n))) (hUsub : U ⊆ Finset.univ.powersetCard t) :
    ∃ σ : Equiv.Perm (Fin n),
      U.card * F₀.numTransversals t ≤
        n.choose t * (U ∩ (F₀.map σ).transversals t).card := by
  classical
  let P : Finset (Finset (Fin n)) := Finset.univ.powersetCard t
  have hPcard : P.card = n.choose t := by simp [P, card_powersetCard]
  -- Count permutations covering a given `t`-set `T`.
  let c : Finset (Fin n) → ℕ :=
    fun T ↦ (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      T ∈ (F₀.map σ).transversals t).card
  -- `c T` is constant over all `T ∈ P` by transitivity of `Equiv.Perm (Fin n)` on `t`-sets.
  have hc_const : ∀ T₁ ∈ P, ∀ T₂ ∈ P, c T₁ = c T₂ := by
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨τ, hτ⟩ := exists_perm_image_eq
      ((mem_powersetCard.mp hT₁).2.trans (mem_powersetCard.mp hT₂).2.symm)
    refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      have h1 := (perm_map_props hvars hk ht σ).2.2.2
      have h2 := (perm_map_props hvars hk ht (τ * σ)).2.2.2
      rw [h1, mem_image] at hσ
      obtain ⟨S, hS, hS1⟩ := hσ
      rw [h2, mem_image]
      refine ⟨S, hS, ?_⟩
      rw [← hτ, ← hS1]
      ext x; simp only [mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨σ y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      refine ⟨τ⁻¹ * σ, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      have h1 := (perm_map_props hvars hk ht σ).2.2.2
      have h2 := (perm_map_props hvars hk ht (τ⁻¹ * σ)).2.2.2
      rw [h1, mem_image] at hσ
      obtain ⟨S, hS, hS2⟩ := hσ
      rw [h2, mem_image]
      refine ⟨S, hS, ?_⟩
      ext x; simp only [mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hmem : σ y ∈ T₂ := hS2 ▸ mem_image.mpr ⟨y, hy, rfl⟩
        rw [← hτ, mem_image] at hmem
        obtain ⟨z, hz, hzeq⟩ := hmem
        have : τ⁻¹ (σ y) = z := by
          apply τ.injective; simpa using hzeq.symm
        exact this ▸ hz
      · intro hx
        have hmem : τ x ∈ T₂ := hτ ▸ mem_image.mpr ⟨x, hx, rfl⟩
        rw [← hS2, mem_image] at hmem
        obtain ⟨y, hy, hyeq⟩ := hmem
        refine ⟨y, hy, ?_⟩
        apply τ.injective; simpa using hyeq
  -- Double-count total incidences over `P × Perm (Fin n)`.
  have hsum_P : ∑ T ∈ P, c T = Fintype.card (Equiv.Perm (Fin n)) * F₀.numTransversals t := by
    have hswap : ∑ T ∈ P, c T =
        ∑ σ : Equiv.Perm (Fin n), (P ∩ (F₀.map σ).transversals t).card := by
      simp only [c, card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    rw [hswap]
    have hcard_each : ∀ σ : Equiv.Perm (Fin n),
        (P ∩ (F₀.map σ).transversals t).card = F₀.numTransversals t := by
      intro σ
      have hsub : (F₀.map σ).transversals t ⊆ P := fun T hT ↦
        mem_powersetCard.mpr ⟨subset_univ T, (mem_transversals.mp hT).2⟩
      have hinj_img : Function.Injective (Finset.image (σ : Fin n → Fin n)) :=
        Finset.image_injective σ.injective
      rw [inter_eq_right.mpr hsub, (perm_map_props hvars hk ht σ).2.2.2,
        card_image_of_injective _ hinj_img, numTransversals_eq_card_transversals]
    simp [hcard_each]
  -- Double-count over `U × Perm (Fin n)`.
  have hsum_U : ∑ σ : Equiv.Perm (Fin n), (U ∩ (F₀.map σ).transversals t).card =
      ∑ T ∈ U, c T := by
    simp only [c, card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  -- Multiply by `P.card = n.choose t`.
  have hmul : P.card * ∑ T ∈ U, c T = U.card * ∑ T ∈ P, c T := by
    by_cases hUe : U.Nonempty
    · obtain ⟨T₀, hT₀⟩ := hUe
      have hT₀P : T₀ ∈ P := hUsub hT₀
      have hU_eq : ∑ T ∈ U, c T = U.card * c T₀ := by
        rw [Finset.sum_congr rfl (fun T hT ↦ hc_const T (hUsub hT) T₀ hT₀P),
          Finset.sum_const, smul_eq_mul]
      have hP_eq : ∑ T ∈ P, c T = P.card * c T₀ := by
        rw [Finset.sum_congr rfl (fun T hT ↦ hc_const T hT T₀ hT₀P),
          Finset.sum_const, smul_eq_mul]
      rw [hU_eq, hP_eq]; ring
    · rw [not_nonempty_iff_eq_empty.mp hUe]; simp
  -- Average over `σ : Equiv.Perm (Fin n)`.
  have havg : Fintype.card (Equiv.Perm (Fin n)) * (U.card * F₀.numTransversals t) =
      ∑ σ : Equiv.Perm (Fin n),
        n.choose t * (U ∩ (F₀.map σ).transversals t).card := by
    rw [← Finset.mul_sum, hsum_U, ← hPcard, hmul, hsum_P]
    ring
  by_contra hlt
  push Not at hlt
  have hpos : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, mem_univ _⟩
  have hstrict :
      ∑ σ : Equiv.Perm (Fin n),
        n.choose t * (U ∩ (F₀.map σ).transversals t).card <
      ∑ _σ : Equiv.Perm (Fin n), (U.card * F₀.numTransversals t) :=
    Finset.sum_lt_sum_of_nonempty hpos (fun σ _ ↦ hlt σ)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hstrict
  omega

/-- **Fact 2 (`Introduction/circuits.tex:20-24`)**: For all `n t k : ℕ` with `t ≤ n` and
`1 ≤ maxTransversals n t k`, there exists a monotone `Σ_3^k` circuit `Fs` computing
`Cslib.threshold n t` with top fan-in at most `n * n.choose t / maxTransversals n t k + 1`. -/
theorem monotoneSigma3_threshold_upper_bound {n t k : ℕ} (ht : t ≤ n)
    (hMpos : 1 ≤ maxTransversals n t k) :
    ∃ Fs : List (CNF (Fin n)),
      IsMonotoneSigma3 k Fs ∧
      Sigma3Computes Fs (Cslib.threshold n t) ∧
      Fs.length ≤ (n * n.choose t) / maxTransversals n t k + 1 := by
  classical
  obtain ⟨F₀, hvars, hk, hthr, hnum⟩ := exists_extremal_monotoneCNF n t k
  let M := maxTransversals n t k
  let N := n.choose t
  have hNpos : 1 ≤ N := Nat.choose_pos ht
  have hMleN : M ≤ N := by
    dsimp only [M]
    rw [← hnum, numTransversals_eq_card_transversals]
    have hsub : F₀.transversals t ⊆ Finset.univ.powersetCard t := fun T hT ↦
      mem_powersetCard.mpr ⟨subset_univ T, (mem_transversals.mp hT).2⟩
    exact (card_le_card hsub).trans (by simp [N, card_powersetCard])
  -- Inductive greedy construction: after `m` steps, uncovered set has size `≤ N * (1 - M / N)^m`.
  have hgreedy : ∀ m : ℕ, ∃ σs : List (Equiv.Perm (Fin n)), σs.length = m ∧
      ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ ∀ σ ∈ σs, T ∉ (F₀.map σ).transversals t).card ≤
      ((N : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      simp [N, card_powersetCard]
    | succ m ih =>
      obtain ⟨σs, hlen, hcard⟩ := ih
      let U := (Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ ∀ σ ∈ σs, T ∉ (F₀.map σ).transversals t
      have hUsub : U ⊆ Finset.univ.powersetCard t := filter_subset _ _
      obtain ⟨σ, hσ⟩ := exists_perm_covers_avg hvars hk hthr U hUsub
      rw [hnum] at hσ
      refine ⟨σ :: σs, by simp [hlen], ?_⟩
      let U' := (Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ ∀ τ ∈ σ :: σs, T ∉ (F₀.map τ).transversals t
      have hU'_eq : U' = U \ (F₀.map σ).transversals t := by
        ext T; simp only [U', U, mem_filter, mem_sdiff, List.mem_cons, forall_eq_or_imp]; tauto
      have hU'_card : U'.card + (U ∩ (F₀.map σ).transversals t).card = U.card := by
        rw [hU'_eq, card_sdiff_add_card_inter]
      have hstep : (U'.card : ℝ) ≤ (U.card : ℝ) * (1 - (M : ℝ) / (N : ℝ)) := by
        have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
        have hσR : (U.card : ℝ) * (M : ℝ) ≤
            (N : ℝ) * ((U ∩ (F₀.map σ).transversals t).card : ℝ) := by
          exact_mod_cast hσ
        have hsplitR : (U'.card : ℝ) + ((U ∩ (F₀.map σ).transversals t).card : ℝ) =
            (U.card : ℝ) := by exact_mod_cast hU'_card
        have hdiv : (U.card : ℝ) * ((M : ℝ) / (N : ℝ)) ≤
            ((U ∩ (F₀.map σ).transversals t).card : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ hNposR]
          linarith
        linarith
      have hfac_nn : (0 : ℝ) ≤ 1 - (M : ℝ) / (N : ℝ) := by
        have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
        have hle : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMleN
        rw [sub_nonneg, div_le_one hNposR]
        exact hle
      calc (U'.card : ℝ) ≤ (U.card : ℝ) * (1 - (M : ℝ) / (N : ℝ)) := hstep
        _ ≤ ((N : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ m) * (1 - (M : ℝ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard hfac_nn
        _ = (N : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ (m + 1) := by ring
  let m := (n * N) / M + 1
  obtain ⟨σs, hlen, hrem⟩ := hgreedy m
  -- Prove the uncovered set is empty!
  have hcov : ∀ T ∈ (Finset.univ.powersetCard t : Finset (Finset (Fin n))),
      ∃ σ ∈ σs, T ∈ (F₀.map σ).transversals t := by
    let U := (Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
      fun T ↦ ∀ σ ∈ σs, T ∉ (F₀.map σ).transversals t
    have hUzero : U.card = 0 := by
      have hlt1 : (U.card : ℝ) < 1 := by
        by_cases hn0 : n = 0
        · subst hn0
          have ht0 : t = 0 := by omega
          subst ht0
          have hN1 : N = 1 := rfl
          have hM1 : M = 1 := by omega
          have hm1 : m = 1 := by simp [m, hN1, hM1]
          have h0 : (N : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ m = 0 := by
            simp [hN1, hM1, hm1]
          linarith
        · have hn1 : 1 ≤ n := by omega
          have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast Nat.choose_le_two_pow n t
          have h2lt : (2 : ℝ) < Real.exp 1 := by
            have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
            linarith
          have hN_lt_exp : (N : ℝ) < Real.exp (n : ℝ) := by
            have hpow : (2 : ℝ) ^ n < (Real.exp 1) ^ n :=
              pow_lt_pow_left₀ h2lt (by norm_num) (by omega)
            rw [← Real.exp_nat_mul, mul_one] at hpow
            exact hN_le_pow.trans_lt hpow
          have hfac : 1 - (M : ℝ) / (N : ℝ) ≤ Real.exp (-((M : ℝ) / (N : ℝ))) := by
            have := Real.add_one_le_exp (-((M : ℝ) / (N : ℝ)))
            linarith
          have hfac_nn : (0 : ℝ) ≤ 1 - (M : ℝ) / (N : ℝ) := by
            have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
            rw [sub_nonneg, div_le_one hNposR]
            exact_mod_cast hMleN
          have hpow_le : (1 - (M : ℝ) / (N : ℝ)) ^ m ≤
              Real.exp (-((m : ℝ) * ((M : ℝ) / (N : ℝ)))) := by
            calc (1 - (M : ℝ) / (N : ℝ)) ^ m
                ≤ (Real.exp (-((M : ℝ) / (N : ℝ)))) ^ m := pow_le_pow_left₀ hfac_nn hfac m
              _ = Real.exp ((m : ℝ) * (-((M : ℝ) / (N : ℝ)))) := by rw [← Real.exp_nat_mul]
              _ = Real.exp (-((m : ℝ) * ((M : ℝ) / (N : ℝ)))) := by ring_nf
          have hmM : n * N < m * M := by
            have hdiv : ((n * N) / M) * M + (n * N) % M = n * N := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod (n * N) M
            have hmod : (n * N) % M < M := Nat.mod_lt _ hMpos
            have hm_eq : m * M = ((n * N) / M) * M + M := by simp [m, Nat.add_mul]
            omega
          have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
          have hexp_gt : (n : ℝ) < (m : ℝ) * ((M : ℝ) / (N : ℝ)) := by
            rw [← mul_div_assoc, lt_div_iff₀ hNposR]
            exact_mod_cast hmM
          have hprod : (N : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ m < 1 := by
            calc (N : ℝ) * (1 - (M : ℝ) / (N : ℝ)) ^ m
                ≤ (N : ℝ) * Real.exp (-((m : ℝ) * ((M : ℝ) / (N : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hpow_le hNposR.le
              _ < Real.exp (n : ℝ) * Real.exp (-((m : ℝ) * ((M : ℝ) / (N : ℝ)))) :=
                  mul_lt_mul_of_pos_right hN_lt_exp (Real.exp_pos _)
              _ = Real.exp ((n : ℝ) - (m : ℝ) * ((M : ℝ) / (N : ℝ))) := by
                  rw [← Real.exp_add]; ring_nf
              _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
              _ = 1 := Real.exp_zero
          exact hrem.trans_lt hprod
      have : U.card < 1 := by exact_mod_cast hlt1
      omega
    intro T hT
    by_contra hnot
    push Not at hnot
    have hmem : T ∈ U := mem_filter.mpr ⟨hT, hnot⟩
    have := card_pos.mpr ⟨T, hmem⟩
    omega
  -- Convert `σs` to a monotone `Σ_3^k` circuit `Fs`.
  let permToCNF : Equiv.Perm (Fin n) → CNF (Fin n) := fun σ ↦ monotoneCNFToCNF (F₀.map σ)
  let Fs : List (CNF (Fin n)) := σs.map permToCNF
  refine ⟨Fs, ?_, ?_, by simp [Fs, hlen, m, N, M]⟩
  · rw [isMonotoneSigma3_iff]
    intro φ hφ
    obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hφ
    exact ⟨monotoneCNFToCNF_isMonotone _,
      monotoneCNFToCNF_isKCNFList (perm_map_props hvars hk hthr σ).2.1⟩
  · rw [sigma3Computes_iff]
    intro x
    by_cases hwx : t ≤ BitString.weight x
    · have hthr_x : Cslib.threshold n t x = true := threshold_eq_true_iff.mpr hwx
      rw [hthr_x]
      have hcard_supp : t ≤ (bitStringSupport x).card := by simpa using hwx
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard_supp
      obtain ⟨σ, hσmem, hTtr⟩ := hcov T (mem_powersetCard.mpr ⟨subset_univ T, hTcard⟩)
      have htr_x : (F₀.map σ).IsTransversal (bitStringSupport x) := by
        obtain ⟨hTrT, -⟩ := mem_transversals.mp hTtr
        rw [isTransversal_iff] at hTrT ⊢
        refine ⟨(perm_map_props hvars hk hthr σ).1.symm ▸ subset_univ _, fun C hC ↦ ?_⟩
        obtain ⟨v, hvT, hvC⟩ := hTrT.2 C hC
        exact ⟨v, hTsub hvT, hvC⟩
      rw [List.any_eq_true]
      refine ⟨permToCNF σ, List.mem_map.mpr ⟨σ, hσmem, rfl⟩, ?_⟩
      exact (eval_monotoneCNFToCNF_eq_true_iff (perm_map_props hvars hk hthr σ).1 x).mpr htr_x
    · push Not at hwx
      have hthr_x : Cslib.threshold n t x = false := by
        rw [threshold_apply]; exact decide_eq_false (by omega)
      rw [hthr_x]
      cases hany : Fs.any fun φ ↦ φ.eval x
      · rfl
      · exfalso
        obtain ⟨φ, hφ, hev⟩ := List.any_eq_true.mp hany
        obtain ⟨σ, -, rfl⟩ := List.mem_map.mp hφ
        have htr := (eval_monotoneCNFToCNF_eq_true_iff
          (perm_map_props hvars hk hthr σ).1 x).mp hev
        have hle := (isThreshold_iff.mp (perm_map_props hvars hk hthr σ).2.2.1) _ htr
        rw [card_bitStringSupport] at hle
        omega

/-! ### CCC'24 Theorem: Local Enumeration to `Σ_3^k` Lower Bounds and `k`-SAT (`intro.tex:24-31`) -/

/-- A `TimeM`-instrumented deterministic local enumeration algorithm `Enum(k, t)` that, on any
`k`-CNF `φ` on `n` variables rejecting all inputs of weight `< t`, enumerates all satisfying
assignments of `φ` of weight `t` in time at most `bound n t` (charging at least one tick per
output assignment). -/
structure LocalEnumerator (k : ℕ) (bound : ℕ → ℕ → ℕ) where
  /-- Computable enumerator returning a list of weight-`t` satisfying assignments and its time. -/
  run : ∀ {n : ℕ}, CNF (Fin n) → ℕ → TimeM ℕ (List (BitString n))
  /-- Every returned assignment is a satisfying assignment of weight `t`. -/
  sound : ∀ {n t : ℕ} {φ : CNF (Fin n)} {x : BitString n},
    x ∈ (run φ t).ret → φ.eval x = true ∧ BitString.weight x = t
  /-- Completeness: on any `k`-CNF rejecting all inputs of weight `< t`, every satisfying
  assignment of weight `t` appears in `(run φ t).ret`. -/
  complete : ∀ {n t : ℕ} {φ : CNF (Fin n)},
    IsKCNFList k φ → (∀ y : BitString n, BitString.weight y < t → φ.eval y = false) →
    ∀ x : BitString n, φ.eval x = true → BitString.weight x = t → x ∈ (run φ t).ret
  /-- The output list is duplicate-free. -/
  nodup : ∀ {n t : ℕ} (φ : CNF (Fin n)), (run φ t).ret.Nodup
  /-- Honest output-size accounting: emitting `ret` takes at least `ret.length` ticks. -/
  length_le_time : ∀ {n t : ℕ} (φ : CNF (Fin n)), (run φ t).ret.length ≤ (run φ t).time
  /-- Worst-case time upper bound `bound n t` on `k`-CNFs rejecting all inputs of weight `< t`. -/
  time_le : ∀ {n t : ℕ} {φ : CNF (Fin n)},
    IsKCNFList k φ → (∀ y : BitString n, BitString.weight y < t → φ.eval y = false) →
    (run φ t).time ≤ bound n t

/-- **CCC'24 Theorem, Part (1) (`Introduction/intro.tex:24-28`)**: A local enumerator `Enum(k, t)`
running in time `bound n t` implies that every (possibly non-monotone) `Σ_3^k` circuit computing
`Cslib.threshold n t` has top fan-in at least `n.choose t / bound n t`. -/
theorem sigma3_threshold_lower_bound_of_localEnumerator {k : ℕ} {bound : ℕ → ℕ → ℕ}
    (E : LocalEnumerator k bound) {n t : ℕ} {Fs : List (CNF (Fin n))}
    (hk : IsSigma3 k Fs) (hcomp : Sigma3Computes Fs (Cslib.threshold n t)) :
    n.choose t ≤ Fs.length * bound n t := by
  have hcov : (Finset.univ.powersetCard t : Finset (Finset (Fin n))).card ≤
      (Fs.map fun φ ↦ ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true).card).sum := by
    have hsub : ∀ l : List (CNF (Fin n)), ∀ S : Finset (Finset (Fin n)),
        (∀ T ∈ S, ∃ φ ∈ l, φ.eval (finsetToBitString T) = true) →
        S.card ≤ (l.map fun φ ↦
          (S.filter fun T ↦ φ.eval (finsetToBitString T) = true).card).sum := by
      intro l
      induction l with
      | nil =>
        intro S hS
        have hSe : S = ∅ := by
          ext T; simp only [notMem_empty, iff_false]
          intro hT; obtain ⟨_, hm, _⟩ := hS T hT; exact List.not_mem_nil hm
        simp [hSe]
      | cons φ rest ih =>
        intro S hS
        let S₁ := S.filter fun T ↦ φ.eval (finsetToBitString T) = true
        let S₂ := S.filter fun T ↦ ¬ (φ.eval (finsetToBitString T) = true)
        have hsplit : S₁.card + S₂.card = S.card :=
          card_filter_add_card_filter_not (s := S)
            (p := fun T ↦ φ.eval (finsetToBitString T) = true)
        have hih := ih S₂ (fun T hT ↦ by
          obtain ⟨hTS, hnot⟩ := mem_filter.mp hT
          obtain ⟨ψ, hψ, hev⟩ := hS T hTS
          rcases List.mem_cons.mp hψ with rfl | hrest
          · exact (hnot hev).elim
          · exact ⟨ψ, hrest, hev⟩)
        have hmono_sum : (rest.map fun ψ ↦
              (S₂.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card).sum ≤
            (rest.map fun ψ ↦
              (S.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card).sum := by
          clear hS hsplit hih ih
          induction rest with
          | nil => simp
          | cons ψ tl ihtl =>
            simp only [List.map_cons, List.sum_cons]
            have hle : (S₂.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card ≤
                (S.filter fun T ↦ ψ.eval (finsetToBitString T) = true).card :=
              card_le_card (filter_subset_filter _ (filter_subset _ S))
            exact Nat.add_le_add hle ihtl
        simp only [List.map_cons, List.sum_cons]
        dsimp only [S₁] at hsplit
        omega
    refine hsub Fs _ fun T hT ↦ ?_
    have hTc : T.card = t := (mem_powersetCard.mp hT).2
    have hthr : Cslib.threshold n t (finsetToBitString T) = true := by
      rw [threshold_eq_true_iff, weight_finsetToBitString, hTc]
    have hany : (Fs.any fun φ ↦ φ.eval (finsetToBitString T)) = true := by
      rw [sigma3Computes_iff.mp hcomp, hthr]
    simpa [List.any_eq_true] using hany
  have hle_each : ∀ φ ∈ Fs,
      ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true).card ≤ bound n t := by
    intro φ hφ
    have hrej : ∀ y : BitString n, BitString.weight y < t → φ.eval y = false := by
      intro y hwy
      have hthr : Cslib.threshold n t y = false := by
        rw [threshold_apply]; exact decide_eq_false (by omega)
      have hany : (Fs.any fun ψ ↦ ψ.eval y) = false := by
        rw [sigma3Computes_iff.mp hcomp, hthr]
      cases hev : φ.eval y
      · rfl
      · exfalso
        have ht' : (Fs.any fun ψ ↦ ψ.eval y) = true := List.any_eq_true.mpr ⟨φ, hφ, hev⟩
        simp [ht'] at hany
    have hsub : ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true).image finsetToBitString ⊆
        ((E.run φ t).ret).toFinset := by
      intro x hx
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
      obtain ⟨hTp, hev⟩ := mem_filter.mp hT
      have hTc : T.card = t := (mem_powersetCard.mp hTp).2
      rw [List.mem_toFinset]
      exact E.complete (isSigma3_iff.mp hk φ hφ) hrej (finsetToBitString T) hev (by simp [hTc])
    have hinj : Function.Injective (finsetToBitString (n := n)) :=
      Function.LeftInverse.injective bitStringSupport_finsetToBitString
    calc ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
          fun T ↦ φ.eval (finsetToBitString T) = true).card
        = (((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
          fun T ↦ φ.eval (finsetToBitString T) = true).image finsetToBitString).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ ((E.run φ t).ret).toFinset.card := card_le_card hsub
      _ ≤ (E.run φ t).ret.length := List.toFinset_card_le _
      _ ≤ (E.run φ t).time := E.length_le_time φ
      _ ≤ bound n t := E.time_le (isSigma3_iff.mp hk φ hφ) hrej
  have hsum_le : ∀ l : List (CNF (Fin n)), (∀ φ ∈ l,
      ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true).card ≤ bound n t) →
      (l.map fun φ ↦ ((Finset.univ.powersetCard t : Finset (Finset (Fin n))).filter
        fun T ↦ φ.eval (finsetToBitString T) = true).card).sum ≤ l.length * bound n t := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons φ rest ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h φ List.mem_cons_self
      have h2 := ih (fun ψ hψ ↦ h ψ (List.mem_cons_of_mem _ hψ))
      omega
  have hcard : (Finset.univ.powersetCard t : Finset (Finset (Fin n))).card = n.choose t := by
    simp [card_powersetCard]
  have := hcov.trans (hsum_le Fs hle_each)
  omega

/-- Bitwise complement of a `BitString n`. -/
def flipBitString {n : ℕ} (x : BitString n) : BitString n :=
  fun i ↦ !x i

/-- Negate the polarity of every literal in a propositional `CNF (Fin n)`. -/
def flipCNF {n : ℕ} (φ : CNF (Fin n)) : CNF (Fin n) :=
  φ.map fun c ↦ c.map fun l ↦ (l.1, !l.2)

/-- `flipCNF` preserves clause width `k`. -/
theorem flipCNF_isKCNFList {n k : ℕ} {φ : CNF (Fin n)} (hk : IsKCNFList k φ) :
    IsKCNFList k (flipCNF φ) := by
  rw [isKCNFList_iff] at hk ⊢
  intro c hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  rw [List.length_map]
  exact hk c' hc'

/-- Evaluating `flipCNF φ` on `flipBitString x` equals `φ.eval x`. -/
theorem eval_flipCNF_flipBitString {n : ℕ} (φ : CNF (Fin n)) (x : BitString n) :
    (flipCNF φ).eval (flipBitString x) = φ.eval x := by
  have hlit : ∀ l : Literal (Fin n),
      Literal.eval (flipBitString x) (l.1, !l.2) = Literal.eval x l := by
    intro l
    simp only [Literal.eval, flipBitString]
    cases x l.1 <;> cases l.2 <;> rfl
  have hclause : ∀ c : Clause (Fin n),
      Clause.eval (flipBitString x) (c.map fun l ↦ (l.1, !l.2)) = Clause.eval x c := by
    intro c
    induction c with
    | nil => rfl
    | cons l ls ih =>
      simp only [Clause.eval, List.map_cons, List.any_cons] at ih ⊢
      rw [hlit l, ih]
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [flipCNF, CNF.eval, List.map_cons, List.all_cons] at ih ⊢
    rw [hclause c, ih]

/-- Complementary bitstrings have weights summing to `n`. -/
theorem weight_add_weight_flipBitString {n : ℕ} (x : BitString n) :
    BitString.weight x + BitString.weight (flipBitString x) = n := by
  simp only [BitString.weight, flipBitString, Bool.not_eq_true']
  have hsplit := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ x i = true)
  simp only [Bool.not_eq_true] at hsplit
  simpa using hsplit

/-- Helper loop for `solveKSAT`: scan weights `0, 1, ..., d` in order, checking `φ` and `flipCNF φ`
at each weight and stopping as soon as a satisfying assignment is found. -/
def solveKSATLoop {k : ℕ} {bound : ℕ → ℕ → ℕ} (E : LocalEnumerator k bound)
    {n : ℕ} (φ : CNF (Fin n)) : ℕ → TimeM ℕ (Option (BitString n))
  | 0 => do
    TimeM.tick 1
    let r1 ← E.run φ 0
    match r1.find? (fun x ↦ φ.eval x) with
    | some x => return some x
    | none =>
      let r2 ← E.run (flipCNF φ) 0
      match r2.find? (fun x ↦ (flipCNF φ).eval x) with
      | some x => return some (flipBitString x)
      | none => return none
  | d + 1 => do
    let prev ← solveKSATLoop E φ d
    match prev with
    | some x => return some x
    | none =>
      TimeM.tick 1
      let r1 ← E.run φ (d + 1)
      match r1.find? (fun x ↦ φ.eval x) with
      | some x => return some x
      | none =>
        let r2 ← E.run (flipCNF φ) (d + 1)
        match r2.find? (fun x ↦ (flipCNF φ).eval x) with
        | some x => return some (flipBitString x)
        | none => return none

/-- Deterministic `k`-SAT solver from a local enumerator `E : LocalEnumerator k bound`
(`Introduction/intro.tex:28-31`). -/
def solveKSAT {k : ℕ} {bound : ℕ → ℕ → ℕ} (E : LocalEnumerator k bound)
    {n : ℕ} (φ : CNF (Fin n)) : TimeM ℕ (Option (BitString n)) :=
  solveKSATLoop E φ (n / 2)

/-- Soundness of `solveKSATLoop`: any returned assignment satisfies `φ`. -/
private theorem solveKSATLoop_sound {k : ℕ} {bound : ℕ → ℕ → ℕ} (E : LocalEnumerator k bound)
    {n : ℕ} {φ : CNF (Fin n)} :
    ∀ d : ℕ, ∀ x : BitString n, (solveKSATLoop E φ d).ret = some x → φ.eval x = true := by
  intro d
  induction d with
  | zero =>
    intro x hx
    simp only [solveKSATLoop, TimeM.ret_bind] at hx
    cases hf1 : (E.run φ 0).ret.find? (fun y ↦ φ.eval y) with
    | some y =>
      simp only [hf1, TimeM.ret_pure, Option.some.injEq] at hx
      subst hx
      exact List.find?_some (p := fun y ↦ φ.eval y) hf1
    | none =>
      simp only [hf1, TimeM.ret_bind] at hx
      cases hf2 : (E.run (flipCNF φ) 0).ret.find? (fun y ↦ (flipCNF φ).eval y) with
      | some y =>
        simp only [hf2, TimeM.ret_pure, Option.some.injEq] at hx
        subst hx
        rw [← eval_flipCNF_flipBitString]
        have hinv : flipBitString (flipBitString y) = y := by
          funext i; simp [flipBitString]
        rw [hinv]
        exact List.find?_some (p := fun y ↦ (flipCNF φ).eval y) hf2
      | none => simp [hf2] at hx
  | succ d ih =>
    intro x hx
    simp only [solveKSATLoop, TimeM.ret_bind] at hx
    cases hp : (solveKSATLoop E φ d).ret with
    | some y =>
      simp only [hp, TimeM.ret_pure, Option.some.injEq] at hx
      subst hx
      exact ih y hp
    | none =>
      simp only [hp, TimeM.ret_bind] at hx
      cases hf1 : (E.run φ (d + 1)).ret.find? (fun y ↦ φ.eval y) with
      | some y =>
        simp only [hf1, TimeM.ret_pure, Option.some.injEq] at hx
        subst hx
        exact List.find?_some (p := fun y ↦ φ.eval y) hf1
      | none =>
        simp only [hf1, TimeM.ret_bind] at hx
        cases hf2 : (E.run (flipCNF φ) (d + 1)).ret.find? (fun y ↦ (flipCNF φ).eval y) with
        | some y =>
          simp only [hf2, TimeM.ret_pure, Option.some.injEq] at hx
          subst hx
          rw [← eval_flipCNF_flipBitString]
          have hinv : flipBitString (flipBitString y) = y := by
            funext i; simp [flipBitString]
          rw [hinv]
          exact List.find?_some (p := fun y ↦ (flipCNF φ).eval y) hf2
        | none => simp [hf2] at hx

/-- Soundness of `solveKSAT`: whenever `solveKSAT` returns `some x`, `x` satisfies `φ`. -/
theorem solveKSAT_sound {k : ℕ} {bound : ℕ → ℕ → ℕ} (E : LocalEnumerator k bound)
    {n : ℕ} {φ : CNF (Fin n)} {x : BitString n}
    (h : (solveKSAT E φ).ret = some x) : φ.eval x = true :=
  solveKSATLoop_sound E (n / 2) x h

/-- If `solveKSATLoop E φ d` returns `none`, then neither `φ` nor `flipCNF φ` has a satisfying
assignment of weight `≤ d`. -/
private theorem solveKSATLoop_none_rejects {k : ℕ} {bound : ℕ → ℕ → ℕ} (E : LocalEnumerator k bound)
    {n : ℕ} {φ : CNF (Fin n)} (hk : IsKCNFList k φ) :
    ∀ d : ℕ, (solveKSATLoop E φ d).ret = none →
      (∀ y : BitString n, BitString.weight y ≤ d → φ.eval y = false) ∧
      (∀ y : BitString n, BitString.weight y ≤ d → (flipCNF φ).eval y = false) := by
  intro d
  induction d with
  | zero =>
    intro hnone
    simp only [solveKSATLoop, TimeM.ret_bind] at hnone
    cases hf1 : (E.run φ 0).ret.find? (fun y ↦ φ.eval y) with
    | some _ => simp [hf1] at hnone
    | none =>
      simp only [hf1, TimeM.ret_bind] at hnone
      cases hf2 : (E.run (flipCNF φ) 0).ret.find? (fun y ↦ (flipCNF φ).eval y) with
      | some _ => simp [hf2] at hnone
      | none =>
        constructor
        · intro y hwy
          have hw0 : BitString.weight y = 0 := by omega
          cases hev : φ.eval y
          · rfl
          · exfalso
            have hmem := E.complete hk (fun _ h ↦ by omega) y hev hw0
            have := List.find?_eq_none.mp hf1 y hmem
            simp [hev] at this
        · intro y hwy
          have hw0 : BitString.weight y = 0 := by omega
          cases hev : (flipCNF φ).eval y
          · rfl
          · exfalso
            have hmem := E.complete (flipCNF_isKCNFList hk) (fun _ h ↦ by omega) y hev hw0
            have := List.find?_eq_none.mp hf2 y hmem
            simp [hev] at this
  | succ d ih =>
    intro hnone
    simp only [solveKSATLoop, TimeM.ret_bind] at hnone
    cases hp : (solveKSATLoop E φ d).ret with
    | some _ => simp [hp] at hnone
    | none =>
      obtain ⟨hrej1, hrej2⟩ := ih hp
      simp only [hp, TimeM.ret_bind] at hnone
      cases hf1 : (E.run φ (d + 1)).ret.find? (fun y ↦ φ.eval y) with
      | some _ => simp [hf1] at hnone
      | none =>
        simp only [hf1, TimeM.ret_bind] at hnone
        cases hf2 : (E.run (flipCNF φ) (d + 1)).ret.find? (fun y ↦ (flipCNF φ).eval y) with
        | some _ => simp [hf2] at hnone
        | none =>
          constructor
          · intro y hwy
            by_cases hle : BitString.weight y ≤ d
            · exact hrej1 y hle
            · have hweq : BitString.weight y = d + 1 := by omega
              cases hev : φ.eval y
              · rfl
              · exfalso
                have hmem := E.complete hk (fun z hz ↦ hrej1 z (by omega)) y hev hweq
                have := List.find?_eq_none.mp hf1 y hmem
                simp [hev] at this
          · intro y hwy
            by_cases hle : BitString.weight y ≤ d
            · exact hrej2 y hle
            · have hweq : BitString.weight y = d + 1 := by omega
              cases hev : (flipCNF φ).eval y
              · rfl
              · exfalso
                have hmem := E.complete (flipCNF_isKCNFList hk)
                  (fun z hz ↦ hrej2 z (by omega)) y hev hweq
                have := List.find?_eq_none.mp hf2 y hmem
                simp [hev] at this

/-- **CCC'24 Theorem, Part (2) — Completeness (`Introduction/intro.tex:28-31`)**: If a `k`-CNF `φ`
is satisfiable, `solveKSAT E φ` returns `some x` with `φ.eval x = true`. -/
theorem solveKSAT_complete {k : ℕ} {bound : ℕ → ℕ → ℕ} (E : LocalEnumerator k bound)
    {n : ℕ} {φ : CNF (Fin n)} (hk : IsKCNFList k φ)
    (hsat : ∃ x : BitString n, φ.eval x = true) :
    ∃ x : BitString n, (solveKSAT E φ).ret = some x ∧ φ.eval x = true := by
  cases hres : (solveKSAT E φ).ret with
  | some x => exact ⟨x, rfl, solveKSAT_sound E hres⟩
  | none =>
    exfalso
    obtain ⟨hrej1, hrej2⟩ := solveKSATLoop_none_rejects E hk (n / 2) hres
    obtain ⟨x, hx⟩ := hsat
    have hsum := weight_add_weight_flipBitString x
    by_cases hle : BitString.weight x ≤ n / 2
    · have hf := hrej1 x hle
      simp [hx] at hf
    · have hle' : BitString.weight (flipBitString x) ≤ n / 2 := by omega
      have hf := hrej2 (flipBitString x) hle'
      rw [eval_flipCNF_flipBitString] at hf
      simp [hx] at hf

/-- **CCC'24 Theorem, Part (2) — Running Time (`Introduction/intro.tex:28-31`)**: `solveKSAT E φ`
runs in time at most `∑ t ∈ range (n / 2 + 1), (2 * bound n t + 1)`. -/
theorem solveKSAT_time_le {k : ℕ} {bound : ℕ → ℕ → ℕ} (E : LocalEnumerator k bound)
    {n : ℕ} {φ : CNF (Fin n)} (hk : IsKCNFList k φ) :
    (solveKSAT E φ).time ≤ ∑ t ∈ Finset.range (n / 2 + 1), (2 * bound n t + 1) := by
  have hloop : ∀ d : ℕ,
      (solveKSATLoop E φ d).time ≤ ∑ t ∈ Finset.range (d + 1), (2 * bound n t + 1) := by
    intro d
    induction d with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
      simp only [solveKSATLoop, TimeM.time_bind, TimeM.time_tick]
      have ht1 : (E.run φ 0).time ≤ bound n 0 := E.time_le hk (fun _ h ↦ by omega)
      have ht2 : (E.run (flipCNF φ) 0).time ≤ bound n 0 :=
        E.time_le (flipCNF_isKCNFList hk) (fun _ h ↦ by omega)
      cases hf1 : (E.run φ 0).ret.find? (fun y ↦ φ.eval y) with
      | some _ =>
        dsimp only
        simp only [TimeM.time_pure]
        omega
      | none =>
        dsimp only
        simp only [TimeM.time_bind]
        cases hf2 : (E.run (flipCNF φ) 0).ret.find? (fun y ↦ (flipCNF φ).eval y) with
        | some _ => dsimp only; simp only [TimeM.time_pure]; omega
        | none => dsimp only; simp only [TimeM.time_pure]; omega
    | succ d ih =>
      rw [Finset.sum_range_succ]
      simp only [solveKSATLoop, TimeM.time_bind]
      cases hp : (solveKSATLoop E φ d).ret with
      | some _ =>
        dsimp only
        simp only [TimeM.time_pure]
        omega
      | none =>
        obtain ⟨hrej1, hrej2⟩ := solveKSATLoop_none_rejects E hk d hp
        have ht1 : (E.run φ (d + 1)).time ≤ bound n (d + 1) :=
          E.time_le hk (fun y hy ↦ hrej1 y (by omega))
        have ht2 : (E.run (flipCNF φ) (d + 1)).time ≤ bound n (d + 1) :=
          E.time_le (flipCNF_isKCNFList hk) (fun y hy ↦ hrej2 y (by omega))
        dsimp only
        simp only [TimeM.time_bind, TimeM.time_tick]
        cases hf1 : (E.run φ (d + 1)).ret.find? (fun y ↦ φ.eval y) with
        | some _ => dsimp only; simp only [TimeM.time_pure]; omega
        | none =>
          dsimp only
          simp only [TimeM.time_bind]
          cases hf2 : (E.run (flipCNF φ) (d + 1)).ret.find? (fun y ↦ (flipCNF φ).eval y) with
          | some _ => dsimp only; simp only [TimeM.time_pure]; omega
          | none => dsimp only; simp only [TimeM.time_pure]; omega
  exact hloop (n / 2)

end Papers.arxiv_2601_04072
