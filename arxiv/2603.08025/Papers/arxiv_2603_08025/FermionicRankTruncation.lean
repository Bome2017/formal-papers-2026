module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Mokhtar, Noboru Inoue, Takashi
   Tsuchimochi, "Classically Driven Hybrid Quantum Algorithms with Sequential Givens Rotations
   for Reduced Measurement Cost", arXiv:2603.08025, https://arxiv.org/abs/2603.08025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08025.FermionicBCH
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fermionic Excitation-Rank Bounds, Strict-Equality Counterexample, and Truncation

Formalizes the commutator excitation-rank analysis (`main.tex:388-397`, Eqs. `rankcommutator`,
`rankdoublecommutator`), high-rank BCH stability (`main.tex:471`), a `4`-orbital counterexample to
strict rank equality, and amplitude / rank-aware Hamiltonian truncation (`main.tex:466-472`) of
Mokhtar–Inoue–Tsuchimochi (`arXiv:2603.08025`).

## Main definitions

* `normalOrderedSpan`: `ℂ`-submodule spanned by normal-ordered excitation operators of rank in
  `[rMin, rMax]`.
* `FermionTerm`, `evalFermionTerms`, `ampTruncate`, `rankAwareTruncate`: weighted normal-ordered
  Hamiltonian term lists and amplitude/rank-aware truncation schemes (`main.tex:466-472`).

## Main results

* `commutator_fermionExcitation_mem_normalOrderedSpan`, `commutator_mem_normalOrderedSpan`,
  `doubleCommutator_mem_normalOrderedSpan`: sharp commutator rank bounds
  `[max r₁ r₂, r₁ + r₂ - 1]` and `[max r₁ r₂, r₁ + 2r₂ - 2]` (`main.tex:390-397`).
* `normalOrderedSpan_annihilates_low_particle`, `bch_preserves_high_rank`: high-rank stability
  under fermionic BCH (`main.tex:471`).
* `commutator_rank_strict_equality_counterexample`: `4`-orbital counterexample disproving strict
  equality in Eqs. (`rankcommutator`)–(`rankdoublecommutator`).
* `rankAwareTruncate_keeps_low_rank`, `rankAwareTruncate_preserves_action_above`,
  `ampTruncate_action_error_bound`, `rankAwareTruncate_action_error_bound`: soundness and error
  bounds for amplitude and rank-aware truncation (`main.tex:466-472`).
-/

public section

namespace Papers.arxiv_2603_08025

open Matrix Finset Cslib.Quantum Cslib.BitString

/-! ### Excitation rank bounds, strict-equality counterexample, and truncation -/

/-- `ℂ`-submodule spanned by normal-ordered excitation operators `Ê^{ps}_{qs}` of rank
`ps.length = qs.length ∈ [rMin, rMax]`. -/
noncomputable def normalOrderedSpan (n rMin rMax : ℕ) :
    Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Submodule.span ℂ
    { M | ∃ (ps qs : List (Fin n)), ps.length = qs.length ∧
        rMin ≤ ps.length ∧ ps.length ≤ rMax ∧ M = fermionExcitation ps qs }

/-- Monotonicity of `normalOrderedSpan` in the rank interval `[rMin, rMax]`. -/
theorem normalOrderedSpan_mono {n a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    normalOrderedSpan n a₁ b₁ ≤ normalOrderedSpan n a₂ b₂ := by
  refine Submodule.span_mono ?_
  rintro M ⟨ps, qs, hlen, hlo, hhi, rfl⟩
  exact ⟨ps, qs, hlen, le_trans ha hlo, le_trans hhi hb, rfl⟩

/-- Every generator of `normalOrderedSpan` belongs to it. -/
theorem fermionExcitation_mem_normalOrderedSpan {n rMin rMax : ℕ}
    {ps qs : List (Fin n)} (hlen : ps.length = qs.length)
    (hlo : rMin ≤ ps.length) (hhi : ps.length ≤ rMax) :
    fermionExcitation ps qs ∈ normalOrderedSpan n rMin rMax :=
  Submodule.subset_span ⟨ps, qs, hlen, hlo, hhi, rfl⟩


/-- Normal-ordering step 1: moving a single `jwAnnihilate q` right past `createProd ps` yields
`(-1)^ps.length • (createProd ps * jwAnnihilate q)` plus a linear combination of `createProd ps'`
of length `ps.length - 1`. -/
private lemma jwAnnihilate_mul_createProd_decomp {n : ℕ} (q : Fin n) (ps : List (Fin n)) :
    jwAnnihilate q * createProd ps - ((-1 : ℂ) ^ ps.length) • (createProd ps * jwAnnihilate q) ∈
      Submodule.span ℂ
        { M | ∃ ps' : List (Fin n), ps'.length + 1 = ps.length ∧ M = createProd ps' } := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hcar : jwAnnihilate q * jwCreate p =
        -(jwCreate p * jwAnnihilate q) + (if q = p then 1 else 0) :=
      (eq_sub_iff_add_eq.mpr (jwAnnihilate_jwCreate_anticomm q p)).trans (by abel)
    have hrew : jwAnnihilate q * createProd (p :: ps) -
          ((-1 : ℂ) ^ (p :: ps).length) • (createProd (p :: ps) * jwAnnihilate q) =
        -(jwCreate p * (jwAnnihilate q * createProd ps -
            ((-1 : ℂ) ^ ps.length) • (createProd ps * jwAnnihilate q))) +
          (if q = p then (1 : ℂ) else 0) • createProd ps := by
      rw [createProd_cons, ← Matrix.mul_assoc, hcar]
      split_ifs
      · simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_smul, one_mul,
          one_smul, Matrix.mul_assoc, List.length_cons, pow_succ, mul_neg_one, neg_smul]
        abel
      · simp only [add_zero, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_smul, zero_smul,
          Matrix.mul_assoc, List.length_cons, pow_succ, mul_neg_one, neg_smul]
        abel
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
    · refine Submodule.span_induction (hx := ih) ?_ ?_ ?_ ?_
      · rintro _ ⟨ps', hlen', rfl⟩
        exact Submodule.subset_span ⟨p :: ps', by simp [hlen'], by simp⟩
      · rw [Matrix.mul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
    · split_ifs
      · rw [one_smul]; exact Submodule.subset_span ⟨ps, by simp, rfl⟩
      · rw [zero_smul]; exact Submodule.zero_mem _

/-- Normal-ordering step 2: moving `annihilateProd qs₁` right past `createProd ps₂` yields
`(-1)^(qs₁.length * ps₂.length) • (createProd ps₂ * annihilateProd qs₁)` plus contracted
normal-ordered products `createProd u * annihilateProd v` with `k ≥ 1` contractions. -/
private lemma annihilateProd_mul_createProd_decomp {n : ℕ} (qs₁ ps₂ : List (Fin n)) :
    annihilateProd qs₁ * createProd ps₂ -
      ((-1 : ℂ) ^ (qs₁.length * ps₂.length)) • (createProd ps₂ * annihilateProd qs₁) ∈
      Submodule.span ℂ
        { M | ∃ (u v : List (Fin n)) (k : ℕ),
            1 ≤ k ∧ u.length + k = ps₂.length ∧ v.length + k = qs₁.length ∧
            M = createProd u * annihilateProd v } := by
  induction qs₁ generalizing ps₂ with
  | nil => simp
  | cons q qs ih =>
    set R := jwAnnihilate q * createProd ps₂ -
      ((-1 : ℂ) ^ ps₂.length) • (createProd ps₂ * jwAnnihilate q)
    have hR := jwAnnihilate_mul_createProd_decomp q ps₂
    have hdecomp : annihilateProd (q :: qs) * createProd ps₂ -
        ((-1 : ℂ) ^ ((q :: qs).length * ps₂.length)) •
          (createProd ps₂ * annihilateProd (q :: qs)) =
        annihilateProd qs * R +
          ((-1 : ℂ) ^ ps₂.length) •
            ((annihilateProd qs * createProd ps₂ -
              ((-1 : ℂ) ^ (qs.length * ps₂.length)) •
                (createProd ps₂ * annihilateProd qs)) * jwAnnihilate q) := by
      dsimp only [R]
      rw [annihilateProd_cons, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
        smul_sub, smul_smul, ← pow_add]
      have hexp : ps₂.length + qs.length * ps₂.length = (q :: qs).length * ps₂.length := by
        simp [Nat.succ_mul]; ring
      rw [hexp]
      simp only [Matrix.mul_assoc]
      abel
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · dsimp only [R]
      refine Submodule.span_induction (hx := hR) ?_ ?_ ?_ ?_
      · rintro _ ⟨ps', hlen', rfl⟩
        have hih := ih ps'
        have hlead : ((-1 : ℂ) ^ (qs.length * ps'.length)) • (createProd ps' * annihilateProd qs) ∈
            Submodule.span ℂ
              { M | ∃ (u v : List (Fin n)) (k : ℕ),
                  1 ≤ k ∧ u.length + k = ps₂.length ∧ v.length + k = (q :: qs).length ∧
                  M = createProd u * annihilateProd v } :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ps', qs, 1, le_rfl, hlen', by simp, rfl⟩)
        have htail : annihilateProd qs * createProd ps' -
            ((-1 : ℂ) ^ (qs.length * ps'.length)) • (createProd ps' * annihilateProd qs) ∈
            Submodule.span ℂ
              { M | ∃ (u v : List (Fin n)) (k : ℕ),
                  1 ≤ k ∧ u.length + k = ps₂.length ∧ v.length + k = (q :: qs).length ∧
                  M = createProd u * annihilateProd v } := by
          refine Submodule.span_mono ?_ hih
          rintro _ ⟨u, v, k, hk, hu, hv, rfl⟩
          exact ⟨u, v, k + 1, by omega, by omega, by simp; omega, rfl⟩
        simpa using Submodule.add_mem _ htail hlead
      · rw [Matrix.mul_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
    · refine Submodule.span_induction (hx := ih ps₂) ?_ ?_ ?_ ?_
      · rintro _ ⟨u, v, k, hk, hu, hv, rfl⟩
        refine Submodule.subset_span ⟨u, q :: v, k, hk, hu, by simp; omega, ?_⟩
        simp [annihilateProd_cons, Matrix.mul_assoc]
      · rw [Matrix.zero_mul]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

private lemma createProd_append_comm {n : ℕ} (ps₁ ps₂ : List (Fin n)) :
    createProd (ps₁ ++ ps₂) = ((-1 : ℂ) ^ (ps₁.length * ps₂.length)) • createProd (ps₂ ++ ps₁) := by
  induction ps₁ with
  | nil => simp
  | cons p ps ih =>
    have hpow : ((-1 : ℂ) ^ ps₂.length) * ((-1 : ℂ) ^ ps₂.length) = 1 := by
      rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
    have hswap : jwCreate p * createProd ps₂ =
        ((-1 : ℂ) ^ ps₂.length) • (createProd ps₂ * jwCreate p) := by
      rw [createProd_mul_jwCreate, smul_smul, hpow, one_smul]
    rw [List.cons_append, createProd_cons, ih, Matrix.mul_smul, createProd_append,
      createProd_append, createProd_cons]
    calc ((-1 : ℂ) ^ (ps.length * ps₂.length)) •
            (jwCreate p * (createProd ps₂ * createProd ps))
        = ((-1 : ℂ) ^ (ps.length * ps₂.length)) •
            ((jwCreate p * createProd ps₂) * createProd ps) := by rw [Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ (ps.length * ps₂.length)) •
            ((((-1 : ℂ) ^ ps₂.length) • (createProd ps₂ * jwCreate p)) * createProd ps) := by
            rw [hswap]
      _ = ((-1 : ℂ) ^ ((p :: ps).length * ps₂.length)) •
            (createProd ps₂ * (jwCreate p * createProd ps)) := by
            rw [Matrix.smul_mul, smul_smul, ← pow_add, Matrix.mul_assoc]
            congr 2
            simp [Nat.succ_mul]

private lemma annihilateProd_append_comm {n : ℕ} (qs₁ qs₂ : List (Fin n)) :
    annihilateProd (qs₁ ++ qs₂) =
      ((-1 : ℂ) ^ (qs₁.length * qs₂.length)) • annihilateProd (qs₂ ++ qs₁) := by
  have h := congrArg Matrix.conjTranspose (createProd_append_comm qs₁ qs₂)
  simp only [Matrix.conjTranspose_smul, createProd_conjTranspose] at h
  have hstar : star ((-1 : ℂ) ^ (qs₁.length * qs₂.length)) =
      (-1 : ℂ) ^ (qs₁.length * qs₂.length) := by
    induction (qs₁.length * qs₂.length) with
    | zero => simp
    | succ k ih => simp [pow_succ, ih]
  rwa [hstar] at h

private lemma fermionExcitation_mul_sub_lead {n : ℕ} {ps₁ qs₁ ps₂ qs₂ : List (Fin n)}
    (h1 : ps₁.length = qs₁.length) (h2 : ps₂.length = qs₂.length) :
    fermionExcitation ps₁ qs₁ * fermionExcitation ps₂ qs₂ -
      ((-1 : ℂ) ^ (qs₁.length * ps₂.length)) •
        fermionExcitation (ps₁ ++ ps₂) (qs₂ ++ qs₁) ∈
      normalOrderedSpan n (max ps₁.length ps₂.length) (ps₁.length + ps₂.length - 1) := by
  have hrew : fermionExcitation ps₁ qs₁ * fermionExcitation ps₂ qs₂ -
        ((-1 : ℂ) ^ (qs₁.length * ps₂.length)) •
          fermionExcitation (ps₁ ++ ps₂) (qs₂ ++ qs₁) =
      createProd ps₁ *
        (annihilateProd qs₁ * createProd ps₂ -
          ((-1 : ℂ) ^ (qs₁.length * ps₂.length)) • (createProd ps₂ * annihilateProd qs₁)) *
        annihilateProd qs₂ := by
    simp only [fermionExcitation_eq_mul, createProd_append, annihilateProd_append,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hrew]
  refine Submodule.span_induction (hx := annihilateProd_mul_createProd_decomp qs₁ ps₂) ?_ ?_ ?_ ?_
  · rintro _ ⟨u, v, k, hk, hu, hv, rfl⟩
    have hprod : createProd ps₁ * (createProd u * annihilateProd v) * annihilateProd qs₂ =
        fermionExcitation (ps₁ ++ u) (qs₂ ++ v) := by
      simp only [fermionExcitation_eq_mul, createProd_append, annihilateProd_append,
        Matrix.mul_assoc]
    rw [hprod]
    exact fermionExcitation_mem_normalOrderedSpan
      (by simp; omega) (by simp; omega) (by simp; omega)
  · simp
  · intro x y _ _ hx hy
    simpa [Matrix.mul_add, Matrix.add_mul] using Submodule.add_mem _ hx hy
  · intro c x _ hx
    simpa [Matrix.mul_smul, Matrix.smul_mul] using Submodule.smul_mem _ c hx

/-- **Sharp single-commutator rank theorem (`rankcommutator`, `main.tex:390-393`)**:
the commutator `[Ê₁, Ê₂]` of two normal-ordered excitation operators of ranks `r₁, r₂` lies in
`normalOrderedSpan n (max r₁ r₂) (r₁ + r₂ - 1)`. -/
theorem commutator_fermionExcitation_mem_normalOrderedSpan {n : ℕ}
    {ps₁ qs₁ ps₂ qs₂ : List (Fin n)}
    (h1 : ps₁.length = qs₁.length) (h2 : ps₂.length = qs₂.length) :
    commutator (fermionExcitation ps₁ qs₁) (fermionExcitation ps₂ qs₂) ∈
      normalOrderedSpan n (max ps₁.length ps₂.length) (ps₁.length + ps₂.length - 1) := by
  have hlead_eq : fermionExcitation (ps₁ ++ ps₂) (qs₂ ++ qs₁) =
      fermionExcitation (ps₂ ++ ps₁) (qs₁ ++ qs₂) := by
    rw [fermionExcitation_eq_mul, fermionExcitation_eq_mul, createProd_append_comm ps₁ ps₂,
      annihilateProd_append_comm qs₂ qs₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_add]
    have heven : ps₁.length * ps₂.length + qs₂.length * qs₁.length =
        2 * (ps₁.length * ps₂.length) := by rw [← h1, ← h2]; ring
    rw [heven, pow_mul]
    norm_num
  have hA := fermionExcitation_mul_sub_lead h1 h2
  have hB := fermionExcitation_mul_sub_lead h2 h1
  rw [max_comm ps₂.length ps₁.length, add_comm ps₂.length ps₁.length] at hB
  have hsub := Submodule.sub_mem _ hA hB
  have hpow_eq : qs₁.length * ps₂.length = qs₂.length * ps₁.length := by
    rw [← h1, ← h2]; ring
  rw [hlead_eq, hpow_eq] at hsub
  simpa [commutator_eq_sub] using hsub

/-- **Sharp single-commutator rank theorem with anti-Hermitian generator
(`rankcommutator`, `main.tex:390-393`)**: for normal-ordered `Ê_i` of rank `r₁` and
`Â = Ê^{ps₂}_{qs₂} - (Ê^{ps₂}_{qs₂})†` of rank `r₂`,
`[Ê_i, Â] ∈ normalOrderedSpan n (max r₁ r₂) (r₁ + r₂ - 1)`. -/
theorem commutator_mem_normalOrderedSpan {n : ℕ} {ps₁ qs₁ ps₂ qs₂ : List (Fin n)}
    (h1 : ps₁.length = qs₁.length) (h2 : ps₂.length = qs₂.length) :
    commutator (fermionExcitation ps₁ qs₁) (fermionAntiHerm ps₂ qs₂) ∈
      normalOrderedSpan n (max ps₁.length ps₂.length) (ps₁.length + ps₂.length - 1) := by
  rw [fermionAntiHerm_eq_sub, fermionExcitation_conjTranspose]
  have hlin : commutator (fermionExcitation ps₁ qs₁)
        (fermionExcitation ps₂ qs₂ - fermionExcitation qs₂ ps₂) =
      commutator (fermionExcitation ps₁ qs₁) (fermionExcitation ps₂ qs₂) -
      commutator (fermionExcitation ps₁ qs₁) (fermionExcitation qs₂ ps₂) := by
    simp only [commutator_eq_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hlin]
  refine Submodule.sub_mem _ (commutator_fermionExcitation_mem_normalOrderedSpan h1 h2) ?_
  have hswap := commutator_fermionExcitation_mem_normalOrderedSpan h1 h2.symm
  rwa [← h2] at hswap

/-- **Sharp double-commutator rank theorem (`rankdoublecommutator`, `main.tex:394-397`)**:
for normal-ordered `Ê_i` of rank `r₁` and `Â = fermionAntiHerm ps₂ qs₂` of rank `r₂`,
`[[Ê_i, Â], Â] ∈ normalOrderedSpan n (max r₁ r₂) (r₁ + 2 * r₂ - 2)`. -/
theorem doubleCommutator_mem_normalOrderedSpan {n : ℕ} {ps₁ qs₁ ps₂ qs₂ : List (Fin n)}
    (h1 : ps₁.length = qs₁.length) (h2 : ps₂.length = qs₂.length) :
    commutator (commutator (fermionExcitation ps₁ qs₁) (fermionAntiHerm ps₂ qs₂))
        (fermionAntiHerm ps₂ qs₂) ∈
      normalOrderedSpan n (max ps₁.length ps₂.length) (ps₁.length + 2 * ps₂.length - 2) := by
  by_cases hr2 : ps₂.length = 0
  · have hp2 : ps₂ = [] := List.eq_nil_of_length_eq_zero hr2
    have hq2 : qs₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp2; subst hq2
    have hA0 : fermionAntiHerm ([] : List (Fin n)) [] = 0 := by
      simp [fermionAntiHerm_eq_sub, fermionExcitation_eq_mul]
    rw [hA0]
    simp [commutator_eq_sub]
  · by_cases hr1 : ps₁.length = 0
    · have hp1 : ps₁ = [] := List.eq_nil_of_length_eq_zero hr1
      have hq1 : qs₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp1; subst hq1
      have hE1 : fermionExcitation ([] : List (Fin n)) [] = 1 := by
        simp [fermionExcitation_eq_mul]
      rw [hE1]
      simp [commutator_eq_sub]
    · have hsingle := commutator_mem_normalOrderedSpan h1 h2
      refine Submodule.span_induction (hx := hsingle) ?_ ?_ ?_ ?_
      · rintro _ ⟨u, v, huv, hlo, hhi, rfl⟩
        have hstep := commutator_mem_normalOrderedSpan huv h2
        refine normalOrderedSpan_mono ?_ ?_ hstep <;> omega
      · simp [commutator_eq_sub]
      · intro x y _ _ hx hy
        have hadd : commutator (x + y) (fermionAntiHerm ps₂ qs₂) =
            commutator x (fermionAntiHerm ps₂ qs₂) + commutator y (fermionAntiHerm ps₂ qs₂) := by
          simp only [commutator_eq_sub, Matrix.add_mul, Matrix.mul_add]; abel
        rw [hadd]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        have hsmul : commutator (c • x) (fermionAntiHerm ps₂ qs₂) =
            c • commutator x (fermionAntiHerm ps₂ qs₂) := by
          simp only [commutator_eq_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
        rw [hsmul]
        exact Submodule.smul_mem _ c hx

/-- Every operator in `normalOrderedSpan n rMin rMax` annihilates every Slater determinant `|z⟩`
with `occupationCount z < rMin` (`main.tex:471`). -/
theorem normalOrderedSpan_annihilates_low_particle {n rMin rMax : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hM : M ∈ normalOrderedSpan n rMin rMax)
    {z : Fin n → Bool} (hz : occupationCount z < rMin) :
    M *ᵥ (ket z).ofLp = 0 := by
  refine Submodule.span_induction (hx := hM) ?_ ?_ ?_ ?_
  · rintro _ ⟨ps, qs, hlen, hlo, _, rfl⟩
    exact fermionExcitation_annihilates_low_particle ps qs z (by omega)
  · simp
  · intro x y _ _ hx hy; rw [Matrix.add_mulVec, hx, hy, add_zero]
  · intro c x _ hx; rw [Matrix.smul_mulVec, hx, smul_zero]

/-- **High-rank stability under fermionic BCH (`main.tex:471`)**: if a normal-ordered operator `Ê`
has excitation rank strictly exceeding `N_e`, then its exact BCH conjugate `e^{-θ Â} Ê e^{θ Â}`
under any pure fermionic generator `Â` remains in `normalOrderedSpan` of rank `≥ N_e + 1` and
therefore annihilates every `≤ N_e`-electron Slater determinant. -/
theorem bch_preserves_high_rank {n N_e : ℕ} {rs ss ps qs : List (Fin n)}
    (hrs : rs.length = ss.length) (hrank : N_e < rs.length)
    (hpure : IsPureExcitation ps qs) (θ : ℝ) :
    NormedSpace.exp (-(θ : ℂ) • fermionAntiHerm ps qs) * fermionExcitation rs ss *
        NormedSpace.exp ((θ : ℂ) • fermionAntiHerm ps qs) ∈
      normalOrderedSpan n (N_e + 1) (rs.length + 2 * ps.length) ∧
    ∀ z : Fin n → Bool, occupationCount z ≤ N_e →
      (NormedSpace.exp (-(θ : ℂ) • fermionAntiHerm ps qs) * fermionExcitation rs ss *
        NormedSpace.exp ((θ : ℂ) • fermionAntiHerm ps qs)) *ᵥ (ket z).ofLp = 0 := by
  have hmem : NormedSpace.exp (-(θ : ℂ) • fermionAntiHerm ps qs) * fermionExcitation rs ss *
        NormedSpace.exp ((θ : ℂ) • fermionAntiHerm ps qs) ∈
      normalOrderedSpan n (N_e + 1) (rs.length + 2 * ps.length) := by
    have hE : fermionExcitation rs ss ∈
        normalOrderedSpan n (N_e + 1) (rs.length + 2 * ps.length) :=
      fermionExcitation_mem_normalOrderedSpan hrs (by omega) (by omega)
    have hC1 : commutator (fermionExcitation rs ss) (fermionAntiHerm ps qs) ∈
        normalOrderedSpan n (N_e + 1) (rs.length + 2 * ps.length) :=
      normalOrderedSpan_mono (by omega) (by omega)
        (commutator_mem_normalOrderedSpan hrs hpure.len_eq)
    have hC2 : commutator (commutator (fermionExcitation rs ss) (fermionAntiHerm ps qs))
          (fermionAntiHerm ps qs) ∈
        normalOrderedSpan n (N_e + 1) (rs.length + 2 * ps.length) :=
      normalOrderedSpan_mono (by omega) (by omega)
        (doubleCommutator_mem_normalOrderedSpan hrs hpure.len_eq)
    rcases fermionExcitation_bch_dichotomy rs ss hpure with ⟨_, h1⟩ | ⟨_, _, h2⟩
    · rw [h1 θ]
      exact Submodule.add_mem _ (Submodule.add_mem _ hE (Submodule.smul_mem _ _ hC1))
        (Submodule.smul_mem _ _ hC2)
    · rw [h2 θ]
      exact Submodule.add_mem _ (Submodule.add_mem _ hE (Submodule.smul_mem _ _ hC1))
        (Submodule.smul_mem _ _ hC2)
  exact ⟨hmem, fun z hz ↦ normalOrderedSpan_annihilates_low_particle hmem (by omega)⟩

/-- **Formalization-note counterexample to strict rank equalities (`rankcommutator`,
`rankdoublecommutator`, `main.tex:390-397`)**: on `n = 4` spin-orbitals with rank-`2` operator
`Ê_i = Ê^{1,0}_{1,0}` and pure rank-`2` generator `Â = Ê^{1,0}_{3,2} - Ê^{3,2}_{1,0}`,
1. `[Ê_i, Â] ≠ 0` has pure rank `2 < 2 + 2 - 1 = 3` (lies in `normalOrderedSpan 4 2 2` and not in
   `normalOrderedSpan 4 3 4`);
2. `[[Ê_i, Â], Â] ≠ 0` has maximum rank `3 < 2 + 2·2 - 2 = 4` (lies in `normalOrderedSpan 4 2 3`
   and not in `normalOrderedSpan 4 4 4`), as the rank-`4` terms cancel identically. -/
theorem commutator_rank_strict_equality_counterexample :
    let ps₁ : List (Fin 4) := [1, 0]
    let ps₂ : List (Fin 4) := [1, 0]
    let qs₂ : List (Fin 4) := [3, 2]
    let E_i := fermionExcitation ps₁ ps₁
    let A := fermionAntiHerm ps₂ qs₂
    IsPureExcitation ps₂ qs₂ ∧
    commutator E_i A ≠ 0 ∧
    commutator E_i A ∈ normalOrderedSpan 4 2 2 ∧
    commutator E_i A ∉ normalOrderedSpan 4 3 4 ∧
    commutator (commutator E_i A) A ≠ 0 ∧
    commutator (commutator E_i A) A ∈ normalOrderedSpan 4 2 3 ∧
    commutator (commutator E_i A) A ∉ normalOrderedSpan 4 4 4 := by
  intro ps₁ ps₂ qs₂ E_i A
  have hpure : IsPureExcitation ps₂ qs₂ :=
    ⟨rfl, by decide, by decide, by decide, by decide⟩
  set E := fermionExcitation ps₂ qs₂
  have hEi_ket : ∀ z : Fin 4 → Bool,
      E_i *ᵥ (ket z).ofLp = (if z 1 = true ∧ z 0 = true then (1 : ℂ) else 0) • (ket z).ofLp := by
    intro z
    have hspec := fermionExcitation_spectator_mulVec_ket (rs := ps₁) (by decide) z
    simpa [E_i, ps₁] using hspec
  have hcomm_eq : commutator E_i A = E + Eᴴ := by
    have h1 : E_i * E = E := by
      refine matrix_eq_of_mulVec_ket fun z ↦ ?_
      rw [← Matrix.mulVec_mulVec]
      by_cases hcond : (∀ q ∈ qs₂, z q = true) ∧ (∀ p ∈ ps₂, z p = false)
      · obtain ⟨s, _, hact⟩ := (fermionExcitation_mulVec_ket_of_pure hpure z).1 hcond
        rw [hact, Matrix.mulVec_smul, hEi_ket]
        have hz1 : (z + listMask qs₂ + listMask ps₂) 1 = true := by
          simp only [Pi.add_apply, listMask_apply_of_nodup hpure.nodup_q,
            listMask_apply_of_nodup hpure.nodup_p]
          have h1f : z 1 = false := hcond.2 1 (by simp [ps₂])
          change ((z 1 ^^ decide (1 ∈ qs₂)) ^^ decide (1 ∈ ps₂)) = true
          simp [h1f, ps₂, qs₂]
        have hz0 : (z + listMask qs₂ + listMask ps₂) 0 = true := by
          simp only [Pi.add_apply, listMask_apply_of_nodup hpure.nodup_q,
            listMask_apply_of_nodup hpure.nodup_p]
          have h0f : z 0 = false := hcond.2 0 (by simp [ps₂])
          change ((z 0 ^^ decide (0 ∈ qs₂)) ^^ decide (0 ∈ ps₂)) = true
          simp [h0f, ps₂, qs₂]
        simp [hz1, hz0]
      · rw [(fermionExcitation_mulVec_ket_of_pure hpure z).2 hcond, Matrix.mulVec_zero]
    have h2 : E * E_i = 0 := by
      refine matrix_eq_of_mulVec_ket fun z ↦ ?_
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hEi_ket]
      by_cases h10 : z 1 = true ∧ z 0 = true
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h10 hc, one_smul]
        refine (fermionExcitation_mulVec_ket_of_pure hpure z).2 ?_
        rintro ⟨_, hemp⟩
        have := hemp 1 (by simp [ps₂])
        simp [h10.1] at this
      · rw [ite_eq_right (fun hc ↦ absurd hc h10), zero_smul, Matrix.mulVec_zero]
    have hEi_herm : E_iᴴ = E_i := fermionExcitation_conjTranspose ps₁ ps₁
    have h3 : E_i * Eᴴ = 0 := by
      have h := congrArg Matrix.conjTranspose h2
      simpa [Matrix.conjTranspose_mul, hEi_herm] using h
    have h4 : Eᴴ * E_i = Eᴴ := by
      have h := congrArg Matrix.conjTranspose h1
      simpa [Matrix.conjTranspose_mul, hEi_herm] using h
    dsimp only [A]
    rw [commutator_eq_sub, fermionAntiHerm_eq_sub, Matrix.mul_sub, Matrix.sub_mul,
      h1, h2, h3, h4]
    abel
  have hcomm_mem : commutator E_i A ∈ normalOrderedSpan 4 2 2 := by
    rw [hcomm_eq, fermionExcitation_conjTranspose]
    exact Submodule.add_mem _
      (fermionExcitation_mem_normalOrderedSpan rfl le_rfl le_rfl)
      (fermionExcitation_mem_normalOrderedSpan rfl le_rfl le_rfl)
  let z₀ : Fin 4 → Bool := fun i ↦ decide (i = 2 ∨ i = 3)
  have hocc_z0 : occupationCount z₀ = 2 := by
    rw [occupationCount_eq_card]
    decide
  have hcomm_z0_ne : commutator E_i A *ᵥ (ket z₀).ofLp ≠ 0 := by
    rw [hcomm_eq, Matrix.add_mulVec]
    have hcond : (∀ q ∈ qs₂, z₀ q = true) ∧ (∀ p ∈ ps₂, z₀ p = false) := by decide
    obtain ⟨s, hs, hact⟩ := (fermionExcitation_mulVec_ket_of_pure hpure z₀).1 hcond
    have hEd_z0 : Eᴴ *ᵥ (ket z₀).ofLp = 0 := by
      rw [fermionExcitation_conjTranspose]
      exact (fermionExcitation_mulVec_ket_of_pure hpure.symm z₀).2 (by decide)
    rw [hact, hEd_z0, add_zero]
    intro h0
    have h1 := congrFun h0 (z₀ + listMask qs₂ + listMask ps₂)
    simp only [Pi.smul_apply, ket_apply, ite_true, smul_eq_mul, mul_one, Pi.zero_apply] at h1
    rcases hs with rfl | rfl <;> norm_num at h1
  have hcomm_ne : commutator E_i A ≠ 0 := fun h0 ↦ hcomm_z0_ne (by rw [h0, Matrix.zero_mulVec])
  have hcomm_not_34 : commutator E_i A ∉ normalOrderedSpan 4 3 4 := fun hmem ↦
    hcomm_z0_ne (normalOrderedSpan_annihilates_low_particle hmem (by omega))
  have hdcomm_eq : commutator (commutator E_i A) A = (-(2 : ℂ)) • (E * Eᴴ - Eᴴ * E) := by
    rw [hcomm_eq]
    dsimp only [A]
    rw [commutator_eq_sub, fermionAntiHerm_eq_sub]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul]
    module
  have hdiff_eq : E * Eᴴ - Eᴴ * E =
      fermionExcitation [1, 0] [1, 0] - fermionExcitation [3, 2] [3, 2] -
      fermionExcitation [1, 0, 2] [1, 0, 2] - fermionExcitation [1, 0, 3] [1, 0, 3] +
      fermionExcitation [3, 2, 0] [3, 2, 0] + fermionExcitation [3, 2, 1] [3, 2, 1] := by
    refine matrix_eq_of_mulVec_ket fun z ↦ ?_
    have hEE : (E * Eᴴ) *ᵥ (ket z).ofLp =
        (if (∀ p ∈ ps₂, z p = true) ∧ (∀ q ∈ qs₂, z q = false) then (1 : ℂ) else 0) •
          (ket z).ofLp := by
      have h := fermionExcitation_conjTranspose_mul_self_of_pure hpure.symm z
      simpa [E, fermionExcitation_conjTranspose] using h
    have hEdE : (Eᴴ * E) *ᵥ (ket z).ofLp =
        (if (∀ q ∈ qs₂, z q = true) ∧ (∀ p ∈ ps₂, z p = false) then (1 : ℂ) else 0) •
          (ket z).ofLp :=
      fermionExcitation_conjTranspose_mul_self_of_pure hpure z
    have hs1 : fermionExcitation ([1, 0] : List (Fin 4)) [1, 0] *ᵥ (ket z).ofLp =
        (if z 1 = true ∧ z 0 = true then (1 : ℂ) else 0) • (ket z).ofLp := by
      simpa using fermionExcitation_spectator_mulVec_ket (rs := ([1, 0] : List (Fin 4)))
        (by decide) z
    have hs2 : fermionExcitation ([3, 2] : List (Fin 4)) [3, 2] *ᵥ (ket z).ofLp =
        (if z 3 = true ∧ z 2 = true then (1 : ℂ) else 0) • (ket z).ofLp := by
      simpa using fermionExcitation_spectator_mulVec_ket (rs := ([3, 2] : List (Fin 4)))
        (by decide) z
    have hs3 : fermionExcitation ([1, 0, 2] : List (Fin 4)) [1, 0, 2] *ᵥ (ket z).ofLp =
        (if z 1 = true ∧ z 0 = true ∧ z 2 = true then (1 : ℂ) else 0) • (ket z).ofLp := by
      simpa [and_assoc] using
        fermionExcitation_spectator_mulVec_ket (rs := ([1, 0, 2] : List (Fin 4))) (by decide) z
    have hs4 : fermionExcitation ([1, 0, 3] : List (Fin 4)) [1, 0, 3] *ᵥ (ket z).ofLp =
        (if z 1 = true ∧ z 0 = true ∧ z 3 = true then (1 : ℂ) else 0) • (ket z).ofLp := by
      simpa [and_assoc] using
        fermionExcitation_spectator_mulVec_ket (rs := ([1, 0, 3] : List (Fin 4))) (by decide) z
    have hs5 : fermionExcitation ([3, 2, 0] : List (Fin 4)) [3, 2, 0] *ᵥ (ket z).ofLp =
        (if z 3 = true ∧ z 2 = true ∧ z 0 = true then (1 : ℂ) else 0) • (ket z).ofLp := by
      simpa [and_assoc] using
        fermionExcitation_spectator_mulVec_ket (rs := ([3, 2, 0] : List (Fin 4))) (by decide) z
    have hs6 : fermionExcitation ([3, 2, 1] : List (Fin 4)) [3, 2, 1] *ᵥ (ket z).ofLp =
        (if z 3 = true ∧ z 2 = true ∧ z 1 = true then (1 : ℂ) else 0) • (ket z).ofLp := by
      simpa [and_assoc] using
        fermionExcitation_spectator_mulVec_ket (rs := ([3, 2, 1] : List (Fin 4))) (by decide) z
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, hEE, hEdE, hs1, hs2, hs3, hs4, hs5, hs6,
      ← sub_smul, ← add_smul]
    congr 1
    simp only [ps₂, qs₂, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> norm_num
  have hdcomm_mem : commutator (commutator E_i A) A ∈ normalOrderedSpan 4 2 3 := by
    rw [hdcomm_eq, hdiff_eq]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.sub_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact fermionExcitation_mem_normalOrderedSpan rfl (by decide) (by decide)
  have hdcomm_z0_ne : commutator (commutator E_i A) A *ᵥ (ket z₀).ofLp ≠ 0 := by
    rw [hdcomm_eq, Matrix.smul_mulVec, Matrix.sub_mulVec]
    have hEE : (E * Eᴴ) *ᵥ (ket z₀).ofLp = 0 := by
      have h := fermionExcitation_conjTranspose_mul_self_of_pure hpure.symm z₀
      have hnot : ¬ ((∀ p ∈ ps₂, z₀ p = true) ∧ (∀ q ∈ qs₂, z₀ q = false)) := by decide
      simpa [E, fermionExcitation_conjTranspose, hnot] using h
    have hEdE : (Eᴴ * E) *ᵥ (ket z₀).ofLp = (ket z₀).ofLp := by
      have h := fermionExcitation_conjTranspose_mul_self_of_pure hpure z₀
      have hyes : (∀ q ∈ qs₂, z₀ q = true) ∧ (∀ p ∈ ps₂, z₀ p = false) := by decide
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hyes hc, one_smul] at h
      exact h
    rw [hEE, hEdE, zero_sub, smul_neg]
    intro h0
    have h1 := congrFun h0 z₀
    simp only [Pi.neg_apply, Pi.smul_apply, ket_apply, ite_true, smul_eq_mul, mul_one,
      Pi.zero_apply] at h1
    norm_num at h1
  have hdcomm_ne : commutator (commutator E_i A) A ≠ 0 := fun h0 ↦
    hdcomm_z0_ne (by rw [h0, Matrix.zero_mulVec])
  have hdcomm_not_44 : commutator (commutator E_i A) A ∉ normalOrderedSpan 4 4 4 := fun hmem ↦
    hdcomm_z0_ne (normalOrderedSpan_annihilates_low_particle hmem (by omega))
  exact ⟨hpure, hcomm_ne, hcomm_mem, hcomm_not_34, hdcomm_ne, hdcomm_mem, hdcomm_not_44⟩

/-! ### Amplitude- and rank-aware Hamiltonian truncation (`main.tex:466-472`) -/

/-- A weighted normal-ordered fermionic Hamiltonian term `h_i Ê^{ps_i}_{qs_i}`
(`main.tex:196-200`, `466-472`). -/
@[ext]
structure FermionTerm (n : ℕ) where
  /-- Scalar coefficient `h_i`. -/
  coeff : ℂ
  /-- Creation orbital indices `p₁, …, p_r`. -/
  createIdx : List (Fin n)
  /-- Annihilation orbital indices `q₁, …, q_r`. -/
  annihilateIdx : List (Fin n)
  /-- Equal creation and annihilation rank (`r`). -/
  rank_eq : createIdx.length = annihilateIdx.length

/-- Excitation rank `r` of a normal-ordered fermionic term. -/
def FermionTerm.rank {n : ℕ} (t : FermionTerm n) : ℕ :=
  t.createIdx.length

/-- Evaluation of a list of weighted fermionic terms as an operator on Fock space. -/
noncomputable def evalFermionTerms {n : ℕ} (terms : List (FermionTerm n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (terms.map fun t ↦ t.coeff • fermionExcitation t.createIdx t.annihilateIdx).sum

/-- Amplitude-threshold truncation (`main.tex:467`): discard every term with `‖h_i‖ < ε`. -/
noncomputable def ampTruncate {n : ℕ} (ε : ℝ) (terms : List (FermionTerm n)) :
    List (FermionTerm n) :=
  terms.filter fun t ↦ @decide (ε ≤ ‖t.coeff‖) (Classical.propDecidable _)

/-- Rank-aware truncation (`main.tex:470-471`): drop all terms with `rank > N_e`, retain all
`rank ≤ 2` terms unconditionally (provided `rank ≤ N_e`), and retain `2 < rank ≤ N_e` terms iff
`‖h_i‖ ≥ ε`. -/
noncomputable def rankAwareTruncate {n : ℕ} (N_e : ℕ) (ε : ℝ) (terms : List (FermionTerm n)) :
    List (FermionTerm n) :=
  terms.filter fun t ↦
    @decide (t.rank ≤ N_e ∧ (t.rank ≤ 2 ∨ ε ≤ ‖t.coeff‖)) (Classical.propDecidable _)

/-- Rank-aware truncation unconditionally retains every term of rank `≤ 2` (within the `N_e`
particle sector, `main.tex:471`). -/
theorem rankAwareTruncate_keeps_low_rank {n : ℕ} (N_e : ℕ) (ε : ℝ)
    (terms : List (FermionTerm n)) {t : FermionTerm n} (ht : t ∈ terms)
    (hleN : t.rank ≤ N_e) (hle2 : t.rank ≤ 2) :
    t ∈ rankAwareTruncate N_e ε terms := by
  classical
  simp [rankAwareTruncate, ht, hleN, hle2]

/-- Rank-aware truncation omits every term of rank exceeding `N_e` (`main.tex:471`). -/
theorem rankAwareTruncate_drops_above_particle {n : ℕ} (N_e : ℕ) (ε : ℝ)
    (terms : List (FermionTerm n)) {t : FermionTerm n}
    (ht : t ∈ rankAwareTruncate N_e ε terms) :
    t.rank ≤ N_e := by
  classical
  simp only [rankAwareTruncate, List.mem_filter, decide_eq_true_eq] at ht
  exact ht.2.1

/-- Every normal-ordered excitation monomial maps any Slater determinant `ket z` to a vector of
Euclidean norm `≤ 1`. -/
theorem norm_fermionExcitation_mulVec_ket_le_one {n : ℕ} (ps qs : List (Fin n))
    (z : Fin n → Bool) :
    ‖WithLp.toLp 2 (fermionExcitation ps qs *ᵥ (ket z).ofLp)‖ ≤ 1 := by
  rw [fermionExcitation_eq_mul, ← Matrix.mulVec_mulVec]
  by_cases hq : qs.Nodup ∧ ∀ q ∈ qs, z q = true
  · obtain ⟨s₁, hs₁, ha⟩ := annihilateProd_mulVec_ket_of_nodup hq.1 hq.2
    rw [ha, Matrix.mulVec_smul]
    by_cases hp : ps.Nodup ∧ ∀ p ∈ ps, (z + listMask qs) p = false
    · obtain ⟨s₂, hs₂, hc⟩ := createProd_mulVec_ket_of_nodup hp.1 hp.2
      rw [hc, smul_smul]
      have hvec : WithLp.toLp 2 ((s₁ * s₂) • (ket (z + listMask qs + listMask ps)).ofLp) =
          (s₁ * s₂) • ket (z + listMask qs + listMask ps) := rfl
      rw [hvec, norm_smul, norm_ket, mul_one, norm_mul]
      have h1 : ‖s₁‖ = 1 := by rcases hs₁ with rfl | rfl <;> simp
      have h2 : ‖s₂‖ = 1 := by rcases hs₂ with rfl | rfl <;> simp
      rw [h1, h2, mul_one]
    · have h0 : createProd ps *ᵥ (ket (z + listMask qs)).ofLp = 0 := by
        apply createProd_mulVec_ket_eq_zero
        by_cases hnd : ps.Nodup
        · right; by_contra hall; push Not at hall
          exact hp ⟨hnd, fun p hp' ↦ Bool.eq_false_iff.mpr (hall p hp')⟩
        · exact .inl hnd
      rw [h0, smul_zero]
      have hzero : WithLp.toLp 2 (0 : (Fin n → Bool) → ℂ) = 0 := rfl
      rw [hzero, norm_zero]; norm_num
  · have h0 : annihilateProd qs *ᵥ (ket z).ofLp = 0 := by
      apply annihilateProd_mulVec_ket_eq_zero
      by_cases hnd : qs.Nodup
      · right; by_contra hall; push Not at hall
        exact hq ⟨hnd, fun q hq' ↦ Bool.eq_true_of_not_eq_false (hall q hq')⟩
      · exact .inl hnd
    rw [h0, Matrix.mulVec_zero]
    have hzero : WithLp.toLp 2 (0 : (Fin n → Bool) → ℂ) = 0 := rfl
    rw [hzero, norm_zero]; norm_num

private lemma evalFermionTerms_nil {n : ℕ} :
    evalFermionTerms ([] : List (FermionTerm n)) = 0 := by
  simp [evalFermionTerms]

private lemma evalFermionTerms_cons {n : ℕ} (t : FermionTerm n) (ts : List (FermionTerm n)) :
    evalFermionTerms (t :: ts) =
      t.coeff • fermionExcitation t.createIdx t.annihilateIdx + evalFermionTerms ts := by
  simp [evalFermionTerms]

private lemma evalFermionTerms_sub_filter {n : ℕ} (p : FermionTerm n → Bool)
    (terms : List (FermionTerm n)) :
    evalFermionTerms terms - evalFermionTerms (terms.filter p) =
      evalFermionTerms (terms.filter fun t ↦ !(p t)) := by
  induction terms with
  | nil => simp [evalFermionTerms_nil]
  | cons t ts ih =>
    rw [List.filter_cons, List.filter_cons]
    cases p t
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
        evalFermionTerms_cons]
      rw [← ih]; abel
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
        evalFermionTerms_cons]
      rw [← ih]; abel

/-- Omitting terms of rank `> N_e` (`ε = 0`) leaves the action of `evalFermionTerms` completely
invariant on every `≤ N_e`-electron Slater determinant (`main.tex:471`). -/
theorem rankAwareTruncate_preserves_action_above {n : ℕ} (N_e : ℕ)
    (terms : List (FermionTerm n)) {z : Fin n → Bool} (hz : occupationCount z ≤ N_e) :
    evalFermionTerms (rankAwareTruncate N_e 0 terms) *ᵥ (ket z).ofLp =
      evalFermionTerms terms *ᵥ (ket z).ofLp := by
  classical
  suffices hdiff : (evalFermionTerms terms -
      evalFermionTerms (rankAwareTruncate N_e 0 terms)) *ᵥ (ket z).ofLp = 0 by
    rw [Matrix.sub_mulVec] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  rw [rankAwareTruncate, evalFermionTerms_sub_filter]
  induction terms with
  | nil => simp [evalFermionTerms_nil]
  | cons t ts ih =>
    rw [List.filter_cons]
    by_cases hkeep : t.rank ≤ N_e ∧ (t.rank ≤ 2 ∨ (0 : ℝ) ≤ ‖t.coeff‖)
    · rw [@decide_eq_true _ (Classical.propDecidable _) hkeep, Bool.not_true,
        ite_eq_right (fun hc ↦ absurd hc Bool.false_ne_true)]
      exact ih
    · have hgt : N_e < t.rank := by
        by_contra hle; push Not at hle
        exact hkeep ⟨hle, .inr (norm_nonneg _)⟩
      have hterm0 : (t.coeff • fermionExcitation t.createIdx t.annihilateIdx) *ᵥ
          (ket z).ofLp = 0 := by
        rw [Matrix.smul_mulVec,
          fermionExcitation_annihilates_low_particle t.createIdx t.annihilateIdx z
            (by rw [← t.rank_eq]; exact lt_of_le_of_lt hz hgt), smul_zero]
      rw [@decide_eq_false _ (Classical.propDecidable _) hkeep, Bool.not_false,
        ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
        evalFermionTerms_cons, Matrix.add_mulVec, hterm0, zero_add]
      exact ih

/-- **Amplitude-truncation action error bound (`main.tex:466-467`)**: discarding terms with
`‖h_i‖ < ε` alters `H |z⟩` by at most `(# discarded terms) · ε` in Euclidean norm. -/
theorem ampTruncate_action_error_bound {n : ℕ} (ε : ℝ)
    (terms : List (FermionTerm n)) (z : Fin n → Bool) :
    ‖WithLp.toLp 2 ((evalFermionTerms terms - evalFermionTerms (ampTruncate ε terms)) *ᵥ
        (ket z).ofLp)‖ ≤
      ((terms.filter fun t ↦ !@decide (ε ≤ ‖t.coeff‖) (Classical.propDecidable _)).length : ℝ) *
        ε := by
  classical
  rw [ampTruncate, evalFermionTerms_sub_filter]
  induction terms with
  | nil => simp [evalFermionTerms_nil]
  | cons t ts ih =>
    rw [List.filter_cons]
    by_cases hkeep : ε ≤ ‖t.coeff‖
    · have hnot : (!decide (ε ≤ ‖t.coeff‖)) = false := by rw [decide_eq_true hkeep]; rfl
      rw [hnot, ite_eq_right (fun hc ↦ absurd hc Bool.false_ne_true)]
      exact ih
    · have hlt : ‖t.coeff‖ ≤ ε := le_of_not_ge hkeep
      have hyes : (!decide (ε ≤ ‖t.coeff‖)) = true := by rw [decide_eq_false hkeep]; rfl
      rw [hyes, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, evalFermionTerms_cons, Matrix.add_mulVec]
      have hadd : WithLp.toLp 2 ((t.coeff • fermionExcitation t.createIdx t.annihilateIdx) *ᵥ
            (ket z).ofLp +
            evalFermionTerms (ts.filter fun u ↦ !decide (ε ≤ ‖u.coeff‖)) *ᵥ (ket z).ofLp) =
          t.coeff • WithLp.toLp 2
            (fermionExcitation t.createIdx t.annihilateIdx *ᵥ (ket z).ofLp) +
          WithLp.toLp 2 (evalFermionTerms (ts.filter fun u ↦ !decide (ε ≤ ‖u.coeff‖)) *ᵥ
            (ket z).ofLp) := by
        ext y; simp [Matrix.smul_mulVec]
      rw [hadd]
      calc ‖t.coeff • WithLp.toLp 2
              (fermionExcitation t.createIdx t.annihilateIdx *ᵥ (ket z).ofLp) +
              WithLp.toLp 2 (evalFermionTerms (ts.filter fun u ↦ !decide (ε ≤ ‖u.coeff‖)) *ᵥ
                (ket z).ofLp)‖
          ≤ ‖t.coeff • WithLp.toLp 2 (fermionExcitation t.createIdx t.annihilateIdx *ᵥ
                (ket z).ofLp)‖ +
            ‖WithLp.toLp 2 (evalFermionTerms (ts.filter fun u ↦ !decide (ε ≤ ‖u.coeff‖)) *ᵥ
                (ket z).ofLp)‖ := norm_add_le _ _
        _ ≤ ε + ((ts.filter fun u ↦ !decide (ε ≤ ‖u.coeff‖)).length : ℝ) * ε := by
              refine add_le_add ?_ ih
              rw [norm_smul]
              calc ‖t.coeff‖ * ‖WithLp.toLp 2
                      (fermionExcitation t.createIdx t.annihilateIdx *ᵥ (ket z).ofLp)‖
                  ≤ ‖t.coeff‖ * 1 :=
                    mul_le_mul_of_nonneg_left (norm_fermionExcitation_mulVec_ket_le_one _ _ _)
                      (norm_nonneg _)
                _ ≤ ε := by linarith
        _ = ((ts.filter fun u ↦ !decide (ε ≤ ‖u.coeff‖)).length : ℝ) * ε + ε := add_comm _ _

/-- **Rank-aware truncation action error bound (`main.tex:470-471`)**: on any `≤ N_e`-electron
Slater determinant `|z⟩`, rank-`> N_e` omissions contribute zero error, so the action error is
bounded solely by `(# discarded terms with 2 < rank ≤ N_e and ‖h_i‖ < ε) · ε`. -/
theorem rankAwareTruncate_action_error_bound {n : ℕ} (N_e : ℕ) (ε : ℝ)
    (terms : List (FermionTerm n)) {z : Fin n → Bool} (hz : occupationCount z ≤ N_e) :
    ‖WithLp.toLp 2 ((evalFermionTerms terms - evalFermionTerms (rankAwareTruncate N_e ε terms)) *ᵥ
        (ket z).ofLp)‖ ≤
      ((terms.filter fun t ↦
          @decide (2 < t.rank ∧ t.rank ≤ N_e ∧ ¬ ε ≤ ‖t.coeff‖)
            (Classical.propDecidable _)).length : ℝ) *
        ε := by
  classical
  rw [rankAwareTruncate, evalFermionTerms_sub_filter]
  induction terms with
  | nil => simp [evalFermionTerms_nil]
  | cons t ts ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases hkeep : t.rank ≤ N_e ∧ (t.rank ≤ 2 ∨ ε ≤ ‖t.coeff‖)
    · have hnot : ¬ (2 < t.rank ∧ t.rank ≤ N_e ∧ ¬ ε ≤ ‖t.coeff‖) := by
        rintro ⟨hgt2, _, hlt⟩
        rcases hkeep.2 with hle2 | hge
        · omega
        · exact hlt hge
      rw [@decide_eq_true _ (Classical.propDecidable _) hkeep,
        @decide_eq_false _ (Classical.propDecidable _) hnot, Bool.not_true,
        ite_eq_right (fun hc ↦ absurd hc Bool.false_ne_true),
        ite_eq_right (fun hc ↦ absurd hc Bool.false_ne_true)]
      exact ih
    · by_cases hgtN : N_e < t.rank
      · have hnot : ¬ (2 < t.rank ∧ t.rank ≤ N_e ∧ ¬ ε ≤ ‖t.coeff‖) := by omega
        have hterm0 : (t.coeff • fermionExcitation t.createIdx t.annihilateIdx) *ᵥ
            (ket z).ofLp = 0 := by
          rw [Matrix.smul_mulVec,
            fermionExcitation_annihilates_low_particle t.createIdx t.annihilateIdx z
              (by rw [← t.rank_eq]; exact lt_of_le_of_lt hz hgtN), smul_zero]
        rw [@decide_eq_false _ (Classical.propDecidable _) hkeep,
          @decide_eq_false _ (Classical.propDecidable _) hnot, Bool.not_false,
          ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
          ite_eq_right (fun hc ↦ absurd hc Bool.false_ne_true),
          evalFermionTerms_cons, Matrix.add_mulVec, hterm0, zero_add]
        exact ih
      · have hleN : t.rank ≤ N_e := le_of_not_gt hgtN
        have hgt2 : 2 < t.rank := by
          by_contra hle2; exact hkeep ⟨hleN, .inl (le_of_not_gt hle2)⟩
        have hlt : ¬ ε ≤ ‖t.coeff‖ := fun hge ↦ hkeep ⟨hleN, .inr hge⟩
        have hmid : 2 < t.rank ∧ t.rank ≤ N_e ∧ ¬ ε ≤ ‖t.coeff‖ := ⟨hgt2, hleN, hlt⟩
        have hcle : ‖t.coeff‖ ≤ ε := le_of_not_ge hlt
        rw [@decide_eq_false _ (Classical.propDecidable _) hkeep,
          @decide_eq_true _ (Classical.propDecidable _) hmid, Bool.not_false,
          ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, List.length_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul, evalFermionTerms_cons, Matrix.add_mulVec]
        set tsDrop := ts.filter fun u ↦
          !@decide (u.rank ≤ N_e ∧ (u.rank ≤ 2 ∨ ε ≤ ‖u.coeff‖)) (Classical.propDecidable _)
        set tsMid := ts.filter fun u ↦
          @decide (2 < u.rank ∧ u.rank ≤ N_e ∧ ¬ ε ≤ ‖u.coeff‖) (Classical.propDecidable _)
        have hadd : WithLp.toLp 2 ((t.coeff • fermionExcitation t.createIdx t.annihilateIdx) *ᵥ
              (ket z).ofLp + evalFermionTerms tsDrop *ᵥ (ket z).ofLp) =
            t.coeff • WithLp.toLp 2
              (fermionExcitation t.createIdx t.annihilateIdx *ᵥ (ket z).ofLp) +
            WithLp.toLp 2 (evalFermionTerms tsDrop *ᵥ (ket z).ofLp) := by
          ext y; simp [Matrix.smul_mulVec]
        rw [hadd]
        calc ‖t.coeff • WithLp.toLp 2
                (fermionExcitation t.createIdx t.annihilateIdx *ᵥ (ket z).ofLp) +
              WithLp.toLp 2 (evalFermionTerms tsDrop *ᵥ (ket z).ofLp)‖
            ≤ ‖t.coeff • WithLp.toLp 2
                (fermionExcitation t.createIdx t.annihilateIdx *ᵥ (ket z).ofLp)‖ +
              ‖WithLp.toLp 2 (evalFermionTerms tsDrop *ᵥ (ket z).ofLp)‖ :=
              norm_add_le _ _
          _ ≤ ε + (tsMid.length : ℝ) * ε := by
                refine add_le_add ?_ ih
                rw [norm_smul]
                calc ‖t.coeff‖ * ‖WithLp.toLp 2
                        (fermionExcitation t.createIdx t.annihilateIdx *ᵥ (ket z).ofLp)‖
                    ≤ ‖t.coeff‖ * 1 :=
                      mul_le_mul_of_nonneg_left (norm_fermionExcitation_mulVec_ket_le_one _ _ _)
                        (norm_nonneg _)
                  _ ≤ ε := by linarith
          _ = (tsMid.length : ℝ) * ε + ε := add_comm _ _

end Papers.arxiv_2603_08025
