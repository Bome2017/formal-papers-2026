module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.NParticleCBA

/-!
# Ordering Amplitudes and Coxeter Path-Independence

Formalization of the ordering-sector exchange law and Yang--Baxter / Coxeter path-independence for
the $N$-particle massive Thirring Bethe ansatz in Section 4.2 of Parameshwar R. Pasnoori,
*Generalized Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive
Thirring Model* (`arXiv:2610.29998v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.orderingAmp`, `Papers.arxiv_2610_29998.orderingAmp_one`:
  ordering-sector amplitudes $A_Q(\boldsymbol{\beta})$ generated from a reference amplitude
  $A_{\mathrm{ref}}$.
* `Papers.arxiv_2610_29998.adjSwap`, `Papers.arxiv_2610_29998.permInversions`,
  `Papers.arxiv_2610_29998.orderingAmp_mul_swap_adj`: adjacent transpositions and the
  adjacent exchange law $A_{Q s_k} = S_\mu(\beta_{Q(k)} - \beta_{Q(k+1)}) A_Q$.
* `Papers.arxiv_2610_29998.wordPerm`, `Papers.arxiv_2610_29998.wordAmp`,
  `Papers.arxiv_2610_29998.orderingAmp_word_eq`,
  `Papers.arxiv_2610_29998.wordAmp_eq_of_wordPerm_eq`: sequential word evaluation and Coxeter
  path-independence.
* `Papers.arxiv_2610_29998.exists_wordPerm_eq`,
  `Papers.arxiv_2610_29998.eq_orderingAmp_of_adjExchange`: generation of $S_N$ by adjacent
  transpositions and uniqueness of amplitudes satisfying the exchange law.

## Source correspondence

Formalizes lines 1068--1085 of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

/-- Permutation inversion set $\{(u, v) : u < v \wedge Q^{-1}(v) < Q^{-1}(u)\}$ indexing the
S-matrix factors in `orderingAmp`. -/
def permInversions {N : ℕ} (Q : Equiv.Perm (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun pr : Fin N × Fin N ↦ pr.1 < pr.2 ∧ Q.symm pr.2 < Q.symm pr.1)

theorem permInversions_def {N : ℕ} (Q : Equiv.Perm (Fin N)) :
    permInversions Q =
      Finset.univ.filter (fun pr : Fin N × Fin N ↦ pr.1 < pr.2 ∧ Q.symm pr.2 < Q.symm pr.1) := by
  rfl

/-- Ordering-sector amplitude
$A_Q(\boldsymbol{\beta}) = \Bigl(\prod_{i < j,\, Q^{-1}(j) < Q^{-1}(i)}
S_\mu(\beta_i - \beta_j)\Bigr) A_{\mathrm{ref}}(\boldsymbol{\beta})$
generated from the reference ordering $x_0 < \cdots < x_{N-1}$. -/
noncomputable def orderingAmp {N : ℕ} (μ : ℝ) (ARef : (Fin N → ℝ) → ℂ)
    (Q : Equiv.Perm (Fin N)) (β : Fin N → ℝ) : ℂ :=
  (∏ pr ∈ permInversions Q, scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ)) * ARef β

theorem orderingAmp_def {N : ℕ} (μ : ℝ) (ARef : (Fin N → ℝ) → ℂ)
    (Q : Equiv.Perm (Fin N)) (β : Fin N → ℝ) :
    orderingAmp μ ARef Q β =
      (∏ pr ∈ permInversions Q, scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ)) * ARef β := by
  rfl

/-- Reference ordering evaluation
$A_{1}(\boldsymbol{\beta}) = A_{\mathrm{ref}}(\boldsymbol{\beta})$. -/
@[simp]
theorem orderingAmp_one {N : ℕ} (μ : ℝ) (ARef : (Fin N → ℝ) → ℂ) (β : Fin N → ℝ) :
    orderingAmp μ ARef 1 β = ARef β := by
  have hid : ∀ x : Fin N, (1 : Equiv.Perm (Fin N)).symm x = x := fun x ↦ by
    rw [Equiv.symm_apply_eq]; simp
  have hempty : permInversions (1 : Equiv.Perm (Fin N)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p _ ⟨h1, h2⟩ ↦ by
      rw [hid, hid, Fin.lt_def] at h2
      rw [Fin.lt_def] at h1
      omega
  rw [orderingAmp_def, hempty, Finset.prod_empty, one_mul]

/-- Adjacent position transposition $(k, k+1)$ in $S_N$. -/
def adjSwap {N : ℕ} (k : Fin (N - 1)) : Equiv.Perm (Fin N) :=
  Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩

theorem adjSwap_def {N : ℕ} (k : Fin (N - 1)) :
    adjSwap k = Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ := by rfl

@[simp]
theorem adjSwap_mul_self {N : ℕ} (k : Fin (N - 1)) : adjSwap k * adjSwap k = 1 := by
  rw [adjSwap_def, Equiv.swap_mul_self]

@[simp]
theorem adjSwap_apply_left {N : ℕ} (k : Fin (N - 1)) :
    adjSwap k ⟨k.1, by omega⟩ = ⟨k.1 + 1, by omega⟩ :=
  Equiv.swap_apply_left _ _

@[simp]
theorem adjSwap_apply_right {N : ℕ} (k : Fin (N - 1)) :
    adjSwap k ⟨k.1 + 1, by omega⟩ = ⟨k.1, by omega⟩ :=
  Equiv.swap_apply_right _ _

/-- Inversion-set update under right multiplication by an ascending adjacent transposition. -/
theorem permInversions_mul_adjSwap_of_lt {N : ℕ} (Q : Equiv.Perm (Fin N)) (k : Fin (N - 1))
    (hlt : Q ⟨k.1, by omega⟩ < Q ⟨k.1 + 1, by omega⟩) :
    permInversions (Q * adjSwap k) =
        insert (Q ⟨k.1, by omega⟩, Q ⟨k.1 + 1, by omega⟩) (permInversions Q) ∧
      (Q ⟨k.1, by omega⟩, Q ⟨k.1 + 1, by omega⟩) ∉ permInversions Q := by
  let k₁ : Fin N := ⟨k.1, by omega⟩; let k₂ : Fin N := ⟨k.1 + 1, by omega⟩
  have hQ'symm : (Q * adjSwap k).symm = Equiv.swap k₁ k₂ * Q.symm := by
    change (Q * adjSwap k)⁻¹ = Equiv.swap k₁ k₂ * Q.symm
    rw [mul_inv_rev, adjSwap_def, Equiv.swap_inv]; rfl
  have hsw : ∀ x y : Fin N, (x, y) ≠ (k₁, k₂) → (x, y) ≠ (k₂, k₁) →
      (Equiv.swap k₁ k₂ x < Equiv.swap k₁ k₂ y ↔ x < y) := by
    intro x y h1 h2; simp only [Equiv.swap_apply_def, Fin.lt_def]
    split_ifs <;> simp_all [Prod.ext_iff, Fin.ext_iff, k₁, k₂] <;> omega
  have hne12 : ∀ u v : Fin N, u < v → (Q.symm v, Q.symm u) ≠ (k₁, k₂) := by
    intro u v huv h
    have hv : v = Q k₁ := by simpa using congrArg Q (Prod.ext_iff.mp h).1
    have hu : u = Q k₂ := by simpa using congrArg Q (Prod.ext_iff.mp h).2
    subst hv; subst hu; exact lt_asymm hlt huv
  refine ⟨?_, ?_⟩
  · ext ⟨u, v⟩
    simp only [permInversions, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.ext_iff]
    constructor
    · rintro ⟨huv, hQ'⟩
      by_cases hp : u = Q k₁ ∧ v = Q k₂
      · exact Or.inl hp
      · refine Or.inr ⟨huv, (hsw _ _ (hne12 u v huv) fun h ↦ hp ⟨?_, ?_⟩).mp ?_⟩
        · simpa using congrArg Q (Prod.ext_iff.mp h).2
        · simpa using congrArg Q (Prod.ext_iff.mp h).1
        · simpa [hQ'symm] using hQ'
    · rintro (⟨rfl, rfl⟩ | ⟨huv, hQ⟩)
      · exact ⟨hlt, by
          simp only [hQ'symm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.lt_def, k₁, k₂]; omega⟩
      · have hne21 : (Q.symm v, Q.symm u) ≠ (k₂, k₁) := fun h ↦ by
          have hv : Q.symm v = k₂ := (Prod.ext_iff.mp h).1
          have hu : Q.symm u = k₁ := (Prod.ext_iff.mp h).2
          rw [hv, hu] at hQ; simp [Fin.lt_def, k₁, k₂] at hQ
        exact ⟨huv, by simpa [hQ'symm] using (hsw _ _ (hne12 u v huv) hne21).mpr hQ⟩
  · simp only [permInversions, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      Equiv.symm_apply_apply, Fin.lt_def]
    intro _; omega

/-- Adjacent exchange law for `orderingAmp`:
$A_{Q s_k}(\boldsymbol{\beta}) = S_\mu(\beta_{Q(k)} - \beta_{Q(k+1)})\,A_Q(\boldsymbol{\beta})$
for $0 < \mu < \pi$. -/
theorem orderingAmp_mul_swap_adj {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (ARef : (Fin N → ℝ) → ℂ) (Q : Equiv.Perm (Fin N)) (k : Fin (N - 1)) (β : Fin N → ℝ) :
    orderingAmp μ ARef (Q * adjSwap k) β =
      scalarSMatrix μ ((β (Q ⟨k.1, by omega⟩) - β (Q ⟨k.1 + 1, by omega⟩) : ℝ) : ℂ) *
        orderingAmp μ ARef Q β := by
  let k₁ : Fin N := ⟨k.1, by omega⟩; let k₂ : Fin N := ⟨k.1 + 1, by omega⟩
  rw [orderingAmp_def, orderingAmp_def]
  by_cases hlt : Q k₁ < Q k₂
  · have hinv := permInversions_mul_adjSwap_of_lt Q k hlt
    rw [hinv.1, Finset.prod_insert hinv.2]; ring
  · have hk12 : k₁ ≠ k₂ := Fin.ext_iff.not.mpr (by dsimp [k₁, k₂]; omega)
    have hlt' : (Q * adjSwap k) k₁ < (Q * adjSwap k) k₂ := by
      change Q (adjSwap k ⟨k.1, by omega⟩) < Q (adjSwap k ⟨k.1 + 1, by omega⟩)
      rw [adjSwap_apply_left, adjSwap_apply_right]
      exact lt_of_le_of_ne (not_lt.mp hlt) (Q.injective.ne hk12).symm
    have hinv := permInversions_mul_adjSwap_of_lt (Q * adjSwap k) k hlt'
    rw [mul_assoc, adjSwap_mul_self, mul_one] at hinv
    have hswap1 : (Q * adjSwap k) k₁ = Q k₂ := by
      change Q (adjSwap k ⟨k.1, by omega⟩) = Q k₂
      rw [adjSwap_apply_left]
    have hswap2 : (Q * adjSwap k) k₂ = Q k₁ := by
      change Q (adjSwap k ⟨k.1 + 1, by omega⟩) = Q k₁
      rw [adjSwap_apply_right]
    rw [hinv.1, Finset.prod_insert hinv.2, show (⟨k.1, _⟩ : Fin N) = k₁ from rfl,
      show (⟨k.1 + 1, _⟩ : Fin N) = k₂ from rfl, hswap1, hswap2]
    have hunit : scalarSMatrix μ ((β (Q k₁) - β (Q k₂) : ℝ) : ℂ) *
        scalarSMatrix μ ((β (Q k₂) - β (Q k₁) : ℝ) : ℂ) = 1 := by
      rw [show ((β (Q k₂) - β (Q k₁) : ℝ) : ℂ) = -((β (Q k₁) - β (Q k₂) : ℝ) : ℂ) by
        push_cast; ring]
      exact scalarSMatrix_unitarity_real hμ₀ hμπ _
    linear_combination -((∏ pr ∈ permInversions (Q * adjSwap k),
      scalarSMatrix μ ((β pr.1 - β pr.2 : ℝ) : ℂ)) * ARef β) * hunit

/-- Permutation generated by a list of adjacent transpositions $w$. -/
def wordPerm {N : ℕ} (w : List (Fin (N - 1))) : Equiv.Perm (Fin N) :=
  (w.map adjSwap).prod

theorem wordPerm_def {N : ℕ} (w : List (Fin (N - 1))) :
    wordPerm w = (w.map adjSwap).prod := by rfl

/-- Ordering amplitude accumulated sequentially along an adjacent-swap word $w$. -/
noncomputable def wordAmp {N : ℕ} (μ : ℝ) (ARef : (Fin N → ℝ) → ℂ)
    (w : List (Fin (N - 1))) (β : Fin N → ℝ) : ℂ :=
  (w.foldl (fun st k ↦ (st.1 * adjSwap k,
    scalarSMatrix μ ((β (st.1 ⟨k.1, by omega⟩) - β (st.1 ⟨k.1 + 1, by omega⟩) : ℝ) : ℂ) *
      st.2)) (1, ARef β)).2

theorem wordAmp_def {N : ℕ} (μ : ℝ) (ARef : (Fin N → ℝ) → ℂ)
    (w : List (Fin (N - 1))) (β : Fin N → ℝ) :
    wordAmp μ ARef w β = (w.foldl (fun st k ↦ (st.1 * adjSwap k,
      scalarSMatrix μ ((β (st.1 ⟨k.1, by omega⟩) - β (st.1 ⟨k.1 + 1, by omega⟩) : ℝ) : ℂ) *
        st.2)) (1, ARef β)).2 := by rfl

private lemma foldl_wordAmp_eq {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (ARef : (Fin N → ℝ) → ℂ) (β : Fin N → ℝ) (w : List (Fin (N - 1))) (Q : Equiv.Perm (Fin N)) :
    (w.foldl (fun st k ↦ (st.1 * adjSwap k,
        scalarSMatrix μ ((β (st.1 ⟨k.1, by omega⟩) - β (st.1 ⟨k.1 + 1, by omega⟩) : ℝ) : ℂ) *
          st.2)) (Q, orderingAmp μ ARef Q β)).2 = orderingAmp μ ARef (Q * wordPerm w) β := by
  induction w generalizing Q with
  | nil => simp [wordPerm_def]
  | cons k w ih =>
    rw [List.foldl_cons, ← orderingAmp_mul_swap_adj hμ₀ hμπ ARef Q k β, ih (Q * adjSwap k)]
    simp only [wordPerm_def, List.map_cons, List.prod_cons, mul_assoc]

/-- Every adjacent-swap word $w$ evaluates `wordAmp` to `orderingAmp` at `wordPerm w`. -/
theorem orderingAmp_word_eq {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (ARef : (Fin N → ℝ) → ℂ) (w : List (Fin (N - 1))) (β : Fin N → ℝ) :
    wordAmp μ ARef w β = orderingAmp μ ARef (wordPerm w) β := by
  rw [wordAmp_def, ← orderingAmp_one μ ARef β]
  simpa using foldl_wordAmp_eq hμ₀ hμπ ARef β w 1

/-- Coxeter / Yang--Baxter path-independence: any two adjacent-swap words with the same product
permutation yield identical amplitudes. -/
theorem wordAmp_eq_of_wordPerm_eq {N : ℕ} {μ : ℝ} (hμ₀ : 0 < μ) (hμπ : μ < Real.pi)
    (ARef : (Fin N → ℝ) → ℂ) {w₁ w₂ : List (Fin (N - 1))} (hw : wordPerm w₁ = wordPerm w₂)
    (β : Fin N → ℝ) :
    wordAmp μ ARef w₁ β = wordAmp μ ARef w₂ β := by
  rw [orderingAmp_word_eq hμ₀ hμπ, orderingAmp_word_eq hμ₀ hμπ, hw]

private lemma exists_descent_of_ne_one {N : ℕ} {Q : Equiv.Perm (Fin N)} (hQ : Q ≠ 1) :
    ∃ k : Fin (N - 1), Q ⟨k.1 + 1, by omega⟩ < Q ⟨k.1, by omega⟩ := by
  let idR : Fin N → ℝ := fun i ↦ (i.1 : ℝ)
  have h1 : StrictMono (idR ∘ (1 : Equiv.Perm (Fin N))) := fun a b hab ↦ Nat.cast_lt.mpr hab
  have hnsm : ¬ StrictMono (idR ∘ Q) := fun hsm ↦ hQ (strictMono_perm_eq h1 hsm)
  rw [strictMono_fin_iff_lt_succ] at hnsm; push Not at hnsm
  obtain ⟨k, hk⟩ := hnsm
  exact ⟨k, lt_of_le_of_ne (Fin.le_def.mpr (Nat.cast_le.mp hk))
    (Q.injective.ne (Fin.ext_iff.not.mpr (by dsimp; omega)))⟩

/-- Generation of $S_N$ by adjacent transpositions: every $Q \in S_N$ equals `wordPerm w`
for some word $w$. -/
theorem exists_wordPerm_eq {N : ℕ} (Q : Equiv.Perm (Fin N)) :
    ∃ w : List (Fin (N - 1)), wordPerm w = Q := by
  have hrec : ∀ n : ℕ, ∀ Q : Equiv.Perm (Fin N), (permInversions Q).card = n →
      ∃ w : List (Fin (N - 1)), wordPerm w = Q := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Q hcard
      by_cases hQ : Q = 1
      · exact ⟨[], by simp [hQ, wordPerm_def]⟩
      · obtain ⟨k, hk⟩ := exists_descent_of_ne_one hQ
        have hlt' : (Q * adjSwap k) ⟨k.1, by omega⟩ < (Q * adjSwap k) ⟨k.1 + 1, by omega⟩ := by
          change Q (adjSwap k ⟨k.1, by omega⟩) < Q (adjSwap k ⟨k.1 + 1, by omega⟩)
          rwa [adjSwap_apply_left, adjSwap_apply_right]
        have hinv := permInversions_mul_adjSwap_of_lt (Q * adjSwap k) k hlt'
        rw [mul_assoc, adjSwap_mul_self, mul_one] at hinv
        have hlt : (permInversions (Q * adjSwap k)).card < n := by
          rw [← hcard, hinv.1, Finset.card_insert_of_notMem hinv.2]; exact Nat.lt_succ_self _
        obtain ⟨w, hw⟩ := ih _ hlt (Q * adjSwap k) rfl
        refine ⟨w ++ [k], ?_⟩
        rw [wordPerm_def, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ← wordPerm_def, hw, mul_assoc, adjSwap_mul_self, mul_one]
  exact hrec (permInversions Q).card Q rfl

/-- Uniqueness of ordering amplitudes satisfying the reference condition and adjacent
exchange law. -/
theorem eq_orderingAmp_of_adjExchange {N : ℕ} (μ : ℝ) (ARef : (Fin N → ℝ) → ℂ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (β : Fin N → ℝ) (href : A 1 β = ARef β)
    (hexch : ∀ Q : Equiv.Perm (Fin N), ∀ k : Fin (N - 1),
      A (Q * adjSwap k) β =
        scalarSMatrix μ ((β (Q ⟨k.1, by omega⟩) - β (Q ⟨k.1 + 1, by omega⟩) : ℝ) : ℂ) *
          A Q β) (Q : Equiv.Perm (Fin N)) :
    A Q β = orderingAmp μ ARef Q β := by
  have hrec : ∀ n : ℕ, ∀ Q : Equiv.Perm (Fin N), (permInversions Q).card = n →
      A Q β = orderingAmp μ ARef Q β := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro Q hcard
      by_cases hQ : Q = 1
      · subst hQ; rw [href, orderingAmp_one]
      · obtain ⟨k, hk⟩ := exists_descent_of_ne_one hQ
        have hlt' : (Q * adjSwap k) ⟨k.1, by omega⟩ < (Q * adjSwap k) ⟨k.1 + 1, by omega⟩ := by
          change Q (adjSwap k ⟨k.1, by omega⟩) < Q (adjSwap k ⟨k.1 + 1, by omega⟩)
          rwa [adjSwap_apply_left, adjSwap_apply_right]
        have hinv := permInversions_mul_adjSwap_of_lt (Q * adjSwap k) k hlt'
        rw [mul_assoc, adjSwap_mul_self, mul_one] at hinv
        have hlt : (permInversions (Q * adjSwap k)).card < n := by
          rw [← hcard, hinv.1, Finset.card_insert_of_notMem hinv.2]; exact Nat.lt_succ_self _
        have hIH := ih _ hlt (Q * adjSwap k) rfl
        have hA := hexch (Q * adjSwap k) k
        rw [mul_assoc, adjSwap_mul_self, mul_one] at hA
        have hs1 : (Q * adjSwap k) ⟨k.1, by omega⟩ = Q ⟨k.1 + 1, by omega⟩ := by
          change Q (adjSwap k ⟨k.1, by omega⟩) = _; rw [adjSwap_apply_left]
        have hs2 : (Q * adjSwap k) ⟨k.1 + 1, by omega⟩ = Q ⟨k.1, by omega⟩ := by
          change Q (adjSwap k ⟨k.1 + 1, by omega⟩) = _; rw [adjSwap_apply_right]
        rw [hA, hIH, orderingAmp_def, orderingAmp_def, hinv.1, Finset.prod_insert hinv.2,
          hs1, hs2]
        ring
  exact hrec (permInversions Q).card Q rfl

end Papers.arxiv_2610_29998
