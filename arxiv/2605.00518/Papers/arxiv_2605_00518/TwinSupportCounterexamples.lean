module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.TwinSpectralSymmetry

/-!
# Counterexamples for Twin Spectral Symmetry and Periodicity

Formalization of the explicit finite-graph counterexamples accompanying Section 5 (`main.tex`
lines 1084, 1118) of `arXiv:2605.00518v1` (*Quantum fractional revival on zero-divisor graphs over
$\mathbb{Z}_n$*, by Bui Phuoc Minh and Songpon Sriwongsa):

- **Erratum 1 counterexample (`exists_properFractionalRevival_odd_b_counterexample`)**: on
  $K_4 - e$ (`Fin 4`), false twins $0, 1$ admit proper fractional revival at
  $\tau = 2\pi / \sqrt{17}$ with $\Phi^+_{0, 1} = \{(1 \pm \sqrt{17}) / 2\}$, where $a = 1 \neq 0$
  and $b_j = \pm 1$ are odd.
- **Erratum 3 counterexample (`exists_fr_int_in_support_not_periodic_counterexample`)**: on
  $K_4 \cup_{K_2} C_4$ (`Fin 6`), true twins $0, 1$ admit proper fractional revival at
  $\tau = 2\pi / \sqrt{5}$ with $1 \in \Phi^+_{0, 1}$, yet neither $0$ nor $1$ is periodic.

Verification uses standard Lean axioms.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2605_00518

section Counterexamples

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma simple_spectrum_twin_support {u v : V} (htwin : AreTwins G u v)
    (S : Finset ℝ) (hspec : G.spectrumMultiset = S.val)
    [inst : DecidablePred fun θ ↦ θ ≠ twinEigenvalue G u v ∧
      ∃ w : V → ℝ, w ≠ 0 ∧ w u ≠ 0 ∧ G.adjMatrix ℝ *ᵥ w = θ • w]
    (hsupp_char : ∀ θ ∈ S, θ ≠ twinEigenvalue G u v →
      (∃ w : V → ℝ, w ≠ 0 ∧ w u = 0 ∧ G.adjMatrix ℝ *ᵥ w = θ • w) ∨
      (∃ w : V → ℝ, w ≠ 0 ∧ w u ≠ 0 ∧ G.adjMatrix ℝ *ᵥ w = θ • w)) :
    G.AreStronglyCospectral u v ∧
      strongCospectralPlusSupport G u v =
        @Finset.filter ℝ (fun θ ↦ θ ≠ twinEigenvalue G u v ∧
          ∃ w : V → ℝ, w ≠ 0 ∧ w u ≠ 0 ∧ G.adjMatrix ℝ *ᵥ w = θ • w) inst S := by
  have hcount (θ : ℝ) (hθ : θ ∈ S) : ((G.adjMatrix ℝ).charpoly).roots.count θ = 1 := by
    rw [← G.spectrumMultiset_def, hspec]
    exact Multiset.count_eq_one_of_mem (Finset.nodup S) (Finset.mem_val.mpr hθ)
  let μ := twinEigenvalue G u v
  let w₀ : V → ℝ := Pi.single u 1 - Pi.single v 1
  have hw₀ : w₀ ≠ 0 := fun h ↦ by
    have := congrFun h u; simp [w₀, Pi.single_eq_of_ne htwin.ne] at this
  have heig₀ : G.adjMatrix ℝ *ᵥ w₀ = μ • w₀ := by
    ext i
    simp only [w₀, Matrix.mulVec_sub, Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply,
      Pi.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply, twinEigenvalue_def, μ]
    by_cases hiu : i = u
    · subst hiu
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne htwin.ne, sub_zero, mul_one,
        G.loopless.irrefl i, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases hiv : i = v
      · subst hiv
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne htwin.ne.symm, zero_sub,
          G.loopless.irrefl i, ↓reduceIte, G.adj_comm]
        split_ifs <;> norm_num
      · have hadj : G.Adj u i ↔ G.Adj v i := htwin.2 i hiu hiv
        simp [Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv, G.adj_comm, hadj]
  have hμ_S : μ ∈ S := by
    rw [← Finset.mem_val, ← hspec, G.mem_spectrumMultiset_iff_exists_eigenvector]
    exact ⟨w₀, hw₀, (G.mem_eigenspace_iff μ w₀).mpr heig₀⟩
  have hzero_of_eig {θ : ℝ} (hθ : θ ∈ S) {w : V → ℝ} (hw : w ≠ 0) (hwu : w u = 0)
      (heig : G.adjMatrix ℝ *ᵥ w = θ • w) : G.spectralProj θ *ᵥ Pi.single u 1 = 0 := by
    funext i; rw [Matrix.mulVec_single_one, Matrix.col_apply,
      G.spectralProj_apply_of_count_roots_eq_one (hcount θ hθ) hw heig i u, hwu]; simp
  have hpos_of_eig {θ : ℝ} (hθ : θ ∈ S) {w : V → ℝ} (hw : w ≠ 0) (hwu : w u ≠ 0)
      (heig : G.adjMatrix ℝ *ᵥ w = θ • w) : G.spectralProj θ u u ≠ 0 := by
    rw [G.spectralProj_apply_of_count_roots_eq_one (hcount θ hθ) hw heig u u]
    have hdot_pos : 0 < w ⬝ᵥ w := lt_of_lt_of_le (mul_self_pos.mpr hwu)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ u))
    positivity
  refine ⟨?_, ?_⟩
  · rw [G.areStronglyCospectral_iff_forall_mem_spectrum, hspec]; intro θ hθ
    rw [Multiset.mem_toFinset, Finset.mem_val] at hθ
    by_cases hθμ : θ = μ
    · right; funext i
      simp only [hθμ, Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        G.spectralProj_apply_of_count_roots_eq_one (hcount μ hμ_S) hw₀ heig₀]
      simp only [w₀, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne htwin.ne,
        Pi.single_eq_of_ne htwin.ne.symm]; ring
    · left; exact spectralProj_mulVec_single_eq_of_ne_twinEigenvalue htwin hθμ
  · rw [strongCospectralPlusSupport_eq_erase_of_areTwins htwin]; ext θ
    rw [Finset.mem_erase, Finset.mem_filter, G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
    constructor
    · rintro ⟨hneμ, hdiag⟩
      have hθS : θ ∈ S := by
        rw [← Finset.mem_val, ← hspec, G.spectrumMultiset_def]
        exact Multiset.mem_toFinset.mp (G.eigenvalueSupport_subset_roots u
          ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mpr hdiag))
      refine ⟨hθS, hneμ, ?_⟩
      rcases hsupp_char θ hθS hneμ with ⟨w, hw, hwu, heig⟩ | hpos
      · exfalso; have h0 := congrFun (hzero_of_eig hθS hw hwu heig) u
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h0
        exact hdiag h0
      · exact hpos
    · rintro ⟨hθS, hneμ, w, hw, hwu, heig⟩; exact ⟨hneμ, hpos_of_eig hθS hw hwu heig⟩

/-! ### 1. Erratum 1 Counterexample: `K₄ - e` -/

private def k4MinusE : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ by simp only [ne_comm] at h ⊢; tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel k4MinusE.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (i = 1 ∧ j = 0)))

private def adjMatK4MinusE : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]

private lemma k4MinusE_adjMatrix_eq : k4MinusE.adjMatrix ℝ = adjMatK4MinusE := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with h
  · suffices adjMatK4MinusE i j = 1 from this.symm
    revert h; fin_cases i <;> fin_cases j <;> intro h <;>
      first | exact absurd h (by decide) | rfl
  · suffices adjMatK4MinusE i j = 0 from this.symm
    revert h; fin_cases i <;> fin_cases j <;> intro h <;>
      first | exact absurd (by decide) h | rfl

private lemma k4MinusE_eig_neg1 :
    k4MinusE.adjMatrix ℝ *ᵥ ![0, 0, 1, -1] = (-1 : ℝ) • ![0, 0, 1, -1] := by
  rw [k4MinusE_adjMatrix_eq]; funext i; fin_cases i <;>
    simp [adjMatK4MinusE, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma k4MinusE_eig_quad (lam : ℝ) (hlam : lam ^ 2 = lam + 4) :
    k4MinusE.adjMatrix ℝ *ᵥ ![2, 2, lam, lam] = lam • ![2, 2, lam, lam] := by
  rw [k4MinusE_adjMatrix_eq]; funext i; fin_cases i <;>
    simp [adjMatK4MinusE, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ring
  · ring
  · linarith
  · linarith

private lemma k4MinusE_eigenvalues :
    k4MinusE.spectrumMultiset =
      ({(0 : ℝ), -1, (1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2} : Finset ℝ).val := by
  let lam₁ : ℝ := (1 + Real.sqrt 17) / 2
  let lam₂ : ℝ := (1 - Real.sqrt 17) / 2
  have h17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h4_lt : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let S : Finset ℝ := {(0 : ℝ), -1, lam₁, lam₂}
  have hcardS : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨by norm_num, ?_, ?_⟩
              · dsimp [lam₁]; linarith
              · dsimp [lam₂]; linarith),
      Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_⟩
              · dsimp [lam₁]; linarith
              · dsimp [lam₂]; linarith),
      Finset.card_insert_of_notMem (by simp [lam₁, lam₂]; linarith), Finset.card_singleton]
  have heig_mem (θ : ℝ) (v : Fin 4 → ℝ) (hv : v ≠ 0) (heig : k4MinusE.adjMatrix ℝ *ᵥ v = θ • v) :
      θ ∈ k4MinusE.spectrumMultiset := by
    rw [k4MinusE.mem_spectrumMultiset_iff_exists_eigenvector]
    exact ⟨v, hv, (k4MinusE.mem_eigenspace_iff θ v).mpr heig⟩
  have hsub : S.val ≤ k4MinusE.spectrumMultiset :=
    (Multiset.le_iff_subset (Finset.nodup S)).mpr fun θ hθ ↦ by
      simp only [S, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl | rfl
      · exact heig_mem 0 ![1, -1, 0, 0] (fun h ↦ by have := congrFun h 0; norm_num at this) (by
          rw [k4MinusE_adjMatrix_eq]; funext i; fin_cases i <;>
            simp [adjMatK4MinusE, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
      · exact heig_mem (-1) ![0, 0, 1, -1]
          (fun h ↦ by have := congrFun h 2; norm_num at this) k4MinusE_eig_neg1
      · exact heig_mem lam₁ ![2, 2, lam₁, lam₁]
          (fun h ↦ by have := congrFun h 0; norm_num at this)
          (k4MinusE_eig_quad lam₁ (by dsimp [lam₁]; linear_combination (1 / 4 : ℝ) * h17_sq))
      · exact heig_mem lam₂ ![2, 2, lam₂, lam₂]
          (fun h ↦ by have := congrFun h 0; norm_num at this)
          (k4MinusE_eig_quad lam₂ (by dsimp [lam₂]; linear_combination (1 / 4 : ℝ) * h17_sq))
  exact (Multiset.eq_of_le_of_card_le hsub (by
    rw [k4MinusE.card_spectrumMultiset, Fintype.card_fin]; exact hcardS.ge)).symm

/-- **Erratum 1 counterexample (`K₄ - e`)**: on `K₄ - e` with missing edge `{0, 1}`, vertices `0`
and `1` are false twins (`twinEigenvalue = 0`) exhibiting proper fractional revival at
`τ = 2π / √17` with `Φ⁺_{0, 1} = {(1 + √17)/2, (1 - √17)/2}`, where `a = 1 ≠ 0` and
`b_j = ±1` are odd (refuting the source's evenness requirement on `b_j` in Case 2 of Theorem 5.8).
-/
theorem exists_properFractionalRevival_odd_b_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      AreFalseTwins G 0 1 ∧
      twinEigenvalue G 0 1 = 0 ∧
      (∃ α β : ℂ, HasProperFractionalRevivalAt G 0 1 α β (2 * Real.pi / Real.sqrt 17)) ∧
      strongCospectralPlusSupport G 0 1 =
        {(1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2} ∧
      ¬ (∃ (a : ℤ) (Δ : ℕ), 1 < Δ ∧ Squarefree Δ ∧
        (a : ℝ) ≠ 2 * twinEigenvalue G 0 1 ∧
        ∀ θ ∈ strongCospectralPlusSupport G 0 1,
          ∃ b : ℤ, Even b ∧ θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2) := by
  let lam₁ : ℝ := (1 + Real.sqrt 17) / 2
  let lam₂ : ℝ := (1 - Real.sqrt 17) / 2
  have h17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h4_lt : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htw : AreTwins k4MinusE 0 1 := ⟨by decide, fun w h0 h1 ↦ by
    fin_cases w <;> simp_all only [Fin.isValue, Fin.reduceFinMk] <;> decide⟩
  have hμ : twinEigenvalue k4MinusE 0 1 = 0 := by
    rw [twinEigenvalue_def, ite_eq_right_iff]; intro h; exact absurd h (by decide)
  have hq1 : lam₁ ^ 2 = lam₁ + 4 := by dsimp [lam₁]; linear_combination (1 / 4 : ℝ) * h17_sq
  have hq2 : lam₂ ^ 2 = lam₂ + 4 := by dsimp [lam₂]; linear_combination (1 / 4 : ℝ) * h17_sq
  classical
  have hsp := simple_spectrum_twin_support htw
    {(0 : ℝ), -1, (1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2} k4MinusE_eigenvalues
    fun θ hθ hne ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl | rfl
      · exact absurd hμ hne
      · exact Or.inl ⟨![0, 0, 1, -1],
          fun h ↦ by have := congrFun h 2; norm_num at this, rfl, k4MinusE_eig_neg1⟩
      · exact Or.inr ⟨![2, 2, lam₁, lam₁],
          fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num,
          k4MinusE_eig_quad lam₁ hq1⟩
      · exact Or.inr ⟨![2, 2, lam₂, lam₂],
          fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num,
          k4MinusE_eig_quad lam₂ hq2⟩
  obtain ⟨hsc, hsupp_raw⟩ := hsp
  have hsupp_eq : strongCospectralPlusSupport k4MinusE 0 1 = {lam₁, lam₂} := by
    rw [hsupp_raw]; ext θ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hne, ⟨w, _, hwu, heig⟩⟩
      · exact absurd hμ hne
      · rw [k4MinusE_adjMatrix_eq] at heig
        have h0 := congrFun heig 0; have h1 := congrFun heig 1
        have h2 := congrFun heig 2; have h3 := congrFun heig 3
        simp [adjMatK4MinusE, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
        exfalso; apply hwu; linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rw [hμ]; dsimp [lam₁]; linarith,
          ![2, 2, lam₁, lam₁], fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num,
          k4MinusE_eig_quad lam₁ hq1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by rw [hμ]; dsimp [lam₂]; linarith,
          ![2, 2, lam₂, lam₂], fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num,
          k4MinusE_eig_quad lam₂ hq2⟩
  refine ⟨k4MinusE, inferInstance, ⟨htw, by decide⟩, hμ, ?_, hsupp_eq, ?_⟩
  · let τ : ℝ := 2 * Real.pi / Real.sqrt 17
    refine hasProperFractionalRevivalAt_of_aligned (lam₁ := lam₁) htw hsc (by positivity)
      (fun θ hθ ↦ ?_)
      (fun hsin0 ↦ by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
        rw [hμ] at hm
        have hm' : ((1 + Real.sqrt 17) / (2 * Real.sqrt 17)) * Real.pi = (m : ℝ) * Real.pi := by
          dsimp [τ, lam₁] at hm; linear_combination -hm
        have h2 : 1 + Real.sqrt 17 = (m : ℝ) * (2 * Real.sqrt 17) :=
          (div_eq_iff (mul_ne_zero two_ne_zero (by positivity))).mp
            (mul_right_cancel₀ Real.pi_ne_zero hm')
        have hrat_17 : (1 : ℝ) = ((2 * m - 1 : ℤ) : ℝ) * Real.sqrt 17 := by
          push_cast; linear_combination h2
        have hsq_17 : (2 * m - 1) ^ 2 * 17 = (1 : ℤ) := by
          have hsq := congrArg (· ^ 2) hrat_17
          rw [mul_pow, h17_sq] at hsq; exact_mod_cast hsq.symm
        have h17_dvd : (17 : ℤ) ∣ 1 := ⟨(2 * m - 1) ^ 2, by linarith⟩; omega)
    rw [hsupp_eq, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl
    · rfl
    · refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := -1) ?_
      dsimp [τ, lam₁, lam₂]; field_simp [show Real.sqrt 17 ≠ 0 by positivity]; ring
  · rintro ⟨a, Δ, hgt, hsf, _, hall⟩
    rw [hsupp_eq] at hall
    obtain ⟨b₁, ⟨k₁, rfl⟩, hb₁⟩ := hall lam₁ (by simp [lam₁])
    obtain ⟨b₂, ⟨k₂, rfl⟩, hb₂⟩ := hall lam₂ (by simp [lam₂])
    have hdiff : Real.sqrt 17 = ((k₁ - k₂ : ℤ) : ℝ) * Real.sqrt Δ := by
      have h := congrArg₂ (· - ·) hb₁ hb₂
      dsimp [lam₁, lam₂] at h; push_cast at h ⊢; linarith
    have hsq : (k₁ - k₂) ^ 2 * (Δ : ℤ) = (17 : ℤ) := by
      have h1 := congrArg (· ^ 2) hdiff
      rw [h17_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)] at h1
      have h2 : (((k₁ - k₂) ^ 2 * (Δ : ℤ) : ℤ) : ℝ) = ((17 : ℤ) : ℝ) := by
        push_cast at h1 ⊢; exact h1.symm
      exact Int.cast_injective h2
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 17) Δ
      (Int.ofNat_dvd.mp ⟨(k₁ - k₂) ^ 2, by linear_combination -hsq⟩)) with rfl | rfl
    · omega
    · have hk2 : (k₁ - k₂) ^ 2 = 1 :=
        mul_right_cancel₀ (by decide : (17 : ℤ) ≠ 0) (by linear_combination hsq)
      have hk_one : k₁ - k₂ = 1 ∨ k₁ - k₂ = -1 := sq_eq_one_iff.mp hk2
      have hsum : (1 : ℝ) = (a : ℝ) + ((k₁ + k₂ : ℤ) : ℝ) * Real.sqrt 17 := by
        have h := congrArg₂ (· + ·) hb₁ hb₂
        dsimp [lam₁, lam₂] at h; push_cast at h ⊢; linarith
      have hirr := irrational_sqrt_of_one_lt_squarefree (by decide : 1 < 17) hsf
      rcases hk_one with h1 | hneg1
      · have hne : ((2 * k₂ + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k₂ + 1 ≠ 0)
        rw [show k₁ + k₂ = 2 * k₂ + 1 by linarith] at hsum
        refine hirr ⟨((1 - a : ℤ) : ℚ) / ((2 * k₂ + 1 : ℤ) : ℚ), ?_⟩
        push_cast at hsum hne ⊢; rw [div_eq_iff hne]; linear_combination hsum
      · have hne : ((2 * k₂ - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k₂ - 1 ≠ 0)
        rw [show k₁ + k₂ = 2 * k₂ - 1 by linarith] at hsum
        refine hirr ⟨((1 - a : ℤ) : ℚ) / ((2 * k₂ - 1 : ℤ) : ℚ), ?_⟩
        push_cast at hsum hne ⊢; rw [div_eq_iff hne]; linear_combination hsum

/-! ### 2. Erratum 3 Counterexample: `K₄ ∪_{K₂} C₄` -/

private def k4JoinC4 : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧
    ((i.val ≤ 3 ∧ j.val ≤ 3) ∨
     (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
     (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
     (i = 5 ∧ j = 3) ∨ (i = 3 ∧ j = 5))
  symm := ⟨fun _ _ h ↦ by simp only [ne_comm] at h ⊢; tauto⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel k4JoinC4.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧
    ((i.val ≤ 3 ∧ j.val ≤ 3) ∨
     (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
     (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
     (i = 5 ∧ j = 3) ∨ (i = 3 ∧ j = 5))))

private def adjMatK4JoinC4 : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![0, 1, 1, 1, 0, 0], ![1, 0, 1, 1, 0, 0], ![1, 1, 0, 1, 1, 0],
    ![1, 1, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 1, 0]]

private lemma k4JoinC4_adjMatrix_eq : k4JoinC4.adjMatrix ℝ = adjMatK4JoinC4 := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with h
  · suffices adjMatK4JoinC4 i j = 1 from this.symm
    revert h; fin_cases i <;> fin_cases j <;> intro h <;>
      first | exact absurd h (by decide) | rfl
  · suffices adjMatK4JoinC4 i j = 0 from this.symm
    revert h; fin_cases i <;> fin_cases j <;> intro h <;>
      first | exact absurd (by decide) h | rfl

private lemma k4JoinC4_eig_0 :
    k4JoinC4.adjMatrix ℝ *ᵥ ![0, 0, 1, -1, 1, -1] = (0 : ℝ) • ![0, 0, 1, -1, 1, -1] := by
  rw [k4JoinC4_adjMatrix_eq]; funext i; fin_cases i <;>
    simp [adjMatK4JoinC4, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

private lemma k4JoinC4_eig_neg2 :
    k4JoinC4.adjMatrix ℝ *ᵥ ![0, 0, 1, -1, -1, 1] = (-2 : ℝ) • ![0, 0, 1, -1, -1, 1] := by
  rw [k4JoinC4_adjMatrix_eq]; funext i; fin_cases i <;>
    simp [adjMatK4JoinC4, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  all_goals norm_num

private lemma k4JoinC4_eig_1 :
    k4JoinC4.adjMatrix ℝ *ᵥ ![1, 1, 0, 0, -2, -2] = (1 : ℝ) • ![1, 1, 0, 0, -2, -2] := by
  rw [k4JoinC4_adjMatrix_eq]; funext i; fin_cases i <;>
    simp [adjMatK4JoinC4, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  all_goals norm_num

private lemma k4JoinC4_eig_sqrt5 (s : ℝ) (hs : s ^ 2 = 5) :
    k4JoinC4.adjMatrix ℝ *ᵥ ![2, 2, s, s, 1, 1] = (1 + s) • ![2, 2, s, s, 1, 1] := by
  rw [k4JoinC4_adjMatrix_eq]; funext i; fin_cases i <;>
    simp [adjMatK4JoinC4, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · ring
  · ring
  · linear_combination -hs
  · linear_combination -hs
  · ring
  · ring

private lemma k4JoinC4_eigenvalues :
    k4JoinC4.spectrumMultiset =
      ({(-1 : ℝ), 0, -2, 1, 1 + Real.sqrt 5, 1 - Real.sqrt 5} : Finset ℝ).val := by
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_lt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let S : Finset ℝ := {(-1 : ℝ), 0, -2, 1, 1 + Real.sqrt 5, 1 - Real.sqrt 5}
  have hcardS : S.card = 6 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> linarith),
      Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> linarith),
      Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨by norm_num, ?_, ?_⟩ <;> linarith),
      Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, ?_⟩ <;> linarith),
      Finset.card_insert_of_notMem (by simp; linarith), Finset.card_singleton]
  have heig_mem (θ : ℝ) (v : Fin 6 → ℝ) (hv : v ≠ 0) (heig : k4JoinC4.adjMatrix ℝ *ᵥ v = θ • v) :
      θ ∈ k4JoinC4.spectrumMultiset := by
    rw [k4JoinC4.mem_spectrumMultiset_iff_exists_eigenvector]
    exact ⟨v, hv, (k4JoinC4.mem_eigenspace_iff θ v).mpr heig⟩
  have hsub : S.val ≤ k4JoinC4.spectrumMultiset :=
    (Multiset.le_iff_subset (Finset.nodup S)).mpr fun θ hθ ↦ by
      simp only [S, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact heig_mem (-1) ![1, -1, 0, 0, 0, 0]
          (fun h ↦ by have := congrFun h 0; norm_num at this) (by
            rw [k4JoinC4_adjMatrix_eq]; funext i; fin_cases i <;>
              simp [adjMatK4JoinC4, Matrix.mulVec, dotProduct, Fin.sum_univ_six])
      · exact heig_mem 0 ![0, 0, 1, -1, 1, -1]
          (fun h ↦ by have := congrFun h 2; norm_num at this) k4JoinC4_eig_0
      · exact heig_mem (-2) ![0, 0, 1, -1, -1, 1]
          (fun h ↦ by have := congrFun h 2; norm_num at this) k4JoinC4_eig_neg2
      · exact heig_mem 1 ![1, 1, 0, 0, -2, -2]
          (fun h ↦ by have := congrFun h 0; norm_num at this) k4JoinC4_eig_1
      · exact heig_mem (1 + Real.sqrt 5) ![2, 2, Real.sqrt 5, Real.sqrt 5, 1, 1]
          (fun h ↦ by have := congrFun h 0; norm_num at this) (k4JoinC4_eig_sqrt5 _ h5_sq)
      · exact heig_mem (1 - Real.sqrt 5) ![2, 2, -Real.sqrt 5, -Real.sqrt 5, 1, 1]
          (fun h ↦ by have := congrFun h 0; norm_num at this)
          (by simpa [sub_eq_add_neg] using k4JoinC4_eig_sqrt5 (-Real.sqrt 5) (by simp [h5_sq]))
  exact (Multiset.eq_of_le_of_card_le hsub (by
    rw [k4JoinC4.card_spectrumMultiset, Fintype.card_fin]; exact hcardS.ge)).symm

/-- **Erratum 3 counterexample (`K₄ ∪_{K₂} C₄` on `Fin 6`)**: vertices `0` and `1` are true twins
admitting proper fractional revival at `τ = 2π / √5` with `1 ∈ Φ⁺_{0, 1}` (an integer), yet
neither `0` nor `1` is periodic (refuting the source's Corollary 5.12 hypothesis that a single
integer in `Φ⁺_{u, v}` implies periodicity). -/
theorem exists_fr_int_in_support_not_periodic_counterexample :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj),
      AreTrueTwins G 0 1 ∧
      (∃ α β : ℂ, HasProperFractionalRevivalAt G 0 1 α β (2 * Real.pi / Real.sqrt 5)) ∧
      (1 : ℝ) ∈ strongCospectralPlusSupport G 0 1 ∧
      ¬ ∃ τ : ℝ, G.IsPeriodicAt 0 τ := by
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2_lt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htw : AreTwins k4JoinC4 0 1 := ⟨by decide, fun w h0 h1 ↦ by
    fin_cases w <;> simp at h0 h1 <;> decide⟩
  have hμ : twinEigenvalue k4JoinC4 0 1 = -1 := by
    rw [twinEigenvalue_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : k4JoinC4.Adj 0 1) h)]
  have hm_eig : k4JoinC4.adjMatrix ℝ *ᵥ ![2, 2, -Real.sqrt 5, -Real.sqrt 5, 1, 1] =
      (1 - Real.sqrt 5) • ![2, 2, -Real.sqrt 5, -Real.sqrt 5, 1, 1] := by
    simpa [sub_eq_add_neg] using k4JoinC4_eig_sqrt5 (-Real.sqrt 5) (by simp [h5_sq])
  obtain ⟨hsc, hsupp_raw⟩ := simple_spectrum_twin_support htw
    {(-1 : ℝ), 0, -2, 1, 1 + Real.sqrt 5, 1 - Real.sqrt 5} k4JoinC4_eigenvalues
    (inst := Classical.decPred _) fun θ hθ hne ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hμ hne
      · exact Or.inl ⟨![0, 0, 1, -1, 1, -1],
          fun h ↦ by have := congrFun h 2; norm_num at this, rfl, k4JoinC4_eig_0⟩
      · exact Or.inl ⟨![0, 0, 1, -1, -1, 1],
          fun h ↦ by have := congrFun h 2; norm_num at this, rfl, k4JoinC4_eig_neg2⟩
      · exact Or.inr ⟨![1, 1, 0, 0, -2, -2],
          fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num, k4JoinC4_eig_1⟩
      · exact Or.inr ⟨![2, 2, Real.sqrt 5, Real.sqrt 5, 1, 1],
          fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num,
          k4JoinC4_eig_sqrt5 _ h5_sq⟩
      · exact Or.inr ⟨![2, 2, -Real.sqrt 5, -Real.sqrt 5, 1, 1],
          fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num, hm_eig⟩
  have hplus_eq : strongCospectralPlusSupport k4JoinC4 0 1 =
      {(1 : ℝ), 1 + Real.sqrt 5, 1 - Real.sqrt 5} := by
    rw [hsupp_raw]; ext θ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hne, ⟨w, _, hwu, heig⟩⟩
      · exact absurd hμ hne
      · rw [k4JoinC4_adjMatrix_eq] at heig
        have h0 := congrFun heig 0; have h1 := congrFun heig 1
        have h2 := congrFun heig 2; have h3 := congrFun heig 3
        have h4 := congrFun heig 4; have h5 := congrFun heig 5
        simp [adjMatK4JoinC4, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
        exfalso; apply hwu; linarith
      · rw [k4JoinC4_adjMatrix_eq] at heig
        have h0 := congrFun heig 0; have h1 := congrFun heig 1
        have h2 := congrFun heig 2; have h3 := congrFun heig 3
        have h4 := congrFun heig 4; have h5 := congrFun heig 5
        simp [adjMatK4JoinC4, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
        exfalso; apply hwu; linarith
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hμ]; norm_num,
          ![1, 1, 0, 0, -2, -2], fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num,
          k4JoinC4_eig_1⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [hμ]; linarith,
          ![2, 2, Real.sqrt 5, Real.sqrt 5, 1, 1],
          fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num,
          k4JoinC4_eig_sqrt5 _ h5_sq⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by rw [hμ]; linarith,
          ![2, 2, -Real.sqrt 5, -Real.sqrt 5, 1, 1],
          fun h ↦ by have := congrFun h 0; norm_num at this, by norm_num, hm_eig⟩
  refine ⟨k4JoinC4, inferInstance, ⟨htw, by decide⟩, ?_, by rw [hplus_eq]; simp, ?_⟩
  · let τ : ℝ := 2 * Real.pi / Real.sqrt 5
    refine hasProperFractionalRevivalAt_of_aligned (lam₁ := 1) htw hsc (by positivity)
      (fun θ hθ ↦ ?_)
      (fun hsin0 ↦ by
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin0
        rw [hμ] at hm
        have hm' : (2 / Real.sqrt 5) * Real.pi = (m : ℝ) * Real.pi := by linear_combination -hm
        have hrat_5 : (2 : ℝ) = (m : ℝ) * Real.sqrt 5 :=
          (div_eq_iff (by positivity)).mp (mul_right_cancel₀ Real.pi_ne_zero hm')
        have hsq_5 : m ^ 2 * 5 = (4 : ℤ) := by
          have hsq := congrArg (· ^ 2) hrat_5
          rw [mul_pow, h5_sq] at hsq; exact_mod_cast hsq.symm
        have h5_dvd : (5 : ℤ) ∣ 4 := ⟨m ^ 2, by linarith⟩; omega)
    rw [hplus_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl
    · rfl
    · refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := 1) ?_
      field_simp [show Real.sqrt 5 ≠ 0 by positivity]; ring
    · refine exp_I_mul_eq_of_sub_eq_int_mul_two_pi (k := -1) ?_
      field_simp [show Real.sqrt 5 ≠ 0 by positivity]; ring
  · rintro ⟨τ, hper⟩
    have h1_plus : (1 : ℝ) ∈ strongCospectralPlusSupport k4JoinC4 0 1 := by rw [hplus_eq]; simp
    have hp_plus : 1 + Real.sqrt 5 ∈ strongCospectralPlusSupport k4JoinC4 0 1 := by
      rw [hplus_eq]; simp
    have hmem_neg1 : (-1 : ℝ) ∈ k4JoinC4.eigenvalueSupport 0 := by
      rw [← hμ]; exact twinEigenvalue_mem_eigenvalueSupport htw
    obtain ⟨r, hr⟩ := hper.ratio_mem_range_ratCast
      (mem_eigenvalueSupport_of_mem_plus htw hp_plus)
      (mem_eigenvalueSupport_of_mem_plus htw h1_plus)
      (mem_eigenvalueSupport_of_mem_plus htw h1_plus) hmem_neg1 (by norm_num)
    have hirr := irrational_sqrt_of_one_lt_squarefree (by decide : 1 < 5) Nat.prime_five.squarefree
    exact hirr ⟨2 * r, by push_cast; linarith⟩

end Counterexamples

end Papers.arxiv_2605_00518
